import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s37941 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 140204310257855) (lf 909834881834975252) (lf 1204363)) (node (lf 101716168335525) (lf 8043591143241168617488) (lf 101716168335525) (lf 101716168335525)) (node (lf 1548465) (lf 9371927868729675431980) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 1098969579348983846) (lf 6241755165) (lf 6241755165))) (node (node (lf 43433863667727) (lf 3244331) (lf 9224110711864247484442) (lf 43433863667727)) (node (lf 26941189349391) (lf 7895981166252251250712) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 8043744303011894837332) (lf 59928551710789) (lf 59928551710789)) (node (lf 974887) (lf 765686706262409224) (lf 974887) (lf 974887))) (node (node (lf 118208171548823) (lf 3490145) (lf 7748398214159633039398) (lf 118208171548823)) (node (lf 1499191) (lf 6346391615862070296604) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 1157518572118163468) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161132188794928) (lf 891789696731086860) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 85837127663781805736230924) (lf 954870333855924252) (lf 8707809067571555745862) (lf 85837127663781805736230924)) (node (lf 12550758555) (lf 6862963501421172195358) (lf 12550758555) (lf 12550758555)) (node (lf 135804116066455) (lf 725164212468531222) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393817) (lf 7231871352502177021966) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 2751602697) (lf 3318163) (lf 1126010965704917012) (lf 2751602697)) (node (lf 1400875) (lf 8043744265628499492880) (lf 1400875) (lf 1400875)) (node (lf 1459212463857270853) (lf 9371927873127721943092) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 1107978977626996778) (lf 6376087583) (lf 6376087583))) (node (node (lf 26939175854093) (lf 3506491) (lf 7748524308352129875994) (lf 26939175854093)) (node (lf 11745419407) (lf 7600869289869380583448) (lf 11745419407) (lf 11745419407)) (node (lf 114912724033677) (lf 9372081028500401651824) (lf 114912724033677) (lf 114912724033677)) (node (lf 1925323) (lf 7305604282303086018568) (lf 1925323) (lf 1925323))) (node (node (lf 101715094462601) (lf 3211639) (lf 9224263840848648126502) (lf 101715094462601)) (node (lf 12282290327) (lf 8043537106642709839900) (lf 12282290327) (lf 12282290327)) (node (lf 1744981) (lf 1157562552583929868) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 7231862344203410636812) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 981891932828155950) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12685107381) (lf 7527109338470707314718) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 1125988427595989014) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936701104218) (lf 747680004065902612) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 13624254603) (lf 3522833) (lf 7748371183765775745046) (lf 13624254603)) (node (lf 24741897609229) (lf 6420178589958019465240) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 8043681238323460374586) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114587295) (lf 1107994370789785670) (lf 17114587295) (lf 17114587295))) (node (node (lf 97316510998665) (lf 3195211) (lf 7453250307880231714852) (lf 97316510998665)) (node (lf 11879686313) (lf 7896044216647034552344) (lf 11879686313) (lf 11879686313)) (node (lf 100948774286038799349235726) (lf 738678858701897736) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873069) (lf 7453232278088559411208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1270064576834289691) (lf 3342715) (lf 9002893906963499352106) (lf 1270064576834289691)) (node (lf 8120639529) (lf 7527109337371195686940) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 1107974028549603342) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863572) (lf 7453250294686092181516) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8191210140627843072142) (lf 1117009268907638868) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4228309023) (lf 8043735266125826129950) (lf 4228309023) (lf 4228309023)) (node (lf 67626341195803) (lf 1098966830100152346) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 945840589646282772) (lf 2072701) (lf 2072701)))) (node (node (node (lf 95118293049483) (lf 3326235) (lf 7453376400973216923670) (lf 95118293049483)) (node (lf 103915460059277) (lf 6641584554839210524696) (lf 103915460059277) (lf 103915460059277)) (node (lf 181424653697099) (lf 9372026955618059157562) (lf 181424653697099) (lf 181424653697099)) (node (lf 1826977) (lf 6124949611188743929864) (lf 1826977) (lf 1826977))) (node (node (lf 46732801155093) (lf 3293523) (lf 9224263839749136498724) (lf 46732801155093)) (node (lf 133053390684306) (lf 7896134288639582126104) (lf 133053390684306) (lf 133053390684306)) (node (lf 5436465225) (lf 1098966828892192776) (lf 5436465225) (lf 5436465225)) (node (lf 17114734799) (lf 7453376393276635529224) (lf 17114734799) (lf 17114734799))) (node (node (lf 8043492070650799079562) (lf 918841536031588368) (lf 8707755023276515573828) (lf 8043492070650799079562)) (node (lf 34638576050203) (lf 8043735265026314502172) (lf 34638576050203) (lf 34638576050203)) (node (lf 65426780905495) (lf 141300398063636) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086666477617206) (lf 9076897039547911536652) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 12081004709) (lf 6641530507245635469328) (lf 12081004709) (lf 12081004709)) (node (lf 516157) (lf 9150485872852442087464) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 1157540563961659428) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345131196) (lf 891803990382395412) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 106505) (lf 1056895) (lf 1107993268392067092) (lf 106505)) (node (lf 11879653543) (lf 8043618164838932889616) (lf 11879653543) (lf 11879653543)) (node (lf 1515681) (lf 8043618181331607306286) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 1157562554328760358) (lf 16980353243) (lf 16980353243))) (node (node (lf 113809185431691) (lf 3375405) (lf 7453232287984164061210) (lf 113809185431691)) (node (lf 11142112670088899641358) (lf 7379481339386699038744) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 44535388872717) (lf 9372081013107238862932) (lf 44535388872717) (lf 44535388872717)) (node (lf 16174882985) (lf 945830694041583624) (lf 16174882985) (lf 16174882985))) (node (node (lf 118209782145171) (lf 3244397) (lf 7305793449980110340134) (lf 118209782145171)) (node (lf 65425170161687) (lf 7379409283991684235292) (lf 65425170161687) (lf 65425170161687)) (node (lf 185823237144659) (lf 1157533965281181708) (lf 185823237144659) (lf 185823237144659)) (node (lf 1974449) (lf 1098955282677137420) (lf 1974449) (lf 1974449))) (node (node (lf 8117414157133615939724) (lf 878304192522305566) (lf 9224434995226674561094) (lf 8117414157133615939724)) (node (lf 9224227824150619963546) (lf 6862972508620426952734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076770979996205891734) (lf 765700457405693974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872528070710125068344) (lf 8707610878401625505806) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 92919001391241) (lf 3482023) (lf 1108015258624950292) (lf 92919001391241)) (node (lf 163831125213227) (lf 9372062961325334003728) (lf 163831125213227) (lf 163831125213227)) (node (lf 112163609419970) (lf 9371783759039157452854) (lf 112163609419970) (lf 112163609419970)) (node (lf 8523604047) (lf 891820489163980868) (lf 8523604047) (lf 8523604047))) (node (node (lf 44531361882121) (lf 3408193) (lf 9076707896060143026202) (lf 44531361882121)) (node (lf 3288719405) (lf 6863008534118911098904) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629901) (lf 88520216551438) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 9224065665972369047560) (lf 15772246187) (lf 15772246187))) (node (node (lf 972865490711134344) (lf 3424633) (lf 9076707902657212792870) (lf 972865490711134344)) (node (lf 135802505322663) (lf 9297933718055750565916) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 725164211931660302) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 9076536751577721241612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 105014032031895) (lf 981891933365026870) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685058221) (lf 8043618172535514284062) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 1157516374034399258) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140467) (lf 909809593067159572) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 11476885643) (lf 3277079) (lf 7305658333195195957270) (lf 11476885643)) (node (lf 33538124849165) (lf 7379409281792660979736) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027399367) (lf 9371864826031473524794) (lf 14027399367) (lf 14027399367)) (node (lf 1056863) (lf 1157554860163170378) (lf 1056863) (lf 1056863))) (node (node (lf 7674638256168252850312) (lf 3342667) (lf 7305793448880598712356) (lf 7674638256168252850312)) (node (lf 16174686377) (lf 7527172385566955733016) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300559) (lf 765700456466169864) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104396091597) (lf 9076545756577952743432) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 120407194837147) (lf 3441021) (lf 7748524317148222898218) (lf 120407194837147)) (node (lf 12416639129) (lf 8043618171436002656284) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 88521021014036) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135043461982617780) (lf 7305793435686459179020) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 270361) (lf 1144034165206794330) (lf 270361) (lf 270361)) (node (lf 8523341855) (lf 9298140884738121613342) (lf 8523341855) (lf 8523341855)) (node (lf 67626072629275) (lf 747687708901818404) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727732019261) (lf 747687700647411732) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 112710479126669) (lf 3473693) (lf 9076689879462610255894) (lf 112710479126669)) (node (lf 130304007577741) (lf 7527028270378879615000) (lf 130304007577741) (lf 130304007577741)) (node (lf 129206509478091) (lf 9372026963314640552008) (lf 129206509478091) (lf 129206509478091)) (node (lf 1810593) (lf 5682236760618164142088) (lf 1810593) (lf 1810593))) (node (node (lf 30238650343447) (lf 3539285) (lf 9076707901557701165092) (lf 30238650343447)) (node (lf 11363464596172608667668) (lf 9371873814539030609944) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 5436448785) (lf 1125988426656464904) (lf 5436448785) (lf 5436448785)) (node (lf 17114685615) (lf 9076689871766028861448) (lf 17114685615) (lf 17114685615))) (node (node (lf 8043618172539877081226) (lf 878288798956634136) (lf 7748542345840383574084) (lf 8043618172539877081226)) (node (lf 11585104751533025091626) (lf 9298140883638609985564) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 135804250415315) (lf 111059332055060) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672215) (lf 765690004797292558) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 100617059377319) (lf 9297861653864642740240) (lf 100617059377319) (lf 100617059377319)) (node (lf 499761) (lf 9371765739143089799212) (lf 499761) (lf 499761)) (node (lf 9224371956933029609626) (lf 1125990077601628196) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089087) (lf 1098969576328445972) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 172045) (lf 2105599) (lf 1062958370958917652) (lf 172045)) (node (lf 97318121808009) (lf 8043699229632225706000) (lf 97318121808009) (lf 97318121808009)) (node (lf 2105505) (lf 9371927869829187059758) (lf 2105505) (lf 2105505)) (node (lf 14832803997) (lf 909820594022334506) (lf 14832803997) (lf 14832803997))) (node (node (lf 113811198828687) (lf 3506477) (lf 9224119719063502241818) (lf 113811198828687)) (node (lf 11879702695) (lf 7895990173451506008088) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939109294114897932) (lf 9372026971011221946454) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16107765928) (lf 1125974681820758024) (lf 16107765928) (lf 16107765928))) (node (node (lf 963870386017198226) (lf 3441009) (lf 9002893904764476096550) (lf 963870386017198226)) (node (lf 12416639143) (lf 7895918118056491204636) (lf 12416639143) (lf 12416639143)) (node (lf 118211795902611) (lf 1157540562351046668) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662547) (lf 6124994649384040972300) (lf 16443662547) (lf 16443662547))) (node (node (lf 34636696870935) (lf 981891931754414110) (lf 9224480056511715786868) (lf 34636696870935)) (node (lf 4094124061) (lf 6862999530218191224862) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 1157533965952270358) (lf 5973401685) (lf 5973401685)) (node (lf 136905775325369) (lf 7305793436785970806798) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 92369178460297) (lf 3162383) (lf 1126035154961088532) (lf 92369178460297)) (node (lf 129205167038635) (lf 6420169582758764707864) (lf 129205167038635) (lf 129205167038635)) (node (lf 5839118407) (lf 8855401025763917086774) (lf 5839118407) (lf 5839118407)) (node (lf 14967070927) (lf 1157554859760517188) (lf 14967070927) (lf 14967070927))) (node (node (lf 82209907429036952849072140) (lf 3522881) (lf 7453232293481722200100) (lf 82209907429036952849072140)) (node (lf 7583703085) (lf 7822239225953552613400) (lf 7583703085) (lf 7583703085)) (node (lf 8707854109071898132620) (lf 137449759055994) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722466349) (lf 7305649318299359805448) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1269787) (lf 3539321) (lf 9224317884044176670758) (lf 1269787)) (node (lf 1515577) (lf 8043564128240474112028) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1157516373229092878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 7453232280287582666764) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 122608365592731) (lf 963880284506996808) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091053) (lf 9371783745845017919518) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 891801247240732698) (lf 14564270233) (lf 14564270233)) (node (lf 138005018534075) (lf 1107967979624251412) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 1155085) (lf 3473689) (lf 9224119716864478986262) (lf 1155085)) (node (lf 90673421238059478307651596) (lf 7895918115857467949080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 8043744288718243676218) (lf 114912455598217) (lf 114912455598217)) (node (lf 729169) (lf 1099008062255956076) (lf 729169) (lf 729169))) (node (node (lf 14161207443) (lf 3359055) (lf 9002893903664964468772) (lf 14161207443)) (node (lf 16308953269) (lf 8043681219631762702360) (lf 16308953269) (lf 16308953269)) (node (lf 13893198023) (lf 1157532865501102088) (lf 13893198023) (lf 13893198023)) (node (lf 1135039063399416012) (lf 9224137723566407106568) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 120407060603019) (lf 3359103) (lf 9224263843047671382058) (lf 120407060603019)) (node (lf 16711622837) (lf 9371783744745506291740) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254355) (lf 90168610816020) (lf 65426915254355) (lf 65426915254355)) (node (lf 69827109511223) (lf 9076680866765797359628) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319065) (lf 6346364587667236257808) (lf 1319065) (lf 1319065)) (node (lf 17114325179) (lf 9298275992726942973982) (lf 17114325179) (lf 17114325179)) (node (lf 121510733439179) (lf 882795697723179044) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419772) (lf 909817289648668692) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 918820095555379338) (lf 3490079) (lf 6125057707475405668378) (lf 918820095555379338)) (node (lf 130304812884109) (lf 8043537104443686584344) (lf 130304812884109) (lf 130304812884109)) (node (lf 129207314800843) (lf 9298140910026889052236) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105553) (lf 7305550239107557474312) (lf 2105553) (lf 2105553))) (node (node (lf 1252030385236410391) (lf 3359067) (lf 9076743930354720194596) (lf 1252030385236410391)) (node (lf 12416622757) (lf 9150548914451132366872) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 141296639574028) (lf 14027448525) (lf 14027448525)) (node (lf 139654084772014) (lf 9076861008551869251592) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 51129237069845) (lf 878301993096364056) (lf 9224281871739832057924) (lf 51129237069845)) (node (lf 12685107355) (lf 6346436652957855711262) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 129753177489428) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421687) (lf 1107963581577723918) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12215189671) (lf 9297870661063897497616) (lf 12215189671) (lf 12215189671)) (node (lf 1056817) (lf 8043699245025388494892) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 882796797234806822) (lf 6241869909) (lf 6241869909)) (node (lf 14093889002893577273406) (lf 891806189405683732) (lf 14093889002893577273406) (lf 14093889002893577273406))))) (node (node (node (node (lf 565269) (lf 3187075) (lf 945866977925742612) (lf 565269)) (node (lf 11342749833) (lf 9298086833846011674640) (lf 11342749833) (lf 11342749833)) (node (lf 1663171) (lf 8043618184630142189620) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 1062942981353209898) (lf 1826911) (lf 1826911))) (node (node (lf 927837191354318991) (lf 3391797) (lf 7748515301152875118618) (lf 927837191354318991)) (node (lf 105015105904783) (lf 9371729699350954491928) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871749) (lf 9298276025712291807322) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 7231799291609604079624) (lf 16846266603) (lf 16846266603))) (node (node (lf 84626873552489231146975240) (lf 3539313) (lf 7748524314949199642662) (lf 84626873552489231146975240)) (node (lf 135802102669479) (lf 9297870667660967264284) (lf 135802102669479) (lf 135802102669479)) (node (lf 8043744303020015894674) (lf 1157559254048997388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023667) (lf 7231817308207136849932) (lf 2023667) (lf 2023667))) (node (node (lf 52231030431771) (lf 981891932425502760) (lf 52231030431771) (lf 52231030431771)) (node (lf 8389107765) (lf 8043600158137004769310) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 1157554856673509398) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 7748524301755060109326) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 900812294652559497) (lf 3408145) (lf 6272631657866327261206) (lf 900812294652559497)) (node (lf 1053937981860438154) (lf 7822122132363240767512) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 117661167575234) (lf 9371927874227233570870) (lf 117661167575234) (lf 117661167575234)) (node (lf 17114587351) (lf 1157536168196784198) (lf 17114587351) (lf 17114587351))) (node (node (lf 97316511015053) (lf 3424585) (lf 9076545771971115532324) (lf 97316511015053)) (node (lf 11879702701) (lf 9297978751853001097240) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139599) (lf 88519813005320) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639371844329504812) (lf 9224110701968642834440) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 50031738740763) (lf 3219847) (lf 7305793452179133595690) (lf 50031738740763)) (node (lf 8120639543) (lf 6863008536317934354460) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 945844441963970574) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 9076545758776975998988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7010483411371519295630) (lf 963883583041880142) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228341807) (lf 9371864810638310735902) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978075) (lf 945844442769276954) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501002938) (lf 765696601867108372) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 42334217707533) (lf 3195163) (lf 7305793441184017317910) (lf 42334217707533)) (node (lf 130304007577771) (lf 9297870665461944008728) (lf 130304007577771) (lf 130304007577771)) (node (lf 14564270217) (lf 9150566947541339553850) (lf 14564270217) (lf 14564270217)) (node (lf 1827037) (lf 1157562559026380908) (lf 1827037) (lf 1827037))) (node (node (lf 1946361877) (lf 3162451) (lf 7748524313849688014884) (lf 1946361877)) (node (lf 16308953235) (lf 9371846792941266337816) (lf 16308953235) (lf 16308953235)) (node (lf 14966972615) (lf 1157536164036034568) (lf 14966972615) (lf 14966972615)) (node (lf 1135039063399170220) (lf 8707745983091911983112) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 102815008776331) (lf 3473791) (lf 9224317886243199926314) (lf 102815008776331)) (node (lf 1531963) (lf 9298077833243826683932) (lf 1531963) (lf 1531963)) (node (lf 65426781003847) (lf 93469293232148) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523800663) (lf 8707754992490189996044) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413531813) (lf 9297843639466133225488) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819226783) (lf 9371765736944066543656) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139035) (lf 909817295487451172) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067245805) (lf 1107975676205760532) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1171471) (lf 3506473) (lf 7453223280784909303834) (lf 1171471)) (node (lf 8707709976289488486540) (lf 9371702677753190219800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634058123378647646346) (lf 9372062994310682837068) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925315) (lf 675614712372822024) (lf 1925315) (lf 1925315))) (node (node (lf 87421443301523) (lf 3375457) (lf 9224480012531250675748) (lf 87421443301523)) (node (lf 16443154597) (lf 9372026936926361485336) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 738678858970333196) (lf 14027432137) (lf 14027432137)) (node (lf 1974385) (lf 738667307118788620) (lf 1974385) (lf 1974385))) (node (node (lf 85835946946058649289785356) (lf 963877532842246168) (lf 9224480030123436720196) (lf 85835946946058649289785356)) (node (lf 12819325083) (lf 6862945487022662680606) (lf 12819325083) (lf 12819325083)) (node (lf 118211661586583) (lf 141303619682324) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050661371822262) (lf 7231862345302922264590) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 89462576903014139050622984) (lf 8043555114444149587984) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1564849) (lf 8855364991469339918380) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 1157536166049300518) (lf 6241820749) (lf 6241820749)) (node (lf 17114816703) (lf 1098971775351734292) (lf 17114816703) (lf 17114816703)))))) (node (node (node (node (node (lf 1597579) (lf 17114587327) (lf 945863679390810132) (lf 1597579)) (node (lf 92919941079177) (lf 9371765723749927010320) (lf 92919941079177) (lf 92919941079177)) (node (lf 1548449) (lf 9372026947921477763116) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 1157559255793827878) (lf 8389369885) (lf 8389369885))) (node (node (lf 1215997190170869775) (lf 3260715) (lf 6272640667264605274138) (lf 1215997190170869775)) (node (lf 25841409253391) (lf 6641611576436974796824) (lf 25841409253391) (lf 25841409253391)) (node (lf 42336231399437) (lf 9150548947436481200212) (lf 42336231399437) (lf 42336231399437)) (node (lf 581671) (lf 882780298318872584) (lf 581671) (lf 581671))) (node (node (lf 118209782161559) (lf 3514795) (lf 9002776811174164250662) (lf 118209782161559)) (node (lf 31339772698647) (lf 6420178592157042720796) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948497) (lf 882794047046451212) (lf 16174948497) (lf 16174948497)) (node (lf 1974509) (lf 909804095509004300) (lf 1974509) (lf 1974509))) (node (node (lf 103914386186381) (lf 981891931620196380) (lf 9002956972751445442630) (lf 103914386186381)) (node (lf 16845856939) (lf 7527046288075924013086) (lf 16845856939) (lf 16845856939)) (node (lf 9076798002144061571270) (lf 1157509776696098838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440393785) (lf 7305658328797149446158) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 4899086345) (lf 3350935) (lf 1062964968028782612) (lf 4899086345)) (node (lf 32438747504683) (lf 9298140877041540218896) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111747322053) (lf 9372026952319524274228) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 1107978975479513130) (lf 6376054863) (lf 6376054863))) (node (node (lf 44531361898509) (lf 3522875) (lf 8707755000186771390490) (lf 44531361898509)) (node (lf 12819226767) (lf 7896017195049270280216) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323533) (lf 9372081032898448162936) (lf 130306155323533) (lf 130306155323533)) (node (lf 1925291) (lf 7453178234893030866952) (lf 1925291) (lf 1925291))) (node (node (lf 119307280507017) (lf 3252619) (lf 7748542329347709157414) (lf 119307280507017)) (node (lf 16577388711) (lf 6862963500321660567580) (lf 16577388711) (lf 16577388711)) (node (lf 64327403610195) (lf 88520215658510) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 7305649320498383061004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572614550798350) (lf 1080971124630487086) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12685107373) (lf 7600896314765679738910) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 738678859909857306) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936701104186) (lf 765694402843820052) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 10403045515) (lf 3162391) (lf 9076536757075279380502) (lf 10403045515)) (node (lf 59926403964965) (lf 6641539518842936737816) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502125765) (lf 8043699252721969889338) (lf 119310502125765) (lf 119310502125765)) (node (lf 778333) (lf 1157560357452955718) (lf 778333) (lf 778333))) (node (node (lf 114908697043081) (lf 3244363) (lf 7748398213060121411620) (lf 114908697043081)) (node (lf 11879686289) (lf 8043618169236979400728) (lf 11879686289) (lf 11879686289)) (node (lf 12322848423588720590862) (lf 1157515273314795528) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 139104127639757) (lf 7748380183268449107976) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87421711769747) (lf 3375485) (lf 9076680883258471776298) (lf 87421711769747)) (node (lf 8120639513) (lf 7600896313666168111132) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1125988427059118094) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135043461982863540) (lf 7748398199865981878284) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1318945) (lf 981902379597906006) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 8043744273325080887326) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694859) (lf 1107974029354909722) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732084845) (lf 1062934181702746132) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 112710479093899) (lf 3375389) (lf 7748524306153106620438) (lf 112710479093899)) (node (lf 130303739125901) (lf 6715371531134182948888) (lf 130303739125901) (lf 130303739125901)) (node (lf 181425459003467) (lf 9298276008120105762874) (lf 181425459003467) (lf 181425459003467)) (node (lf 1810649) (lf 7231754255613330292744) (lf 1810649) (lf 1810649))) (node (node (lf 3557007381) (lf 3342675) (lf 7748542328248197529636) (lf 3557007381)) (node (lf 133053390700690) (lf 8043708241229526974488) (lf 133053390700690) (lf 133053390700690)) (node (lf 7583965263) (lf 1157559253780561928) (lf 7583965263) (lf 7583965263)) (node (lf 17114734767) (lf 7748524298456525225992) (lf 17114734767) (lf 17114734767))) (node (node (lf 8043618172539944263826) (lf 963877532305375248) (lf 9002902928456405270596) (lf 8043618172539944263826)) (node (lf 67624193450027) (lf 8043744272225569259548) (lf 67624193450027) (lf 67624193450027)) (node (lf 103367511432038939215151174) (lf 108862456250388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204444672243) (lf 9224479999337111142412) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1368103) (lf 6862891436130552741904) (lf 1368103) (lf 1368103)) (node (lf 516153) (lf 9298059825442386935848) (lf 516153) (lf 516153)) (node (lf 9224371956933029675210) (lf 1062939680670842916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 909818389160312852) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 172041) (lf 1056893) (lf 1126007667169984532) (lf 172041)) (node (lf 101716168335497) (lf 9297996761853464100880) (lf 101716168335497) (lf 101716168335497)) (node (lf 2105529) (lf 9297996778346138517550) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 882798994110578730) (lf 14832853149) (lf 14832853149))) (node (node (lf 96217938911371) (lf 3391789) (lf 7748380193164053757978) (lf 96217938911371)) (node (lf 97318524510375) (lf 7527055291976643887128) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 9298140915524447191126) (lf 59928551661581) (lf 59928551661581)) (node (lf 16711753897) (lf 1062924286098046984) (lf 16711753897) (lf 16711753897))) (node (node (lf 118209782210711) (lf 3285391) (lf 7453367402570055188518) (lf 118209782210711)) (node (lf 65424633159703) (lf 7526983236581629083676) (lf 65424633159703) (lf 65424633159703)) (node (lf 185823505580115) (lf 909815644810723340) (lf 185823505580115) (lf 185823505580115)) (node (lf 16174948529) (lf 1107962482066096140) (lf 16174948529) (lf 16174948529))) (node (node (lf 990895282853224588) (lf 918841536971112478) (lf 9224480031222948347974) (lf 990895282853224588)) (node (lf 1548349) (lf 7379481342685233922078) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061472918) (lf 1157518572789252118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130805) (lf 9002758783581515202574) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 1126029657402867732) (lf 110511187435657)) (node (lf 163831125229611) (lf 9372080975723843518480) (lf 163831125229611) (lf 163831125229611)) (node (lf 116561655931074) (lf 9371846809433940754486) (lf 116561655931074) (lf 116561655931074)) (node (lf 6375989279) (lf 1157533969039278148) (lf 6375989279) (lf 6375989279))) (node (node (lf 44533509398537) (lf 3440961) (lf 6272640672762163413028) (lf 44533509398537)) (node (lf 3288719377) (lf 7379517368183718068248) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898132676) (lf 88521021857818) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 6125057697579801018376) (lf 1941613) (lf 1941613))) (node (node (lf 972878685320454294) (lf 3449251) (lf 9224281855247157641254) (lf 972878685320454294)) (node (lf 135802505322647) (lf 9371720694350722990108) (lf 135802505322647) (lf 135802505322647)) (node (lf 64327135158293) (lf 1157509776159227918) (lf 64327135158293) (lf 64327135158293)) (node (lf 1675407239156768852) (lf 6272640659568023879692) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 122606218076311) (lf 1080971125167358006) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685058205) (lf 8855274911780210950174) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 765700457674129434) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140459) (lf 945838390622994452) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 13624369291) (lf 3375385) (lf 7748380190965030502422) (lf 13624369291)) (node (lf 59926403915789) (lf 7526983234382605828120) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564270279) (lf 8043708259921224646714) (lf 14564270279) (lf 14564270279)) (node (lf 761945) (lf 1107996569813041226) (lf 761945) (lf 761945))) (node (node (lf 7674638256168252833928) (lf 3391821) (lf 7453367401470543560740) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 7600959361861928157208) (lf 16174686353) (lf 16174686353)) (node (lf 14027448519) (lf 882780298318979080) (lf 14027448519) (lf 14027448519)) (node (lf 139104396091565) (lf 9224119709167897591816) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 102814874558611) (lf 3473789) (lf 8707755008982864412714) (lf 102814874558611)) (node (lf 16711622839) (lf 8855274910680699322396) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 84671052595220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 7453367388276404027404) (lf 2023543) (lf 2023543))) (node (node (lf 270353) (lf 1135039060579942512) (lf 270353) (lf 270353)) (node (lf 12819325111) (lf 9371927861033094037534) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961290) (lf 1157516374705487908) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 765702099425329172) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 112711552868493) (lf 3490077) (lf 9224263832052555104278) (lf 112711552868493)) (node (lf 103915460010125) (lf 7600815246673852039192) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813212455051) (lf 9372081006510169096264) (lf 113813212455051) (lf 113813212455051)) (node (lf 1777873) (lf 6051171642093026263048) (lf 1777873) (lf 1777873))) (node (node (lf 47830836387863) (lf 3359063) (lf 9224281854147646013476) (lf 47830836387863)) (node (lf 11363716799950966136868) (lf 7896161310237346398232) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965257) (lf 1157562552315494408) (lf 7583965257) (lf 7583965257)) (node (lf 15772278959) (lf 9224263824355973709832) (lf 15772278959) (lf 15772278959))) (node (node (lf 1286173) (lf 878294296514854936) (lf 8707773037675025088580) (lf 1286173)) (node (lf 11585104751533025091610) (lf 9371927859933582409756) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415303) (lf 141300800765972) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672183) (lf 882783596853755918) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100067236446375) (lf 9371648630159615164432) (lf 100067236446375) (lf 100067236446375)) (node (lf 1056829) (lf 7527109346167288709164) (lf 1056829) (lf 1056829)) (node (lf 9224362949183415074970) (lf 1157562554194542628) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 69827243728991) (lf 1107976775717404692) (lf 69827243728991) (lf 69827243728991))))) (node (node (node (node (lf 303117) (lf 2105597) (lf 1098987168514752532) (lf 303117)) (node (lf 11879653541) (lf 9298077826646756917264) (lf 11879653541) (lf 11879653541)) (node (lf 9445588753034933305504) (lf 9372026949020989390894) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353229) (lf 1157536166317735978) (lf 16980353229) (lf 16980353229))) (node (node (lf 783713206245908618) (lf 3522861) (lf 9076563780872066908186) (lf 783713206245908618)) (node (lf 11879702671) (lf 8043564126041450856472) (lf 11879702671) (lf 11879702671)) (node (lf 114912724082885) (lf 9372081014206750490710) (lf 114912724082885) (lf 114912724082885)) (node (lf 16644636840) (lf 5682272789415183171592) (lf 16644636840) (lf 16644636840))) (node (node (lf 963870386419859607) (lf 3457393) (lf 9076680881059448520742) (lf 963870386419859607)) (node (lf 12416639127) (lf 8043492070646436053020) (lf 12416639127) (lf 12416639127)) (node (lf 120410819158163) (lf 1157554856002420748) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007283) (lf 7305586270103599759372) (lf 2007283) (lf 2007283))) (node (node (lf 52228882915351) (lf 1080971123556745246) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107771) (lf 8043591150937750011934) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 1157536164975558678) (lf 8120901719) (lf 8120901719)) (node (lf 16712114393) (lf 7453367389375915655182) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 109961364504713) (lf 3211535) (lf 6125012669280108625942) (lf 109961364504713)) (node (lf 129204227498123) (lf 6862891440528599253016) (lf 129204227498123) (lf 129204227498123)) (node (lf 118211393167559) (lf 9298122883533751631926) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 1157559257807093828) (lf 17114587355) (lf 17114587355))) (node (node (lf 82209907429036952849072136) (lf 3547567) (lf 7748380198661611896868) (lf 82209907429036952849072136)) (node (lf 3288670225) (lf 7896026202248525037592) (lf 3288670225) (lf 3288670225)) (node (lf 8707854107422429315212) (lf 725156514947497992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 7453223270889304653832) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 32437673631771) (lf 3162491) (lf 9003074048749571244070) (lf 32437673631771)) (node (lf 3825655861) (lf 9371729701549977747484) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726246480931749908) (lf 765700456868823054) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664576213) (lf 7748380185467472363532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 105014031999119) (lf 954875284275494988) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091037) (lf 7527172388865490616350) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 1157533966220705818) (lf 16711884953) (lf 16711884953)) (node (lf 138004481663163) (lf 1125982378402168852) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 1946296333) (lf 3490073) (lf 7305676347593705472022) (lf 1946296333)) (node (lf 90673421238059478307602444) (lf 8043492068447412797464) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564270277) (lf 9298122885732774887482) (lf 14564270277) (lf 14564270277)) (node (lf 1056857) (lf 1157559260491448428) (lf 1056857) (lf 1056857))) (node (node (lf 1269907) (lf 3408207) (lf 9076680879959936892964) (lf 1269907)) (node (lf 16308936851) (lf 8855337958876459368472) (lf 16308936851) (lf 16308936851)) (node (lf 113813078204559) (lf 891801246032773128) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399415980) (lf 7305793433487435923464) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 120409073885339) (lf 3383707) (lf 8707773023381373927466) (lf 120409073885339)) (node (lf 12416524441) (lf 8043681221830785957916) (lf 12416524441) (lf 12416524441)) (node (lf 48934106587159) (lf 141298250317844) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147479) (lf 9224254819355742208012) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319057) (lf 6862873421732043227152) (lf 1319057) (lf 1319057)) (node (lf 12819292335) (lf 9372080983420424912926) (lf 12819292335) (lf 12819292335)) (node (lf 138003542139091) (lf 1157532867380150308) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658288700) (lf 945846087204503572) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 918828891648401546) (lf 3260711) (lf 6272631660065350516762) (lf 918828891648401546)) (node (lf 6936768500368374268044) (lf 8855193843688383250456) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416439435) (lf 9371927886321861476428) (lf 120410416439435) (lf 120410416439435)) (node (lf 1712289) (lf 7453124191697502322696) (lf 1712289) (lf 1712289))) (node (node (lf 1252047977422454807) (lf 3391835) (lf 9224317882944665042980) (lf 1252047977422454807)) (node (lf 16443187381) (lf 9371909843336049639448) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 1157507577001721868) (lf 14027448521) (lf 14027448521)) (node (lf 131957100495022) (lf 9224479997138087886856) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 33537051025421) (lf 900827138058944536) (lf 9002956971651933814852) (lf 33537051025421)) (node (lf 16845873339) (lf 6420223629252828135454) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068499) (lf 129751030005780) (lf 135804653068499) (lf 135804653068499)) (node (lf 135805995245751) (lf 6124994650483552600078) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12215238823) (lf 6862963493724590800912) (lf 12215238823) (lf 12215238823)) (node (lf 96718788214909369626001440) (lf 9150503889449974857772) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 1157532867514368038) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893308837950) (lf 909820588183601172) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 565285) (lf 3219847) (lf 1062960569982205972) (lf 565285)) (node (lf 11879653513) (lf 7896161305839299887120) (lf 11879653513) (lf 11879653513)) (node (lf 1728707) (lf 9371783757939645825076) (lf 1728707) (lf 1728707)) (node (lf 6376087639) (lf 1062942979205726250) (lf 6376087639) (lf 6376087639))) (node (node (lf 927837191354310794) (lf 3424565) (lf 9076680874462378754074) (lf 927837191354310794)) (node (lf 12819226795) (lf 6715425574329711493144) (lf 12819226795) (lf 12819226795)) (node (lf 112713566560397) (lf 9372063002007264231514) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 6051225685288554807304) (lf 15906726091) (lf 15906726091))) (node (node (lf 84628054252200188107210772) (lf 3178869) (lf 8707755006783841157158) (lf 84628054252200188107210772)) (node (lf 12819292327) (lf 9371657643955939688476) (lf 12819292327) (lf 12819292327)) (node (lf 8929188018558074372242) (lf 1107962482805096460) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 9076491715581447454732) (lf 16846315731) (lf 16846315731))) (node (node (lf 34636696838159) (lf 1080971124227833896) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 9297978755151535980574) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 1098966829831716886) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 9224263827654508593166) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 9597722763) (lf 3440913) (lf 7231862349700968775702) (lf 9597722763)) (node (lf 1053944578930204810) (lf 8043483061248158040088) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 117661570228418) (lf 9372026953419035902006) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967038111) (lf 945864784204152902) (lf 14967038111) (lf 14967038111))) (node (node (lf 114908697059469) (lf 3490121) (lf 9224119724561060380708) (lf 114908697059469)) (node (lf 11879702697) (lf 9371765728147973521432) (lf 11879702697) (lf 11879702697)) (node (lf 43435743043599) (lf 141296371138568) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314162220) (lf 6272640657369000624136) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1270046982769180699) (lf 3244411) (lf 7453367404769078444074) (lf 1270046982769180699)) (node (lf 3825639449) (lf 8043600157037493141532) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 1062938032275816462) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 9224119711366920847372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191075032088930599054) (lf 981897981551394894) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228341791) (lf 8043708244528061857822) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905995) (lf 1157540563290570778) (lf 52232909905995) (lf 52232909905995)) (node (lf 9372081034554964132026) (lf 882790193923571732) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 42334217805837) (lf 3244315) (lf 7453367393773962166294) (lf 42334217805837)) (node (lf 103915460059301) (lf 9371657641756916432920) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 9298140900131284402234) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1827033) (lf 1108019657409740916) (lf 1827033) (lf 1827033))) (node (node (lf 29139004497941) (lf 3195219) (lf 8707755005684329529380) (lf 29139004497941)) (node (lf 16308986003) (lf 7600977376260437671960) (lf 16308986003) (lf 16308986003)) (node (lf 13893165199) (lf 945844441561317384) (lf 13893165199) (lf 13893165199)) (node (lf 17114734827) (lf 9002893888271801679880) (lf 17114734827) (lf 17114734827))) (node (node (lf 120407194820747) (lf 3506559) (lf 9224471008630530801706) (lf 120407194820747)) (node (lf 33539064422427) (lf 9371864809538799108124) (lf 33539064422427) (lf 33539064422427)) (node (lf 47834326425623) (lf 141298653020180) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 9076689873965052117004) (lf 8523800631) (lf 8523800631))) (node (node (lf 98967590600869) (lf 9371630615761105649680) (lf 98967590600869) (lf 98967590600869)) (node (lf 17114325167) (lf 8043618178033072422952) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 909817293339967524) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245789) (lf 1125990074983677972) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 25840603766799) (lf 3522857) (lf 7748371185964799000602) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 6420241640352802766872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8634058124478159274122) (lf 9372081008709192351820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990851) (lf 693629111150739464) (lf 1990851) (lf 1990851))) (node (node (lf 100615582834835) (lf 3408225) (lf 7231889380094826070054) (lf 100615582834835)) (node (lf 134702591025317) (lf 9372062965723380514840) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 1157515273583230988) (lf 16174948557) (lf 16174948557)) (node (lf 1657395039200706608) (lf 747674506507747340) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 85837127537679366701088780) (lf 981891931351760920) (lf 7748542346939895201862) (lf 85837127537679366701088780)) (node (lf 16845889723) (lf 7379454321087469649950) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164759) (lf 135250735710228) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117028513516011702) (lf 7305649321597894688782) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10920724719606218145800) (lf 9297933711458680799248) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1564833) (lf 9298086849239174463532) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 945847192018108454) (lf 8389369941) (lf 8389369941)) (node (lf 140204578693311) (lf 1107978974740693012) (lf 140204578693311) (lf 140204578693311)))))) (node (node (node (node (node (lf 1597587) (lf 9445881521099733975230) (lf 1062957271447273492) (lf 1597587)) (node (lf 11342766245) (lf 7527109330774125920272) (lf 11342766245) (lf 11342766245)) (node (lf 2105533) (lf 9372062976718496792620) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 1157560355305472038) (lf 14832853205) (lf 14832853205))) (node (node (lf 1216014783430770703) (lf 3309867) (lf 7231871359099246788634) (lf 1216014783430770703)) (node (lf 34637770743823) (lf 6715398552731947221016) (lf 34637770743823) (lf 34637770743823)) (node (lf 59929625469003) (lf 9298140914424935563348) (lf 59929625469003) (lf 59929625469003)) (node (lf 16712081609) (lf 891787497707831304) (lf 16712081609) (lf 16712081609))) (node (node (lf 100615985488019) (lf 3539297) (lf 9076563787469136674854) (lf 100615985488019)) (node (lf 65424767508503) (lf 6641539521041959993372) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1157532865769537548) (lf 1728595) (lf 1728595)) (node (lf 16175177905) (lf 945832893064839180) (lf 16175177905) (lf 16175177905))) (node (node (lf 121506572230797) (lf 878294296917508126) (lf 9076743949046417866822) (lf 121506572230797)) (node (lf 16845856923) (lf 8043555122140730982430) (lf 16845856923) (lf 16845856923)) (node (lf 8191327264458147414166) (lf 1157515274254319638) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950812216) (lf 7453232281387094294542) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 1108000964973576212) (lf 22541666230281)) (node (lf 1342104577880981547) (lf 9371927853336512643088) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 954875284611965122) (lf 9372080995515052818484) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523604055) (lf 1157560355573907498) (lf 8523604055) (lf 8523604055))) (node (node (lf 26939175854089) (lf 3350935) (lf 9076689881661633511450) (lf 26939175854089)) (node (lf 7010555477762724118670) (lf 8043591147639215128600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 88519813898248) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 7748326140072920563720) (lf 16846250187) (lf 16846250187))) (node (node (lf 119309428007049) (lf 3375481) (lf 8707773021182350671910) (lf 119309428007049)) (node (lf 16577388695) (lf 7527046286976412385308) (lf 16577388695) (lf 16577388695)) (node (lf 51132995625029) (lf 141296773791758) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 7453223273088327909388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550765582) (lf 981891933230809140) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107357) (lf 7822257243650597011486) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 1157515274522755098) (lf 16711885015) (lf 16711885015)) (node (lf 1702428837122097210) (lf 882787994900283412) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 11476787339) (lf 3211543) (lf 6272640665065582018582) (lf 11476787339)) (node (lf 59927477723179) (lf 6715326495137909162008) (lf 59927477723179) (lf 59927477723179)) (node (lf 13490512069) (lf 8855355991966666555450) (lf 13490512069) (lf 13490512069)) (node (lf 778329) (lf 1157562556476244038) (lf 778329) (lf 778329))) (node (node (lf 7674566190327676371080) (lf 3260747) (lf 9076563786369625047076) (lf 7674566190327676371080)) (node (lf 16174686381) (lf 9297996766251510611992) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300615) (lf 747686057956655112) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127639725) (lf 8707610875103090622472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 87421711769739) (lf 3391869) (lf 9224254835848416624682) (lf 87421711769739)) (node (lf 12416639157) (lf 7822257242551085383708) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 1157562552718147598) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1117027414004367540) (lf 9076563773175485513740) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 270367) (lf 1080983770423492698) (lf 270367) (lf 270367)) (node (lf 4228243487) (lf 8855419026968287068190) (lf 4228243487) (lf 4228243487)) (node (lf 50033349713947) (lf 1125988427864424474) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084829) (lf 1107970178647539732) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 112711552835723) (lf 3391773) (lf 8707754997987748134934) (lf 112711552835723)) (node (lf 97318390243469) (lf 6862945483724127797272) (lf 97318390243469) (lf 97318390243469)) (node (lf 181425459019851) (lf 9372062984415078187066) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810641) (lf 7305541231908302716936) (lf 1810641) (lf 1810641))) (node (node (lf 5704491029) (lf 3391829) (lf 8707773020082839044132) (lf 5704491029)) (node (lf 1482805) (lf 9150512885654113337368) (lf 1482805) (lf 1482805)) (node (lf 5436465169) (lf 1107974028146950152) (lf 5436465169) (lf 5436465169)) (node (lf 16174932143) (lf 8707754990291166740488) (lf 16174932143) (lf 16174932143))) (node (node (lf 8043618172539944263818) (lf 981891930814890000) (lf 9076689904751377694788) (lf 8043618172539944263818)) (node (lf 67624193450011) (lf 8855419025868775440412) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 141300532297748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538391) (lf 738668406630416398) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30239724216359) (lf 7526974222785304559632) (lf 30239724216359) (lf 30239724216359)) (node (lf 516145) (lf 9372026945722454507560) (lf 516145) (lf 516145)) (node (lf 8191345281055680184474) (lf 1157554857613033508) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 945847186716147732) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 303113) (lf 1056889) (lf 909835981346619412) (lf 303113)) (node (lf 12416524455) (lf 9371783738148436525072) (lf 12416524455) (lf 12416524455)) (node (lf 1450145) (lf 9371783754641110941742) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 891806193365336106) (lf 14832804045) (lf 14832804045))) (node (node (lf 113810124955787) (lf 3440941) (lf 9002758790178584969242) (lf 113810124955787)) (node (lf 11879702699) (lf 7600842268271616311320) (lf 11879702699) (lf 11879702699)) (node (lf 100344237589254090412032012) (lf 9371927891819419615318) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16644964552) (lf 1098953083653881864) (lf 16644964552) (lf 16644964552))) (node (node (lf 819742003801809042) (lf 3375473) (lf 7748515307749944885286) (lf 819742003801809042)) (node (lf 11437260579666835849238) (lf 7600770212876601507868) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 185823505596499) (lf 1157536164304470028) (lf 185823505596499) (lf 185823505596499)) (node (lf 16577896691) (lf 1125976880844013580) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302559) (lf 927848736225869854) (lf 8707809069770579001418) (lf 1302559)) (node (lf 4094124085) (lf 8043564129339985739806) (lf 4094124085) (lf 4094124085)) (node (lf 9076798001593970114710) (lf 1157532866440626198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130777) (lf 9076545759876487626766) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 110512261177481) (lf 3547567) (lf 1108019656671526932) (lf 110512261177481)) (node (lf 102816082665643) (lf 5829873772398985314328) (lf 102816082665643) (lf 102816082665643)) (node (lf 116561924366530) (lf 9371864823832450269238) (lf 116561924366530) (lf 116561924366530)) (node (lf 8523603999) (lf 1157536168062566468) (lf 8523603999) (lf 8523603999))) (node (node (lf 82208726765350394861289480) (lf 3473729) (lf 7231871364596804927524) (lf 82208726765350394861289480)) (node (lf 7583703087) (lf 7527091320773662916632) (lf 7583703087) (lf 7583703087)) (node (lf 8117504253868195217548) (lf 141303082745889) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 6272631650169745866760) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 9002956955159259398182) (lf 7969822190145161576584)) (node (lf 135801968320663) (lf 6715398554930970476572) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327135043605) (lf 738678859104550926) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675407239156768820) (lf 7231871351402665394188) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 105014032031887) (lf 1144021519950659638) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091061) (lf 9150422816960100646942) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 1157518573057687578) (lf 14564368537) (lf 14564368537)) (node (lf 139105067229371) (lf 1062931982679457812) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 13624500363) (lf 3408153) (lf 9002758787979561713686) (lf 13624500363)) (node (lf 59927477723149) (lf 7600770210677578252312) (lf 59927477723149) (lf 59927477723149)) (node (lf 13490512009) (lf 7896161328929044070458) (lf 13490512009) (lf 13490512009)) (node (lf 761937) (lf 1157554860700041298) (lf 761937) (lf 761937))) (node (node (lf 10403111059) (lf 3457357) (lf 7748515306650433257508) (lf 10403111059)) (node (lf 12550856885) (lf 7822320290746845429784) (lf 12550856885) (lf 12550856885)) (node (lf 14027448463) (lf 882794046778015752) (lf 14027448463) (lf 14027448463)) (node (lf 132507057627309) (lf 7231889363602151653384) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 120407060603027) (lf 3506557) (lf 9002902914162754109482) (lf 120407060603027)) (node (lf 12416622761) (lf 9150422815860589019164) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 141297579147284) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 8523817079) (lf 7748515293456293724172) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319071) (lf 1144046259834699888) (lf 1319071) (lf 1319071)) (node (lf 12819325103) (lf 9298239963929923944478) (lf 12819325103) (lf 12819325103)) (node (lf 104576584825608357357961242) (lf 765702107411333156) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 882795691481792532) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 112711552966797) (lf 3359007) (lf 9224281846451064619030) (lf 112711552966797)) (node (lf 130304812884133) (lf 7822176175558769311768) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410282221707) (lf 7896161338824648720460) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105561) (lf 6124958618387998687240) (lf 2105561) (lf 2105561))) (node (node (lf 47832447000599) (lf 3424599) (lf 8707809048879858073636) (lf 47832447000599)) (node (lf 11363716799950966136852) (lf 9298113859841822457880) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436416017) (lf 88520081440780) (lf 5436416017) (lf 5436416017)) (node (lf 17114456239) (lf 9076707886164538376200) (lf 17114456239) (lf 17114456239))) (node (node (lf 15944730714125) (lf 878297595049787416) (lf 9002920942854914785348) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 9372026939125384740892) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441649815) (lf 115459526115348) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775308983) (lf 891790796242714638) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100067236446375) (lf 6862900443329807499280) (lf 100067236446375) (lf 100067236446375)) (node (lf 466993) (lf 8043618180232095678508) (lf 466993) (lf 466993)) (node (lf 9224371956382669815962) (lf 765703206922960934) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093889002893577470014) (lf 1125991174495322132) (lf 14093889002893577470014) (lf 14093889002893577470014))))) (node (node (node (node (lf 565261) (lf 2105593) (lf 1107994367903711252) (lf 565261)) (node (lf 101716168319113) (lf 9371864802941729341456) (lf 101716168319113) (lf 101716168319113)) (node (lf 1614019) (lf 9372080992216517935150) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 945849388893880362) (lf 14832738461) (lf 14832738461))) (node (node (lf 927828394321764490) (lf 3359023) (lf 7305793443383040573466) (lf 927828394321764490)) (node (lf 96218744414351) (lf 9150368770466037219352) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082829) (lf 9298239996915272777818) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355549610152) (lf 6051207670890045292552) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 963870386419851410) (lf 3482023) (lf 9224254833649393369126) (lf 963870386419851410)) (node (lf 16577405111) (lf 8855148809891132719132) (lf 16577405111) (lf 16577405111)) (node (lf 133605361377491) (lf 1098966829160628236) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846348531) (lf 6051225687487578062860) (lf 16846348531) (lf 16846348531))) (node (node (lf 34636696870927) (lf 1135014319085289502) (lf 34636696870927) (lf 34636696870927)) (node (lf 4094074925) (lf 8855247890182446678046) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 1157540563022135318) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 7748515294555805351950) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 109962438246537) (lf 3244303) (lf 7453178242589612261398) (lf 109962438246537)) (node (lf 837765199746654346) (lf 7379400274593406222360) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 963883583378350274) (lf 9371909859828724056118) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070879) (lf 1157560357318737988) (lf 14967070879) (lf 14967070879))) (node (node (lf 82209907429036952849055752) (lf 3178821) (lf 8707610890496253411364) (lf 82209907429036952849055752)) (node (lf 7583703081) (lf 8043600154838469885976) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 1157502079175065608) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639378441600868428) (lf 7748371176069194350600) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 50029859676187) (lf 3187075) (lf 9076897053841562697766) (lf 50029859676187)) (node (lf 3825655849) (lf 6862999529118679597084) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 891801246435426318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576181) (lf 8707610877302113878028) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 122606218043535) (lf 963882483530252364) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 8043681222930297585694) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 909815645750247450) (lf 1794139) (lf 1794139)) (node (lf 9372081034555501134042) (lf 738675003700232212) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 24740957921293) (lf 3522841) (lf 7453250300183650320406) (lf 24740957921293)) (node (lf 97318390292645) (lf 8855148807692109463576) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 9371909862027747311674) (lf 119310502109321) (lf 119310502109321)) (node (lf 1056849) (lf 1157560360003092588) (lf 1056849) (lf 1056849))) (node (node (lf 14161240211) (lf 3457359) (lf 9224254832549881741348) (lf 14161240211)) (node (lf 12550856851) (lf 9150485864056349065240) (lf 12550856851) (lf 12550856851)) (node (lf 122609439694991) (lf 1157533965012746248) (lf 122609439694991) (lf 122609439694991)) (node (lf 1080994218401956012) (lf 7453367386077380771848) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 102815008776339) (lf 3408255) (lf 9002956957358282653738) (lf 102815008776339)) (node (lf 16711622825) (lf 7600977378459460927516) (lf 16711622825) (lf 16711622825)) (node (lf 48934106488855) (lf 91270269943828) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 7453376395475658784780) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351717) (lf 7895891089861657165840) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 7379508369780556333096) (lf 12819292319) (lf 12819292319)) (node (lf 121510733439131) (lf 891802896977936420) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 1062939679260966932) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 918828892453707914) (lf 3424553) (lf 7231862351899992031258) (lf 918828892453707914)) (node (lf 8707709976289488486564) (lf 9150341748868272947224) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8634058124478226456770) (lf 9372026965513663807564) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9445732885817342951584) (lf 7748272096877392019464) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 1252047979033067543) (lf 3539291) (lf 9076861023945032040484) (lf 1252047979033067543)) (node (lf 12685058213) (lf 9298140881439586730008) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 725164211797442572) (lf 16174948559) (lf 16174948559)) (node (lf 139654084542638) (lf 6124958620587021942796) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 51129237069837) (lf 927848735823216664) (lf 9076743947946906239044) (lf 51129237069837)) (node (lf 138001394393243) (lf 6641584558137745408030) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631447) (lf 141303082745876) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310192311) (lf 7231817309306648477710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1384489) (lf 7527046280379342618640) (lf 1384489) (lf 1384489)) (node (lf 1564861) (lf 9298077842039919706156) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 1157533967026012198) (lf 8389369947) (lf 8389369947)) (node (lf 17114816759) (lf 945849385739436052) (lf 17114816759) (lf 17114816759))))) (node (node (node (node (lf 1122313) (lf 3252619) (lf 1098989367538040852) (lf 1122313)) (node (lf 12416524425) (lf 8043735258429244735504) (lf 12416524425) (lf 12416524425)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 6376087631) (lf 1157554858015686698) (lf 6376087631) (lf 6376087631))) (node (node (lf 1187857) (lf 3359031) (lf 9224254827052323602458) (lf 1187857)) (node (lf 11745452175) (lf 7379508360984463310872) (lf 11745452175) (lf 11745452175)) (node (lf 121509793849485) (lf 9372081016405773746266) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726059) (lf 6125012661583527231496) (lf 15906726059) (lf 15906726059))) (node (node (lf 84628054252200188107210760) (lf 3228021) (lf 9002902911963730853926) (lf 84628054252200188107210760)) (node (lf 12819292311) (lf 6862945485923151052828) (lf 12819292311) (lf 12819292311)) (node (lf 8929206032956583854226) (lf 1125988426924900364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056435) (lf 6125057699778824273932) (lf 2056435) (lf 2056435))) (node (node (lf 52228882882575) (lf 981891932693938220) (lf 52228882882575) (lf 52228882882575)) (node (lf 8389107757) (lf 9371765731446508404766) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 1107974029086474262) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 693636807732150292) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 10403029131) (lf 3457297) (lf 7305649325995941199894) (lf 10403029131)) (node (lf 1053944579064422538) (lf 6198817661073102192664) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1646665) (lf 9372062982216054931510) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 1157540566243360838) (lf 17114587343) (lf 17114587343))) (node (node (lf 97316511015049) (lf 3539273) (lf 7231889378995314442276) (lf 97316511015049)) (node (lf 11879702673) (lf 7379535382582227583000) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534031) (lf 1157507576733286408) (lf 52232104534031) (lf 52232104534031)) (node (lf 1639378441399271468) (lf 7231871349203642138632) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1270064574955225115) (lf 3277179) (lf 7748515309948968140842) (lf 1270064574955225115)) (node (lf 8120639541) (lf 9371765730346996776988) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 1098966829294845966) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 7231889365801174908940) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8191210140627843104918) (lf 963886881576763476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341883) (lf 9298086841542593069086) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 1062938033081122842) (lf 52232909905947) (lf 52232909905947)) (node (lf 9298289549712696230074) (lf 891797393312530452) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 95117487743115) (lf 3277083) (lf 7748515298953851863062) (lf 95117487743115)) (node (lf 95119232770189) (lf 6346436649659320827928) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9371927876426256826426) (lf 1663051) (lf 1663051)) (node (lf 1827025) (lf 630578715964833800) (lf 1827025) (lf 1827025))) (node (node (lf 46731190542357) (lf 3227987) (lf 9002902910864219226148) (lf 46731190542357)) (node (lf 133053390700724) (lf 9371864807339775852568) (lf 133053390700724) (lf 133053390700724)) (node (lf 14966972559) (lf 1157540562082611208) (lf 14966972559) (lf 14966972559)) (node (lf 16175161551) (lf 9076680864566774104072) (lf 16175161551) (lf 16175161551))) (node (node (lf 120409073901723) (lf 3539327) (lf 7453376426261984362564) (lf 120409073901723)) (node (lf 67624059232299) (lf 8043708243428550230044) (lf 67624059232299) (lf 67624059232299)) (node (lf 65426781003799) (lf 107762944606228) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 7748542315054057996300) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 11544101029) (lf 5829873768000938803216) (lf 11544101029) (lf 11544101029)) (node (lf 17114325151) (lf 7822320299542938452008) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 1157536165915082788) (lf 138003676356819) (lf 138003676356819)) (node (lf 139105067180221) (lf 765703198936973332) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 43432789811215) (lf 3162411) (lf 8707601877799440515098) (lf 43432789811215)) (node (lf 8707709976289488437388) (lf 7379472332187444281368) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 9372026966613175435342) (lf 1679437) (lf 1679437)) (node (lf 16242262210) (lf 738665108095533064) (lf 16242262210) (lf 16242262210))) (node (node (lf 118207768879251) (lf 3440993) (lf 7305676356389798494246) (lf 118207768879251)) (node (lf 134702859460773) (lf 9372080980121890029592) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432081) (lf 1157516373094875148) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188794928) (lf 765688905285664780) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 85837127663781805736280084) (lf 878288799225069596) (lf 9076707920249398837318) (lf 85837127663781805736280084)) (node (lf 138001528610987) (lf 7527028273677414498334) (lf 138001528610987) (lf 138001528610987)) (node (lf 135804653068487) (lf 141303753916436) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144050661371592886) (lf 7748371179367729233934) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10920724719606218129416) (lf 9371720687753653223440) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 2105535) (lf 9371873825534146887724) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 1157540564095877158) (lf 6241820701) (lf 6241820701)) (node (lf 17114783967) (lf 1125993373518610452) (lf 17114783967) (lf 17114783967)))))) (node (node (node (node (node (lf 13020315786) (lf 2105473) (lf 1098986069003108372) (lf 13020315786)) (node (lf 97318121824393) (lf 7822257235954015617040) (lf 97318121824393) (lf 97318121824393)) (node (lf 1515697) (lf 9372080991117006307372) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 1125991177113255974) (lf 14832853197) (lf 14832853197))) (node (node (lf 96216999387275) (lf 3326251) (lf 7305658335394219212826) (lf 96216999387275)) (node (lf 34637770711055) (lf 6862972505321892069400) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710733) (lf 9372026969911710318676) (lf 59928551710733) (lf 59928551710733)) (node (lf 16712081577) (lf 909801896485748744) (lf 16712081577) (lf 16712081577))) (node (node (lf 118208171532435) (lf 3178861) (lf 9224137740059081523238) (lf 118208171532435)) (node (lf 34638307581975) (lf 6862900449926877265948) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033618231379) (lf 891789700690919436) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974481) (lf 1062926485121302540) (lf 1974481) (lf 1974481))) (node (node (lf 990895282853224602) (lf 878297595452440606) (lf 9224317901636362715206) (lf 990895282853224602)) (node (lf 138001260044443) (lf 9371720695450234617886) (lf 138001260044443) (lf 138001260044443)) (node (lf 9076798002144061571222) (lf 1157516373765963798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528070710259286072) (lf 7748380186566983991310) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 1126015363751493652) (lf 40133852274697)) (node (lf 163830319906859) (lf 9372026932528314974224) (lf 163830319906859) (lf 163830319906859)) (node (lf 954875284611965122) (lf 8043618185729653817398) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6376054815) (lf 1157562554597195818) (lf 6376054815) (lf 6376054815))) (node (node (lf 44531361898505) (lf 3375425) (lf 9224263834251578359834) (lf 44531361898505)) (node (lf 1450033) (lf 9371756720948718764056) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 88520082333708) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 9076491713382424199176) (lf 16846250155) (lf 16846250155))) (node (node (lf 828750302635278472) (lf 3408249) (lf 9002920926362240368678) (lf 828750302635278472)) (node (lf 105015642742935) (lf 8043555121041219354652) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135158341) (lf 1157507577135939598) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 7748371178268217606156) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87421577519247) (lf 963877534855512118) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 7896044219945569435678) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 747686059164614682) (lf 14564384921) (lf 14564384921)) (node (lf 1702429936633724986) (lf 891795194289242132) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 13624270987) (lf 3227927) (lf 7231871356900223533078) (lf 13624270987)) (node (lf 59926403964941) (lf 6862900447727854010392) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 9298077849736501100602) (lf 110514274869385) (lf 110514274869385)) (node (lf 778321) (lf 1157540566511796298) (lf 778321) (lf 778321))) (node (node (lf 7674638256168252850316) (lf 3293515) (lf 9224137738959569895460) (lf 7674638256168252850316)) (node (lf 11879653521) (lf 9371783742546483036184) (lf 11879653521) (lf 11879653521)) (node (lf 14027448523) (lf 1157516372826439688) (lf 14027448523) (lf 14027448523)) (node (lf 130307900154029) (lf 9002758780282980319240) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 102815008792731) (lf 3416479) (lf 7453376411968333201450) (lf 102815008792731)) (node (lf 12416639145) (lf 7896044218846057807900) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 141297310679060) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041812513849524) (lf 9224137725765430362124) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 270365) (lf 1135026965952036954) (lf 270365) (lf 270365)) (node (lf 8523341871) (lf 9150566932148176764958) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694811) (lf 1157562553523453978) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732019293) (lf 1125984577425457172) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 95118293082253) (lf 3440925) (lf 9002902903167637831702) (lf 95118293082253)) (node (lf 130304007577765) (lf 7379454317788934766616) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 9372080998813587701818) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105565) (lf 9076428662987640897544) (lf 2105565) (lf 2105565))) (node (node (lf 1237015) (lf 3424597) (lf 9002920925262728740900) (lf 1237015)) (node (lf 33538661720085) (lf 9298086838244058185752) (lf 33538661720085) (lf 33538661720085)) (node (lf 7583965261) (lf 1157560353292206088) (lf 7583965261) (lf 7583965261)) (node (lf 17114685647) (lf 9002902895471056437256) (lf 17114685647) (lf 17114685647))) (node (node (lf 8043618171440365453450) (lf 1135014318145765392) (lf 9224263857341322543172) (lf 8043618171440365453450)) (node (lf 67623924883483) (lf 9150566931048665137180) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441748167) (lf 111061479538708) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775538359) (lf 747675606019375118) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1324087980348211239) (lf 8043483056850111528976) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 499769) (lf 9372080988917983051816) (lf 499769) (lf 499769)) (node (lf 9224371956933029675162) (lf 1157560355171254308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872510601273245884) (lf 1062940778772611092) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 565257) (lf 1056881) (lf 945864778902454292) (lf 565257)) (node (lf 11342766217) (lf 9371846788543219826704) (lf 11342766217) (lf 11342766217)) (node (lf 2105521) (lf 9298077843139431333934) (lf 2105521) (lf 2105521)) (node (lf 16980353237) (lf 1157533967294447658) (lf 16980353237) (lf 16980353237))) (node (node (lf 113811198697611) (lf 3457325) (lf 9076545766473557393434) (lf 113811198697611)) (node (lf 97318524477583) (lf 7822203197156533583896) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 9150666042126304673878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16644964520) (lf 1107960283042840584) (lf 16644964520) (lf 16644964520))) (node (node (lf 963857191877664914) (lf 3408241) (lf 8707745999584586399782) (lf 963857191877664914)) (node (lf 11437512784544570728470) (lf 7822131141761518780444) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 120410953392339) (lf 945832896219463692) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 6051207673089068548108) (lf 16846332147) (lf 16846332147))) (node (node (lf 17044242358287) (lf 963877533244899358) (lf 9076743951245441122378) (lf 17044242358287)) (node (lf 4094124077) (lf 9297942726354516951070) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 891801246972297238) (lf 1777753) (lf 1777753)) (node (lf 16712130745) (lf 9224119712466432475150) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 1126034055449444372) (lf 110512261243017)) (node (lf 96218878664843) (lf 6198808653873847435288) (lf 96218878664843) (lf 96218878664843)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 14967070935) (lf 1157540566109143108) (lf 14967070935) (lf 14967070935))) (node (node (lf 82209907356971112272592904) (lf 3506497) (lf 7305658340891777351716) (lf 82209907356971112272592904)) (node (lf 3288702993) (lf 7600878297068635340824) (lf 3288702993) (lf 3288702993)) (node (lf 8707800064226900869260) (lf 134151224172660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930605) (lf 7231862342004387381256) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 972878685320454280) (lf 3506553) (lf 9076743931454231822374) (lf 972878685320454280)) (node (lf 9076653869361651826838) (lf 6862972507520915324956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 1157515273717448718) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1675407238955171892) (lf 7305658327697637818380) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 122606218076303) (lf 981891933633462330) (lf 122606218076303) (lf 122606218076303)) (node (lf 12684992669) (lf 9297996769550045495326) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 882794047985975322) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791611) (lf 1098960780235292692) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 7453250302387237781643) (lf 3424537) (lf 9076545764274534137878) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 7822131139562495524888) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399365) (lf 8043735281518988918842) (lf 14027399365) (lf 14027399365)) (node (lf 1056861) (lf 1157560358258262098) (lf 1056861) (lf 1056861))) (node (node (lf 1237139) (lf 3490125) (lf 8707745998485074772004) (lf 1237139)) (node (lf 12282405011) (lf 7896107267041817853976) (lf 12282405011) (lf 12282405011)) (node (lf 122609439695047) (lf 882780302412906504) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104127393965) (lf 7305676339897124077576) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 102814874558603) (lf 3539325) (lf 9076689890457726533674) (lf 102814874558603)) (node (lf 12416622745) (lf 9297996768450533867548) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 90170758299668) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 8707745985290935238668) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319069) (lf 1144052856904466556) (lf 1319069) (lf 1319069)) (node (lf 12819325087) (lf 9372026940224896368670) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357895706) (lf 1157518573728776228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419804) (lf 891802890870751252) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 774704907479523466) (lf 3408159) (lf 9224480004834669281302) (lf 774704907479523466)) (node (lf 130303739076749) (lf 7895963151853741735960) (lf 130303739076749) (lf 130303739076749)) (node (lf 129206375243915) (lf 9371900864724097204300) (lf 129206375243915) (lf 129206375243915)) (node (lf 1777825) (lf 7231763262812585050120) (lf 1777825) (lf 1777825))) (node (node (lf 47832447049751) (lf 3539287) (lf 9002956954059747770404) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 8043744270026546003992) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 76974471151628) (lf 7583965201) (lf 7583965201)) (node (lf 139654084772046) (lf 9076743914961557405704) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 33537051025429) (lf 878300893584719896) (lf 9076707919149887209540) (lf 33537051025429)) (node (lf 12685107371) (lf 9372080982320913285148) (lf 12685107371) (lf 12685107371)) (node (lf 135804250415255) (lf 141301337702420) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 1098956382188765198) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11678318759) (lf 8043492064049366286352) (lf 11678318759) (lf 11678318759)) (node (lf 1056825) (lf 9371783753541599313964) (lf 1056825) (lf 1056825)) (node (lf 1810525) (lf 1157518573862993958) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634616894) (lf 882798990016725012) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 303125) (lf 2105585) (lf 1126008766681628692) (lf 303125)) (node (lf 12416524453) (lf 8043708236831480463376) (lf 12416524453) (lf 12416524453)) (node (lf 1630403) (lf 9371765743541136310324) (lf 1630403) (lf 1630403)) (node (lf 16980353181) (lf 1157540564364312618) (lf 16980353181) (lf 16980353181))) (node (node (lf 927837190414786698) (lf 3457327) (lf 7453367395972985421850) (lf 927837190414786698)) (node (lf 11745452199) (lf 9297942723055982067736) (lf 11745452199) (lf 11745452199)) (node (lf 121509793849541) (lf 9372026973210245202010) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941739) (lf 6124994647185017716744) (lf 1941739) (lf 1941739))) (node (node (lf 13745439023113) (lf 3506545) (lf 7453376409769309945894) (lf 13745439023113)) (node (lf 101717107859607) (lf 9150296715071022415900) (lf 101717107859607) (lf 101717107859607)) (node (lf 8929206034056162730178) (lf 1098955283550339084) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 6125012663782550487052) (lf 16577880275) (lf 16577880275))) (node (node (lf 52228882915343) (lf 954870334661230632) (lf 52228882915343) (lf 52228882915343)) (node (lf 4094074909) (lf 6863008537417445982238) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 1062938032812687382) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 7453376396575170412558) (lf 2056315) (lf 2056315)))) (node (node (node (lf 109962438312073) (lf 3375377) (lf 6125057705276382412822) (lf 109962438312073)) (node (lf 1053944579064430763) (lf 7600761203478323494936) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 113263121064130) (lf 9150566945342316298294) (lf 113263121064130) (lf 113263121064130)) (node (lf 14967038159) (lf 1157562556342026308) (lf 14967038159) (lf 14967038159))) (node (node (lf 79724190736521) (lf 3227973) (lf 9002758795676143108132) (lf 79724190736521)) (node (lf 7583703057) (lf 9150404799263056248856) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 1157503178686709768) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868396) (lf 9076536749378697986056) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 50031738724379) (lf 3195259) (lf 9224471006431507546150) (lf 50031738724379)) (node (lf 3825655833) (lf 8043591149838238384156) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 909815644944941070) (lf 119311307530437) (lf 119311307530437)) (node (lf 134706483601589) (lf 9002758782482003574796) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 122608365592727) (lf 1144026468625399884) (lf 122608365592727) (lf 122608365592727)) (node (lf 4228341815) (lf 8043699237328807100446) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278219) (lf 1157536165243994138) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372081034555501134010) (lf 747682203089190932) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 42333143965709) (lf 3162395) (lf 9076563778673043652630) (lf 42333143965709)) (node (lf 97318390292621) (lf 9150296712871999160344) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490495625) (lf 8855419042361449857082) (lf 13490495625) (lf 13490495625)) (node (lf 106390194915959185433296928) (lf 1126029660020228204) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 1728659) (lf 3539279) (lf 7453376408669798318116) (lf 1728659)) (node (lf 16308986039) (lf 9298059816646293913624) (lf 16308986039) (lf 16308986039)) (node (lf 13893197967) (lf 909815644542287880) (lf 13893197967) (lf 13893197967)) (node (lf 1135037413930401964) (lf 7748515291257270468616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 120407194820755) (lf 3441023) (lf 9076743933653255077930) (lf 120407194820755)) (node (lf 16711622809) (lf 8043699236229295472668) (lf 16711622809) (lf 16711622809)) (node (lf 52232641470487) (lf 141298384551956) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 7748524300655548481548) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078370853) (lf 8043465042451602014224) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 7379517376979811090472) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 1157533966891794468) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 1098968476816801812) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 918828892453732493) (lf 3457321) (lf 7305649328194964455450) (lf 918828892453732493)) (node (lf 8707655931444491223180) (lf 9297915701458217795608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8634004080183119200394) (lf 9298276018015710412876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990891) (lf 9224011622776840503304) (lf 1990891) (lf 1990891))) (node (node (lf 1252047979033116695) (lf 3318163) (lf 9076897052742051069988) (lf 1252047979033116695)) (node (lf 16443220149) (lf 9371927857734559154200) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 1157509776025010188) (lf 14027448465) (lf 14027448465)) (node (lf 139653681889454) (lf 693631310173995020) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 51131384569883) (lf 954870333587488792) (lf 9224317900536851087428) (lf 51131384569883)) (node (lf 12819325099) (lf 6715371534432717832222) (lf 12819325099) (lf 12819325099)) (node (lf 135804116164807) (lf 134149076582420) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050661371822294) (lf 6125057700878335901710) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 22542605918217) (lf 7895981161854204739600) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564857) (lf 9371864818334892130348) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 909818394999078950) (lf 6241869853) (lf 6241869853)) (node (lf 17114816735) (lf 1062942977795899412) (lf 17114816735) (lf 17114816735))))) (node (node (node (node (lf 1677860873) (lf 3285391) (lf 1107996566926999572) (lf 1677860873)) (node (lf 6789194545579406164104) (lf 9298113855443775946768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 46734412161093) (lf 9298140896832749518900) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604059) (lf 1098971778372239402) (lf 8523604059) (lf 8523604059))) (node (node (lf 9346855575561) (lf 3359035) (lf 7453376403172240179226) (lf 9346855575561)) (node (lf 12819226791) (lf 7527082313574408159256) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871693) (lf 9372063014101892137072) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056427) (lf 7231817306008113594376) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252200188107194376) (lf 3309941) (lf 9076689888258703278118) (lf 84628054252200188107194376)) (node (lf 16577454263) (lf 7379454319987958022172) (lf 16577454263) (lf 16577454263)) (node (lf 8929206034056095482002) (lf 1125976881314611212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990867) (lf 6272631652368769122316) (lf 1990867) (lf 1990867))) (node (node (lf 86441664234464075638292494) (lf 963877534318641198) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 8389107741) (lf 7379535385880762466334) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 1157560354231730198) (lf 8120901657) (lf 8120901657)) (node (lf 69827243499579) (lf 738672804676943892) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 11476770955) (lf 3490065) (lf 7453223278585886048278) (lf 11476770955)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 12101460473106039078920) (lf 9372080996614564446262) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 14966972575) (lf 1157554859894734918) (lf 14966972575) (lf 14966972575))) (node (node (lf 114908697059465) (lf 3162443) (lf 7305676355290286866468) (lf 114908697059465)) (node (lf 16174686383) (lf 7600896311467144855576) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623686) (lf 725164211529007112) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 132507057873101) (lf 7305658325498614562824) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1270064576834273307) (lf 3309947) (lf 8707746001783609655338) (lf 1270064576834273307)) (node (lf 3825541145) (lf 7379535384781250838556) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 1157559254183215118) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 7305676342096147333132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140627843104910) (lf 981901280086278228) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309039) (lf 7896161313535881281566) (lf 4228309039) (lf 4228309039)) (node (lf 52232909840411) (lf 1157554856941944858) (lf 52232909840411) (lf 52232909840411)) (node (lf 9372076526007534436538) (lf 909811792090447892) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 112709673787531) (lf 3293467) (lf 9076680872263355498518) (lf 112709673787531)) (node (lf 130303739125925) (lf 6420223625954293252120) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 9298239979323086733370) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105567) (lf 6051162634893771505672) (lf 2105567) (lf 2105567))) (node (node (lf 3556974613) (lf 3277139) (lf 9076689887159191650340) (lf 3556974613)) (node (lf 133053122248850) (lf 7822347312344609701912) (lf 133053122248850) (lf 133053122248850)) (node (lf 8191291231262545068174) (lf 1157554855733985288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175161519) (lf 9224254817156718952456) (lf 16175161519) (lf 16175161519))) (node (node (lf 6862900449933387776138) (lf 878288798419763216) (lf 7748524331441874059332) (lf 6862900449933387776138)) (node (lf 67624059232283) (lf 7896161312436369653788) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907479) (lf 107760797122580) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986667575) (lf 9076743917160580661260) (lf 7986667575) (lf 7986667575))) (node (node (lf 12080971941) (lf 6346382602065745772560) (lf 12080971941) (lf 12080971941)) (node (lf 9371806279240076607646) (lf 7896107275837910876200) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066907) (lf 945846092506480676) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345131228) (lf 882796790993436692) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 43433863553039) (lf 3195179) (lf 9076536759274302636058) (lf 43433863553039)) (node (lf 1433647) (lf 7600833261072361553944) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 9372081009808703979598) (lf 44535388921925) (lf 44535388921925)) (node (lf 974919) (lf 747672307484491784) (lf 974919) (lf 974919))) (node (node (lf 100615985504407) (lf 3473761) (lf 7453250308979743342630) (lf 100615985504407)) (node (lf 1098981675520925860) (lf 6198817663272125448220) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948553) (lf 765700456734605324) (lf 16174948553) (lf 16174948553)) (node (lf 1657395039200477232) (lf 882782497342128140) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 85837127663781805736280076) (lf 878304192388087836) (lf 9224281872839343685702) (lf 85837127663781805736280076)) (node (lf 138001528610971) (lf 8043537107742221467678) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804653068439) (lf 137449758998548) (lf 135804653068439) (lf 135804653068439)) (node (lf 1144050111280234678) (lf 9076536752677232869390) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 97318121824421) (lf 6862999522521609830416) (lf 97318121824421) (lf 97318121824421)) (node (lf 1548473) (lf 9298140892434703007788) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 1157554857747251238) (lf 8389369933) (lf 8389369933)) (node (lf 17114783935) (lf 891820483057057812) (lf 17114783935) (lf 17114783935)))))))
set_option maxRecDepth 524288 in
private def p37941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2164460814108ca0e447b090cf90ae01bc038915304ba098c867849b21c9215e01f80411fe5188e25b800d0012002c0e580a502ee008400f818f03ce4734185816b013a003c3118391073e050442b885910ba217c40c881b103e20844838845118a24fc079854f0d061e948ef91e500de01c423e846322a6097413190db23a210d620b8434a3cb000c01f843b2296453c8a8870323b5477e35e86b708fa1be40388003007e10ec8a7915123b71fd449bc69f0ddd188e00680090016072c05281770042007c0c781e7239a0c1c18180a7001e4764424882f113e23444a891df126e050442c885d1036207c42288c501e6188c34184bf08c618042488181119a245443449378012002c0e580a50042007c0f38849105e2544468889f06060c1c8ec816b014e02741ac8369096e079c183830b060247843d08937127a206c40f8845118a03cc2a786230d06476c25f807123c711f423151e1901218a43f951df83ce0c1c18191df0282215c40c890723aa1ada8efc1e7060e0da40f3830706060c2c8ea86b7120e2064421893301e61e8431191dd90121fca424c863114e21228edc001000600fc21d82e30e32453a8ecc80b0c060fcc0c088a923af251c43251d5901e1bfc8e7c3f31226245445651cd8736093c445888f104a20a44548869109321241ad5153a2a609bc24f90c0a2a7454c24d913e9ec33d84405880f0d6d472e0a0885d103e23142324f619abe180c0c0886510d22094414890f119a1bfc24686b89abf1af435b8601091a1bfc4658947121d347e46e893b924624ea2aac55b0aaa172c32b88f112a623e235ac415088a10d2327c03f04ba01ba1adc303060e0fca0bbc16b031e007c01080a5014e072c0058009001a0a0c0f3830106161ad432783eb06b60e5c1cf8177044a21f443f88831032206c40f8907123620cc422885d010a03cc0a084b70862188c2a78d1f0e5a357c7848f6105be001421d8f009ec31c4c38c8f609e133be417c8f089abf0274005800f001a472c8e68071239e357c20a84172191357e6af843523a2129c36390d323a71c6433e51d1888a433a8e7c26f239e105420b9160a39f10ec80851cd800610ec7e7826f2021472e03b806f1abe000c21d472d8e5a1cbc2c985070cae158c47c91c992a623aa6afcd5f22ca458c6b9c78b0e321dea6afc4a72021347e68386b708be1bfc25f890d12a62342687c4170875193e35a8021003e063c14181e7060e0c0c1858301014a072c0058009001a21cc1748d1f06b20d9c09b8d0f0c9e464468b8cef07e622a44128865030217f430188e18a1623843978821123d193e010801f0506079c183830306160c040b580a503960274005800f0012464400080710c9e11f40c08865104a22a41f9880b1abe341c2538d72a3230b8c38c871d206135de43e8d1b926a241a687cd1f06ce0d64010801f031e0a0c0f38301001600240068d0f1e1a3c2477c871d1cb5343e68f813706b21ad4010801f031e0a0c0f3830706060c2c180816b014a072c04e800b0012003468d800100e2193c0c08865104a22a41f98d0f1aa235dc72dc2f905b9193e23e8021003e0a0c0f383070606029405381cb0c86193c1f988a7105e2344141822710fe221440d882110662114463808501e6118c21884be9a3f1ad4010801f031e0a0c0f3830706060c2c05280a70396002c004822510fe220c40d890b1066211442e808501e6050421886230bee06044318865105e209446888eb115212fc1f985c50ca6158a68dc35906ce0b8c38987190e3a4642683c22710fa206448386bc8d6b008400f818f0506079c183830306160c040b580a5039602740058009001a08fc1cd887305d2341c0c0886510d2209441488a9111e0fcc129880b101a203c67780771a3611f435a8909103a24743964d1b901e202c04e807700de11f40008d0f05c60d648df887d1032241c35a4d0f8e261c6472d4d07831e007c010828303ce0c041858303060e341c079839b001a00240e580a5014e190c325864f0bee17f4300860307e6229c45488ad105e209441488eb1116244c68782529a2f035c7824d0f8d061bfc2b186b50a16241c49a88d89a0f0e6c006800b0012072c052887305d208fc141816b014e02740078843108a211c40c881b103a241c48d887f1182236c41a80850d0608ac1b3813723920604432886710d2209441388291152239c44783f304a6194c405880d101e1cb435a853508fa142c03b8d1b1a0e347c6878d170e3a1e2c2bb877aa393190c327860107e6118c45884bf105a235a439c8991136209441388a910ce0fcc424c64f0301079e0f380f110e6242c42451c78cce197c06b80d30bcd47160f1881710262044333865f081e0ff434f871d0f6a1edc1c186ef0de20a9404784d70bca470e20d91c181ae001a8dfc2830455208e4118886a37b11948ddd1a5045546e649c8832a36f24e446d48c39246230a8d5c817102646aa8dac419093610b28d9c8171026103c202804109361b4413a8074a36305b409f51af91ee238246fc90b11bd46b6222868ca357126436851a981c235e28d3c81510260be43a151a5910a468e47b88c6a343120423148b5926a22d28cfc815102215dc3bb519d807602dc04b519b819e001a8ccc03b000d22064918880a32f091c2438bf0a32b1ddc1928584a327205c40882970de1) (ReplayFast.packedGroup 6 0x2df403b847d1ada3f2c1158e1b10fe12dc25d881b108a03cc2a7851f11d535b600582df05e20b8c1d081dd21ea08ac43f881b108a03cc2a7851f204e3f946b68d6f1e8145360ff8412a1eb0b7c17882e307423f746ac8d5b1ffa3d060ff8f4096fb000c2da8023003e0084005800d003a08fc0328f4716fa117c0428833103621fc5d9c2251f952df65be8a4b17660d34876c1d1025b16c40964f4785e23d1c0ec851d0a3e28f42d090e583a204b26edcf0d008204dc0c7800b219e376c38e9020a19f007c18080f1108a206c43f800b04563fca6edcf0d0082000c2fb8137031e04c4073801f014e072c03c800b001a007417182df1ec23d8c8608ddb045621fc40d8833108a021407984b70c3a153c2aa843b21ad3d8e1d082f1204235ac6b3812706f606e420981dd057629027b0cf431fa13d7616081ea9e1b04dc0b5818f003e0274005800f001a01bc11f8f0d044a21fc40d8833108a02140788301000e105420b8419083619ec7ae85c50976457a7aecf4321953d1e1d1826505e2409c6b68d6f1e813d0e17182df0746099417890211ad6359c7a0c37b08253c36005800f1c1a3fba711c1cd079e06e270dc08508c220cc49c88c09c2b1f0c1ad4e0d882a001a6b9c50b1a2f118c396c8c311b90d6e0a087a510be0c0e47b893e850f105425f4177850e1a040bb800b00123bf4181800b001200144838f0a8607002400581770042007c0c78681050e3bf4396835b014a072c6b9830300fe378c68b4e0b8d5219f268bc009001e345c4694de388ca472c460835910360b8c422830101e10c0e004800b0d020c0c6b9c7191e15345e20a84191e950c0e005800903ce0c04181830705c60d640a0885f104224fc3d28933873e4762396c287031e1a040bb800b00123bf4396800310923d8c483c71911a71a8c33e472d8016002439680051e1a212638e87f38d4e19f2396c00b00123c34010801f0d02002c424435b850e05dc005800906b6171c2e48d171dfa1fcc004872d11a31064003472d920e3d721adc5b5050e1a040bb81e30262039c03c800b00120d6c22e85c51a2e1cb47868d170e3a1a9c1c187bf23220b841eb83450fea0cba424c3830ac6464413f830103cd1cb602789071e850d6e005800f00121cb41ad87f3809a3c0a396cf471e7a3d0438e86a50d77105433e435b8016003c0048f0306b61a0c2688f0086b70d6c2abc4190d5211ea1adcf471e7a3d04352841508f50a1e00f818f0d0205dc0b580a5039602741ad827f050e01fc39688d10aae002c00491cb08ca0e4446088c51036207c422893d01e603c4181884923b220bc3d08951101218943f94557803e072c35d84648aa7155c2a986568d77002c00488c1118a206c40f884510ba1aea468c00b001e17142e488d3007e2342469c09d00160034037893311a5357e40d88c108c124ce12e86230ac643cc483c41b000d234e005800f11a33fbc00588579ffa210e20a88198e3a12fa396c16b0016003c006885700de01c4341872d04ba206486990c921961c6420b88318d4219f240cc49b1fa11cb67f9849b1fdd1aee0a080f107220da4424864992a6227a311c0d71fa5158e3518383047912fe34f867c86b70d6c1cf839707d6188c2fb85b5001a002400581cb014a05dc010801f031e079c8e6830b060205ac053809d001e12fc0428831106620d440c881b103a241c48d88c1108e03cc2a7861b0d061cb42b184610b8a172423e8e0b00e1158e0b58d5f219d12fe311818f02ee05ac04e800b001e003425b84bf219e12ec2e285c90042007c0f3830b06020274005800f001a158c001803f23ca192403b88d1086e111435d46498c92210c89c456380de01c42b188d304ba098c86d90f50aee43b2469c84311a342fc137914a9087192435dd1430aee44f2324c4a71fed158e038806f0c921b3435d825d1a1e436a25fc6230c3a12dc1ad839f072e0fac2fb81370b6a008400f818f03ce0c1c185830102ee05ac05381cb013a00342b189071212206440e884312662474079854f0d061cb425f85c50b9223440008003007e10ec6f187132299234603786bb04ba343c86e8d7321bd1aee687914f22a2172e38c86ba897f187425f88d111a623544178825105223e447989590cae1fcc2a987a30b95158e1ad839f07d6188c00680090016072c05281770042007c0c781e7239a158c22f86bc9c170004001803f1bc61c4c38e915a9bc7147c8ac91570d771fd43bf464980de192412e86bb2322001406b88eb8876436235dc22d04621bca324c6490d6a3fc2324d14523b6450a2b1c00d0012002c0e580a50042007c0f391cd014e003c6af435b8c4617dc00680090016072c05281770042007c0c781e7239a0c1c181816b23b221240c0882f10ca21a446888eb104a20a445488cd06b6203c32986490042007c0c781e706160274005800f001a1aec0428831106a206440e8907108e03cc34186b70ac6171486746bb901e194c3248021003e063c0f3830b014e0274005800f0012003425b8f6121ca206448386bb219e12ec2e285c91c1a01bc0388e0b04ba098c6f14e0b9c16129c70d4e0d807e47947118e150aee3832872c1e70616210c07986830ac6171425f4f6188be1232311c00d0012002c0e580a502ee008400f818f03ce47340b580a7013a003c3118085106220cc40c881b120e)) (q (ReplayFast.packedGroup 6 0x1dc51f8a55094a129c7ea87e523c947ae32781e1058209ac8f551ed8f2e04c41c491eb148e07fc1b38fdca3d71e5c0988d5b071247a61b38a46825b05dc0c7813101ce008c00f802100f2002c004800d003a04b48f483f71ada47ac51e8ef904023bea8f5c40901ce45428f4c12d02ee063c073801f0042002c004800d003a35a46f18a3d23cf3be41028efaa3cb1abc52c51e38d1229528efc37b0636474638e82e2824f039c09351cd8d16295a8dbc1e11df1469616083a903b2456e67d8cf90825456616083a903b209ca8a9c0e71bc53d1e1cb8f46a2a30d4c6aa514d84ea129c7e650f5884608147ef4de99bd237ac20950cf83a2439433684129ec7060417788671256226a7b0cfd91bb71c5433e4d69826201e40e681b9026235a409b8dda9ebb0e44198834f06a60d245ba8b771e8f0edc709c87305d1384634c867c9bdf0ea416084129bc707440934ddb87f601e40dd83d90cb618d431f90e5152601fc5714d6d839a06e26b4c3fb00f206ec1e783d90cb618fc8728d5f957e01fc5434d5596f62f8e2d8812897672de41a98a46971721ac1f98b7d905622ba4c2cd551aae104a475ca7721da2f8a40fcded1bde104a2aac417000d07ae5c590ed148104b60bb816b013a002c006812d007e01bc12e8fdb1f920a5c2b1412d82ee05ac0c7801f013a002c2aa812d0002001406b806f00e208fc40f81eb0e321c74475481f88fa002c007800d1f963f347e4849b1fa2118c46088c710362084422888501e2089c180827f03e507ae23e823f031e039c00f80210016003c00e826b04de09944c2846311822314463881b103e2084422885d110a03c40a0830106b20b7417c82f103b22df4113827f03d63f7c7f68d551aae129409384130fce1a7c51e83dd0f6d2df60f88fdc930b002c0078984825b15540c7801f001604b438c871d0e3e23ae81890270aba03cc42bc50d106746dc422422590ba242c441412d8aaa05dc0b5818f003e01e4096822511d604c4073801f004202740068b7d060203c4422881b10b221fc460814106b20b844198345047e0ea411390ab1b9a373c18d81b910ae104a5bec09d05c60d640a0885d103e220c462883306b2002c006823f17650896096855502ee05ac0c7801f00f20894475c07f1bc50896073801f013a002c112830101e2211440d885910fe23040a0835905c20d1417a8833047e09941138d5f1fb908960988021013a002c17182df06b2388c178814110ba207c44188c5044a20ce8f18076844b0e841ac823f04ca07641128b73079a356a096c00d025a20cc00180411c25215e15c82c116e520ce096800f001a383446890ca825b15540bb816b031e04c403c812d0082215c005827f1ada38441358265106635a242bc0e7003e002c00e885703c2376c7b182e290af002c006826b04ca3d84867883386b2215c170412d8262039c011801f00420274005800f003a01bc038826b04ca04b4706830101e2211440d885902820d6417083451ac23f7c6ae88328aab05dc0b5809d0016003c09b855504fe01fc4758001000a035c0378071047e11f45be89850e3a0b640f98fec96fb17147a18ff4930b2614800900b0d4a19f24c2c49b097e4082475c00b16fa17144758b7d0aaa04dc0bb816b031e261403f827f003e0274005800d1f963d1c18080f1108a206c43f88c11eb93d1e0f98fc8930b063c0b58177026e155403f8b7d003e02744c2830101e2211440d887f11823d1a7aec22908c208fc23e80769e8f3d1c03b847d08c13d1e005823f04d609941148fdd0622357e18d8d5b9ab2356c209498580f204c40c7816b02ee16d409b855500fe2df42e28d5f0006039c00f8021013a002c00e898500ee11f413f84611182206c42280f30a9e147c0f98fe49abf0274005800d00de01c411f847d1abe3f2c7a1c4611e8346941144d5f813a01c423e806f01ce007c010800b003a261418080f11abe21124c2c2e305be388c0ec89851e8d2df60058b7d0e3a3c3402090209e1b19ec0034b7d8aaa09fc09b8177031e002c0068b7d000601046b48e111c2712fc8754e119ada376e0f081dd068a0bd47f18d6b1ace0c6c8a64d6d85c60b7c1d082f11fc640846b58d671e8207aa6b4c01f0016003411f8f61060203c4422881b10fe35b411f826b04ca08a487f8e111c260c444194b7d8aaa04dc0bb816b031e007c04e800f001a01bc038823f16fa35a418080f1108a206c43f8ddb045242f26edc49b1adb08a48604d6984fe0b8c1d18d6d219642b424f8d689adb09fc24d84a7216235a67ae827496fb05ac04e806f047e01c409b818f0262039c011801f004201e4005800f003a04b418080f1108a206c43f8e0d04523fba42bc3451fc635ac6b388338636104a096c2e305be3d0c71181d905e2126c5bd8a3d1aba04b22aac5f7026e05ac04e800b10ae000400280d700de01c411f85550b8a206481345bd8e3a19f22aac5b5031e007c05381cb00162df424d90191ad23fcc2de822510fe206c4198845010a03cc25b854f0aaa10ec8064b7d8016003c7f7900120160894352887f08f6206c25b88330109215e0058ddb0b8a215c475c71d0e3e409a42bc137031e007c005800f11d60c040788845103621fc11588571fdd23ae6ed85c51e1a000c09b85b502ee05ac0c7813101ce007c04e80790016003417182df1c46) (q (ReplayFast.packedGroup 6 0x1e46b680d301e12a7e404880d15f521fe0009218908b17dc0bc859310b1206e416890481e30034004800f00160274283807901ce35b40e681c10cbe486c05380a50042007c096921d0c8218fc31a865d0cb206340e58167007a012402591b71df233bc77e8f03047e0b04209838b076209b42588a9f244a2dc48ec8179060221940788825108a22a440d887f044e08a403f83b915ca0cf41f95225840a0a928ecc1cb16ea2ddc5b8833310e60f0c8ec8ac4953f2a94550845f153d48760738079039a0704320863b0c6a197c32c8619039648745308a2f14f229c4537839702f220242fb886310ca0fac417882514da23c447d85530b9a1e5c3cf879914ca29dc1d392238e721f8a90ec079039a070431a865f0cba19646b6809d2436034c90e52219012487e5558a9d10e62af290ec167000600f402591b71dfe3be4160841304da12c43458428a43707340ac921905820e8c209521980de46da283c1cd01ce01e400e850707ee070432d8128a3f707c415251e3904e24a25c5c17b10b3195c432894711f5141e0e6812687d717c428341b9971605e209dc947111504b60738023003e008405280a7039601e4005800f001a04c40c7812d03720fdc1ff84091ada0fac5168a3d069a0d1c1aa8a43148a295c40688730276216440d884501e6061c8a9c5ef0c1618445298a4f0a0f186c2835151884601ca439c3b710e50fae20480e7003a4542184c80d05de226441288a9124e0fcc1848784837304b40c781310046007c01080a5014e002c0078009001a00748a981b9145a25a451e8a49039e47ec1fa83eb030e184430a8617149e292c52c921703b228fc1ce91e2a42f10b47e651e3a406478a908c4f909be11a4299c6890de114be0e7861500da06221f5d1fb07ea063c00f801d0012003c00581cb014e0294098812d22a606e451681cf1486061c2f7860b0c22185430b8a53149e292c52c83eb10161ca4908879d0fa625244a588271052239c46685330b8a1232283c5910a0e195c297921591f6484e4a388e4a4230ed4523813b07960f4442c8a4514b6206c1998809108a0fcc07988af0b221894480c82b1202195a8e5c3cd2422291a1f5c5f923f60ed40dc801d0012003c0e580a7003e008c0c7812d22a6039c1f5838d148e04ec1e583d1079a21645228a5b03d6206c03f884501e61644312875d0cae23e447d882f104a254446587ef091a17248e543df8c7a0f7a908c3b507a60f6c5228a5b241f202443951fb831e007c00e800d0012003c05380a5004204c40969153037228b40e78a3d12d247ec1d581870c22185430b91ed1496296451f920b873a4812901c5f90d62480a904c65b09bd22364098815102e296452b8a550bf60e7439185970d5e14d412988e7125622328f6c3ab058246940ec806d085a47b28fdc01d001a0024007800b0396029c0528021003e008c098818f025a454c0dc8a49147a28b452191fb24160e2c1d783b3147e29649028a4b241a293c39481e124123f5a906c42303c23f32905c1cf030e104c30a86170582292c52c8a3f07324812904c68b0e91481e2c785a30b5e16a45288a57149e0cf439385fb02ed48162ff86b32407094c2488891119f240c467520187e647748ffc8a723fb254c4a851fb8016003440388111026205452d8a5914ae0e64392833d05de226441288a907e60ef41e1813b01e247e642c91f7927221128fac8071022204c40a8a5b14b2295c1e391f387320cf4499c725126506e600e801f026204b48a980e700f207340dc81bb07b20fd432c863f030e2dc28f8ca8900fe2b2a8f7c1f3043d47ae3a8875d15e1479e87985c521d53d7620a8e0d00c610b2439c38d06660fcc43982e89ad3251c44c4b77953201fc5744b75950a01fc5574b73950601fc5504b71946201fc51b493385de0fcc439c899128e22a20bbc80d0a6a239441288fb124e195c2af8784825b063c09880e7003e008405281cb00f2002c004800d025a1e5c0bb833107ee0ffc6b68933147a0d341a38a43148a0e5c7a38bb307120884174889b10e6209c1df888d1482093c1168a3e92670ffc1fb8331069e0d4c1a48f5d16f22ddc5ba8389072e0884174889b10e6209c1df888d16e6093c1168b7082ef05dc0c780e7003e00840058009001a00746b49153147a24cc8f351e58a1643d60a08d5191ba216e491885a9267007400f80e71ad2063c011800d0012003c00581cb014e00840969153149228f40bb80a523ca0ed41fa83f923de43d410f8d5105fe1a2c390831b14ae291419c91eb1266293c39f8a58a1eb02740e5818f01ce35a48a98a3d149205ac0ec8077147e43d41cd8a4f0bfa06044328869104a20a4487888f049e0d9c52383d114b6202434486ff14a947be00680090016072c052801f004228f40118a4907fa0fd41da879714860e5c3458a57067a24cc43982ef14b21c8439387e30c1e293a8f5c5970bfa14d447288e7104a209c49388670f120f9c0c051e9807e001a8f2c01d003e35a40108a3d0f2e05ac04e800b001e00348f491eb1f9a47941d483a100de291c01f83671f9547b66e98dd1082547ae51e816b0c9e0bd48f651e9803e008c5248021147a1e5c04e800b001e00348f58fcd23ca11147e791e900ee01bc24d803f1fa23f2c2e484bb06ce472a8f4c261074647a47e551e59a9e354c20982c10592) (ReplayFast.packedGroup 6 0x3c004800d003a073428380f106620fdc6b681c10c3218d431d86410292051c0a1814503ce299c53c8a7114de299440483bd0f3e14cc1a5834514ea29843a7838d10ff1fbc2a9d1ff07e514ce53c880914de0fac536879f077a298c3ae88730fde29844a88351105e29d43be900911f2164c21186570be629a20f3c1cb069a0d1c91080070cba196c20a841708b505260738079039a0fdc0e086410c7618d432c861908160ffc0e58149145e29e45388a6f101217dc1f5817b14da218c432882f104a23c447d86570aa6164c2e68a750f2e1e649118a768293039c03c81cd07ee0704320863f0c7618d46b68331039602741a6834702920d1c1aa877d153e0d3420383f703ce055443f8533113e47ac559874f156d227e7ec8f0b04ba4892299caa7158e21cc55d41e7880e0fdc0f3803d0092489477c41e7869a101c1fb8167243208b410682a48293072c5bb8b7116e62dd41cb83c31c2503c628381cd01ce007c010807901e20f6444f814912d6297c03f8a6b0c7e06ec0a18145000d052644f80f107ba0f641ea83cf07fa0fd41da8507039a039c011801f014a029c0e580790016003c00481e70c7e06ec0a18145029214cc4b98ad9157a2aac56888090f3e109c6af86751c362b543a891909c3716ac2d28acd07d62b3a6afc61f101213d456987f1121b2544417890d0dfd109e3088615030a109c77f453389e6155426f86a10a65079e44f80f107ea07340f386590362061a422cf5d2135079e00f850701e20f64006800b039602941e78d5f07aa2dd41ee8b77101221cc5b9802323e2227c1fe81cd031a039c04e8079001e00240dd8143028a05240f385a30b5e16a48f5877d1e8e11f47a2806d2012211411a8443236a3fec80a901f044612ec70d4f458b52168c6af8f511e52105422181d90a323d6c42282351ebe3d142ad82231521079e5bb8b75013a1a2c0f392291e1a13e43a88f469e1b3c343bc4f479fb23c2c0ec807283cf19d40c281e6913f03c41ee83d907aa0f3c1fe83b50a0e07340968023003e008405281cb001600247a38a67145e29e45328a6314be20241c8807f02f229ac43188650c7e13cc4178825113e22a41f9833914ea0dac2d7879f0f3619d4538860914ed3d1e07883dd07b20f541e783fd07ea0ed428381cd025a039c011801f014a072c03c800b00123d1c90892310c7e47640dd523187ba0f641ea83cf076a48e2908ca3515b22af45558809072205e44318865105e209444f88a907e60ce456a836b0f2e1e7c3cd8ad115ae1cec30487e2a3b3476406985a9013a002c0078009246e059c2aa84f309be484420c846724614766279809d0016003c0048675247648f48ec523f8e1a1de291ec4f30096137c34584330ef948ee04e800b001e002491d91d981a6476291dc4f3001e002401e804b09be11140f98f510d023cb291cc1cb16ea47c45bb8d5f16e220241c8817910ca209445483f3067248ae345922995ca01fc54a4f4781e20f741ec83d5079e0ff428381cd01ce008c00f80a50396027403c800b001e00240068f47244218fc279922b0376168c21985850cea03549145221a4422b62908d21100e148de279803d00963bfc91ac44309bd48ce20c846700e248c62168efea45713cc344868b03e61df49158445245f137c916c6a10de148ae005800f1fbe1a04804522989e6476401e804b1dfe111426f51d982ce181c03881e69e8f072c5ba8d5f16e22dcc57dc3331e8d03c628381cd01ce008c00f8021014e072c04e80790016003c6b681c10cb2197c31a863b0c7e19040788143028a051c57d83ab082647645338a7914e229bc5358a6510121e7c1f5807f14da297c15c82bf031601cc2118937201547661d5841301ce0aec8f891d90d160b443bb8209065d476615d8d5f16ee0eac5ba868b23d6464617191910e261c743cf879b0fc62bd2784c32f0e320b8257dcf0d05c1079e7068efe81e3039c03c81cd0382190431d86350cbe196430c8507025a007c01080a70396002c007800901e2079c5178a7914e229bc40485f707d605ec536886310ca20bc41288f111f6195c2a985930b9a29d43cb879f0f321cf45328a7707421f8a0f3c0e700f207340e086410a0e008c00f81e710122a7c3458ad883cf079c00680090016029400f802301ce04b428380f123b2027403c8d6d039a070432f8def243a190431f863b0c6a197432d86590c32072c57d922905762dc4422839b02f221a4414888f04a6034c355800b001e002400681670006012c2588f0905a21c8428f8eff0a8e10b2914c41300160024006922695f737bc0e5922905762ddc5b8884516ea0e6c0bc8863105e254457d5229813a37bc90e8413244f0bd477c521b81a6059a0f3c0090016007c01180e7025a141c07891d9013a01e46b681cd0382197c6f7921d0c8218fc31d86350c32063401081cb24360c0434591f104fe07a40f38efaa43b00f4037521b8d162b3c51a8ad115b22af4555875d0bee0ef43cf817b0fde47f443151d980f207340e086410c7e18ec32f861903960e8420982c1057647c45bb8b710d1621141cd817910c620bc4a88afb059a2dd257dc3c323d64772422ca7b00fe29fa078c0e700f207340e086410c7618d430c8507025a007c01080a70396002c0078009001a487454f80f114c228bc53a8a7114de0e5c42240f181ce)))) (q (q (ReplayFast.packedGroup 6 0x52c0a78b7b8aaa383422d4a418a5e292a30cc61922a619d230cc33d101a1864318863d14a6296c3a783c714822c7c523887f871a1e7c43f4b1f839e0e941e5841294830f1c19e880d058228fc51ac395240128c627981cf0c6e10cc33a845b0c2228be30a842c824f073c093450787a607a4784417b829217920b2c0f1025a008c00f8021014a072c005800902ca0cc40bd8a2f14ce2dec58f834f06ae066c5ea850717c128be198834d06a60d5454e8a49146a2e2c56a417b82ca101c1fb833101e204b400f8021014a072c03c800b001200740bd8a31147a28bc03d819b00fa297c5358a3703720e441cb839b14ca298452e8345045a47ea51bc8090dda29e2518c4091043039c5f1417b82ca102c204840707ee0cc4078812d003e02940e580790016003c004800d069a0d1c1a9835502f628c451b8eff1df208040f082a5045a208251bc353068e0d3420584090396027403c803d243a01c4520864f045a3f34410c163104201f46b58a369483101c1ff83f7054a08048a64a318396227c518807b077e28b4521850714ad28c65208a3115062a545c5c19b0a0f0e5c40681b8860f01fc03e8a4082f70d4c1a3834d080e0fdc19881cb013a01e47da8ef70402193c7db8fb9054a0a0c44f8a3115060c1c1cb8e1282cb03c409680e70046007c01080a70396002c004801d02ca05ec5338b7b163e43940ce858f0b5a16cc5ee8be10bfa20345c5417b82ca03c409680e7003e00840e5809d00f2002c0078009001a00748768a3d145e01ec0cd819d00fa297c535817b0a0e33c477f8ef919da077c0ee8d6b07520ae40b18951879a104a283c00d0012003c005801d01ce43b451e8a2f14d605ec279803d00e2141c1fd83fd079a0f4c0b18a630c62181c07786750b4629ba2ebc70f0cf9141e90e82b9007a01c42eb8f5c82f7039c6a48fb51a9a3eec6a581df03ba35ac15c83a914e2104c2fb83db079a0f4c0bd8a7914ca298c431879f01de20bc53789510b4618dc219858b0e961fba127c2b904f1079e211845a82cb03c40968023003e02940e580790016002400681e70a0e05945248a3500f6066c0ce807d15122b2c8ff8cf119de3be4676824f07ea3d12127c2bb049e3c2c2098a7d04b60e8c15281e9243d47fe4b991b781a614ca785c24f234a29f2299c03d000d059628380f100f2002c007800902ca0fec1fe91b71dfe14cc6b5837902c514ce004800b01e2141c0b291b7001e3bfc20a81e701ce008c00f801d05d20f6c1e683d302c62dc4069815f00963c0c29985a30b5e110c3be8f011e1612ec2b08ae08a67007c005800f00123bfc1fe83fb089e111433a8f010c5e177c25d85331e0946de01e83791ebb034c0af41798c6219d20b2c1790a0e079c07880e70046007c04e800b0012003400e81651ab648746788ced05d23d7415d84129ebb05e40068009001602742838d5b243a489a174c2e91519356e1608d5a82cb05e428380f1013a01e4005800f001200340b282c1243a084c77c41659ab648746788eff19da104c1d08d6b02c7059400081629ad71054279863116e22a1433a84670b5210b26adc1d907524762682c62f0ce92dde6818d0508252dce32f866108252bee211860d09592b1e31884f307fa0fec30384670cea112c26f4a37946e2a8455f8afb155d20865168a45148e2bec521417982f2034c28345d788fa08fc005800f001a0d641d191d90c9e356c7a185d7082635ac24d8d608baf357424d8d6685d301fc03e81ea82f3079c28380f1025a007c05281cb0016003c004800d02f20ba413f83cd02c6057c2da803d0092012c8db8efd1e0608fc11388851042231c7ae846485d30ff41fd807905d2000c01e804b19de3bfc563837916e6058a174c3fd07f6027403c816102be0f4417484f30aaa18c426f85d7246616a433a42e9958e20245bb417983ce141c078812d003e02940e5809d00f2002c0078009001a05e413f82bb05d200f4024804b19e233bc8db8ced1dfa0a94781823f082607a41d1822702c622142da8821118e119403e8a45148e21cc52142e98576057c90c83a31c1a35846ae841282f301e41748003007a012c6788eff236e33b416084130746058c0bc8b738c622a145b8c6050c0e10b20bcccf119da104c1c581cb16e205e45b951f18e2a12fa174c09d02c2057c90c83a305820ba46788ced082547666a98d4f08250ba603c809d00e20ba4553c4f90aaa18c444dc46709bd0ba60e58b7116e60e5c0bcc17910ce209c44d8aa705d146461ed83cd07a648827afc6a30de12a36526807b15193d7603e91cb1485357e45483f28a0f079c078812d0046007c05281cb001600240068507076a0fd41fe8d5f149201ec5448f4587b60f341e992112441386e26c86749abf04b4005800f1f7600347da8205088a3edc3418fbc96eb03bc5574ac7876a072c5b88b73072e05e4432882511520fcc553c33d2455093e15d839b02f2218c4328869105e209441489511152223c1278221054a07a43768aab15b220248ee830507e5146613581e08a0f04b40058009001a141c6a48fb51a9a0bd428c4a8589e648d433a489f948a01ec54245338ab62b8228cc2130825141e6a48fb51a9a3bdc0f082c104d6104a0f3c0e7003a378a0a4c5190a361c6c2f44145882a10aa078c12d01ce008c00f8021014a029c0e580790016) (ReplayFast.packedGroup 6 0x25cc1da8acd0786109c33a850789ea13c45698ac90a0e29f40ec92168a0f0e3c90143c388563eea1dac3ab039e184439e81870f2a034c199c71905c50ba615d81cf153a46441748413100e204c40a8ad723e62b52174d19105760e941d783b315ae202c90f81e90a0e0a9400086eb047507ae00e800d0012003c00580a7014a007c01180f102ca049c0e7812d01ce072c04e807903d60eac199819b033a01f41da858f0cb6198c33685a30b5e16a417482bb14f6104c1ed83cd07a61df4525884512f22acc5798ac123d62a2c577887f158e0f0a422c3db07a61df454f83ab01de25444b88abb156e21fc563874f07870f0c0a88f4685d301ec07381cb05d225b45488a95151e20341f5888d15250ed603e819d0336039c0e5809d00f20ed44228807102620544868a3512662b945738adf0ebb165c3ae4a35902a20441fe80e7149a07a451a832f0cf61dda526c81510221df45268ab315e647ac6be4a4d902a20440778abb15322ada525cab101de2baa486c3fd19e235346b08d5b007a4542422c2bb0756073c073841307b60f341e9868b153e24344998ae9157e2abc5728751108a2b7c2cb8a8b15c6182c317867509f22a0c56d490d8756073c15d841307b60f341e9868b153e29ec2798179121a25445598af115e62b045758aef0b2e47ac545495181de2ac41f58ab4921b0eac0e78611030e062c01e883581a605a21dac19d00f6039c0e5807905d225b430c8a9101de227c41a8a8f0b220ed44038813102a2a5c54a875d8e4617ec1efc657242a14d21dac4f302f22a4c1f5880d0d162a52199c3ab039e072c04e807912d20ccc15d8a35148a0ed432d86630cda168c2d785a90826294452b8a4f07b620343ab83eb0efa294c43f8a870787073c0c4817b2136010470643b592d228d452283b5149a24cc528868b14ae1d5c1ef8a4514a2295c3ab880d09e60aec1d581cf082605e41ed8a530efa0fac4a88a4e876b25a451a8a45076a201c4088815102e296c52b8a550c520f0c3a8890d23b90ed64b48a35148a0aec1d581cf08260ed41ed83cd14b6291c314875d0d16295c3a88845149e165c5258a8b14a6182c6824a8b901217c43cf896f8cae25bc3f748458756073c3088951030e062c01e80d31e191d761d581cf0576104c1ed8a5b101225a451a8a4514a21d74345877d12a2293c1f58a530c1621fc4228a8782a2383480448458756073c4228188949718a440484f914962a0e2fc865723ba25be8fe88f892a30eac0e78611030e062c804803d08463d1a199c9690396027403c82e90666196c33185a30b5e16a45288a57149e20341f58a53111b21fc003815108e605ea43fc3ab039e05340c3433389e625a430c8a5106661a2c52b880d106a293c1f58a5302f20ff444691ed147d20d61d581cf0c22061c0c5803d059e001a199c9690c322944522868b14ae1d5c19983df90221df46be4333948a25a430c8a510d16295c3ab880d09e60eac0e7817914a60fac5278611066619d40c3818b1ab618f401e80730efa108c8044179839e05e2199c4f3039e184433a8b8b07bd07ae00e800d001e002c05380a5003e008c0788165024e04b407381cb00f207ac0cd819d00fa20d415d887f0b1e19b42d185af0b5225bc53d8333146a2c7c002850686670aec0e78a8315662bc45758333101a1c9c439830915820e2c4a84a838576073c0778ab71562203419e8a870e4e0fac2098177156a17e45638aac94f7039c4ba8ae1146a2dd24b7c0e712de29ea43fc2bb01ce2a0c43f84f30d1624cc54583d303d228d4197867b0dda1dda499c637086624cc20d85849517073c5458ab315e220344398ac1074a0f3420988110efa2bcc3a88d7c951703bc55b8a871516204455d877d15331d3c6be4a8b839e104c1ed83cd15762aa43a7881d156a05e63058178950f0cf4406838b07660fcc55c88a90e4a209444c82ee90ff0aec0e78975146a2abc1998a870d162b944068873157e0e94209881310fe2b9a543c3db079a2ba49078abe9507039c4b78aa1126629ee55180ef153628d61e98bd4926718dc21985850b161c5c375867c906b01ec0e780e7039601e41748a8309e620d42c7865b0cc619b42d185af0b522a4454a8a8f101a0cf439383eb02ee2a4c2fc8a8b08ce2a14256806300da2a9c0f08847829a41d241ac4f300f625b40ce819b039601e43458a95101a0cf430c8a9101de227c423883510262a5c43fc399126520d60e788350ce9211e305861115260fac5474835867a2034318863d15262a643a7881d150e2c7c1608a3514f5207619e880d10fd18662798637086628c426f8811102e48b20f5c01d001a003c00580a7014a007c01180f102ca049c07381cb00f225a452181eb04fe0aec8e58bd5148a47340b281cf01e2007c05281cb00160034406833d10e618645238085074a20d4209881d1026211c52c80f307321c942c9830897ab0aec0f482a5120e0cba30cc33d101a073c4398a47074a104c408881314b629641e187510732154c8f041eb9486073c07381cb00f20ba40f586190b1e198c2d185af0b52481c5288a57149e2964406833d0e4e0fac1d9817714a6061c2fc814d02a22a9c5254619948647d42798969039e28c45288bd50d16295c406861897ab25a45188a51148629143458a57101a21cc523915317170e9427981cf030e)) (q (ReplayFast.packedGroup 6 0x115c4088817187623ac4868911104e24a440a8c3d100e19b433389378f1224ce390854c921b204440b8c3b100e1bea475c2b5056e2f640168a02913f13ac40888171876204c61f8423185a1ab422b8cde911b04c42758811102a30f440b8c3b102630fc40386710cda199c20884050a9a061c3908b3d0f1220840b689290d5e1ab44138be9185a20ec25a806b140621fe15b861989de02d2275c6971022205461e8817102619b433386d10c3213ac2cb859b185e30ac211854490e717247234855856e13bc380484587321f5a275c619102e204c34b86d10da620443338411080a21142758847967a01b40c544eb8d56204440a8c3d102e30ec4098c3f100e19b4208840b0c060e7c3eb8821128a0fb41a08343104a2f6455d890f025e1c0401784eb185521164088815187a204c61f866d0cce1c843918547185d20861cf86030f121f5c493881d928e25123bec6710822103c03580ca8ebb205440b868e8c331a5c40889ad0bf31c7c33e458f905a2152283c13707d71e746e343c381a60e221dac0d3000d0e5670e8d13048237921c5c667082210140c543318d3e1eea184c71d070a034c17143078e26469a174c81710261a5c368422d902e204449b41eb870a057a0f3c88111b9076e2bc8d0e833b03540bdc043000d05e62e1850a82ef205c409869d0da10596408863d0ce905661e78159037d054e16081d923dd054616081d9043d052e0a58393071e2ca20a5cb23073a2d3a096c80d0b26186c32b412987e61e1c8f188aa824f13e40f340f190b20602053c65f102248ba030c4f316f5008e1fe865f037d0086011801f0042029405381cb00f2002c007800d003a04b40788165039e049c198840b0252018451e8a6700f6066c0ce807d14be29ac51b84f3029629b41c5858f0cb6198c2d185af14de29d407783eb14c629c41a28a610e4e05dc2fc8a6908ce2a14256806d00c6076c4238aa6829713cc4b5840b039e18442d4867502f218f431b8a7114f229bc0778a6306960d1453a8a610e9e20740bd8a6480c304a419881cb00f20d341a3835502a2052c0cd819d00fa01844b98aab153a2b54406921f029e07ac56685970e4e0c241cc8ad70c2e054a0f5c61102a70ffc213406186aa0d1c1a6840b0662039c0a981eb00c20ba45258ab315462bc42cb872706120e545408307071a08b4560430786aa2bc41a38ab312f2101c1ff83f7054a080437682730efa2bcc0368751085a434a174c5a3126501861aa8347069a101c1ff83f7066225d45508aaf15ca2b7c40685970e4e21cc1848abf072a018453f41eb839e153c0778a4b155e2a6c55b85970e4e05dc279880d0bde17e44a88aad0c62119c54284ad0dda01b4031877d15762a9c0f0874f029a41fa0a9c355068e0d341ff80e70b5207ac174893312f22acc5518af1101a21cc0a98ac085d30d541a3834d07fe25d45508aaf15ca20344398153157d07ae2d4861106aa0d1c1a6840b07fe073c0778aaf12e22a6c55b84f302f219d455a863d15761d3c40e81531551052e03c8355068e0d3420383ff07ee0cc40e589691486291452b880d10e62ecc0f58a4f0b2e1c9c1848395147e018611682a5040209cc030806d000e10b40a5907483d725a40bdc3ff02a718440e78187029f053c0a5800682a30d1c0948079060e227c546815100f603bc544896d1522168c30c415182520c1c5468347113e0d541a6840b07fe0cc40e58a491486295c40688731766054452785970e4e0c241ca8a3f02f6168c52883eb02ee294c2fc8153148105ee2798969146205e452883eb14a505461838a8d0c2216a45c54129839e039c1a9834902f605445eb80ef17be169c094417b86a6073c0738d5482a3073c410412782ca03c409680e70046007c01080a5014e072c04e800b001e0024006801d03d6049c51e8a6700f6066c0ce807d14be29ac1748151100e204c40a88eb14ea05ec3ae8a6c82f7205c5398cf11aa6358421181dd14d209bc3568d7482a30eac4b581cf146e0ed4536838b0cb6198c2d18a6f01de0fac5318a7107a621fc20982b902a2073c0bd818908e6119c03943b5875613cc0e786110b5219d40c3818b0c6e00f453780ef14c60f4c20982b900e6108c0ee8fcc85d3039c53082e9100e204c40a88eb23e629d2174ca6114ce25ac0e780e7146e0ba4536838b0b1e168c2d78a6f14ea03bc19e872714c605dc1e985fb14ee0ecc20986eb052219f438c832e871729b4279896b02f20e2c53883eb14dd0ba653385a905d10e2e27981cf0c6e10cc33a8a2f08b50ba653384f3039e039c30886750c6e29bc0778a6307a60ba420982b903b618440e78fb5241a062c01e807285d3299c1c583af076629744759205241a29a20f5c165039e03c409680e70046007c05280a70396027403c800b001e0024006801d024e07ac4b98a4900f6066c0ce807d15122b2c15d82e907560f0c20983b507b60f341e9858f0cc62b6455e8aab01de2b3c2d085a5159a2b543a88a8b15a221fc283815182a2001a283c6630756109e0e781868787205c569881315ae0ff46788d4d1ac2356c01e8a7d00e61abc2538d74876b0eac15d8973039e104c1ed83cd07a62b6455e8aab01de2b3c31b83b515aa1d441e18acd0b2e2a2c568850702f10f0e1d581cf0c2219d40c3818b09e200f403981d908523f321dacabd039e) (q (ReplayFast.packedGroup 6 0x1044205871301a6035c3a18741030e0b3c2a280710852115c064821f052a054a445c88b02860ba4408881718ea204c63d88890d5e2fdc4b589b7102a31e433686670816101417f84eb0a8e307456e8c6f0e4a46a2445c14305d2204440b8c75102631ec44486af17ee25ac4db91c091130ba40a18de5002e35d2416c45708510e7640b8815041e1a3a0cfc14305d220444098c7b102e31d4207840504fa2fdc0cf8a1512d20e2c5ad419f82860ba440b881118ea204c63d8405081e09f45fb86af072a26dc3388411018e0114003881107162d6c174881718ea204c63d8405081e050c13e8bf70d5e344c6ba816d01a636fa0cdc82d1081050e3ae8815102e1a344b9805103aa20444098c7b102e31d40cd801d005a28540e582b709de02d441c88251116050c60e81d917ee1abc1ce8252828720440cd802f15ba00b450a881518f2204c63d87250285066e4b98811136e205463c881318f619b43338411080a066c39087250e46307463781d9033e061c2a382ef807a47020cfc6710822103c03b8075007603220cdc97300a2075440a881118f2204c63d86710cda1044207840b03362854064803b033e2d6c03a8603073e076460e833d05de036c4d642ef838e3d8a0cfc671081e1044064807912e601440ea82e91022204c63d881718ea201c3368667081610140338bf705621abc1ce8cad19be094c444888f105e20a4436894b025e35d40c387d715ba045c09886431b32067c0d38bb8833725cc3338411080a02740cd81d900ee01cc175c03d030d066e408866d0822102c60e89ad028720544088c79067a204c63d839912e607543338411080a066c06d8b5b030e00f40a1882511320baa0a1c815102231e419e881318f60e6440b8c75056e072c4db880711520fcc0a780071892050c1dd8bb8833720544088c790b3e0cf44098c7b0732205c63a84ef056e072c4b9805103aa201c32f841107fa0bbc44c88251072213445480b102360fcc03c80e7033607045dc4a2f8d46464a501c6710822103c01680ca92e7204440a88170cce1044202818b16b625cc34749ad825e2b724b9c81112e63074174881318f6205c63a86710822103c0ec821917ee032c4b48a1492eb205c40a82050d1d25ce1748815102231e44098c7b0e4a25cc1838e5292e70c1c20282e9081e204440b8c75102631ec3578bf704f2205463c87251a32205c40a88110ce21044207868f0432032c6718a15013e34fc351829d0de125c64328947109925b6414891292d7103c202827d007e09d24b4c16b047e1abc02a80771a25254640b88150d1e00bc3464933887a07ea475c7190ef1227e02e800690f721ec21f488d83aa0bfa43dc41d0a991d26416887a89d719b4208840b233604aa0edc1db03f7205c40a868c83b713ac4088815187a205c61d8813187e26b40ed8c2d0d5a07ec61787231ca610b471887410e2239342948d7483f71d2420e8811102e30ec0ed8c2d09ce204c61f86ad0bfe205461e8807081610140fd80510922232c46688251052243c4a5870107d20ac415a87d717d22f643908725182e18660ec82fe83f720440ed8c2d03f600743388411081e032c30c8a028e9307ec00e866d0ce2116c40888171876204c61f81db185a1ab427586670822102c6ba812f0a8a2aec08b8d9901a215e40884469819a001a0edc74909d6223472981db03f613ac4088815102619b432f87410e1a1c4472a8e4d001e38c42228e3f0b06156461a41db89d61d244468e5303f6007440889ad0ce219b433384110816108c09384ab1aea04bc2a28abb0e22045c33e8d9908d2076a446c811102a30f44098c3f0cda199c3908723185e211e211854c8efb0104003474983f600742758811102e30ec4098c3f0ce219b433386af12a22fa43be8a030e9212d4028806d167a2234617889f1266211a44fc1fb003a204440a8c3d0cda1044205859f11d5211e4098811187e0e7c3018817187613bc15b81cb102a30f44038411108d22364098811187e0e7c3018817187613bc15b81cb102a30f440384110e46165c423c789124e24a4412882710ca20ec47e817f0162195c098819700f2008c5ce47499022205c61d8813187e1abc5f4895103f6007440a8c3d100e19b433384110816101420e8423185e1c8c2cb85fb0f12249c41288e50a6a04bc55d80dd108d186640888171876204c61f86ad09d6344c02b838b167907ee2758811102a30f440b8c3b102630fc4d686710cda199c0fd86af0d5a2fa461689510e92227c25584b500820144035806d14062cf40e582b70c060e7c30c8839104a21940bf8181111a15142c98c350a22001a4a8c811102a30f4336841108160d0c4b488eb825e2aea3a4c811102a30f46178597102630fc3918817187607ec3568c2d0d5e2fa42758807081e10143c48929104e20ec475877d19c6280c15b87490c32243613e81d90d1d23ae4088815187a30bc2cb8813187e1c8c40387891252209c41d8817187607ec3568c2d0d5e2fa427586710cce23ac30c845709691866028806b1406072c30c41fb89d6204440a8c3d102e30ec4098c3f100e337c475890d1222209c494896903f630bc39185970f1107ee4088815187a13ac66f8969089a205c61d88eb121a244441388751c7e25442cf8abb005e2f6434181fa92d30d041a18bd9005e2aea4a8c4eb19be) (ReplayFast.packedGroup 6 0x289c014869485d7053440b8811139a0acc15782ab17ca300c6099159045e001a052c817102200ac0178a2705662f92050c8a910de21344098811102e32841cf81c7029a205464f88070ce21044207833d029e2be417586450b26166c6488c6914ae04040818bcf03b60f041f981a500f2031c51380a5102e2044336840b07ca0acc0508be5034a00bc5e7810121c902964088817102a327c175859b18d2164c6488645109a053c57c833d115221bc4098ca1073e071c0a6880719e604040818bcf03b60f041f981a5056602945f2802f19690bae4088817102a327c19e881319421c9449381f7900e1e220a7c33d038e167c06d811a829b204c40888171942205464f805105d62be40e4859f06861d5c61181f714ca07dc408881714ee2f3c1758af9039227343338411080a061c098803d029e0e640038c61128605341dd882f192e21b431081a08733204c40888171942205464f875718461c941cc89cd100e00f40a7800718c2053464b85f50f3a1f4a518c1c90c06036c52241f7902e20441758af914ee2f3c0758c9101ce1d5c61181f7139a19b4333865f08221014475858701ae001c01d803d14ea036c6a6818f1a490fae09a83ea91d72054408832311d51d5e0fb840b080a25d417f81f712ea204440a8817193e0bac57c83430b3e204c40387210e261e243a0839d0d1a249c41288cb1462111453d842314b6033c1678a7303b629f43ab4a5b9026204440b8ca1028617fc20e8051139a19c43338411081e10140039199007e00f40648a5b030e01dc24886ab04e928c60fb89751022205440b8c9f05d62be41a1859f102632844e688070ce219b43338411080a151406b8007007a01040c38b6d10421aac51884ab028507e60fc885110ef245443b4939839224e253ec815102248fa3abc811102a205c64f866d0cbe367c2c3875694f72054409853d0e221d0253cc0cd0a6522ae1f9811d1156213e495884e94ef28f44088817139a29a60038a678cbe10441fe80cf01a606f2532cb6d0c06036c52289710235297e45583f2947b104401d8a3c83ef205c40889cd03ee466c40b88131022104420783fd007e00ec01e8a69054a008c6098bcf00f6289c02f805d02861b644448e1d14ce37fa0fbc811102e0bac57c81f714ca29a44e680071026328440a8c9f0cce10442028a7318461c9452f8d7901b6034c53ac18716d9297e17581f71022205c57c8a6514d227340038a73102a204c3a18817102219b432f840b07fa1c34388832f0b0e297a539c8171022197c20883fd059e034c0ed81bd01d22f3a537c40b080a0bfa534c8131022205c65086670cbe10141fe803f007600f40208d31238a0e242f48d4518c21e7464b4a6583ee204440b82eb15f2273432f841107fa01e40e08bcf01d2063c0ed8a65000e00fc01e8dad14ce36a2532c8171022199c2088405059e034c61181871a9a036c5b641f79022205c4e68a6514d200fc3518a7303ee0974537800694e7299440b881514e311343464a6f8cfa29b616981e094d7205c4088f5e94d3361c6c58a671a4e204440b89cd09b610dc37786970d4211146c98d990ce2199c6c684ab0902050a533c8171022103c1fe807905060a946094a659b0e1a0c6c841f7997a361c40b8811081e102c10f8d8503ee2f92053c817102219c405386f494c7072408f80b514c3213c495883a94bf324407681da94bb172464b4a5b9022205c338840f08220324513866d0cbe139427684e918fa31a40a184df0936116a175ca57019e295c0738051102e20444e686670cbe104420783fd000e00fc01d803d00820bac0118b6d179e296c52e81db020632443138a5f026a04cc64b8c610bd21ecc19082a50de1297e4098811102e32841cf8603038e201c20283fd02fe218c435882f105621b44a681a10fa60eec3cb838918c129764098811102e32841cf8603038e201c333865f078229740bf886310d620bc415886d129a06843e986210f2e17a464b4a5d8782204440a8817193e0ce44098ca1073e180c40386670cbe04d464b85e90f2e47143e9830d128622764a9889c94b7204440b841100462f3c4098ca1139a205464f866d0cce197c39087230e4a321c61185470e3e296c08a851f06420b342f48c61238a04cc6d44a5b9022205c2088023179e19c432f850f0af2325c26f813518fa34ac6db84bb1b650bae3338411080a0baa52bc411081619b40954859838e04d4310885902fd11b640b88110ce2199c208840f080a12b42368047009611ac64b80c70312008c63e8a2716da2f3c03e81351a55293e4818852949b0ab43804a4b808e001a524c81710220a843784a45873e0602422c7251089290e32b883d909e24ac47e4829905220f2520c95310d9056e0ad8006947f1a5c3784939823e25c40c049219272248251ec03d004525ae4b58888935b1a0c71f4889902e204c4088889135a328251bc04d04f128d60658a269463205c4098811194222244b5c96b000d28562c287768eaf1d5c64849b7902a204c4088ca30eae324a4d6c6b1180d25ce40b8813081e101436c817704e5222640b8811111122661a188209117205c40a869491131ab43598c0282a7205c40a86710cda116c3464143902e2054347814305d2204440b8c75102631ec44486af17ee25ac4db8007111610142078275033e2054338866d0cce))))) (q (q (q (ReplayFast.packedGroup 6 0xb3463040a59022205440b8c9f0686167c4098ca1073e180c0e3814d100e19c4208840f02fa2194412884d11f6047c32b801d015228d2050c08b01ce204440b866d0822102c23680a11022205c1fe865f0116039c20881bd179e204c336866701d603a464881db014a056c643850f0bce161c35287730f6d02964088817014204040528c8702b703746a640a19022205c1fe865f0116039c20881bd179e273420281930266318405084e1190e14d457c80dd02b61e5c2c983888a6b022c0738a5689c3204440b83fd0cbe022c0738411037a2f3c0998c61020219b42058489814a11b60958af8814b204440b83fd0cbe022c0738411037a2f3c4e6866d01d603a464881db0a1e02942c340a19022205c1fe865f0116039c20881bd179e04cc0508c6082b7204c408881719420e7c30181c7029a205464f88070ce2104420787230b2e1f4c4a28949129a2094413882b109a23ec473886b0cae14d45228489033e119c63e84e509c2289c63480cb140600ac00e8be515f20d0408f40a181ce205c408866d0822102c16a81db02560282080c40507fa1aa43528388814b1dcc33e40a181d22be2045c8131022205c650839f0c06205464f8807081610140458825128a028405286ab108a1f5c611872105fd029605280a1029a205c40889cd0ce2199c207840b080a0ff413e84b1180604040ad915b048634040268007029a033c679415b8202204440b814d080a103c050827d1806199c33880a509622734123824b1b9e3614026919a8203204440b80a1011620944a2881319420e7c3018815193e201c42287d718461c8453740a58142053440b8811081e10140a180a504fa300c444805b1a250296050814d12e5028605082e9102e20444098ca1102a327c1cf808b104a2514301880701421aac3eb8723190e1c84052866d0cce211a050c0a50142022c41288e51026204440b8ca10c0605344e68815193e19c4333840f080a056c25a84b1083a108c64387230b2e14d406e8af9020200bc0038a3703b9056e05280a10116209433686670286056c23687570732151406880d51a8e05b46c1475788da022c41280a1014a056c0a18811102e05344e6866d0cce103c205840507fa33cc5bb8d13090222242a28d0d04f203442c9c04d000d0e660a68817102227343388411081e101402b805b073111b6050845701490e665138c03018e09e419ec045000d0bae429882b125e1e220adc143128a204c408881719420e7c301814d139a205464f8807081e101464387230b2e1f5c444827905d610b40ad42eb91ca219430181c7148a122c29a415b829a205c40889cd081e102c20283fd01ba2be4080802b000e289c02680571a1a12045bb412d8d5619c4333840f080a01240258279096222240a141018822102c33680cf025503e60218468814b028410c888a8143022c41288651026204440b8ca10c06071c0a68815193e19c4208840f0196289c08087210e4a308c07c8a4500aa300c0ec888b1022205c0458825014a028464340f9902e20440528c870ce2103c208814d0196289c46588131942180c3368667081603e4097854d15f21074211814300ae13a409684908203205c408808b104a0294643894510ca204c650839f0c06201c3eb86ab0202028407c412d911232d40ec802517c903e640888170822102c336812f15f2036c6118671081e05340658a2718d2222c07c81d900aa300a080c811102e19c42078411029a032c51388131942180c0e38667148a015c0cf84b5084631a440888170ce2103c208814d0196289c336840b025e32ec0138af8814b204440b8671081e10440a680cb144e25144728865102632841cf8603038e205464f88070cce1c8c2cb87d70d560294522853500ae107425a819e814b205c408866d0822102c06e80a481f3204440b8671081e10440a680cb144e19b42058cb5004e02960978af8814325d440888170ce2103c208814d0196289c0458825119621944098ca1073e180c0e386670cbe028420e84230286015c274817f19fa123409891c508ba34842f48a5c814319b433383070a99022e4098811102e32841cf81c7029a205464f88070ce219b43338411081e213449380a11846022c57c859f0686047408d801d01ba032c6438a27004a009c5f28c69014a07540ec8c0300aa24dc157841d0846050c2749204814b201c20584050259022e3368411081604ac0a68811102a205c3388411081e022c51380cb005200ac34a408b9022205440b8c9f014a32440508c230202022c1a080f917c9022e40888170142308c0528c911152071c4098811102e32841cf880702020fcc47d80f9011504b617f87210f11022e208840b0cda04bc04e8811102e273401a84eb1022205440b8c9f0b26204c6508603038e053440386710cbe022c5e78627078a195c60984e909ca067c63e846d011e11ac22384de8117205c408865f082203fc0ed83b7077e3184609808b02b103e6208840b0cda04bc00e8811102a205c64f859311f620e44098ca10c06071c4e68807005e31a42768657025a02cc3138c9700f22f3c07c815b004504060a688171022273415982af05562f946018c1322b208bc27540a59022205c454881319420e7c0e38815193e201c08080fd02062f3c0ed833907820fcc40888170142308c40a866d0822102c09780a505d6) (ReplayFast.packedGroup 6 0x10ee2378b6b16a204e458d4023882e197c20883fd037a008c048843b020e001a289ccf7002636921f5c417014a056c19c82ad08d619dc1f586710cce12c4268855688df165c5d8813518b90fae3338405082206240458817102620440a184790da211bc41286ad07d61222237c08b102620445b78b6b16a21e743568e5888d7056c19c82ad0cce10142088189102219c40ed869d0d5212c40a1846b111236fc4128e591c9217245b5446b82b6076c34e881510261d0c2028817081e24321f5cc9d026e319a19cc81310221c3c35387b6855b056c333865f0bd21aa42f381f78e22076e20b867c82b7056c33380a5082e205440988110cbe1c4c0ed87b70d4a1d042f28513000d076e8e3800682b7199c20284110312029420b881102b60c1c0ed81f718ba2d4409a8a69176107de20283070cce10440c480a5082e20440fb8b6b14d2165a0fbc405081e09cc409881108160ff409b8b6f16561e747138d21048237a20edc405081e09cc409881119ee36b46e38da50482301c600879d17dd056e40988110e1e1ee2096c42309690296207840503ee0114052830704e502960fb8047008a01e43338405082204b40c48721082e205c40a8813102219c432f83fd08d619dc3a0846f0d561b6434c84ad15f617a41c48a7b086e10e4044808d011e056c3ab81db014a34346808cf71a22088c2e28c5c814b20544098811100e19b4208840b014a04bc02a8a291456283c4ed859b1131076e4098811180e2e1c60083eb17dd02960e3808b055a20544098811100e19b4208840b003a00cc095810303b60ce427780550166301c602883f073e2df40524339902a204c4088807145228ac50783390b362082237c045008e105c33886670822103c258814308da222406580891c92344c21b8483088e38c2235c047008a199c2028411031219c423584b108da0224270446b902e204c36941f78cce1014208812d031219c420780c70a6a07dc026846d08d611bc270446d902e204c0a186d9111211b20fbc671081e10440638667080a0624408804f0ee612c40a18889104a344c0fb89ea904b36fc689816d1ae91dce40b88130d3a1b4a3abc08b102620444038b6f13d62cac0a584ef056e1abc3ab8701928a209448787008eaf204c4088b6f100e199c32f87d70fa217d43cb85e916d514d629a822f14d5165e09b81331795157e207840512e609f229ac12d102e204c2078405009e09e434d86d108d613820adc81102b62cca283c3670451138640b88110ddd056e4098811182a30442838c0c825b19c43338411081e101409680430092031c0c5815b02860ba4236c811081e10146898279073307dc4f5805b13f907de02b80591655056e0258671102e20540ad8afb0d19056e3338671095a053620b84450855022e40b88110cce1044202814d0116062c5b640a1888e00ca045c14d1022205c3388411081e102c20283fd0116039c0ad80cb219e289c57c80a10286015c65a811719e1067e36c88891a2505de207840503b245640bb827c8143204440a8817193e103c1fe84050816022c073815b219e2be43388411029a032c51380a1102632840cf81f70e461c946438c2315f631a44458027196a015430c8c0283ef19c40a680a10cce12c43558811102a205c64f840f07fa1014205808b01ce056c8678af90686167c4098ca1100e20820cfc671029a028433384ad09621aac4088815102e327c20783fd080a102c04580e702b6433c57c83430b3e10440658a27102632841cf8603038e201c336865f0e4229ec3eb8945104a23ec49387850e96161c648855d0abe344466e80a90cad056e050808b01ce204c408881719420e7c301814d139a205464f88070ce219b4333865f003a056c643853515f2167c1a183990e4207dc0cf8afb096212b4355853d0fae251441289270f0a1d2c2c38c910aba158421c8e3c83ef0e640e388131022205c6508603073e00740ad8c8708da07dc0bf814d081e101402d8c0309c20c1c13e44e1829a11f41cc830712e50e660e388131022205c6508603073e00740ad8c8708da07dc0bf866d0cce151c06b84e10732050a270c811102e00740ad8c870cda199c2cb854c83ef204440b801d02b6321c0a6866d0cce07dc390854d09c2067c2cbc423126631a2270c811102e00740ad8c870cda199c0fb87210a8e035c0a6847d09c2165c1ccc2e90731165e23e82e91a25138640888171026328400e815b190e11b433686670e4210142a380d70142053420786ab0f862224244839904f2348435383810bc21eea0fbc865104a249c40888170a6a2be440a8c9f0b3e0d0c0fb44899b6e121c67b4101838e0402236c0a10116039c40b88110cda199c32f841108160ff409881bd179e04cc09a8c61192e17a43d9848882b7028404580e71026204440b8ca1073e180c40a8c9f100e19b4333865f0822102c1fe87230b2e056c09881bd179e04d464b85e90bca1e5c28287d31292209c473853101ba11b20adc811102a205c64f88131942022c073839f0c0619b4208840b08da165c0e3834301ba040608f897102f9028605080d30142012c40b8811139a001a052c339077e0fca050c08b01ce053440b88131022197c20883fd037a2f3c0508c97026a188467b853515f203a40ed80a501b6308c0808dc70d4a0b343dd41019026204440b8ca10f3a)) (q (ReplayFast.packedGroup 6 0x204440a8ca3082219b420581fb1af2115c0978afd068232243938c25059e033c5338c3f1a8e03a45e9448d90262044208866d0cce102c20281fb08ae04bc57e8341191203745b7818703150d06011866d0cce035c2a3422f852a08f2034c817102a46b2017c069005e07ec22684450046204c40884110cda199c205840505fe04bc246854d184a2bf46bc80e1191102761a081fc80d300bc4098811102a205c2088671081e01a45158a71019101a60178069089a01a404e80a7843200d2034c02f0046204c40889cf0cda199c32f806900a2029c635822f1af225d42228d570a9a358464485271ade035c38f80070a3a00f402091c50bd10ad638b919e845f204c4088051014e31ac208840b0cda04bc57e802f0046199c0c38b6f01ba3224222854c814f20444098411081619b40978afd00462054651808b004e139c67184e3197501a640888130822102c336812f15fa07540118667080a062c15a8b6f01ba036c6448c250a9a01a402a8c0703b21d72034c41d1026204440a8ca30116102c1fe8cb509ce00946358be708464694052402f8046204c40889cf082219c43368667081e102c202802f019228ac034812f03162bf45b782b501ba32240fd81270a8e31ec06b8057000e029405382e9045e093a15accf11976027c6924069902620444e784110cbe0ff403482b517a5144624d83eb808201c2034c8131022061c5b780510ce2103c208802f019228ac40a8ca3011619b432f840b025e2bf41f5841d09ce31ac288802517ce01a46928d6500f601f460a8c7f0d06137c3758d57145e25d48d94511805e20444098671081e10440648a2b030e2dbc1f5866d011620546518051081604bc57e841d09ce31ac40b8cbb00d21a3a273c59f09de0adc0e58027016a10fc42088b311790fae40888130822102c336812f15fa008c338866708b615346358c89004e037465d42b5838229e40df4187902620444e784110cce10148db818680d3008c4098811081610145b780dd01b63224612842305fe076403b402f9026204440a8ca303f60fac0fd82b508ae01a440888130a22244c48a892d102a328c40384e717ce00bc10c8afd0b3e12343c445118116201c37f44e783ea1d72118c0dd0bfa24e2034c01d0046204c40888151946022c20886710cda199c20786510c9a13bc2738a2b18f6031c016802b00d601a40288be715fa301c5b78341073624e406e8230856b022c4098811056a0adc5f3802d1455138e0118813102219b4333841d0a5a08c2246c0231026204440a8ca30cda199c205840505fe1534237cc250e4e3222235c4df054a1bd2175c7190eed08c62a68c8882ef245c0a7c903107d018e15b84ef0161008e3908813102220546518817100e10443338405004607ec0a7818b16de05dc57e83430b3e1e24494892b107624440318a030d1d018e0e3801d0116204c4088807081e10145158031056e13bc42a821900c602d20bbc9510045053e01188131022053c4a88afc829f0144011801d0e42204c40888151946022c40381c90686167c3c48929125620ec0a7887f1455053e40a802303f6205c016868e80c70154355827d180d008e3908813102220546518807082219c4336840b025e2bf40fd823101ce0bac031845b004620444098afd139e10443368667080a29e40c38b6f01ba32242a280d10af2001c51e810e80c7204c408881519461044205866d025e2bf42cf83430e42201c3c4892f1206214c0e4823101ce04740fd8929125623f44938947119619c4333840f080a107453d8063084631ec235818b01962dbc515814f004a015c6128be702ee0292235c08b09ce204c40889cf100e1044333865f080a014453c818716de180432b848d08ba179464e85bb0b7e36ea031c8131022273c40387210822102c336812f15fa2054651823101ce0bac3338405191210b406e8b6f030e062c0318468846307ec4098811102a328c3908411081619b40978afd0686201c2cf8789125224ac47e81c9139e022c33384050462008c222846b086631fc27187130e8215142878511193a001c30e803d0cae061c2fb8b6e88d708c40fd844500462044409866d139e2054333865f0e261d0433e854501ae001c28f8041007a1a7c2f4423183f6204c408881519461c84208840b0cda04bc57e8343100e167c3c48929125624444e7808b102e19c432f83fd08b629ec2c283070e261d0c3a0842318f6139c2358231187e0cbc167868f03d2305452686ab12d511ae40a88110eed0fae1a0834317ce00bc57e42b18c06291415887d6833f15e408740a5902e204c0cf81428047105c05283b500450ce620b8447085108c64098811136e08c464942eb83920d0c2cf82eb023505f6301839f0fae05f4158c94d055b240c43542498e1a19f2118c0ed1b3d056e389867c8047105c20283fd00460ab41c483070e26199c202841103121c84045881710262044403815b04621b640a184e7111220946898de516de2cac12485ff05621c043eb42ad882e19c4333870f055a19f4352869909610ab63cb8721055a0c1c2af42ad8116050c2738667080a10440c488171026204440386d9111220945b78b2b0bfe1f3c1588700846319c4333815b0ee6382c258415b846219f2011c667080a10440c480a51022056c19c82ad08d619dc11d823d004610ec289825f07d5) (q (ReplayFast.packedGroup 6 0x231446489211a36237c41187610a1a089c3f485b504fe1ada495c32103e524a638e80cf06420b8a491c03d1c19246e20a85d6922b1a7c20b85d6922724044ad491185f2243638e83851217034c17049099a2e23da482c41714f1240e38e80cf05c523de2e2850c90b3468c23244eb8dfa25b447d42238442088a0e3c3a909d503c60e380f08373071c0dc470189da1c0202dc1c900b50ac60e382b0908f17dc42c414988360522118c599046105f60e3817c8ea317e442347338b321cca045c75101151236405848c908b203442248bb838e2912459c34d1bdd1e2640687888f0f20343c3417f838e05fa0c0c1c703011fbe40487ee8fe320243f847ed90121fb2056c1cb015902be0e580ae8f0b20343c247d190161f4205ac1cb016902c60e580b08df7203c37d411f8392047a08dc1c9023504660e48118823b072408e47d390161f4a3ebc80b0fad1f3e40587ce8fab202c3ea46fd901e1bf2451c8b31145224e4598892914b240c45d4871920621c2430c8a510c1217e47b885e91ab245446a48cd922a233244bc915112d223e48a888e91db24ac47648b9925622e2479c94711e523c64a988f090bb242c42e48ff9246242247ec9351235195e482865691f723fc32b48f991fa195a473c8fb0cad22be47c865687e722bc1f948ad915a0fca0e2c415233106860e281a0834707140d140b3839602ca0d2c1c5034916fe31885be8abf204c2af46d983a61b62273c41b09cd00be0e8802e80c7072c0314855901e2152472c41516e1049e2d4812682b307340ac4151869a0542465c4f915f5032e0e980ca818b074c06240c983a60322214c4150851031e0e980c68313073c0c44477883211da0e0c1cd038106f60e681bc885b1054216451b8836146a28bc41b0a2d109620a84248873105c21c4437882e10da28ec41b0a39147e20d851e88eb106423a447b883211ea097c1d1025d04ae0e8812a88f3106423c48c78d3646aa3f3c8130fcd1e5640a8794837707340dd41bf839a06fa402c81110091f9640987e48fc7204c3f147e190261f823efc8130fbd222e01f888a905b1054416446f83a211ba297c3af0a5d155e0268556917b17e47074875925621d2458c6f9096e1bca40dc3f30cae206c45848a7914e0fca454c3f3116622c244dc4db1a1d1eee01d80b700e51ade34f87bb0f821adc37c86f08ebb010c3ae4153873a054a44ac953112922663bc832d142908be022822e86071e9c18188c691171a74131823a91131a0c7224887808a026a43fccc7001233f2435ccd5001234222fcc6711022205c35186ef0cbe1bc414e84df083217e44354873803637ca435c815102219b432f886b0e3246543bc486b945e21ac436ce050d06390a435c6810cfe37d2432c90b1279211e4238e2490a710141fe91c50711211e70b85591c1d0c2e6fa830b1b21210642088731b7521062e385c31b6d20fe333865f0bd203542f144e3902e204c0458c950f36315a011c8131022138c0118c550f32314a41ec5c908c9138e409881109c63142417c82b107a390a415c82f10551d4640b8815191e1d44618483d9c7a15746c8482f8ab215846ca482b9c9e156c6cf48278f4e347c28648259b0e156c6fe4807910e1e9c45289408f731e6c3cc91bc8ebb069c04d44e399161e6c64640238f3e1e74011441199fa091c6ff422388ba199c20284110312138c33884b1102e204c32f83fd071217a441382230f7212245028b41188a25a4623448988ba12242e4875c8f73205c40987b88447209c338845d0cce12c44098223104a303c3cd8806904f1174333865f0bd2204c41384890eba17243b9482788ba199c32f85e90ce212c44108806904b117424483670eb920865f5879f17e1201e22e86670cbe17a433884b11a42371c72c9197048e2fac09c8b828f73315c5a48c5b12d22822244c4891b7d1dce5f6879b17fd1d7669084871cb11d5e03e807f17191cce0e380dd067e047a380c027055e015453146ff8e6619f236cc2c3018d194631c85828b7f13c444d459b89f2181c33a4597901e1bfa2afc73f0c1e1f8a29ac81306a21cec3ca418b839e062a289c2c304f113ae20982f104e5139e38c80d70a3d12361cf87d488df040c1a4802e8717196432e84b08683168c31b84f30ce90ba634b86f6830f072c02b8601030102960e3839b00aa060202dc3430b3e195c41e811a805f169c09540239022204c011802f00b60114052405b80b6008e4098811005e00ec4e7818716de008c003405b8cce19c41a0805b095a00bc0238813102202964e7800707162dbc011c3410046204c40889cf0cda199c2a68c89014a03742758afc814b204c40880230cda0d04333854d191235e46b0852701ae35ba02dc8131022103c2028c7b05d209e460380a500b60e2c5b74341805e01e440988110116205c40a8807082219c43368667081e102c2028069068200ec0218045008e06245b781c7091a032c51582b709de138c3558855122e240c41f80b300c6015c63d846f025e2bf401380dd18d6049c64444e38ce2199c207840504f212c4236448d88ae1a32237c02f068200ec67880231af2204c408866700861014208818916de01140348815194619c4336840f0816032c0978cbb14562bf4012802700ae01545f38c6b18f6301c093915908dd0d064098811139e001c24680231026) (ReplayFast.packedGroup 6 0x18142f44adb87b206fa21ac5a90b4210d256cc71b0bc2035428e4ad78136025456ac2bd01952b4e06782e095a320746af4acf84020c440f842ef88360bba0cec41b03392b361d482b9082528d63df87b70c1228d2565cdbb1b72104a564c70f0e7e1ef23edc67f0fb52b06293872e8fb71a043ed48c38cd219cc0e781d3095601c23edc8430fb62b0245bc48709023cb23edc1030d3e1aac22e8221152a2ad453f820512ea0a7c0f881df03ba0d141d4824f082619a433981cf03a612ac038871d000619f2210c421116e230c23084b70fb6343a563c5271fd12b060818aab10862a5455a49eb8e3a0bd44f54abf8b5a04aa55ec21903bd2aee8f18788957313d421b45538aa61fc255bc2f905bd2ad6559910885f70bec0ef4ab380323f8236cc4fd0db12ac675f800b1fc12abe886843d80323f92210c421087a10e43edc54f0fb52ab610c844d0d212aae10281ee94ef29dc4644aa981ae0b8a553d0c9154700647e74a9d953a003c550c00b1f992a7675780191cf92a262658a7294fb083c01b4a69803629f251ac3ad0fcd28be3728694820712fc081494186961e5245ac71b0cf915b62658449086d11be06b82e0820722d4081856d02062504866867f21b228bc51a8439041e07c42378036945f113451a49418206377c6f0867f128243622b6c74b14d22a7433f8aa10e42006c0068a2f1dae10e4543856d15112a76534867f153a2a8600d915e953b1a7c20b85d7003645ca534c67f14d22a6e00b900e94d3090c52b844500d210dc25b84cb09b22a6c5348460953711f42144a699192208c0068227028a10a413f85a10c1a07bc33a820f19b525064a08a56916b1a0445a4a35801e3ad245aca35116a29a251ac68114692a662228428946b22d45338103216637246e58445028a10dc29c85370996386a45ac01b020622d44a384bf8e36106c25f49478cfe1a0488c48b5916a040c51a89469527035c28e4a358e361a7c0ed4a2f888a113476b49478d0244346fd8dfd1283111421b8637099629aa45ac4390d0228d235bc71b0a3d176610681ee8207040c2ec89470d6e19fc00c8fcf082e00643ed85270ea63f5a3edc50911ba236446188b508c21f6c21047b39a2e14323a9c69f0bad1ade08188430f66210c0818a2f0bb2251c48490750d3e1d2c20b85d721a21d4c79082470d6e12dc21b844d0d73002475746b78d3e1ae446e850908c23d0c45f88c906b2346c41186bd044e1c8c13f89410d6d251e421810309022a543d9c67f21911ebe0c1815e8ea714147e6890500162a1c75745d9953215644218103145e1d4c4a285d90b8a2a4c23188c9104608ac3afc27f12551766864801520ee033453f90c91bae3754791803d0bb2118c2da800f1d62083c0f781f1053e0c5c20989b70306059a2ecd0771e4600f40668a7f1bae375486486ab08ba2324411800f1d62083c0f781f104fe0a7c18b8227082626dc11f818300ea48740b380c30bb212aa3a9ca2f153215742a78843020610e4226875f0eb21d4c4a385c5151624a419087b30f5e30e23a9c54f1a1e12dc23088c9104610e422684f30aba1d4c54e8947153641d454fc00f1d352a76355845d0442014412384af044e09fc0f782090d1609dc5f94a9b887211344828f21001e397a54cc103108615642408a97a1922a5634f8a8a95270d644944a9188ca1cb42854a8f8d3e246a081c8430cfe040c5414a7f852225ae10481ee820728bc4218a7f0e9625ac121801b001a004c08184170a0a1a7c35c85d711ba14245438a8e92d728bc4218a7f12d52a3e76d852b1d052a360b081cf030a19d2545c4170b792a26107844d03de07c421b86e5062e1e5434a496b8902121c12185050e960034081896b150f083c2268437087200dc26c85a70b0d25ae006801709023a0a081ca8712d6083c22681f1020600da4b5c4171cc629e474f88f711ba24a4440896a950f105c6878439096e11347318a791d3e24d62e28934950b1cb42324a7f8ab229fc541c01b150129fe00d8a7e9503005c7ff4a7f8a9e10e42268a7d802e00347414a7b88ae051253bc823044d29d61a1881a94e7110421b4a71888a10da517c681145d29be43883f294b71c7435d48a190e2228252bc445087128be5178a5b14ae29a633f90ae94af29bc53482430d3e295a534ca6914df19fc51b4a6988ae19fc0068ebe946b11342228a3494b728bc52d8dcb1b9229a421b8439099613645338a6b828a10a42d0860d0ce929a62228a67a15a299600c8fc894bb16943ca4a5b949a090c34f844514af0514214852108fa142435c88dc949b006c522c0171fbd28be2ac8a2f147b42bc00b8fe0946f006c8844a2f8a9e10e42268445145e28d600d800d1d7928be755800f215928a61418226944f46bc8d18a158b8a118c285847d0a4210b2507c7c10d7927f60d3809293d70dcc17049db92da165a4dbc375136d273627e80c8936f0dfc209497389de47524b8c7a90cf925ae1ac8228924f249c40e87d292d30a444a9c1ff03dd2546252842c928f3a54007903a928b15642ae903c92830c040f9493d91ee11942a784b71a1d24de2e28437087212dc2a7893588ca1cb447b4933890224262e2890892430a840f748b189b610da35cc881118623fc11384610d7209fc45848c184fe089a3edc43d096e10da3b0c70f0fb61ef235bc8c1117e)))) (q (q (ReplayFast.packedGroup 6 0x25d4183810902a600b43e186811c0500b6338866710d6008c03484ab16e212040a18815102600b20a9c02300d21a046f94109860e25d404786710cce21ac01180690956205c40a868d089a1a3c3cb8b71102619b432f81091c6a38cc15a87c30bc6150c71785c318e2325464c8c850d621c9c5ff8151183d04265b8808f060e120400786710cce21ac01180690956205c40a868d089a1e5c5b888130cbe339c67182b50f86178c66e85c318e1023e435802300d238c440b88150d1a11340078cde811b119425b8b7b1a1d022e49d888104521acc3d2402d8e9a31da011c08f011a022c01185f916e2199c32f802d10a617a4084827f0d06054a0f4c3670455054e43588131c7e22f47228db306ce172462d822b09c622143568b288213205c4088109096e1bd2084c02310d6054c08489ac82a7008c045888882132dc4011808b011e0234016886d0cce197c2f485f910a6204c3418db306ce172462d84e30d5e1ab47a1408f8046078c2fc8817102219c432f840f07fa11aa046c02303c6205c40a840f08161a3c3468683043e375c22b801b147d022e0118b71102e2044046808b045a1a7c378827f096e078c4358817102a103c205868f0d1a1a0c10f8e3f117a375c22b82431c56120453b408d8ce2197c26f822c8117008c8e2802d8086205c40a86710cda1a3c346821908b610541da40238bf22dc440b88110ce2197c207840b080a0ff40f484b709be008c34f8a490de2207c13f88c70cf60422011c0231c120e744ba8ceb001a37aa011c08b0046205c40a868d0d1e19c432f81e909be17e4435840f080a1e5c046897502a600b413a8415038a05ec43586710cce12c43cb8b711026197c20283fd071217a40c4846d104212243b9408d8116205c40a868d0d1e19c432f81e909be17e45b8886b0cda103c205840507fa207c2708219005a116c20a81c5000e09e4046808f0086088a045c815102e1a3c207840b080a0ff404587b882132dc44358dff0d3e19f438a87db1c09022e338865f03d2137c207840b080a0ff41ce897514921a7c0458ceb001a37a2045c5f90ce2197c0f484df14921a7c1e1883f0cee033c06b866d0cbe161444c874e804719c432f81e909be17e4208808b12ea292415086770d3e07cc5c3883f07860c2c1ca80d102120cb43a88022872b17e445e83c3107e035c336865f0b0a22644158022861717e4338865f09be292434f83c3107e2e1c15081f310d60e5418588eb01ae2db43a7c82f00450c2e41f8005102a204453c80d102120cb44208bcf00460c2c62e874f18b1022e0458411902e2054346868f0ce2197c0f484df0bf221ac336840f081610141fe8825103e1044270803b04320182412c5f910d625d40a981c50729022e06b80cf1bea19b432f8585104a022a0f4c1e9102a205c34783fd0816101420787b989c20864663800b1309138640b88150d1a1a3c207840b1b96087c22b887283d3205c40a868f0bf220441ce89750dea138434f827f054207a433b87790f722fa445e47b990d61ee41858a03048619fc71f4a038cfe375a3dcc5f9080a103c435827516e21ee45018cb7097633523dcc86b102e204c4088a7717f22ff45fd86ad0f71280e5b8800d1bae12ec697486d8d0622f2185c86b17c9022e501886d0cfe102c1fe8a03065e022c43588131c7e0c2c3578c3296e32dc41ce8cd912ea00346ee4b71902e20545b8868d00d21134716800f19b1303e3538af29407205440882ea805b19c4336802d1406071422d4c0798b604cc5b44835809220d2602c5c906ce46f2601c32102191ee63dc8e5897ef17142854bf3a3c623e25f7cf4108c52fa633f8e2491332054408866d0cbe22625f3c67f1bcd2f9672a82431bcd2f8e13f809a97c3011c04d4bdf831e05048fc80f697bb2cf42fc4bd9974e2e5c0768a4697af1e645d84bd5809a08ea5e7c22110d62e1c1b38dbf048636925dcc04d04792ece020849b08ed2e763e6881a971709740ee4b8790d6103c205840507fa39646f482431c4d2e0e3a587ee96fb1c542c34395872a2df46e7824719f52df6121824b1a012dee2a7850c918f204c40888c696eb46ec23048c78f6a1edc2da8359237921fe10181dc90d7205c40a8813081e101446380690d1a17e422b86970da61b44253827312ea21ac341887e918f205c40a86710cda1a3c34688c702a6116c10c8a3f0036372c3418dd6947f054c71586831be5231e40a8817118e28fc4ba868d089a2dd45bbcdd3001a33425bac815102e28fc4ba868d089a006c0078cc2918f231c40b88130ce2199c34e86d30da2098c2564b719c721a0c6fc4a7794ee118251fca3f102e204420783fd054a1a5c26d86ee96db19b432f80d7019e161a1e1c40507fa0f0a5adc6970cf92b9657286fc96a3205c408840f07fa0a9426b86ee918f231c34d8b3c810b063c0424b3d902e204426886ee900f201c1154b3390ca220a595c0d70a3d041608281bc9653468c2314b1b903a239a57dc85502ee018a42cc85911092be62e1850c95e701241c3823c95e30e0411e4aef883a006c54e4ae98b861eca572c96d12b12b8e34c85d6918f231c34d85f9102e205440986710cda103c202868d0da61b44347845b093e08641394a3f902e204451f4adf8d3611da0e5c1cb11f623e4414884f01660fb408f40c5818e0314163803695bb) (ReplayFast.packedGroup 6 0xf240e88ac303a6282440481c3198e22a44ae91dd19a2315c3a68c590d0a3104276859d103533460e188a91232074c5308a08998f07345d4862d03a22b0c0e98a091012070c19f834317b631643438c5709de1a2c2cb8c41122e16744804cc3816620a44564a6f81d20cdc53781a4997b07340e7879f0f360ff265dc1cd039e1e641e1c3c3175d2dce0e981cf0806103413a827d007e01c2243cdb519ea121c6de42dd86461c6434f82dd196a0b7a16ec71906461fd43bc835103e20c8c38c87f50ef21a7c65b837b05ba231c34382090cfa1bbc1da8b730832105c33984de996f0c8c38c82e3196b001433e42dd86e630941d682dc995b0ae413e47618c0e1d8264fc60b084d324e6498fd70a524342649c5270a563f32648c44d126d323e069837105c132361a785ad025d1246009801b0921322e3a98804991318ec0de45418586032a29fc53f0a82102a643c49908f13216351829d047931fe21c84f31a1d31f638a86990f7d31ee60e85c721e931e623c84f108f531de34c870f0fb21ef263ac247090e2fba41fc26f183e129c36a883f0dad31c6320880498df0be4389874688e7034c170834505c511c6238846708e62e0218bc3cb03c20c5c0ef4c6b8a6e0512634c5290a153186350847a98bb142c62acd1f0f4922863a7863108f10db61dd836d1142068a579c6a7053a2bca629c4450d2107ae06981ea9893074c0e78070988f0be40ef4c458cfe363a61fc7c311c130f633786690a8e109261dc1d3039a0252269c1d3039a134c04a419f839a0744068819e9873369c61ac6831b61043e0e681d1007a043c6c04c33909e297a618c39f0fa530be38982de83eb074c0e881f5004a00e46594c2d8ef230ae36d868c984b1c741b987b698470d341a281f0983f09bc0f041538c0a18bc0a94c1d8b8e143260bc3710769062e0af860b03153056226843684f73d940c78fb484ef09dc200827a982700dc01885a30a02102a608c2bb057e1a3a530c2b709de165a2c6c3430b3e047453080b28b13163432d8588981b106c20b84190c6e137c33585829817105c20c84f309bd300e1a1878497ff19040e041bf81ae1c7c60182e31c460f3c0df857517fd300e38f80d707aa042c0df8bff8c6a147a5fec5c70a152fee33b826d83e607c416f82e3079a0aec1a682f7076909ae2d485a10871099e136826707690996132826b07691d4668786f30dea1a7c3a84bf98d4a376a5f4c6a109ae11da193c32703e521fe2ad85088407080c55581df10fe2f9e0f883d3068a008a5f2c34903e12f7621b8d0f0b46161a580c3dd0c8206fa336c25d047208ec3368b0097ab097412f84b4979f1aa41e983cb17712e1e19887bf0e1e1f9a5c2c04d0d522b340f081dd04760e84594442b87a220121a0c3410c6e10ac2d0840a970310b423c84290b5218c430284f308152dee21b8d0f08d718bc2354b778c762b6a580c25d1716294458081e096e3170c5484b6d809208ea5a8cb1b0fa52c7e11d823903ba078456683a1163d2c061d08b00967b1a8c11c4b298d52226411c8b1f879a2c0615d83b495c318540c54adf8c22062a566c1e1069a0772546c21503b929ae10a81de94a309745c5834d03c129262d0858a947f18ec0df486190c22322463c2a103e512ce0ee83a903bd12be2598665095d0a562e18974845f011414a86a3118e08ba501c5591269275611e83a3047126de10781ee935b1a8c37b446b8b4611aa4bac4650e5a14324b7c607095922ce0f788b3047923ae24b84430815231e0f788b384720f2c18bc3470581042e1ea810b0c7607020acc6a3052e22f445983cf02b2070411c81f303de0c5c16048b38d460a5c45e882b047a0f5445948bd8c7e190437b48b3809206fa44cc6a917a90b0616083a3076921ce0e981d110e522260e681d1180521ce101803090db074c0e68295012521ae0e981cd0125214e0e981cd03a22b844ea807d14a1210638f851a907f0eb4364855f085920be36986d5075a184c3f1482b852e07ca412c63b0375208631b840a903f1c7417048178e3a0b7a40ac03b016e1eec0388813875e109a408c9410ece38423dcc76d12811dce301881d23ae04ec3ea817f06ce09423a8c63907ae1dd4402474f89322b7a39ac5b302551c9e3f2869f0d63175c3f346758e6a0eb433e869f0fc919c625384288cdb00fc11c83cd0475199e381865f07b61bba32fc7030de517e6303860d0a39166e38186d489c7083418c81f08047008c56644e1804629aa244c023151911b601189b688d7008c2cd434180460d020e3c023038d104e0118d6a8823008c459440f80462c7a205c0230ce90ed60118412873b0eac069842683f71a9420c85bc80470ed438c8817004619dc0fd88110de22d444ba8b3d073a2f9c6eb439d876a19dc40b88110de2008c59e871903f62d441ce800d19aa19fc673440580d600d21fecc0717910f0e09a8b4e876b008c1cac41910610c2e6058c0d0f323022111c49b105907ee01186a917b901a631683c912dd00b61e487f08047088c03481fb005a38dc011844d001e33aa183d1fd0fe10ad65ab8bb70266310a116cb01170a04dc5c04223952a008a0a9c50f0bc9050e03e807b14ed042605b8032811f1a9c1c3823a80d301a4011402d902a205c3468023089a00b40348b77005a205440b868d00461134577402d811e)) (q (ReplayFast.packedGroup 6 0x2f0c5da8bc710ee23b421d87ed16d222a415982b716fe1a245e24b69839a0cfc3458b7e8fdb19bc20481cd12ba253c3f7874b0f2a1c8439c87ec91db19bc330840907f61da446bcc8b0f2921de0e68991039e0edc1de8b990f0f1dc421d4369839a03b409981d313de26441c88a53015e10240e181cf08060da45bf802505660cfc46b843b16d22f1440784ef0f0e0edc5cc8771178e21dc53180b501b620ec5c991e310ea1e2404e8721111921de19f82b3004a07340e78403081a014402a816d045a047c13e885103aa21dc04e4787867e0acc01283f30f0e053c4764b6983a607344f781c30dc21b8c5dd8099171a13943ab83b91952330a46bca53067e074c0e6813313de0acc0128391038620241de878711520fcc0b6895d029e02d432387f086d30734076813303a627bc4c88a53015e070c0e784030cd2235c1b483e3066e0d0c19d8b99178e2e4c3438bc509de1dc421d86290e961db45e186250fde256c4808bf3168f1cec3f34629839a04cc0e989ef072219bc29a894117e62f2439087d30c52252a3b8c66f0cc20fec3b58c8b12810da60768133039a26440e7836907720edc1de8b8d173210ec5a386e90ee219841fd880516cf1c743de4771839a26443b8867c968f100c33487e51263130c3f349138d4e1ef2314c96d14c10da6076813311ae074c0e689ef015e070c0e784030cd20da415582b7171a2f1436f86890dca1b8c5da8bbb08762e1c27686290fca1fc45f9891286d303b409988d703a607344f7839114a6070c52f83f3109e053c4928bb506d21a2c5e347ed8fa62f221b4c0ed026607343f68b9314a6074c4f781c311ae0e4452f884f07e6053c4928bb50d122f1445386491152253c201866906d21f9c39f892d17811fb60e180ed0266235c1c88a5f109e294c06d87ed023d24b606e801f023d0da60768391026602bc0e681cf080610345f98bc9091a1f4c39286af172608b40ec827504420da2492c02709da23be08f88ed82da02d246bc1cd101e20345e28687178d1fb607681cd0266294c0e9801f13dd1e1e01282b31866047a076c1cf01da1e1c5b447cb8e9a1fba3c3c1cf0cd2100c3f287e713061d4a261c66107f61eac1248c8a81db07340e78b130776074c4f38a530f820e4c0768b670686167c3c3833109860aac15b8b310dc62d92261c7c106620d0c40581cf03a6279c0e68b13038622a445388d71232225466391d516ca1b843718b5d166218ac03e84c30d060a223c3c1cf039a02bc33083fb1cae1e1c402843b039a073c589862d1016074c4f381c30fda2d9415b84ef1152206c49887cb0f111fb60e681cf162618b440581d313ce070c3f8895712b625748f188a90f120aac3e58b3112021b942728b5c8f0f202c0e781d313ce02bc0e681c30e961e1c492893123fa22a415582b716622d9437187ed0875159606b82e30eea139a076c7c114a603b419885648f931cf45b04565815e073c0e989e70aca33a4013802516a61a2c590456583a607440e5868b0061072e0e981d1006503be01c802519d103b63e0866f0cc210241fd80ed100a1e5434f870f0f7903b60e681cf1626294c05781d10ed61da459d811301d21fd46d040af8cc207340e783fb03a21e5c057880503961d8c3b58769022615943e4836714a603b4099898316c62cec07788ec81db07340e8811313222e645e180ed11db234c6c447c9839a0744089866908061e5c3f28ba918b6314461380ef1b2e1f0c3c58d9a8acb1e5c33083fb100a1d2c33484030fca07340e181d10b72171c2e0830b0f8e0f0c40587c9026a24b45ec8ba70b2a23e447685648f93202c0e681d10226074c0e181cf160e278c59c8b4701d20cdc1e085950aca365c47791c90f92163c45388af01560472185c1cd039e33420e5c0af0cd2100c3cb87e5039a073c0e5830b19a304e409b879d16310c2e3cb866107f620143a581d3039e28cc185892d026a278c27784e516961b845a1430b86161f1a596c1d3039a27b415b8baa946707340e78bad026a2d321e1c1cd039e0f0a496c1d3039a27b427784e517561b845d147c7839a073c0e88a33026a291a185c5c10b72070c185478580c605b408d430f83a6070c0e781d116922da45b389e714762d941af836510160d0c2cf82b709de22a449889190f0a1f0c37e41cb8f2e19841fd80af100a1d2c33484030fca07340e781cb06be0d943e3830f0c4f2d9c0998bc6861f294c3a581d30386073c40683430b3e1e1c492892d126222744b688a919a20c2c66a81330c56189c0c989e716ba2d8c18782ab0dda1dd45964cd583a607344f78a6105562f143718b8c99a3074c0e68cc7026627bc53084e5178a1b845dd4cc783a6073c4f38a6109ca2d943708b5c8f8f0d9c33484030f2e1f940e681cf17e6260c5b487c50f8e394470c86a304912fce09986031791294e0e681cf03a2294c0998a3a861720341a1859f17e61e1a0e5c1d3039a070c0e781d11752282462d8b491586316440586030686167c3c3892d125e25b45308c570dc2312c31584e5120102be33484030f2e1f940e981cd0386073c0e8843b101232f465d8ba91412316c5a48ac30c5a180c66382b705660aac62b8bdb06161a1c34486e518b23104625859f004e13b403e88fb039620a40b680ae998f073c5a4866908061e5c3f28c5b0c060e7c0e68ba90c5a) (q (ReplayFast.packedGroup 6 0x1534587409d8e4207340e7897d02e22c640e989dd03a228b420484030d0a1a2458b8aff0e4a0094159809d111a2c12096c1cd03a2073c516859d0b3e2c243428b1681df03b40e68069027204dc0e7897d02e22c641c9880b03a627740e88a2d015e070c32384e509da2c3458486e10dca1a1421d8b03162e0ef415583430aa503b603480af03a607340e181cf080619a43e380ed13122c1c4f6887501de28cc1a1812d0c8e13bc2728bab17461b84372872708762e241e183c705560e7c2a9412d80d21f1c0778a330b3e0d0c43a81cd039e03b458385f703a627b405781c3025a10ec30f89010cae256c0cd858f02de1fc41f289250d5e2e7c012868916f104b643a80690f8e03bc519859f039a073c0768b070bee070c35686570b1e066c480892f0686074c4f6898902ea2e8c2cb86e302e22e243c483c3055601fc391892501622e940968b9e8b2f0734076887500d21f1c0778a330b3e073c58385f703861ab4480891717562cb42cb46af8b1e066c47743c18fea19bc33084030cd2160c2c5871b01a21ef41e0851c8d5b03b40e680690c3a2e8c0bac6e102df03b459681cd175601a43e380ef1466167c1a181cf160e17dc0e989ed131202bc0b88a610786245c487839f029e20740ba848d0e421c8c39286ad0d5e2e945c88ba10e5208b2077c875039a03b44c48069039e1be40b780ef0c36187c5d388ed087521d60e680ed131202bc0e784030cd220244058cb1087624c45d7416f839a03b403487c70b3216745d28b9f025a1a1459681cd17561be40e989ed0d162de401280b5029e05ba096c1cd03a627b40e78b070ce619a40288057025a2e8237cc1cd03a627b41cbc4ef09da2eac3428b9e81df01a40e681cf01da2c1c2fb81d313da1f1c0e1890111ce195c4a6887923ae066c2c780ef17561a1c3428b79173e0acc19f892481df01a40e681cf01da2c1c2fb81d313da1f1c05784030ce619a437c82b701de1c843f383c3091a1ab43578ba1045a0e5c5d2872917220cec518892500a204b45cf4729839a074c4f6840908061ca402880b5004a0bfc0ec8b788e53100c3398669081a09f425a81d908461a421cbc1cd03a627b40e78b070806103406e872911762e44028827d03aa07645bc8025067e07f2077c1cd03a627b40e78b07080619a46188baf0fce1ce439d8ba517220cec49640ed83a6073c034813513c603bc5a584ef056e07341cb843b01da188405787cd8fe2276c4ac4785880619a434f8b8681df07340e783970876202407681d300d204d44f1897f0c421f1c05781d102e21fc41e1833112ae256c4ae85f51cae478c3c28a330d0e1a140778b1c8f0b074c0e789e303860d0c2cf878912021f3427288a916860aac3728b2e872f03b40e981cf00d204d44f1897f0c4202bc3378409039a070c1cb8b4b0dc61b8436d8171165e2d0c04c878507860aac03d84e51a76350c40587f50ea635043ca8d3d14661e043c18b9c872f073c034813512fe1f1c057866f0cc210240e683fb03a20e5c519877111da2ce408980e91b421fd446b439783a6073c09a89e309de0adc40786210f8e070c2cf8397039e100c33485f5169e1f943d58785839e25fc20186690bea17c45a78b4507831bfc3f34397920205be48b859681db074c0e78069026a278c4bf87c7039a0f941e4819503220f141e0843b165e2ce43718771169628cc277801f0b1901a60e681cf01da2ea40b78c5700d206661e483c508761b8c6044069839e03b45a481cd175226bc0b78c5702e2301c1cf860303a22b0c0348c590b3e0d0c43a81d3141202bc0e18199087618b43f8895b12ba240445484e505560da662586e5181106660e98a09039a2ea40e186e30dc2302462582ab0c56139440d402d8c5a00b20bac9270f1105c620186690e4d05be0e880ed158601a462c859f068621d44d781cf1692074c50481cd1752070c2018669081a0adc277805b180e1f943f3870f02e2018c1cb839b02de05cc60c8bed14c600945ed81d90fe609d20b8c9af039a2ea40e783c9098610ea031c19909de0adc40d83f302e205d40a78a4f00c6063c08d4199856e066202dc2b70b3e0d0c1cf805b033306640cb819307e6053c527878480b70e7c30184ef056e167c1a1881b0cae06540c8819b00c605b402d406990ea03b44d781d11586073c5a481d3141207345d480af0cde10240e184030cd22d1c1b4833f066e0cec5ed8c2718321a1c3b88c57087613bc3168b510fce1e543458c070e963104301859d00d12d460e88ac3039e2d240e68ba903861c8439e873b189e301c2fe859916a121d607689af039a2ea405781cf080619a4404880b196210ec60387ab0d610da60768ca9168e0da40e88ac3039e2d240e98a09039a2ea405781c3080619a420683f31abe297c0a78a4f1866207443a8c4119162f6c0128733189e2f1c3f38c070d0a180c24681fd18ae075427786af016a2fb4028827c991703b46548b4706d2322a654c9af039a2ea40e783c9078210ec3b88c26968f073c0768b49039a2ea42018669072e0e7c60c8b47180d322e0e88ac3039e2d240e98a0903860fcc619868b188130ce527814f0b3a24925e3c7210e72301c30187d286d3074c50482b3056e2f6c3438c5681db02bc0e981cd0386073c52980ed02660e444c889ef06d21914329864b0b3216542ce859f1782) (ReplayFast.packedGroup 6 0x36c4340844514ae370c0a2854f0aee14842848aca81df074c0e88873014230e2051c069039a073c0b1809d1b5601fc0e986730cd203bc0518db50962050c0b78d28814707340e7816300d202740e98403081a028c13c85111b5e09340078cbe849b02742068403014609d40d1c1d303a204b610c8030814707340e7816300d203b467a812d0146014c591412d81da33d40e78053164d03b60e981cf008201ba051c07f0c420eec22e81cd039e058c0348dbd013a36ac0518d29034621bc479812d1a0e011c0e981cd01d904b62fa879d0b9d028e03481cd039e058c04e8dab19ea01fc310845d1b7a01ec0518227110a21f48d78d1b0d7a1e7409686a51b8905c610c81dc825b07340e781631b8a32ac20481c3080610341fd87c10bea1ef42e7870f0e361c544788dc11596370c45785230aa21422077c069039a073c0b1809d00fe100c20680ef19ea09e40298b2481df36ac624803b008234a40a18db4813b05c409681cd039e058c034809d0986074c2018669047e01dc67a80ef00aa2d5c5a0824d0f2e1e743f28b58849b01fc09681cd039e058c034809d0986074c11f807719ea03bc02a8b570c422d046de824d0442100c3348dc506da1a9c5c3807d046e1bb45aa40ef839a073c0b18069025a074c04e84c3140a284407786b183a6100c33487970f3a1f9450940ef839a073c0b18069013a130c09681d312c203bc20186690d611ca6022809482e307340e7816300d205c46d18069039a073c0b181d30c9e33d400887288d63371435386b112251ca603481cd039e058c6a44171825a03bc0e681cf02c601a46de809d0986100c33481d502e21f9c6e089131b8a1f0c5b98bf482e3075409680ef039a073c0b18069013a130c0b889131b8a2dcc5f88bf50f3a2faa393c78b0d191be614b81ee82e307340e7816300d2100c33487e502e2186e00d8dae82e31a9c48d412d839e19cc334809d0962074c0e6816300d2193c6d180171a9103be38c871d039a073c0b180691b8602746da8dbd0cde198420484030cd210341fd87e51b8a20143898dc10f2a1f0c0778c9d0b861c7c56540ef839a073c0b180691b7a1f0c077879f0e9a318a077c1cd039e058c0348dbd0f861d3464c409d8d522ee42ab81cd039e058c03484d1052e30e203fc09d00fe10640b8407f839a073c0b1806900fe03bc30d8dab025a130e0e981cf08fa121c03b864f16e504b60e681cf02c601a403f80ef0fea370c04e861b1b561eac261803f047a0a5c09644c38cd2100c3f381cd0ce612c44c584c28d5b0a0c53b461b9b7a139e6da83b78fea1f6c6e1416f807630ec25b80ed14ed04a61a1859f0251027604e807e825b1a046d340ef8f0a01fa057c0af0f3a1e6c5e540af97ae2ea203fc1cd039e058c0348dc51b7a01fc3e18dc10cc20fec057812d175226245c4879901de2ec2096c661039a0fec3ce879b13222e345e580ef900a1ba412440af839a073c0b180691b8a36f403f87c31b8219840e983fb01de1e743cd899113de2f2c0968805015e2eea077c1cd039e058c0348dc51b7a01fc3e18dc10cc2074c1fd8ba9131227b43cc812d17622e8c40280af8dce092203fc1cd039e058c0348dc50cd2100c3f2807f015e1984204840d07f62f245d7879f07222f4c402816f01de0ee41db8363171e2e6c6d586ed0eea139c2ab85979596170c6da40ef839a074c07789f082df07440e68a59132a0cdc1a18b9b0ee22f42096c27f03a6073425b812c80ff01a40e681cf02c6074c201866900fe1f946e2816f0b2e2f245d789f10f3e2f4c37186e10c3604b45c74597839a19a4201807f0fca01a40e781631b8a05bc6de866107f61f0c6e086ad175226243cc859717611ab633081cd07f61e743cd89911796165e40286db049105be5d58bc50f3a2f3203fc78500fe02bc03481cd039e058c201866903a205bc30d8a5513262f342cb87e68ceb03746a4461b839a1b844c68171177901fe0578069039a073c0b1816f0f0a12dc0e981cd0c361b8c04c8d290cea27c403f8b8e8ceb074c0e684030cd21f9c33a807f12be05c233ac9870ea504b604c812c8c3719a420181cd179a1f9c4c981d114aa165e33a8b9502eb036c6a4416f8f820272076c27f012502be0e781cd00d2058c05780ed163104b603f8d2881db19a420187e50d3e1f9c0e781cd12fa074451686750dfe2c1458780e11a9102be0e681cf16262c1c0b180690f821e746e2809d8d3e2d9a034c1d3039a073c057806901da04e409b89dd013a2c5415b84ef025a05bc21d83bd0f9905be09681cf00d203b409c81d3039a04dc4ee809d162a13bc407897d0386100c334816f14c2245c48085f50be22c6458787e50fce1eac37f416f839e07344be81d1145a16542cf8b1111da2c5a096c1cf00d203b409b8139039a25f42018669025a0e4c1c68b19160a19d43f3412d81da01a409c8137039a073c30f843b0c3a2c343768b0307720744516897d0c362c444768b170686074c4ee809d162a03be27782b70386475204ec06901da04dc09c81cd039e027430f861d08761b84586409d80d203b409c8137025a03bc0e681cf12fa05c458c83930bea202c0e989dd03a228b4057866f0812070c48088f9129a21e445c87d30e4202745848027087e10740b78b170d0e1e5401c8ce90fea0cc20b7c721039a073c33786690e46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c6e280690cc20fec0ba88050e3206845ad417f80f634a20bac069013b1a5c38186f080ff100c334817500fe1f8c0bf81cd039e058c6e2809d049a1e7c3cd89c700d219bc204869706ba32648e9879486bb100c334817500fe1f8c0bf81cd039e058c6e2809d049a1e7c0e8879b15ea0d741b18cab00d21aac0e18343073232541dbc2b709de473c0be43998e0601a2126c35d06c601a4337840903860744126879507321e7457b8c9b06861c0c64b82b712e50e660e681cf02c632ac03481c303a2327457e8b6f17a6328c2fb86210b3e1aac381816f194109360348719049a273c5ad424d8e3201a43ce89c916b505fe0e681cf02c637140ba807f080619a43f18069049a05fc633836b1b8219bc2048dc30f2a31943928c1b0eaa30a41688b5a82ff07340e781631b8a05d403f84030cd21f8c04e866f08120e646e187950fd60edc3cc817e8783135c63043b7839a073c0b18cab00d21aac0e181d118b62d3c5628c630bee167c0b7870318bd0e660e681cf02c63714126836d80d20dae38c8b5a849b07340e78163034226ba0bac2210cc210341fd88050dd205d465b82a482eb07340e781630cc20fec40282a11b4e093437681750dd219f2126c76f113630d20bac1d3039a05d20bfc74d18b101fe389807e82fb0adc37e407f80fe093403f8069013a08840e681cf02c6371420181d106ba05f43cd86970cfa00144bd8983138e0b842af8d4901ba26fa0bec0690e4207340e7816319561aac201840d03a22bdc4e48b6b0cfa0dac64e860302fa1f5c06d894d18420ab417c817f00a201541398c0086d701a40e681cf02c6074c36186c518e601dc1cc8cf4849b01a44d78b5a83431024201840d07f6106420d859682eb000c04a416f856e13bc275407f839a073c0b1807f1b89050e2cf8a7480ff1c4c0348697039a073c0b18409080610341fd80ef1596170c03f8db481df106c33e40a38082127c23c409f9b5e00646a4409d839a073c0b18dc503a6100c334809f06da1f8c3898069080607340e781631b8a074c04f836d081210341fd809d1596170c6da84190d3619f204fc1cd039e058c6e281d3080607444f389d7141228943cd8a23013e157c33a8a1c813f07440e989d7039e279c0e6816302ea280204ec0d708de157c28e407f883219f2034c1cd039e058c0e984030cd201a46de809d1b56027c0a1807f047e090c03b8da306d607340e7816300d2050c03f823f03a636f404e8dab00de01040d08db480ff0274201840d014609d403f816f01dd01fe03f847d0806103403481cd039e058c6de8143189201046da84811b5e10b4001809f0cc210240e9866907f6117c12687970b861f94565836d0a7a20146e087190f8619f43738a18849b01a40e681cf02c637140b7c09d00d207340e7816300fe36f40a1847d189201041268db480ff027c03481cd039e058c0e9807f140a284435889e502de371203fc09d080610340518275013e01a40e681cf02c6074c334807f06d71f946e280ef06d60db61b6879d0f3228321b6ca0b0f3e28aa1b5c36d01de01a40e681cf02c6371433484030fca19841fd88050e320daa1b6c6730cd2106420a84aa86d7027c03481cd039e058c6de866f03a619a40e8836b1b821f0c4f489d90aca35242a380dd143d0dae20484030ce619a420683fb0cfa1a846da84ab0b862b2c29e874111da145a077c069039a073c0b18dc50cd2100c3f2809f1b7a074c4b28a0914461e6c3e18a251b821c4c17c8e5b0ee21d0a03fc0a30286019403f878501de1a9423d86a5013e074c4b28069039a073c0b18409080619a420683fb0fea13446e18db10782175c51087e70ab21ef438d8aca81df1e1404e81cd039e058c0348dbd09ce36aa03fc0a302860274201840d04ea014404f81cd039e058c0348dab00fe03bc0e981cf13c61e5c6de822910fa346c1b5839f0d790dae0e981cf13c617dc0e889d30c4219bc334817f10c623c42e685051a92036c06e89ff140e0be42a340ef80fe18843cb80a302860274201840d04ea014404f8069039a073c0b1866906d636d43528b8701de17dc1c8817f0b9e23c443140ef9b6a10641dd86210f2e0db407781d3039e100c33485f5126227a21b6c1d3039e100c3348393071a27a44f082f90fcd0dae0e681cf02c601a46de809d049b36ac0d0c3b70f0905be03f83bb0f2e050c02880690bee0e440bf88630c920daa051c14300a2027c03481cd039e058c03f866f0cc2074c0e889d113e627e44ef83bb0c42028c2fb839102fe1e5c4318a4111e206842e680e701d614144fb87850fea161a0a1c09f00d207340e78163013a36ac6de81d3080619cc334840d19ea09e412381430962121c4fa4143839a073c0b18069013e0274206840304f236f46d58cf5048e074c4f989f901461e5c4ef83910bee01fc31083bb08ba03be2e788f511460daa051c1d3080619a43f28dc50f3a27ea04fc069039a073c0b1809d1b7a028c23e80ef1b6a050c020809f19ea32fc245882d1b5d050e23e86a108f1027e020804719ea027c69440ef88fa36f40e981cf0806103422e8481090e36bc03b827501de32fc0058d48814707340e7816300d236f404e8dab00fe074c3398669014608fc12182471b4633d403b806f007601046948db5095601f40ee8461118a237c1028409080610341fd8da70d06) (ReplayFast.packedGroup 6 0x16644a78c4f0fae1ce462d410f814a05cc0e98a0903a22b0c0e68ba9135e01fc03486ab0386073c1f7833706860cec04f80ab18321dc421d862d021e1cec39e80f1189e180c2cc80dd0fae0ac44a6805500ae24045f682b509de1b3462b410f83a22b0c1a180ab066e027c19f8bdb07da26bc034866f080619a4343881118ae1f8c08780f0814b074456189af00d219bc20186690e4207d462d87e3014a0cdc1a1809f102202aa052c069080619a439081f518b61f8c34c81d1158626bc33780a501ba313c45a8546814b074c504836917da0abc0b981d1158601fc0e1811b0ca6192c2cf80a501560ab465483f2823701a420186690e4207d462d87e30d32074c504836917da074456189af00fe19bc0e681cf0e02310408d86010bfa0ad46278423116a150a08dc1d314120744561836917da1c046208055055e05cc0e68ba900fe070c052893910ce0ab4012884f17b6046c3458191015620341f941f587fa02ac3918c4f0e4a30640e88ac3068607d40e98a0906d22fb402a82af0e4205cc03f80690d5619bc20484030cd20bfc2a681d50846094c6208c3311210ff60e98a0906d22fb4157810f18ae202c0b981d1158601fc0e18ca90d0e1a145ed8c41067e30cc1f941f583a628241b48bed055e043c62b805503a22b0c0e78c4300ee0ff405586870d0a07d45ed43fd83a62824274836917da015415787210cde102420186690e4a1c8c60c8c4f05fe15340ea841d24150da639081d314121024201836d01e2061c15982b717b6315c34380ab0e4a186460c418786da03c40e98a09039a2ea4034810f18ae1b3462184e900ae061c41480b100f601f41b4418783a62824034836d01e2043c62b86cd18861b040b981d1158619bc3348869030e037462785470e3e03ba087c603101605cc0e98a0903a22b0c0e68ba9135e01fc03486ab0386073c02d84ef015632a442a8917123225b40a788a9021e0cdc5ed809f0d161dc4620843b0b3a18b447d436d80d2100c33486c50fc626bc2de42ed92da1bf20b9c07f00d20fa41cd8173073e2fb462d86cb18ae0bb40e98a0909de01a435580b5029e245c37e42ed83a628240e8801f158509363eb84e9163506e60e781d313ce2d2403f8069055e0adc59386cb02fd03863648cba814707340e7807f00d231dc0dc80a9026a2624080843b0c3e20240e989ed0bee1f1c39081c30e721cec5d28b910b32037419d80a2815301fc0dc87c700d231dc39086ab03a607340e181cf12fe278c58381010c4210ec404824d0e721cec5a28b350be2166419d80e1014735fc2e485c71ace14c434d80a311d2484c676858f11ce02a408f424d839a073c58383c90c420f0c65d85f5049a1f3a0dcc06918ee1c8403f86ab039a073c09b813912fa040421d879f0c3e0ef40dc8b1907261f44126c307128506e60e681d1039e28b439c873b161e2c140708d7e834307340e7807f00d231dc4c1810108762c4c1dd8a530e42070c1af8cbd0e721cec5b08b37067603846af8d6905d905fe0e681cf16ca04cc5e2410f804a0cfc05a81731151040633083fb100a1a5c12440ab80fe02ac62c40f180fe07340e783fc815707340e78626813f01fc0e681cf184e2e5c09a8b3880ff01a403f817f013e01fc38d841b06d9027e204866f00d201fc63b8795039a073c0b18dc3034233d4201840d07f62b2c04f810f1b02157405580f11b5e117c26140f1839a073c0b1806900fe1a640d08cf5014636d463b8dc1195619bc33481d1083a09342a18c6d15d6320c5df8c4d19022d7c23f859f0722211a055c3fb080607340e7816308121034565809f021e36046e1855d0cde01a403f8c770f2a1a640d08cf5014636d46e08cab03a619a40e8847d094e1ecc6d785430b6e16ec12680191906286c5df8c4d16be2bac3c1878107760e4408080f1015606e2087c1cd039e058c0d08cf500d2074c073810f00de01c413784a70c36368a087c001021d122e0208478813f19bc3308583039a073c0b18069034233d422f809e890f1c0c346445f888a19c20d0c1cd039e058c0d0807f08be19cc3348051095a10541b6871b0e2a01a463b8dc30cde121c2a38144890f19cc33484e70959117e0e681cf02c606846da806900fe31dc24584870e361c546e1845f187a139e22284c38cfe36c222fc1cd039e058c22f448b9b8219bc3348415083636bc2a18483049a26ca243c36d00fd11d63fa87be834301a403f8699090e11d438e87bf08321bb40d04487839a073c0b180690932117e00a8dae86db01a434c87bd0f7e0d7634c8970849b14b46a441a18d321c0c33e809d0f521b420bfc7f518f901fe0e681cf02c601fc0d08da680ff01a40e681cf02c601fc6d5866107f605fc4028297013906860bf81cd039e058c3408dc282ff01a40e681cf02c601fc6d58dc502fe0a5c6d3824d034236d42ab84d1186906860d08409080610341fd85c306da1c5c565424d839a073c0b1807f1b5601a41ae841704990db634e867c86bb07340e7816300fe36ac1ae8db502fe0a746948069111633d433081d30ce636c426f84bb142e014c5ae435d883201a4126c69d23a505fe0e681cf02c601fc6d580690d3a08f4001836c82eb1c5c33e407f839a073c0b1807f02ea05fc034866107f60db4402809c82ff074c0e68003132226844b2809302fd05d603f81cd039e)) (q (ReplayFast.packedGroup 6 0x3aa077c1d1039e016c51d8b2116a61a2c05583430b3e100c33487e30e421e22075c02d0276073c02d8b49039a2c4c1dd81d313ce01a43378409038602cc0a7812701d602ac3ca80b10a6a31dc59b8cb1071a0fca075c1cf03a6016c4f3813b0166053c0168b49039a2c4c1dd81d1147601a43378661038620341a1858d07e6039c07480eb071e0e3459d8b63164e2cdc2c386c505a203ba093c1cf03a6016c4f3813b016620dc8fe814f1692073458983bb03a228ec03f874b024e02ac2c680e901d6064c59d8b630fde1dd421d4127805a073c02d8b49039a2c4c1dd898300d2070c058812707e60e3c1c68b27166e1b140cc80a4824f073c02d898300fe01a40e68809030e32c2058c1d1039e016c51d8983066e0cec59d8b370ee20292016c13b039e016c5a4807f039a2c4c1dd81d313ce050c3218173016210ec01681a5016620dc09391fd170506960e881cf1476074c00f89e6824f050c0b981cf00b62d2407883931016073458983bb03a228ec03486ab0cde10240e18839029e20741f987d106861c843ca80aa805b016c0e781cd1626074c4f3807d16ba01ec598807f016210ec0a1817302762d2403486ab0dca00b4572817e8163073c0e6805b1626074c4f380b116ba049c03d86ed1661049e02d81cf01622d7407881430bf62d840e6807f0bfe0ad43218b490726202c09d8b130776074451d81d313ce260c0e18a6f16761dc40558343115a0fcc41488710166069400e802701d62d4c5b18433024d02c60e7805b01e2050c2fd8b61039a01fc2ff82b50c862d241c9880b02762c4c1dd81d11476074c4f38983038601f45378b3b0ee202ac1a188ad1052235405980b1003a009c0288b531196049c22e842f098105ce07881cd039e016c58981d313ce2d244c1807f00d219841fd879706ce1e6c3e2810f08762d74402807d0d2e092469e87291c3d050e0e7805b169203c41c9880b0276073458983bb03a228ec0e989e7130601fc0e181730f3610ec0878b5d00fa18ac537814316761dc4055410f8f2e19841fd81cd039e01fc078805b16921e6c21d88050e96260c08786e7061e06663b1867c82e7073c02d8b490726202c09d81cd16260eec0e88a3b130601fc03486ab0cde10240e187d5128625344a791fd11520cdc1a1833b167602ac59b8771087618b43f789010e9616643e487948277073c02d8b49039a2c4c1dd81d11476074c4f3807f00d21aac0e186550c9a13a427784e5056a05fc5ae86cd0d9203c40a5810f0faa253c454833f06862c8408dc6870155043e03f81cd039e1e6c031c6e10875016e03f80690d56073402d8a530266043c08d806307c60d9443b80ab0b3e04ec0788bf3091a2524427817301b2047a0b9c07f00b604cc0e681d313de294c087811b00c60f8c03486ab06ca04ec5f980f1091a25346198bb5129625b40128b7f0d1221540bf413b80fe016c5298133021e046c03188770156167c0e681cf077a10ec1dc8b8d06c2074c4f7839100d21aac0e186e302fe13bc09d822d0d9e2edc02b860102e6245c0a788cf120202c424784bd0dda2eea0b9c1d3039a21544f7413b89de0154128813b121e1bf208dc1d3039a01fc02d813313de01a40e7880f101605fc5e486c90d962edc03b8057194d043e0e981cd00fe016c09989ef05560adc5c6817f0dc6074c0e6807f00b604cc4f782b702fe01a40e782af045a1b345db80570d962fcc07886c11322294c355840908060cc4057848d1a3a253413782ad146219f45c9871305fd018e0e6807f00b604cc4c8839114a6070c0e784030cd2018c322864b0b2a16642cf859d17862f040558bb511da2da421d88a90fda1e5c65e87390fc5018e0e6807f00b604cc4c88a5300d21aac0e78063066e0d0c19d8b9901562e4c3b8843b014a03c45f98cbd091a2534087862517861db41cc862902fd043e0e981cd00fe016c09989ef03862404277839902fd0296034866f080619a429a873b18fa1f8a031c1d3039a01fc02d813313de0e4403486ab0386073c45688a91abe223c466896d129e018c052810f10362fcc30082b50d920edc0bf410f80fe016c09981cd03a627bc1c880690d56190c37e817f021e03c43ea80af0dc21b8c3ab8bba821f074c0e6807f00b604cc4f7839100d21aac0e786cb0d9208b45db80550922094a052c1c300b60e446af8063115a25b441481d3039a01fc09989ef00d21aac0e780b100aa015c11682b50d9a05f40bf406383a6073403f805b026627bc1c880690d56073c27484ef056a05fc36486cd01e208b402a877280b701a44d7805b0d2e056a02dc1d11586046c055859f101a043c0b981d3141207345d489af00fe01a40e181cf080619a40528c5700b6018c62d83c90fc6061e1ae843a814b07345d4807f039e066408d80ab101a043c052817303a6282403486ab0386073c0fa88a9030e253c5f680551a2a01dc36480f10c061f5a0fac1d11586046c055859f101a02940b981d3141207345d4807f00d21aac0e181cf055e0aac5f68c0906da1b3437180f1188610ec30187d709d218b458d411b821e02940b981d314120744561807f00d21aac0e18ca9023632bc1db8c570d0e1a145ed8039004a338208dc07f1952043c052817303a628240e88ac3039a2ea44d780690d56070c0e78c77020210ec404839918ae0adc03188a90c96) (q (ReplayFast.packedGroup 6 0xf2405584e9015e03845a040a9856e13bc0554063839e01fc034805b18ee00b43e385f50be216e41e18b450e7e2cd406f8d7e80b700b403f805b026a1f1c058806900fe00b402d8135039e074c4f18063169613bc15b80570f8e0d0c2cf86ab0152063c08e82ed10a102c60e781d3003e278a054c1d3039e278c27782b70166053c48b885480c7074c0e7802d00fe016c09a89e30c42015c3e383430b3e203403481cd038603ac0318b1d0152195c480819b129a03bc59182af016a2d0436480b10786052c3cc881b08760f143718b2e81df03ac0e786ab0812100c36583c3108a186459a40b583a6073c4f182af00b202d40138689167d02c607586ab039e1b34364814b0faa0f0a054c02d00fe016c09a81cf03a6278c02b87c70686203403481cd09d213945a08b430d9a2c8c37082af08760f2405480ae80c701a403f802d026a03ac0e981cf13c6188402b87c70686167c40681cd038602c427484e516822d0c36483c301de1e6403140ef826a073c0e989e303861f1c31080eb016213a45a086c907861b340a5802505661aac05787d503222524427811c81d7073c2fa85f307861b245a040b1804a0acc055c0ab0cae066c05940af83a6073c4f186ab038619342748b410d9a1b240a583c31152253c3ea405b839a074c4f6807f00d2073c02d8b2d055e0aac1168b890d9a2e8427486e3015d016e01681cd039e2c1c2fb81d313da015c03f87c70686203403486ab0386016c21d80a9015e13a427784e517422eac5d186cd0d921b9411683c317120e6c3ea83c715a102be03f802d039a073c21d80a90c3e2c1c2fb80570f8e167c40680690d56070c20186691202253424683c30fc61a6438e87be8153100c33487970fc632ea04fc1cd03a627b40e18689013d029601384ed01471abc32b405b805a07340e78b070bee074c4f6805700fe1f1c2cf880d00d21aac0e1805b0e06027e0b78baa80b701fc0168069039a191c355805b0dfa1c0c5d5405b839a17040e78b070bee262435584030cd2243c40e848d07860d743f14057805a01fc03486ab03a607340e181cf03a2016c09a85f7026e27b45238989175a015c3458687173e0e5c5d58b2d0b3a203c42a89171866240419b861f0f0e027a02bc02d00fe016c09a81cd026e2eb44c481d1148e074c4f685f700d21aac0e78b79004a015c3908c770202028c21d83c319760e7c3eb8949109e1ccc5d2873d1722036c6bf405780fe00b402d813703a2073409a8a4703a627b401282b3175a262403486ab0cde10240e78795072e029405a805500ae08b45d086cf0d8e19f41e187630ece1d9438a80af17b2044c6d040a5839a074c4f6866f072e07445238025056619a441d814f109e22e448b87330dfa2e945d58685173e167443d405b805a01fc03486ab03a6073c05280a900b602c43e389e301de03ac27784ed16961a1459f40eb83a6073c4f18b1d004a0acc07580b281df074c0e789e3163a0094159833f039a2c1c20486ab0386100c0c781950e062d2c4078855076e245c48c8a4f0e9204640fe81d505ce0bfc59a40eb83a6073c4f18b1d004a0acc0e68b070c4219bc0e1866903a220ec0a7819b1172245c37e8b4b0d0a00e459f8ca50b3a10fc32b841d0be215345a240b1805a01fc03481cd039e04e457f80b10e062c52058c1cd03a2073c03f802d027228b40e989dd004a0acc19f80690d5613bc42a89171232053c3a480b5002607f202dc07f005a029403486ab00b61a2c07581d3039e1f1c4f18b4b01622cfa075c02d00fe01a435581d3039a073c0e8813913ba28b458a8b0901630adc27788550b3a009c48b814f114a02d400a843e814b07340e78a3302722c5a02dc1cf00b61a1c5a6405b805a01fc0e681cf02721a1c58b402d80fe074c0e7805b1692279c01682b3056e2c840bf811b00d2016c016807f039e2d240e989e7056e05fc05281b901e20abc59386cd16ae17fc27486c107da0fc40e68b1303a228ec4c186ab0386167c058811d01d2064c59d8901129a211459b82d10cf902c602d802d037203c40e781d313ce0abc593806900fe2d2415b817f0d9a2d5c2ff84e907d20fc40e68b130d56070c426884f103a23e43ea862b021e2d72055c18f032e290c08e40a5839e074c4f382b31642074451d80270d122d4a016c1cd039e016c58981d11476074c4f38b49130601fc0348409080600b4075818f00f601f45988b5d0dda02c41f3838f071a2c9c59b86c5014a02ac2cf80ef023a009459081d902b60bfa077c1cf00b603ac0e68b1303a6279c03d8b3100fa2d743768b4900fe10ec093819707760c1c42540b1839a073c03f805b005a03ac58981d313ce01ec598807d16ba1bb421d8809024e065c0c78b490776074451d866f0812070c077813b015602c44538a5f23fa213c3f7811d0e9616643ca873916c104ee2cf8343115503be09381cf00b6073458981d313ce03ac03f8197005a2d241dd81d11476260c03481c3004a009c5908b530d1602ac4068343114e297c8fe91e301de1a643f889710875049e0e7805b039a2c4c03f802d16920eec0e88a3b130601a40e184030cd2049a075c02d039e016c5a4807f039a2c4c1dd81d11476260c03481c3080619a407581278f2e0d7c3f18721020210ec40481a10156167c1a18abb14bd03ae0e7805b03a228ec0e989e7003e) (ReplayFast.packedGroup 6 0x6c769448d802e4032244c017001a3a1a23fc383047511be1f7803088bf005c8014423800202dc21186350129114e15e83b488470004211443f86461dea21dc5270a52404a211c0b7233a02541fec3d903790fce191882a87e3005c7b543ef9bc604ac2d8803487db16842a243e78cb2198c2c243e580de01cc30a842687c712a420543e18c622b72187c00b1cd5038660a820f03de07c4070830e86d30da417f43c98af210e21e3c54f04a10f0e1b783a904750ef623d84770c5e181c2f343bb80de273403a43b9889a00da1dbc3a904e90e7e0e781d300dd0da61d583a906d210041d583a9019201ba106c20d03d90e662e28d72872f0c8c0f643938b8630fa1c7c7c30f490e361e9802286db0f6c3bc436980ea13f4037436587960ed20fec49503f90d8610781f086bf01c4409807286870f2c1a1435d88f631e44104343879a07ca1a0c6590cb6153219dc6650cd6153219bc7f50f690cc61a4812a8617146c185851e83830f640e0430f886628ba185c6050a990c1e2b3844b08710bb630487de85cf0a5c4ea427184e209a41da42d181ae0c8c16f42b58646034c16f42b381ae0b7a158c6050c1a11e2157c5c508c90ab602084c7092a11da145c3830155094e33f8f8c84a3113421c422d803608b2126c381121508be2a586630a9108b600c8f6484071f0c35e41fd893a102a0fac65b0bcd0726268847716f611ea0e1c16b047e01d20dcc5c718aa2ff20d2c257051a08e2094c1c9025106861e58c16833700f42444199809a2ca20cbc4150681065622088ea830f22cc0f9417f970211da03fc4f100fd05f624c88a082e70a2c4a9416f8d36321a0acc71f1655053e2298c6a82971a5c32f4143845e231a09dc6970ccd04e6022886c826f033c4444135839a0562093c297135904761c088348237012457841198c0622ea02ac0cf00a9043e0228c848203011c26940f187ba31c2077c3dd17fd03ae439820281c316943dc408f8092023a06dc0d7108102d61ab873481631aa45dc40af8e3e2aa2055c71f08dd02a620c8e0a814b0ec4051c60f0fc9027e381868e80ff13cc21440698a7a0512031c5ed0cb217aa02dc3a307f20ddc1394059852207ca02bc32d03e5015638c832505bd00b615c82a4804f0e9c3d687e2804b09bc0ee401f839a073c03486ab00fe00b400f81370272009c21d8057004a190c323861d161a015458c83930faa252c4b681cf03a607344ee86e102fa2c5202ac1cd039e01fc013843b005a007c09c813700d225f41ae84030cd2015202bc1cd039e04dc09c897d080619a43cb830b00ab04043f14025839a073c03f80270876015c016801f026e074409c8a2d0b3e074c4ee880d00d21aac0e1805507c20ee4581805b004a2c643ea894d120213bc3718b14804b01a402b880d00fe00b400f8137027207340e881cf145a167c02a83e1004e10ec02d809f11260d841f281d313ba1aac0e1802511f625b40518b0b00b2018c116405980b20942051c0250d5607340e780a280b707340e7897d080619a42fa85f30be22c645858b0f0d860d7437f87e280ab07340e7807f00ae00b400f813703a204e4516859f03a6277440680690d56015448c805b045a0e3c157809f0c9a17d42f98b191616028e36486fd1629027e4a786ab039a070c0e786570faa009458c405b839e074c0e689dd0386016c32b84e909de2c2c3668b1480b707340e7809e80ab015c03f802d003e04dc0e681d1039e04e4516834303a6277440680690386016c1168055013f17d42f98b190d9e2c2a02ac07f039e0734016801f0272070c02b880d026e074c4ee81d1145a0d0c02d822d0b3e01a435580551632018e365816f1629016e1c782af1151015602b807f005a007c09b81cd03a2073c09c8a2d0686167c0e989dd101a01a435581c307261f54454894d056e0abc4808b15045a13a43668b0a804f015c03f802d003e04dc0e681d1039e04e451683430b3e074c4ee880d00d21aac0e1879f0c3e0ef40138b190bea0e4c3ea894d129e240445484e909de0abc5858b150d9a08b2013c01f077a00b430f879f00ae01fc09b81cd03a2073c09c8a2d0686074c4ee880d00d2070c01385f316161b243678b15045a0adc1c78552804f01a403f802d003e04dc09c8025077a187c3cf8057039a07440e78a2d0b3e20340e188af23fa1f2a012c1cf03a607344ee84e909de2c2c3648b14803f015c406802d00fe01a435581d3039a070c0e787c70b3e0d0c02d872118ee007c09a85f713da2624080843b0c3e009401384ed014a018c48083e9055e25343eb822d0d960f0a012c02d039a073c03f806900b631dc00f81351312040421d861f03a627b42fb872100ae1f1c2cf880d038600942748901125e02a2012c02d00fe007c09a81cd039e01a402d8c771312040421d861f03a627b42fb80570f8e0d0c2cf880d0d562e8401280630d9a1afc116839b00aa24e406d8b91046219f439b8ba480c707340e989ed03862eac59684ef014500960e68b9f03a627b42cf880d004a027c5bc401f80fe00b43e381d3039e278c00f806281531d346014063839a073c03f806900b631dc4bf8101087600b4583862103a6278c39080570f8e0d0c2cf880d0d56070c03180a9169602ac1f482af16461b343658b41049a0f0a055c1cf03861f1c0e989e3039a2c1c31080a91696)))) (q (q (ReplayFast.packedGroup 6 0x480b8fa71fe21d5c21d871310611d5e1b385c717fa479446e818d031e22047b681e904fe135c04d47558e3220c2323c005120e191a3a8c3e707d91d262e385c522fd191e351864705b3001441582d90cf91cce2e3917e8c8f006413d86470dfb1a0434190148c8f006413d8fe109db19fc7f5427b8a0a09ea254c7d90da10b4e340907084f7006425482d3000a212400d801501a6033c080841d020e13b47ea8fd91f3e3f6c77c85eb04f61574445835918f513b600086fd000235c432384ec8dfb1ccc12f839f19d912a616983bd800a241a169c6fd05a6034c25480e7000a00041de873580323fca37ec019000a206416981011fee3ff434b867d0e2613ac5b8800f096e305474045f7831e31ea169c0d30952039c20e8005000220641de806305a617dc39a86970cfa1c4c16d822f0032407481085270df91cd60808019203517de000800501ce034c1de82d31032018c20e8937001e17dc2e288230032006c3a486970cfa1c4c117875106ce1cd23a8c2db0e2608a4627823f14da324a3a4c101089a3a2a169c00501a61d2434b867d05a6005400d80191dee307c2f54749820200647e1462185f2307a2ebc27f03d112a63a4841d000a000434b867d019e034c40c871305b60ef403184a9045e18842eb905520da1bf62e387508c43107400287490d2e19f4389822f0952000406980cf077a206403182db00321bf431386210b8a1d461b38c4e8e93040400c80cf1f591d1638186908e7f1f643a3473d899e343a32fc11701e90ee62418f3481fb197c128821901fa0ee239dc25f03b91ce60c781408e671a7439947378906108239ac44d1d211cce000825f163d1ca641185f68e4b171489547238b8612dc54846ff86ce46fa37ec0cf1f45112e22587930d191b9e35091268203006c080462d89b624843168689086d1b860678fb08d87033c7d046a581a63eda0aac0cf2071040635281010a0a001400080cf01a60ef2080c6c30cda04043618155019e192600c8fa082ab1aac000841d003219240aa80e70cbe003c73f46cf8efe1b9c68746498032088407386488d8b00647f146578d3e44aa325d0b90e1a42da2e6c0191fa116e638686e282031a9428281e30c9616e42e686570032000408080cd1a92072232bc6a10262141400280010cfa006432b84d10d89040600280010201195e38a8681000235ec0e44621819e3eca080c4d10d420724687867d07f61034330866f02020a942c3876f0ded1736355841d0d5217321dec4d10d420724687867d077a19843378b7c8b7316e400c8621019a1a047e2858104a2195a310c6cf0c96006432f800f1cf1175e06786208b731b3c32586a500321b84240859d0b72003c21088bf1a36033c2eb46e180321b82371c78b0e891b860678fa88d9f034c352864b01ce1b8c367801909021bfc37e85c308c6003c21088bf0a4e1b82380c7191f891bfe352864b0dc61b3c00c84810dfe1f6c21085270e011bfe34086fe8e0300148f889152059192632f86488dff001400091f11b86424c32380151e351bf60698fc68ddb003c74346e381ce192c35286cf0902003c2ce85b90842006445f86e19a36175e29085d70cbe3a322ebc2f918de175c0f046cf8032039c007865f1d0d190e32186468d971b9c3bb46c984ba0782325c0190d86117432546c5877a343a361c0190bd600643528fd10b8a003c2dc88c511be14342a782511cf91b0638686bf8f161dda358c6a704791abe60a844d041e07bc37286908d4b006406b80cf0c46197c342c00f1d11197e10c844d0cbe0ee233ac5c908c519c634090f08cdb08140f882cf03bd199e3c581e1014b1d1405287428cbf02d43494657801e39ea32acc150dba2ab2329c4db18291936555820503be2f9c0ee4155840a0552325c0011a9e07247e84649800200540078e5d1d0232e4323c6a30cd91916336864384ba0e7a316c4db05421d4446342fd85fa07820aac1df03ba12cc0f881ef18460ae413c83d311860992083c10702a9072635081c88c571f04637462986ce3172313c0cf01a63e72312c0cf1f3d18860699034820f136c14e889b020e221a30fc0191f9517060058eb082ab05542e043e389460f8a30ec7f90f6d186e1418243044d18662bb889a8c0714b47fa45ff84fe1bca2fec46310c205022fdc23f118117de2e288e3119224f22fac3b10f6d17ce24084208be3034c7de45ed816e01c22f5c0d31f69038607082508baf08fc50745cf912e21a20aac10f053a136c0aa88868b9b000426881c908ee19a433981cf03a6193c25a45c18002136c087889b053a026c1e78c888b77033c7d245b98b8a46822abc0d70aad142e295850a8b6f0064866459d8902157a2ccc3cf0379165e00b8fa48b2b005c800458f81a63efa2c6c47d0f7510c647b843108c9159644a82888abf171468b852717ed14c600a85308aaf033c8204553848e08a22a8c63f0379152e7908549802600447e644a98a52149c254453180323be2291cf1f0a2f005485e4509802a00447f744ed89da0054008900489db3d3c00c8f0689d714a42938ff889d3034c7e044e787a61bc222fc0d708bd11ee83a80171f75117e22f90cc88470004211847a89cb1a0c7e444d380362992261c6832165130605b80308953033c7d74495816e01ba196c32d03e1124600b8f6c88ab1154212448f801a) (ReplayFast.packedGroup 6 0x19bc33081d3039a073c2018673081a09e401e80710336057c23e85b506b2211c5f786811c95211e3408e208143034c20b81d303a21c645ad884b0142211c6ac800b1991211e4238cd70016359a425c403081a09e401e88c2908f08fc0e981cd039e100c20691f116b609e401e80710bfe21160af884188fa16d41ac8bee8f6319840e681cf0cd205842f187b11c2120ee33086690bc617fa41cc3890bd2007a411ce1104f1208633786610e3e161c68746ad8d5a1034201827304ea074c0e78071000600f43708699105219f2113c859044d1b8633086690bd217fa356c065081a100c13a8273094e074c0e886ad199a1b8410780308dc337c40e981d1006611343418e288d5b0194206840304e609d4253800d1ba101963398669083a01945ea801b0dc10cde38a833680cb1ab4032840d0806068c13946c780320054676406580ca068c35645ff803e19bc33081cd080619cc1fd85fe8d5b003c00c8cb88bff0e24069819a80cb0194201840d04ea127c4104065883a08fc23e86610ce619a422e84ab095a09bc13186c70d9a01943568823003637346ea88351a5a137c25d85ff14ed20d60e981cd0542024a3d8c661039a073c33485e50bc61ec40af48298cde19840e684030ce619a41fd871d0e3e178c00f82db03360e22411c417000e060406b801b1bbd1ab63348673083a117425684ab0d9a1b1c131826f047e11f41fd8823005a1bcc25b801b1b9237343568d2c904719a4339841d08ba12b403281d3039a025423e86730cd2107422e84ab095a09bc1318065047e12dc435827f14ee006c6e6482180363762046d1af2346023240fc71905bd20761e8838890371c4c55b47ad8c1a151a1e7c71f01ae0f3c3d643b3876604aa409c1df05820782307c15908e2168431b858a8ba71f843f385d30c1e11c230bc34f05650ece2d385ad0a35062630b83b30fce1f8c60f890d0311204616380ca901f07643a3480b8b42183c2054809807a01042f4461389e212b425786130da51ff61b9881e8e671fc484f873322f51fc628191870b924282281c5c50b86429a229c3d308a50b0e16182728597140c16547ef807e097411a47ed84aa084610881dc862f1c4c17c83168ecf0eac56f447f8a761e821b2c34506c909b6389800504d90e361a2847f071a158a193c29f064d1d96002867b05be0b841a3840e8cab105c12886550ece1d9433e4107808a041c00347eb8e260b8214dc44f0d21050e14d81428faf1f5c3f585c50b8e45c23f5d1770b9245a23ebd09d2132170c84b47d58fa6420483d85c320f11f4e8f385c90b8e438a3e8c9450ab6437a392c7252262422c2e491228e4b1c942e385c321111c96392909088e31c7c549446788ce11c456e842c88cf181c23385e88f9b013435482388f970bc418a82b28f93035c2bd87c7864a04523e2c71906461dfa3e0c85701ed07d630281f50a8d1eee3dc910d222214ac7ef47b98f722b1c7f247b98a5a14a489647b591ca179a3d6c3d505c51eae12d82f503c115460498551012d0ace38f82b28f53184421342cb8596031a18bc31705c11e86388851c8dbf1b7c55543b18e061b5436883b10c1e1f8a3cfc7110a7a146a19bc69f066d1e7630285a10c5e102a3cdd1590d2111ae23581448f33170c3d047578eae43f2235c42d08d614723c4c3510d2511262248ab90d191e1e3fe87788f0b005c7ee478380323f723c0c49b0851180e29386028eeb01040258f14859f00fc16742d98d460b623b9c41917f1152600a854885cf1a8c17342d18e2e0b4223fc6a708fd069601f81a482fb1a6c0be42ad8d420ab23b8c68121bd1dbe3408f5a8b27105c8cc43fd816e00ec44d84db012a467431d83fc851b10642c94143851a0ed209cc13902851db63ec87b48ecf086422686928eaf19fc88247018cfe42e2371c6e3043239fa371cb8b1df5190e01f864280bb017401a41c980820722322c03f0c891b8600c8d4e8cdb005479146478f822382313c00f1d81189620c8a4a826731345af8133177d17c60678fa6859f1a9c322427b8cfe43120c0c01903021a7c13d867f003609ec0c082cf000a376c3418feb1af61932167c0051ec109ee13d801b1f9e0b3c7f080eb001e3a12167c27b059e00148f881808b1f16843bd45258d4643fa1e2c0191fd10e6e386878b0e810b3e340901481531c64054418181a609ec002801907360604313858f1f8e17c42ad85c30cfe1ecc380848116b63f0a0c0c39b0032191c00282cf0cfe1a0c312855b0cda0f142928181204240c4499871916b640aa336cff31ff63f7449a83230976231c7b44625819e3e84336801b0c490b3e1cd80190c8e033c13d80050002405c7d3900d1fe21d24370852108761c4c33e82cf12661a5c80842cf819e3e9c2a7855d202a1c4c371878b059e1dea370c36717fa2dc48f288dd096e06340c788811eda2f8c0f4439b8032034c13d8005073617c433f870110610e6e00c8647000a1d5c33f86830dc2156c3b383c50a4e14940c09031205e064e35082488303171c1b38c1d18f6209c46e81910326216c44091dd027e08a400a89550736475c0c043c58ab621fc46e80150036216c44083c51fda19b47ed43c58b8e0d9c0f48c7b18ba04fc11483c5031e046415485cf05111d9e3aa8ffa8dc300143aa86e08ec7086401247578032191c067827b000a)) (q (ReplayFast.packedGroup 6 0x2e601d81a7019a02e41da84090f5d02e601d82930172024a367c57704d7147c28d8d0f18fe18c4302826b07d5163e33b86ce86cb0e841b243398b5e1e5203fc25114f60ce460a85a10c1a18dc03f83ea81f70f2c0f081df068e0b02063c5ab0b1d021e24d86ac80bf07bc20a845714f620b407d803509fa001c043805f018d0ece1d985ad0662185a323c1e10dae0b94323484d87ea1004152484785c2211c171484b831e156c63d4847868a02c444c8bcf0045211601b8abf02892106024873b8d3a097c39d823b0472078456682bb104120ee56d81149073033c0ae81bf0f9120d606982e108e6008a40dc71d00920c241c6824c8c830f7432048058fea1a7c378402b805643b215ec37b0f7e0f5c17140c7857a031a1aac3db100905de8d68c5306aa297452b40b394c205dc059401f803e206a13bccad181e09da3b4cad3065d03fe07f86418c8206f20e8c4fd03a10d5e2d983570f2913be3b48a5c816713bc0594829848609047ac48238e2e15cc28f482187420f341da426d86421c4c208826d0cf9204e3a7816f080604b2405c53707d505fe350849b02fd202600780151cbd201e3d3822b0fd209fc17446398c721bba3e3c6370c721bda3d8d049209e1564825479d8d064612265c4cb07d51c8e253842c8a5b324c86690ef0a5a3f4a370c01b1fdd1b1e24183988c07180c89e852b1fdd13ae27591408ce7221442f813e856f0f5c3bb40b3856e02ca0aec7c90af60ccc0ae81588cdf18d431d81588cd30e04171420b86ce201a103c20704160ed223ac7150d3e11d2330c44f0851102e31b842909e2102a1f0c51b07c2147a327c7110a7a11aa326c41702e2086407e889f0a8117fe21484a10815150622680348a7f422434090a88a2312ec14a446b88d6146a27fc4f309fe476a18bc3a10769007e00f831684db007c136446b803e11aa229c01f08a5050e00f814289c3007c405435d803e0d721c6c01f0719119e00f8466896b007c3ce4365803e0d9224fc01f10250f8e00f83e288db007c32641fd803e07f20e4c01f039109c600f827088c3007c29f4265803e09920d0c01f0341099e00f82668827007c6094411803e2fea0ccc01f03310b0600f82c0832f007c0cb440d803e2e120cac01f0329061e00f818682ff007c0bf4023803e008a205c01f09c1102600f846c838f007c0e34403803e104a0b2c01f02c90fee00f841087d7007c20543b5803e0ed21e0c5271ae50e7e34190be81f70d8453e80fb06922afa199c3250665074e02383c083a301ac2a041cf83ba10a4366869082fb011c0be41a3819e1f1a09bc71b050d03b625d846081431344538409d8e3e1aea032c5c308c5007e0328137003e027466080171971027600f8409080610341fd800d00164762016c57714ad007e01681d3039e193c0328511003e48744148287013900b6032802d0142004c004813719810286016806519f2003409b8cb2805b068c01680a080ef1c0c369406583a201dc1f580650ce619a41cf80ed09690e7e0e88077093e17fa0e8c6730cd201dc25683eb03a200fc01e882900ca0e7c2558e110dc10fae6ae800b002e33340d18dd080ef074c0e786c700ee19841f58d028cc31b1c33040778d8e01dc33746c78e461b1c03bc1d3039e01dc038803f003d1c8e00a81d3039e0fac00c8cec8d5b011c5f4466f8cc2340a2ffc5ff002a19860088d5c8bff1b1c68141d183a231221cfc003073d0ad634c86ba83a301941cf417b81a605ea0e6c71d07060b8a0e5c383015d066e35186ba826f115c0e540a1814232e2096c499085102860048cec805b002c0088cb2804f1a1c37a401f805a007c3568719064607c40ec82b505ba027200fc01f004e027402188350059009e013871b0836007c201840d014200b441a801e804f007c013802d0e3a100c20688350006028601d8822804f19840e681cf0cd202742f180d30086058200fc6ad005a21cc11f866f0cc2100c334840d026e074420b812d0b0e343c25b85ff003e0d6440c883b04f202845ad869703e61c4c01386e50da211f43918f4303363322391ccd70012342a2ffc6610cd22a542f141d1805a04dc0e88c451b390746356802d026e04b433786610b1619cc26f887303a217fc33f8ce48bff002c33f8d7a83a3334c69a8e411ac638ec08b855d10a504b638f80d7083604b4003419b801233fa096c003033619f2016c6ad03a2074c0968409080610341fd802d130a002c662402d805a1a0c6b1800b19a5067e23e8bee8337000c33084030cd210345ad869f04f220242ff402d805a2a5404ec661080619a41fd8838805b105c0e68403081a0744069802d013a09e434b8b5b1032474c38f871301421ec40868043104234dc6918d431a72067c69e409d847e19bc33081d3039a073c339803d0b2601c40cd815f1a66210469b402d81a6105c11f866f0cc2074c0e681cf080619cc20683fb00f200b404e8df71bda1c8c13c803d00e221140cd472387f6100c2068409130a198434b8b5b1032474c38f8713100a381c6fd8e0105d2067e2958722813b034c0e68403081a074404e819f021a241413c80a1882e1984334881916b6178c16b801e813b0fec03c802d082e198420480a1065e0c244028847013a212a423c66107f60c24402866f0cd2211c34b8b5b0de21c7c38986cd0a8e10b2423c0d3047e) (q (ReplayFast.packedGroup 6 0x1c3c341876e8e1f3ce433f8f2e8df715c429d83ea8d630bdc35845d381ae174c1d687fc82cf11c406a80ab0ece059a2dcc5b905bd1b661a688208da301ac36c459b868e0d3415942078b4616120cfc6970b3501c610381ee80df01bc038823f033d1ac63fe881706220ed226ac71d05c61ef417083ad068a0ed2158c001236a1e045d982b10b5213541f544438886159c21c46a580163aaa335d0730fb641e20ddc825037618fc687466986a62f9231dc4a5084918e639481e8851312dc144461d80263d221e3c3c70a19142e542850a8bdf005c80445eb80163b322e8c47d0731173e2e883ea8b730d0c17145018e121a3a082c3d5020913f617080fb103d13ce20a91f0812f1a8c04b44cd868e214a1d9c71f076512d607387d087631a5c1d842bd8e3a0af20c9c4190325119e318846682bb033c0ae44ad80362022251c0d30cd1116e20c87548667033c19941a58d46069209ac13902690aa63c5870d0e820eb42dc40c58c4a1064003803300820312134c00101360254154826915a9102639384b486ff1dfc3bc83e70e4e18ec16cc5a507d50aa6000850115ad0a2600082a10135064633f911282330024005837f03220a2434188dd0552046400288191fd904662ad893b1102216c08c42a99df6190c7ee42898322003400584e483230dfc004800d001623740f1800510320b64236855b1276220442d8fcb1fb604660f483670a0e171c4258c7b055204fc3d281910512173c08c437f801a002c2f5846d00161a0c352437d87b20f4c08643358d0644e218bc6830d02453a186c0170032152a164c4f50ded04a64068128858718dc31c41e5812a13740f242a78ad60faa139ceb700163f62134c4fd085109663d88259223e156c89742598aba158488c41e5899a0faa03bc07715c505963de86330f6d04ee1e6802281ff198c33584ac80ef1c0c38787d905921d041a88077000604ec20a84190d321b4407f880f04ce009434884f9095a181c3b083d10ed904ee1d4869904b20ed41be87b70ff61ac207fc7d90e1e1d043c9837f00ee0b241a887d90d321b4420a841708320ea409d82c322b203fc22d413b84e209a41f1813b0c620c5a07fc01d0fb21a6400183a90d561c843cb827322b20fe415382b90d2200c4378814b09e61fdc605816500f2024c2a885ef10f603fc07387cf1286252c44e896d0df626ac4cd89a3066a07941df830c86ff105420c82c900ee0ea438787d90e820d4434c84090da2128c1bf87fb181e07643cd861d04e212b41c2876090f7272c059896683b30ea41fd81d90c391fee1ed80228f3700140018267004a2b841e883dd02bd1876002800307f20f441ee827300da057a1bfc41508321a643ec870f0f6e1db41bf860704e212b2251c7d90d321c3c3a082c906a201dc1d484090da213c437786990da213e425184f106a2187401186f28c3b0f6c607879a88131a643ec870f058a102430e83b480ef1a643ec8076862f1db463b87fb062d16ce2d980b5022a18d41f5453d90d2177c1f542d185a20c8c29e458b8e3e1dfa1e1c62f0b16198c2f4428b8d460d1416683c3028608f20e5c1cb071a0a2a2c7c0490702046c41a823a8653105c19287190b1e19f218cc32906320ed217bc2f305ee0ed243cc5e115b224341c2869f159104b624c812d0b5210b243bc7170a3d19ce28383670ce521d64168a7b08ae05c455e821900d6192601c8405869e2afa11cc239105a115c0b882190809134e24083c08473192482341d189a629148564097853a011411c81d1012d16be01d80b70aa1073e10c8457039d12be38e83830ac60004170444b888a1a34225878d02ed116e2578745013e13e42d7845a838311140e048738fb21b4a438c41b0e2e2d6a437c0010c9d21b67d38fb10ab23eaa1bac3750f6d21ae31886f68c070f541da44eb8c0613ac8aa485781a6007a39fc0d10e3e0c8429e82de8e4f197433585848adf124c1f5435d8ade0d72164c70f0e7d087e3c587270d260b2410f476d8e1e1a643b6474f856614f61a180ae899314f43d0417d82fa011c23084c90e9d0d0e1d0834300b2215a434c51f0a3a219e2b888638a720faa42bcc2307691b6e19183088a0313cc28080948817132423b41c18872102c21b40918c7e02440e046cb81aa177c411426d819e09b20bfc04102fd132e26c84ca8d7f18341f54685896609e2218c5c5234646bc218460593d615364b483b4818f031c2368aee818f00640078e7f018e1a0474740c7818e1a1420d91f0886b035c00f40c78032003c21a8aef1cfe1a14063841d10aa09bc388841b0d061a0433e8e851d1e15dc333878b0d7e076436d868e886b00640078aef1cfe1a14063841d10aa09bc745841b0d061a047428e8f0aee040438b830b0a3619f42d586cb0869031e00780190d0a106c73f8aef083a1a0c3408e851d1e1c5c2bb8b5b1d16040428f851b0c0a007c42b80c70a991a163428019001e218c73f477d88321df2431c18115de003c00c801f1d1a1a0c3408e851d1e105c38c8b5b0eaa47c47458e871d2212042e183c090c30ed413288598426077242bc1dd159a078417a831f04260ed242ac855003200540078e5c90ab215474180091dfd2156008800b1cc5214e19781ff076921463428ed70016400a342c0190d09213e33f91568f5f0bc401140cd8cd6482202fc20f00bd) (ReplayFast.packedGroup 6 0x3400b87b1082a1a043cd81c123e23ba23cdc41500fe1e6a3d8c01700361a0480491f1082e3ffa3d6c68322b91e1e3418ffe88d3105423445f58d3e1c543fa85f50f0d155601e85548f3747c480a4793800a2062164c69f0fea0b24402478d8656172a2e8c82d0ba229ea3c3c7f50e2a1a7c23a87818f6e18243f3475d807e155237dc68122dd195634c8654839b1c740e646e580fe39d22e8c5210ba1100e20187808097012c06988d08d5b005c0098f00812f135c04b86ac8a9714c42a5466b8bae397c0058ef88cab0bdc38288728c773c8c0088fce8b03005c7f744238832108c8cc42b19aa204fa023c49b008e0ac22bdc49b1766122c20184288ae31f6417f445f8036117a2b6c01b00263cf2271c045053a2cf223dc31305bd008e011823c83e31e3419181f10d1609da224c32110550f1e38f819a84031e544a0835105bd0386224857108f615b41e380e10402138c02f8323041215ec463863b0ab6003475485111cd115ee02f800d1d25138e23d83c701c2080416884e28ae3038427983c68adb0f1c02b820089c7003402f8ea488f703841008fb50016017c74d43c781c2080422483c709c6017c006867f1d4111260e080e0878f41fc006805f1d4d0d0e65a874481c311ec00d80e0860706043a240e184020d0c0708303003619fc84d428f851e25aa181c30301c303841e3801b21290f1e100801b0d5e1602070c0e120ea41dc10083c7052e26dc06343c7a0fe0824282844920fa120433587d508c6231446f83c7018d0386070847b0402006c1a143fb8e0e137a1a1c793153d0946067871d06420d0c49441f787f608da070c0e104a21b9433f863a81c30944070801b21310386100857103ee0384208ce9f00163eea0fbc56d03ee0c1c06b84c70df610422b8c01b04a111fe23e819e84a341d483f825109c615ec1004449840219540634251a0f641fc12884e2860719fc83f426b86061192128c20108921c4483e810104d615c4183856d07d611fc12880c68af741d407080c68a0708a4196cb33071d08061009071002e3eda0e6c32d0399092620a8248840308042bd875d0d06082427987870f36140c853800d1d421d8653d876110591e6e2bd86830f0e01fc00680171cf51e1e83b807f1d36002c7da475d8af60804341875d20f6428403f800d1d491d7601690770c77005c7de403788ae00da10fc07f088a087a2c0c00d1d3d0ca62c083288af711ec00d907500323ed221fc57b0c750e3621f81cc85a71a0c84a4201871a423c100875d1d3a01fc169475d871a003483846e5802e3f122bec41516b50e362be82010d020e3403f800d1d4d15f6340907e81db1204076453f807e466a271c67f20ed118620d871f16b5112620d875c887f10fc0028848887f1c74196800310910e3634190a4865b0e0c1c682e085a719fc8434201840241fc00d909a8403080400d82d2863304345bb811085671a5c41f42098a7e11b41594057865a015c02a833304121b62136c78b0e1a0c8c136843f0f0e081c61641ef8f161c3452b81ef0892138c2be82090632118415441ef94e207bc3728c528d63477c358431986320ed41b681f28e8b1c6419185b88cab083c22687448c9b0bdc3f545418366024a159c2b321121a0c0e0909e806f00dc0918276843f1054386878b0492087c3498347185914fe83c80171f7d0ace84487ad0a7e1e6c32a82b28597086460a864d155a150404482ca8f371e6c84b47ada12e003c751463b82b2036c19287c90b9618ea3cdc01b20f11bae20d886f238115de2bb84c68d9f0d0456e42b38d06427a07dc2b301f602aa28ac7170d9d094660a8251136e145437581da8f270c8c1b047478e8e102a1a1c34305bd1afe27886be88b31e3422c868c85b318bc16c476f8c661dfa30fc01b0c3d1db633f8fe0835f06bc04a476789ea1bc23b0c47d0a42118c396c72d02f11cf652b8a710a9e12dc14a463b8cde2b722cdc26f033d0bb63ef82ed0a7211c2051c3a70145131e38f80d704d5115629b845488ef1a8423b8479098e1342220c2c1085a14dc29c843908821cf41f545678c1a202a262c15901b6177c405414987d616942d5814888670ea413c442582da19ca0f6c29703d9102e2d0886285830b042b8856708161314219886708490b0653985710ace102c433842c83331c7c423859b06de0ddc160819888a3114405f80328c2f125c1f5456f8a7218ea24bc53912a10a9e2be82a680d31114034440b892e15ba0f4c36703d20896112873886630cc430b812a808f011c205475d8e222d6a3a3c4510851176e1b385da8d7b006477e46b99ed6002c737465f8a1a20cc32f45db8b8e209a2ebc0110026002473e45cf8b8e0d9c60e882711ba1fa444085d70ded151630685448a8f005400c8f0487430b8c1d082de89a3176c2e741c99f92004c77d40a189a207240508c1510a9087610e80130d710876790800d1cc50806340908483ff21641da409f8f1e087404f417d83fe08041da416f888a22c2096c047093204b40b7842d11ca05f42a3452f89021af2208c713082229fc188831b076a0bdc17083a70e8d0ebe833852720c509de0a287ad085101b61d7806d04ee14ba2f3c377076906d602386ad03a6135c303875d013606d42f3474181a63c6406b8f4d0d021a0c7a88f4908b63d2c49b844d10a9166633785988e1f))))) (q (q (q (ReplayFast.packedGroup 6 0x347424289875e4162120c7dd06e9055609c862d02aa1b7c40382a1118e0b5418d8323100a1b7c067858901a60554070824106ce0a240098017001a3c142d78e888513018c86c85570faa43c42b08c508483055432f90f282ab18b409c86df030209040aa8a812191055636f8181100e034c12087d700c6033c15088c701c20b5419185890ab231440aa828b06ce1faa0aac241100e1b7c0c090cb02aa4352120c139100e1b7c06980cf05121ccc07082910542231c18d832305821ea42f8800d0ff60ba42ae8ee9202a16bc1208f5a85831f0487042918dbe034c403828901c21ccc06790d722fe451c80682410542231c18d87e48513201c36f80d300c6033c16084890b86055446380e105aa0c8c2c482890ab6314400b867f06ce3fea144c6df058212240aa880701a6038406788c70646017c148877682ab170c40386df01a6018c06780e1118e0c0416a83230b120a240aa904306ce251462844898582201c36f80d3019e000410485c70a7a0a84463831b0aa2004c00b8489016e3c0a29ec6df01a6201c06782a1118e0c0418d8794858314f446383230cfe0b0229ec8c7064614f2231c58d08c50a262ad82950db2063414441c380020d9c28381c3027d201e08286de82af2ff40f38506820b0a8446381d309ae1a845f08157117a0412402c84f22910b2e16588068517459c8b89179140612dc009828b233a3d4a3fdc05f1d9d1fde33f91748fd719fc8a147e7896a0a522edc00b1d9d109600b8ff085d30d9c57c8909126a176c63d88dd011612dc3f4818d05d2026c01d84248fcb3d5400585af1dc11f0600b90168f533f3c150800b136e3ac232fc017204d0b0600b90308523231c19082a105821714180867f0cbe0a442ad801710d90a461b385c5126a242447b85db096e23743f4808b05d20a4232fcef32062197c83742c18cfe0b0236fc2a1136e175c01d86de8f2b3f4481f865f1d6600442d78f248eef19fc82b46fb816e11ba32fc55b0cbd1b7e00384150add109641486de8483090421246dfa022452c7ac90a3231205b42e386728db3156c3e046d584ce1b52367c7a908e11b1620b91d28d4b00442aa8f268ae3022c46e439b875a15c2154c95107360aa43f2469b9f96002c75645c18b823f3a2e6c5cd1d7119863528fc881a3106c0688a4a81ab1c5c06a846b0a6e174c43b85df0c2e17fe25086608ba715cc2e985fe84d329ec134466780123c92313c67f1efd18662388a4902b1182e34190ac8c0f19fc821460585ee30ba2fcc4190d36474a2e9c44f081517360058fda8aef19fc878453d8cfe43e2096c001025a204a298cfd900223ca228ac73d1de5133e293873689971a041e444c7802a3cca256c0151e2d10de52280fd21590ee6362910a840b00ec303860b0bd9065600c8fd282ef22dc1dc402d805a18640bb802d01ae08140ca84172332132a102c205086e0c1e07e80c6840b1a0421b871f060e03f40ed85a9159e081421a87950ba511062e4836718e910e62e48367236110de2b781958ca600b20c5c27f180901a65808d6d07aa1dfa016c0a102ee01a401680fd031615dc06386fa80d3062c016846d221603f4313402d886e06540348437031600b403f82c19dda002c80f41958582110421c8d0f099e0652034c74b00d210de050818b086e17348654437831602842ca430b8bf20faa0c5c71f01ae0c2c23585370a7a062c38f845d01ae12b420b804f000d104603f85d68617062c185816381fa2152085c2e30216058a185c30d0317062c0bbc6eb0aee05da0c5c4370ade062c32185ee831710dc29880d70ade007c185866703162a5434785d50506110c1778410831715bc06b871f098e16e456782ef0a9e0c0418d818b0c0a10442f7868f0b920d9c5ef4437886e03f428a461f82b21b3c06d451581ae14541e486af0d0207422c0c61f0b0119ae77d80091cfd175e33585d7001a005c72e46b99fbe004479645978b2e006c00c8f9e87930f2400d80191fb1165e2cb903a8b03160485e4411818e1042347c0c71dbe002c8054667818e3a640058fa48bdf031c766800b1fdd175606385a99d7a002c7ef456f94d22a722a4c22d07e23de2186c549061a10fc77f428b85164352265c4cb1dba005473344cb8012003c7a8406980d205da223c27f088717240f44437888e110c21b856f099515e63409178879317bc869430b81ae1c7c2bc80db061616a41e444ad882e234a0bbc177029a295c38384ac8a5f1f0c29742919de2002c814418b82e60ed417a836f015504761c08049023a1eac0c54071876a0a44038453d951214f20d0c311063625a40d083b505ea0b822e9c6df0d1d15b66158776859712dc41e40fd81fa105c16580068a471c3433344d5857a135227ec71909f9117e2b68522843f075422f41ef83de087a176c5d305d914c606386b8895b14dc43343b381ae0eca21fc01b0a6105760ae843e8333035c0cc421d895a0872204c50f081116ce15d86d885b30b642d9453d81aa14f2145c00d1dbd0936024824d0516128a2c7c4a30b1e0f4c08d453d8a7a17544344107882e041a228c45107d517c600b85f08b2b006c2ca47df800a1d4a3edc0431c191f6600b81c11d0902e6184890d068a0c7405c47d18e1209f23e7c709100915662ac855b20bd17ee0a585fb033d1f26341900e8f631a0c806479b8d06) (ReplayFast.packedGroup 6 0x84857868121be0a0c282883900e2110c83b8fcf00220354791404d809a1c5c0cd8052809b013402fc05f0d42014c0108561004d017e341802100a6009c38b857d005a42c485a84bb01ae20e41438fc92176004478e864f029e11ac85b82ed066214842e987c302b216d423288bf0cc223f4416872f0b7e037c573404d805a008402640578042009a029c05300ad01660c7835a80a71a0c0108a66809b1dc485740278d061c02010c021009a0b440cc8027005a189c7bd40278042009c026c04d038207c2013c02d0332009c1688127217e049c13d40278e7e14140cc82d100b2008402982d10e7e1c7c2be80d7005a066401390db00be00b486f90d7020600b486b9077031e438411283670b92385486e405f8d421aea013c0210332009a02cc60700e1014e0cc8053005a0bbc31d40538332008416880278cfe017c1394021804e00840cc805301ce155c0388321010643c486c80a112562a54193844900b209fc87990c30c0a021483d83190faa018c10540e78332008404190cd004e014c86c80e7150e031a042c6a51fa5020e029819900af00b455340538c5a009e0108199004e0b447be402780ae00840cc802700e2014c866802d219101c6820802d2079014e013802103320fcc02990c3005a42fa029c027004206641c182d105ba0c8c3a590d921e641ec0508101088e07ca013c1990042009c16890cc804f00840cc838305a210bc01380190c4500860cc802100a60c0c7bc405385ba01c4029855b060643541a185112195009e191871907420b8c1f982dd00ae20741c487790f8a0a7c2d283970b0a18dc013407187e60b7419180530606432486a90bd014207cc3a290cb04fe034c22180e080a7015c181903a80430664010822d1ef100861e4867f0a0a066401080d300a6039c03890c9082e001c01e8a87043901c60638053154e039c2828a8680a7014c86486af0add014e0638505010500862828071026a0664070802100a6021404180c6810b435481d90cb219242f43af863881070d841908a872079014e22482970d4640ec0c3803f002a3c3a010c199026a038403880630faa0134073855d031e143446d88dd237247dc42d80f701e61ce409e8301060a0e4441581ed037607cc5e1827f010a020c25b805300422f74118865907da2f02038c04d03321a7c128879323be04cc184831102ca01c40f5830c82cb031c54b41338f26477c128869f0e3a04d4026819901c235b40c585b9062201c420083730ffa1ac426a83ad075608bc64981650bca198c2c381330aba165a0c5c69f1516170209ac67f014201340cc812fa19206043be866c809b06640268f7f038219fc7bd404d83320704026857721b101360e08199009a437c09a80d3025e43a425d884321f2170c3f3904306420c9c02c860521ee142c7ec41358332070402690df20fe04d487484bb108643e43338321089207cc0c590c4826b0134097c1990d4215ec298404d8382013433f819901a6248c31d404d8382066402f804d025e07da026c415103207040cc80e7096a162402680e10faa018c0c78bc3026a0832026c415103207040cc804d041b19fc0f641f78cfe40f20f6d077217e09b48704199841a0b440cc81ed0cfe005c7b84199841a07b40168490824f1b640cc81f7024d07b610682d103d90896016822483db07b431682c103d9049e39f871f01ae00b414b86a305960f0c06d83e115ba18cc09342cb805a05643e38618858319fc02f82d4844b13241e1879e83db083416881ed041a1cfc016822500364162112c20d0e7e00b40f6906907e2414c38f80d70afa4194121821f20c2040c835822501c2004c4918f12844b00b42e483670a06193c83341ed80360b9c22e820d097e1c7c0168479044a07b416080e1002e0b2c01682d6858300b42e48367002e1ce442e885f118a220c49f82c12021089610682e708f2117425f802d044a122407042cb85de0eba112c243002e0b2c2e4850706ce089223cc02d002e3fc41f8c71f0836234a173c01b041a00b410f800d08f23b8210fc71f072907b68b3857d231106660cc821f03d90b5e2be90108203463c36287450d2e04048c6420b84160d5c25741eb807a24340c183ad03d603bc612421f852e02c416b8394841b006c10682e707e21fdc10f874487e30b9c1f885f705ce08342f882dd002e165436f85bb0e891b7e25d80170ab60a54805426d86ce09b236cc2970d46046a2fbc5f106871a8438c83428be3083431682e7841a017c21781f10be1083600b820d1ffe003400b805f1d0909b62ae85f6841b07043578a68809b013410641f18e321aec13687190d760c8c0f986e903e21de2106c2970d46066c173823d06ee0b5c02c820c895f1d6c3a68c368707034c3a2412f819e0c8409741f78f26477c34f829707061be40fb84ae8b9f12dc2e74669832a4332333d0f90b1a410a32fc55b183918b633f83c886730ce43484469809211a22f8c67f05a916362ad8294841b08341da45618e2e1aea2acc4bb107904be0f983190cd204bc32d85a7107514f620a91e889130bbc356447980be4572201c0171edd090634c8240875f006c30e400180022ecc24d840308f10dd63338eb285d3005c37042d5802e003474742cb805a405a160c5c90595041608286248523005c0068e8882ab0554150871d050e26dc2b7428b802e)) (q (ReplayFast.packedGroup 6 0x1d6196843501ae1c7c20d834306b61b2429f825d007e0bd40e583e50632187c18780c300ea15a42b9830a80bb086402e817086b70b5c016835b0d0600647f8435b805a0cd21a1c34306af00fc8e14343805a0d0c16b83168687035c16b871f01f60bd4190831f05c60ddc2f74331879a0bb2196c0d70ef90c9e06b871f06470c7c16e432181f60bc44304319993e1b3a187c30f005a0f0c30f430f88e20d0409b43058546137440186f486071d1c250840a85db0ed4132821085cf00ec8cd42d785ae0bb401cc71f01ae11ac07d82f105ea10d4430821902e2115c41682e700d600e2176c6810d0603ec17a82f105ae1c7c06b846b05da00b443082e70603002c77442ed805a405443082e78ba60c7c3ff858a85af1c7c20d867d0d4212fc07d82f10d061a0406b871f005a106c16b915d22ce45947ff815d00164164769919902e23e44132828308860c7c84a82dd86f20b8a16bc6830d0210d406b802d0836006406390172026403480a919902e20dac7b6823f202228a46bb852e85ab3d5c008900e85970b2c78080191e910b2e00a80111ffd0b0610c868502e10a9e2a39003050b00447a642819fe2004479f426d8a121af479e41cf839e09b211ac21902e22af425982350a260d3c1f7427b843205c455e8457105a29ec368864884e7010c04981a708dd09b610c817108ae12cc289803484a3002c0048f0482a305442808432849314a4396806481ff03fc2a242458d4205d211ac1dd0966144c018423189f61bd20bac41b02e908b612a81dd057608d2115c93f071d06ee13781bb183d08a61b385c917dd06ee34b81ba84171fe4105422584ca0772106c681014245ba105c7810f7d07fe151854083ef1fd438a869f146a17d40f041f385ca2af20f8c037031507b6253859a83d7099c0ff41bb8e0620ba01cc69306ae00e20dcc45b1dd1067e22d8f5a83331e3c27786f48317086422b8844830f452485087330ce505de1c78a27127d0596340879c806f086401b415b83c61a0401390de82b31a0c86b41558d021a0c8c5413d883a05da02ac05514d104de0168618826b0b541394133807617b2097c69909510476069811c82531ab431d4047805a183a000c0470001049e06b84e881eb42cc02fc1550041015600687d8809b01340108f770d0601347b28f7b0a92013403f830e809b017c026805521863f4c01090b30b6e014c3384055809a017c7e9805521e61a7c52d85b680ab017c0268021216619c402f804d00aa436405090e3004242cc1418fd30652410422180e101a61a9202fc0550042017c07a81d08207004478e40f5a15e01fc330407186ce016202fc05500e2040c02f8aa70d3e049a02fd0e101ea435c350868100be092486f40f581ea2a9a093c2490ee1040e08180710d46105c0ad4103882e01c43a980a1009a040c87590c1024e03843ea86ff06ce221442f91af027e2ff40728fd0824f02840698fd10022155479241038142040c070812900fe160409380d48253173434d81278e521bfa081c1010822152a080c0d30aa903de0cd90c880e3015407b8071154e13cc3b840f7952a01c2042c707096101c602a8071010a437487085c301ee432429380151e460f040bc8b7108fa120446e84b721b622042fd819f04c642fa07bc07100aa021487080f58b8203ce2e1876081cf0cb48df408580e20134042852d01aa2dc425b8c150add035686a80191fb50216042807080d32094034408580fe1cf42e640578d3a015a038c055009a1a040388085154e105c05090eb2182432c874828303020ca481f80151e4a14cc07087d503d1021602a8681082a021405090e900fe474c1ba8a99029a129425082a70d6a1b7426c844b0d7d021686b845b21bd01c63408071010a02848658181002a1d747924085a1ae02a486f40718d02105403880a1120e43a2038c415120e437a02fc0a1025d0156026802109860084341805500be2a3c0e8405f8d06015401090bb00be12ec2e18465118a237c03890ad18d23f22038d0bb0cfe42e4390864b097615f47e4801116e23c7429082a880bf00843418055004e064c85840558d0600840e88021004e13cc02a4057807e129c4458263085a01d436b8611074a1f8a02ac04d0042015c02f8085098601c4350874b0e3217e465a8683215642b485d90b7216a149c3e18055206e156c43f88db11ba23648fb888111fa2b0439582e505c20b7c1ac8301045608a407a82850502091409440558f861c64192805506660b941ac872f123e24748d7888112762ff42a9838f0f463c743ba85b50fd2122c3bf849d06b901c6341860b00e242ec8588527013b12ec5b8408580ae0084042809d0d42020a04ec09d0d0601c485d90b1216a170c25d87c308ca231443287a506b20ccc2c69036813b1c642be4085809a0084261405f80ae013401086a300be021426180d50d0642b485d90b7216a06042938719013a1f0c423907106b206e206ac4c30d46182c0388683216242d404e859d20e1027638c858e810b1a8c02b80838e321aea038c683216d017e02b85f90042013402b84c300a6182c02f84bb0d0642ec85b852716e1017e02984c30c161a8c87387030a4e1c648e9824d0faa018c4df83b1001e183475984590a85014e20a8906809b014c09b8053009a1a8404e404d80be00b487090d7009a42fc016805f00a6) (q (ReplayFast.packedGroup 6 0x1a043518113082e07048e98f5100123b72089c0370d06032435181131e92002476941138d061a0420a80830602037a085c6a30216105c0e091d322e9042e8c2808322bd039e1c08b6c816b02d43228677037d02d63f68381009204743d580b50cee046c11d83d90f5e29ac1da40b18f561f3405882550bcd032601f87ab04ba19143648a51171619dc0df83e5058e0ed41bb87ef05320f4c1dd80c905c619941ce40b58702128c2398602806f00dc050803708321a8406f8019006e1a8405a817f0832474c071c6810d06459206fd1d30df902d601b80a1006e116c37e803708b6078c046c0110e1d00de04680370e6a02d201bc0b5006e037c0894037816a0234089803701ce3fe47fe85c309a63fdc13785c309a6038c7fb40e7803202d2071c5c308fe0f0201bc037011a09b205ac08d006e451405a82f904da18843408523228502d689d8043227a3fbc8a084eb04da02d489f839305ca2af42f540b59fde009410c85ea811b00dc021808d01c6039c05a80df2031039e17c804322d240048b8885703c21f5c104823f01c9038e0468037016a038c06f80e30086409c085862101ce120481140e785f2007c0f08127047e08a2071c2f90086400c80585c310ae07847dd823f06ce141c0ab88830a42219407140df8302007a05ac019011a0be401b8043016a037c310885703c21f5c11f80e7022e002c07280fd1d3d039e17c81e10c4208fc42b80e7022f148c2bc40e781ca0b4a071c62b0f49037e00f80110e8102d604682f90e2600dc021917701be188400f885703c20294067806321321f5c11f80b502a219ca06fc043006e0a12046c18701be023400c80fd0dd9037e021808d02c6061c20b8113006e08bc800917122da14ac1068719065203f407c8b5b20b6378c76a916b022e1f0c57687e105ea1462046c187060e058c0c38417022600dc06f90072016170c34090090e320ca407c8b5b1f4a40143e1808d1ed6039c03883591f76034c16b82e3063e2182046c5c3082e05ec04681771f75037e06f80fd00163b6a06fc0df01fa1a3a06fc681008608bc07e800b0a563b7407c81bb0652378c76c83930f860b9406f80e315da062451c4163830e00dc0b14187822600dc0cc81870f62006401b811303321eb40c3c18700321a0c80990170b86134c0dd9010830f1e1c0c3852b0d06459c0dd800b22c23b4c0f98392833300dc11641878d06458a089c0370226010c07e8850822700dc02181130f91059e1788a6a8227010c341801922bd042e02182a681f30bc410b81de806f1a0c07c803705f20704340914f05020acc2914037822603e4341804302163b3c01b8875039d042e0058ff081f31a0c02180f90216215c17c81e1047e059c0e08209201a45fc39980e582ae0394339416783820be462388570e26105402187f116b60784052868b028a10a4290847d1ae5042e021810b006e07040b38683030e3b820b3c10b02ce010c01b419791ba231450a4167821603e434181c1082a059c80b90131d0a170c0048f0105660b9c8088f6d01ce0d6434083332029059e0b3800b00223992085c10b0227010c089417786ce08aa085c0f90d06042c0bb818710ea3b820c3c00b201905de43a82b30d02059c80b9013202240542e180751f7a0d9c0bb41678d020acc0b3800b1dd5059e2e1800b1dce3b94774852b0f8601d462e83671d41042e0e786830216002c0048f00821739940088e8481f31a0c02180f9003e1c4c42b82f9019e078411f810b0566029405a81c122f6018c80791870fe2061c0a8c0d901c62a92085c04303820b5207cc0430d06105407c82b302160b9c34081c1230e46048bd91831f324614199807506b21fc4073410b81f21a0c43a80430382042a089c445029a09dc2d08a568217403c0058ee281f31a0c0e7804304a20704771407581a61c6427e82d705e20c8c43040438e3e072c1268683005a01d4165846100ea073c06b871f08d614dc21a810b040203ec0e582d700ea2b7c0f18c8d008603ec178871f01ae11ac29c82d701f1010e07d82f10e3e035c235853905ae05440ee8213076a0de402183030989042e0e58075032d03e607c84c5089e10a427d869504260ed41e7831d022503e620d80f901f60bc438f80d708d614dc29c82d70a1e15d408583eb06f2113c11883b48087035c38f802d0812059c021810a832f106c1b5871f05ae03ec1788327076a035c2358539086a084c38481dd0a020a6c12784c5032e066216bc2f5191d08c638582130d29072e25f82d7078e1c7c1ca807505ae078c0e7846101f60bc417a871f01ae11ac29b843505de08040a881dd04260ed411881ca86071c1c227868c84631c7c20d8b5b072a03ec17a80d708d60c0c1518231015d0bbe38f839503961c7c20d8b5b072a03ec17882f501ae11ac18180af063e0ed410982930e12140414d876b05de1bd2118c3f907ae08c2181c389103a0f341fc8231846209e40ee42ef88d614e40cb83e0846314dc29c82ef08520e2c2b386bf04610bbe2278689060a0faa16bc075005a08b634182ca84230ed4133821081a3057406888388397013c8e141bf807a0e043d58a5109461fbc11683d3076901d617780d700ea14f403a80fb05e20bd438f80d708d6106c0e5919905da06fc16b80d7063a04542ba830285af01d443a81cb85ae00b434185db1fe1) (ReplayFast.packedGroup 6 0x67e736800b1ecd025e04b8199832a3e0204bc097009a20e413d419580323d9a0c8c67f1f05063601b879b00990416082802083131cfc02f40df8e3a02c406f826682f344a433f911682df0d3c1a981de82d70074005866a82430a7c555411187ee033c1898121022228fc086415b800a043c16d867c82b339fc0088e60829b44cc1258f3682971c6c0a5833b0a39052e38d851d0d6e0d042704139827200820a0c22f0b121eec12c89bc81fb0ab424d848b08aa134207bc05f2155035676580551da10316083804c813f09dc2d680c4812f005c7b3408783aa005c0e440658322442202dc68300ca016c0298a8280cb016c02a86830849016e38c8055006e0134032850500b6021c12686a309c60a74022810f0746158c1ac809f034a0ddc1da83150f1e1dec3bc854f0fd2025c28290eb0faa209a04fc037009a052c26b8158810f430420c80f680b701942828037009a1c6402a845d00b600ec043824d034a138c14e819b021e0384130856306b20ddc3e983b5062a1e3c3bd87790a9e1fa441380d480b7117401b804d0e32050412686a309c60a740cd8045021e038402d83a306b2052c25b82af118a217407e818d029a024c05e827d013e0ed20a6c0370439052e0a587d10de5050601b8f1f029a431c0a080091d590536143845e828303cc28b406580aa019204bc1b509ae108c04b40f790624302043c037073d019601b871900ca021c861819b0cd1021e01b81af0099019601b871900ca005434180f7217d01960268f1f1e4e01148e1405580aa0504043800d0036056c05086810f36105c01b8065029a05ac76e916f192246dc070416b80fe1454776414d805a45d403f8eee80cb056c0508681082e1c64194816f16b605343cd802d082e05e41418065236e11343eb816b126e45c40f4905a80cb0a0c3cd8ccb1dbe3b546678ed90b86090c30d8227110a220c25c84bd002e01920a6c719005a00dc222808303de053413b85ab0ad615b20bcc41702f201fc8db844d1f2624dc7ba41799cde39dc39e8e7282df0ca4050879b005a05bc1488283005a105c01b807f236e45dc82e80e10fae07a20b7c02d0dca3e520adc037061a00dc2084055828200340a08087003605bc0ad842f00a905be329801302de398a037c0b7007617241b3806e82b7105c8db82e707f90506043814102b600dc0268417030204a20adc037005a06520a0c03702f2056c0a041798ca601320adc037009a05bc5504141809a05bc7574087810e006c0438683006e2a8a094d199087d021e094808708b6038a043c129006e021c02686830d02004c0bf819e8253021c0a0812880cb468c8d7886500ca12142e1850d02f2164448083df12b61f0c281879906c64772094c037025201320a0c037010e01340a080d70d062a6c2468037031201320a0c037010e01343418199091a00dc02681410f36056c80790170dfa1c6435d86972022186c44291a300ca003423e882d1d09050601b804d0f363e5c7b68f9b1f3203cc0a04199806e01343cd871f03320a0c0df815b201a405c37e88390bfe3e9c24b846b0886174c26280e0837f00dc356804c83333db40adc0370167005c026408782b602cc04381298d062a02043c1990d0600dc043812883331a0c54d848d03131e6c00b828b01e6405a0b5c03701c102ce059815b006e05ac0c4417b86ce197c2b88ae882d706640bd406f80de05ac09f867310ba08fc46284628333034c00281fb1062021c0e984d70e261ed40fa863504d105ee01b868321b23f3c86b879321c2002c0798eb08167056c0bd819901661a0c20c801323323d22059c0e30d06457c8ae861d00a21c643cd91670b8601e48cc848f003a02dc0dd896501661aac57d8703138902ce110803722c2090c4ce81bf058a02cc4e241bf84ea0edc1d182e08377018c10281630bc506660bd81988373407c2e88fc482f7071401b8683025102fe1f580bf03c9056e0bd815b002e1bf20adc03702b505ee122817b035f00ec8e1417b90e205ec0c34199806e062634190c8830f00dc186417b82ba035c38b846b02f600dc2eb417b905a0e2c1d985390a6e11420bbc15704ca0bf4176416787a60db2030c17104ca09bc01d8061016e07fa0b1c03d016e13740d74157842a0bea0aac219157a115c3c481f082a319dc322414388ae08640b8882d0da200d20a0c00b1ce104ee01d849481bf033c06f4127876a1c1436a40df85e211ea01bc03701be046e34c881901f21c0c00289eb03d60dec3fc84e723a1045e0b389eb0226084206fc037022e1c743f980050719018610c86fb0469010e40c804301be046c0304117806e042c08b803700871c7440c800501f227ac08e80430769047610985010e120ce208bc117006e2af408dc17102ce07dc1bd813b04ca1f3c0e3411780c200da089c37b063e4742030c71d10321a7c3fa8003000a037c51a80f913d60dec16683b50b961de410987090b4a1a4403086ee82171f7c00f40fd8b8a0502021c37b0085037e00284fc81630dec18e890280871a7c1054037808600dc3d580df02ce050c05840df814200dc35484190d061a040dc800b01bd010e01b864300861074089868301fa0b2a021c03702261a0c340804301fa2af407c87ed05ea0ed41bb86a3028608f4001890702aa4594079917c80871a0c34080430215044e06380370192)))) (q (q (ReplayFast.packedGroup 6 0x1cc11c80050cf6000c33c86310c7a270c08483cb134e03a40958978806b01cc15180b700e6024403c84170066106c0758023006e00bc12c858900a20074056899e805f01cc0198003005e02dc03d8093035a00d203dc02f054601ca017c073000a19ec017811f07a60b8a034c76709bd00be20b841b0cf200cc039867b005e0f2c1e887790efe16943e38584805f008c01b841b01d600cc11c807307ea19ec04a807b005e196c400812b018206c403440c18cb200dc20c841b000a19ec00186790182109c06e85b50211037601b80970836106406e811100c503764c8898312f6063c06e8fb681830014001867910d605a2017c023006e00cc20d80eb082a01cc20b809500f61eec3c580c107ce00bc10c8412812b106c20a822f012a1e2c060c67b056e1dea04ac41b082a105c3a8407b882a106c0758023006e00cc11c8073155e106420b8415083619e404a807b2211025620b8ab30836105c33c841900f7156c4de87270ffe1bdc3e384de80e7049401140338046049404a867900e600cc0d481b707b20f7406086f68067025420d8005082e03c403d8033012a01cc33c810d022a047c37b4115800a19ec171410d87ea19e422986f680f702540398005181a0c7408a4033804600dc20d80eb012a01cc04b80050cf6105c0018679083200cc08a83d307ae0f2c05f86f109ea137c31881091342264403d8964817f19e437b4033812a02fc09185a3006502fe6068023006e106c0758097000a19ec20b80030cf2106432885830c5e02fc084811f0f8d04263df81690e4902fe4dd899100fa2592039c005016e06cc048811500e6169c08640958006025405b81ff0046099417680bf03c1025601180950212049610c8224821319ec20b867908320cac3ff877f0dee1bc43e383fa812b04240118037083603ac33c8645000a19ec0018419109a047c17683db07b2059c195877f0afe04940b487250f160252092c41b000a000c20c80630bc606140af41098cf619e43fa8125023e04243df41258fea008c20b86790832044416486f708ea0cdc26f83a70f8e1e34176411f8cf2008c322841b01d6213419841098212044620b867908321fd416486f70c62137a084c41b01d619e40118645000a19ec42687f505da1edc0b3832b06fa182416c80c309fe029a078c3d701e20454091865081e30f741eb810c8183105c001841909be199427b84f106bd02b620d84170b1209644b189a7055602b41df8565106d029620d8415082e050204ac41b082a1eec11789be80e7106c00284170006025408a86370b0500d620d867b082e000c05b85af01260244320837e8047106c07580730046029401a8055082e000c33c80c107960f4c18f823d062d0306092832e806b01cc3418035014a03040398055082a105c89c801b217d030633d800505c60e840018377018102960118073006a106c20a841708320fdc05280f105e60d3c1a2818d1ada08bc03186830e6626444bd89a9137e03a414440a587fe101c1fb8073083200d4070841b000a19ec20b82df05c20c541a3834b021201340c6806307120294088811f0d061d2208fc9a51332075c4ce41118836105c0b240a5882e063420d867b04c602940b28415082e038c20d8415045e106403184170d061ccc21d89be804700d4002867b0046044418980f105bd008e002867b000619e408f82e305c20c740998023047504ce08f8333032201ca08fc035023e01cc02a8417062e049620b805a823f000c1bb836f01830ed4060825707c904260848349068e1302084c3cb081e0ed41d1813a81e30d3c1a684c0817f0eac09d409180060242039c41b01d601ca048c3d307aa024a01ac41b01d600d4039c41503a100d60398035036901ce02a867b0cf2163c20a8417066900d60398407006a02dc10d827280e700d400180b7012606b4002867b00e60b8423983b503060ea409d4073806a000c05b8093035a467431f89fd0cf619e42c7841b082e0e141b88147076a04cc09d827507c61b34378812501e2042418a8791040e1dea01ac67b0cf2163c20d80eb000a000c20c811f006a101c1ff8473054a0e140b181bb00e609d405f813302c20f8c36681a70122049437784c106aa07641a3881e817f19ec08f841b01d619e42c78407054a058c2398003030a02fa039c67b023e106c07586790b1e101c1528163016e11cc0018073243a185405fc147017e049426085b30ec900d633d811f0cf2163c20d80eb006a0a941da8371030620d409d40358cf6047c13f86790b1e106c0758005082a000c20c82bb057e030415c8031006a01cc90e83ef0b6211f427c8615095630441f586d303560a4c02682c3022a068c29a876906b205e20c9c947225d064620b819082f3105420b841902f2064602a831682f3025c0bc875716ea12ec51b411f87a60692075c0eb00bd027e19f8939023e0fa40fc40978332067c0c8809f105a11f453d852100fe3e0c04b8f871ee609ec02681951f0a12641118f891dea092c33f8f8d0ee63e3c43f88dd032623fc10181be832b025c7c3819101e63e3a0c8c41523e2064204fcf8f012e3e1c04f80f31f09027e067807f1f06115c4168a7b012e124c0c9809e83233e340c8819503823e020c9c67f03263e320dfc1bf080601320dfc03708da3e2a0dac01b0099069606982dc812f00b47c18253012e) (q (ReplayFast.packedGroup 6 0x2e4008806e81870d9c061813e80c7035c0698063014a00ac02c80c1016e033c36180d11fda156c38c82db06ce1624628409580b2018402080b7014a033c000806f00223fb406a8fe680df3c4479d83670562197a02cc0610082030405b80a5019e035c8248fe100de44842e38059005604b400080d9223501be03080050b79018602080c1016e0294067800500c241247f086a10056016440c912080b3016488d80951e5e030c21c405986ce17140088f2f00163afc0378097031e01642fe86b301c90366797816d01ab091c33940618cee029403080d10d4200aa068c0a50d8602dc2ad8041000a17142be88191fce05ec7f64061814a033c0308011019b3c440668239002e40da066c00b1d2d018603086a1017302dc2ad800b016e029401585c5008200143d988f70ba211f446e885b110202e2030c041016e0294350802b0ba200f2020c0c1016e060405280cf01a64214823910903a2156c02080610055030e42d885d032d0306060807f018202dc0c080a5086d030605b8181014a07042d440bf88b600aa05cc1c31032035205bc0a501ae029c7f2801701ea02c606780190022002c8868f3310ea3b0a057c01701e902b600c910c814f035c02840a5814a070402a8038814b015401b858080c310c449a8909110a12dc25d847d012e029487d85fb221e22dc07c80610ba902963218045116e1cec88740418cfe029201fc0a1005500d601a801f03a100d601a90850102175479680030a6500d601f90fb006a44340178041222a1f0c1b385c70f763172020c0810baa3cb40018818807f00d488686b9007e073488a81d1005e1b2432282e50f761aa41c9802a806b029c068904703a200bc04085d51e5a010488a803506b202ac05782f5063e0c82020cf2d13d6044c19040358046025c38f87c30082421416b803480831c7c02c85b50b9211c428f8823005616840fe804108ed029e0168064813f027c052c45b2225027e33f80a12211025655a81ed147900d601a832081270744137864681231d8c2ea4081802201f600a8fde80ef002c75e405188da017a025c19d004100f60b5815880671c7415a869900fa243418483451036012c38e838500a202041cd87b707ae00cc01e83a9038e0b1417f812f01fe01da01ec6d70da613ec4b7403386121a641c2871d121a0d14028839b0f6e0f5c03e805f01220cbc019890d06120d14138803d017219541b44091921a0c241a2827100a21c743fa865504820bfa028c09101a600dc02881170db61752028c0d313d62434184834500a2477c133817d03b901460288911006e1c74049405181a627ac4868309068a012c05880df076a014415d81dc80a30ed434c81270e0a184c028409181a627ac4868309068a024404a80b103d50256012891101a627ac01b871d061213348ef8093814a3842048c0d313d624341848345006a07aa040c699121a0c241a2871d070a034c63b87bd057a1f740f582fe80fb1c741c280d310f217840a587bc80f301e47f5802d0ed901e6068871701ae11ac3e5807303160c7c73f80af07a21dfc2e980091df501ce0a7871701ae0bd423583b50a72084c0ee82c50f5e0a6c1f588230c6617742ef84670de901ae06884ec80d30d9c7db4067802e003473f40518d3e1bca01cc05b062d00c600c9108805f019c0178f3700f200c403490b7007201ac03481cf216d00c603490b702aa3b1c039802f805e423420a91b6805f01f420a802f005602840bf8051223a3cdc018912d0122020489b409180d6440c2e3867302da3fa2017c06b220601f48998069216e1054017912d0b8a289c442893f103244dc1b385070f4e1e9411f87e90d6607741cc8ae90a42153c3ac8145226a1a2c175402f88ba01f4899806b220600b488e84bf226e0d9c2e484411e6e3fa404988c510ba024404b8739209a0574017409180d6440c0378090812701ac881807d226612fc89b84411e6e125c7f4802d223a04c42ac8675012e11f440a809180163b1a03ec07d223a10541b5802e810347c4017407d80fe3b1c03490b703da01ca03dc02d0f7217ca03cc0091d8d01ae0358fe90022190c79b407380123cda035d0b700d3005c7f44067878a4442028c0511e6e3fa422e800b0dce03f4763405180223fa2018cf37226608fc0a68247216e1034881402f8cfe44d2015c3b9005600c433f802f225100c6033803100a242c2033cec100163f8a019c00314f100be04184150a4a195c1b59125005e44a433f802a805f449c3e18797005e448c7f1852b006608243928628806700cc7f1807500223cc2028c2f9157900d638c831f034900be0169117006603ec7f182f10cfe44a40ae818b005d00ce8588031802e3f8a017c00b1d8100ae0e0911680531e2c3bd83d70d81008e8cc800380a2007420a841b01d6008c0ea8037000608540b78a8d02ae29ac018806700d608bc3dd8351130225dc4d98997138218042cf80d9013d000e20b8679083200cc0398035000603bc1ec80bf0c7e01a2001c023006e106c0758035012e105c019802f04b216240398239000a1054001898f031e01e44dc808100fa267c4b1811f07a6269c0748979005600a44d881df03ba1014033806b137a057c4da841f210901e60118035082e106403c84df1816030c0534079882e106401a80cd083600cc017858901d6008c01b8259131e) (ReplayFast.packedGroup 6 0x15401fc03f035e0124010802d008e42ba024c1af0042021a01fc03f018e00340d7846107e20b0410c8059016e02f40ae846e807f06bc010803c804f03ec38b8027063e01ca01dc037004200ec33f800b1d9100ee010802d00dd00ce2b4853701b5008638f874f0042036402580218e9e0c6c39f82d10066014c082802112420a8425f803f009226dc01d403f8e3e00fa029c0530e9e0c6c188849f0155014e3a7831b06220bd42a640498cca19742f481368077026404d803b102100fe01f80ce808f3c7400884e4808300b402d401b8b9201c2006c01f07e21bac00681890035003637583f1003e006c010819d086a003401083f10dd6006a006c6eb07e200b40068041008e012419a90fa809301545264047a15a015485e40418836039201fc02d0786011a019c66f0379003620d875308c21c4401688c705a2248414782a10636003410782f701be14ec05185990e861a1c01991c3007e02640238153019d00fe04480cb0dea197421540338076154404d80bb09ba035200dc58100aa0742006c0c107860322003c007001a05cc35182971056006c0f08365046d006e00382970bb200340b9825b0035009e06885730edd006e1da800d0242001a006c139000d0026079802a800f0024003801f03a1002600387130335001e00380090082001c004801b221a190c2634007800e003401780330d460134838810f09c60d6402490ad007e02e4015802701de0232013c4150b8a009c2188ddb127e0e3c02e4049817200ac2af801501e100ce003800d005e006c3218033095a4212019c6430d4602e401585c500ee149c2af801508fa03c4323813c80370024030400780361054003401b806601f400d40338022006e006802f007e02e4015801b00923c7400c8f2d082a00cc79a867f1e72014c02bd1f100b9014e295839305ca034a024c02f003614ac006803f017200ac053804904ba023c02e84e3013a025a024c0b90056013485684e315e603c4124805c8067210401980571e39006e00d81d11fbe003c371401b801a006c02e80b9005603cc0cd803d02a23f2200dc415001a00fc3538ddb0cfe42e41678f38801b00fc05c802b03aa003400b801b0092074473f846901ba3e8404b855b097614444ba805d0b6a00cc0478387243601b4416401b801a006c01f80b903aa038433f802b012a014c0e840959d921744889403f817e08840748095003600fc06280be807f02fc07480090442075401f80c31fc903a60e080be818708840e08019012902fe05f80a71569002601680e900120d5c797400981ea03a4016841b0012004c75f90af0186050a07ac02d01d22ad2078c0b9005612040778f1d04be04f2077c25d04c642d2075cd1b02e208fc29740e9878e19fc35180e902ea444a074c41b002a006c07480c3009903a6351802d0c8605d438740078092001a073c017004d00d60088fde8003000401a40e5800204a206fc0010c99037600087da81b300040d040d78002383206ac0010291034e00084fc81a3000441140cf80020f8200fc001003d0336000846a819300043d040c780021892011c0010045030e000833c8183000428d40078002001a05fcf2f00223f8205cc0010519017602e8fed00324452021c10b008502de203811c816b2a0c55340298e1a00a2058c037005502a600081c480bb3fb400080170022002c85d8f3b1d96383422b805c814f000429e40a58002164a01fc095020e013401f825f04ba105c05380a503b5029e01687130f720004053828d0055029e09e8420814b00041198006807f013404f800f007e02940638001016a007c017859d099e3c5a052c001005a029405a801f0f7600647db86c71df502967308ec51cfe120c34e852901ce0e6474e409f80021d7204ac6b900021d7487d408d82063f2203bc6430d7101be0058ebe80c711b48804059880e0ffc13c8acc800b1c8c1544001814e035c0008005006e02c47f240058002029c06b8005008302bc7f240058002010406b8005120e1a8c0ad804d0d02005c812400180021c4c020800511a500060008059008200144838037099501660008181014e034c8428fdf00b2444c04f867f0056442464880768003029c000806303823f8402080050cfe241c7f540638082005c031804d0d46056a031c001014e010406b806182aa032401e4001800200dc02086a302b602ca000c001006e01040698005120e1a8c030800d0d0206e474740618082056c0264001800201040e080a90df9000602086a90002029c00289070142023202cc3bd0083035c02880b7014a033c06980050182010402c9045210643f4030802b1032441c32f811901e63aea030c041014a01647ee86a1000200447954059818202940698059210e19fc84780bf01a603040528059210e02dc06790330ab601043c9909115f22ba408c847d105a3a7202cc00500c216f40308041016e029406980d700b2171c3928fed0002004479d405980c2010405280d700de018c096800100b23fb40b68f3a80b3016405b80a506ce02543618fe71df6197c0f38552812b0294067816d002e00f411a8f1c80c701bc05280cf00c605b404a80cd016e0294015805900c2156c2e78294812b016405280cf20a202e479d406f80b2010405b80a5019e035c04a812d00dd025602c8041016e0294067809500df00ac03180c320a2))) (q (ReplayFast.packedGroup 5 0x1402f8a66800b01540058005013e00140038187001601fc00280070d46020c01b868102690016005801d000a005c010804d1f96031c052852921821cdc78f4021800a00dc2368782803b003400b90c3006e018a002c0030012001400e802121f61abc7664021801a005c07b807f08da3aea00ec01d000600240e085ee800b000c0048017006e001200bc01105d1004e526801180060704004400f8142002e0018009801a002c02f80091479002e01b800b08da2ad2005c00d006e11b400f81551561002602a8039000e002401b800b009a011406b400b800e002400b86a301061bf2004c007006e02d2002c04d020e136c53890bc8007000c005800d000a105400d8003003a1a0c003867f1fd63f747f2836b23e2116c7f38fed0056170c0048fa10ab62ba457c8067007a198446e807500d2022a004c00d0d06001c00d8fdd0cfe3fac22d802b1fca10548f88fed0b860dac7f38719064a0ccc1ac8c751df602a404b84bb08ca09ac46287e910ca1de41c7878b005d001600d8003003a1a0c2ea400380361a0c001803d001a006c34180031cfe3b0c00c8ebd082a003c8f8805d02fe00ac2e180a9012e12ec5b8850b0a4200140174003801a006c341801100063f94056800d028602ba001c01b0d06004404b800f0012107400c800301023bea001c6830006015c341800300261d540154013801a12ec20e8b71052a1ee40e8854f005205da004c0110036003c34180131fbe10540a191f11f923fb404382230011004e341801b0026074435c8219004a0002009c011028602ca008c6830022006c00980810041004e00680131fc9004600d80110041004e01180128043003401186831df63ccc00c8f2d002720b422b8a7b0042031c3068487010a1a32007c01b0cfe1a0c764867f0d063fac217800f0032004c22b80210d2608640734021801a29ec22b85ab04ee2a3c398805d072a002200dc00d00a1004e0718064801f064c006c02d07e2003c006831700820032007c055001b00840078a4d0019003e010800d07e21e1410f800d002e008401586eb005e12fc02e800d007e025c0ea8461005a3f847f3867f00d61f0c7f58fa1002600cc00d8efb01c217fc24b86cb07d5003601f8021009a00dc38f803b004200fc0268037004e118400680018002443a006c021007e013401b83f108c2010c02e845d001a00bc018809700323f9c00780ed1cfe03ac45f403b872a00aa018c021007e013401b802d1fc200c4013c047004200fc026803707e2050c38f80cd0a6e03ec03c82f1043e035c02785ff0c2e009c01d4047804200fc02680370286106c8db803c807f00b41f8803f0072) (q (ReplayFast.packedGroup 2 0xdc0004003800e003c003800d002a002c01b805d002e244401780030012133c080807b1e69005e01b8017003e00ba00bc0191f6e16747f34015806e046c02e400d800e0034007c00f0161003600680370016005400c8efb003e00bc3dd85c3078211f400c84d31fce1a5c049400b801a00dc21e4007801a) (ReplayFast.packedGroup 1 0x50036004c008800708da001c01b80030002024401b8f2d006e00d2000c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37941 : (runProg 6 (evenMask 217) (s37941,get4 s37941 0) p37941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h50 h51 h57 h67 h74 h89 h114 h116 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37941 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3256,(R Z7249 u74 74),(R u65 Z28 65)⟩,⟨Z1017,Z4833,Z1017,Z1017⟩,⟨(R u96 Z1649 96),Z5502,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),Z6438,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z320,Z3521,Z7410,Z320⟩,⟨Z1151,Z4960,Z1151,Z1151⟩,⟨Z1930,Z5838,Z1930,Z1930⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6752 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z545,Z3762,Z7571,Z545⟩,⟨Z1360,Z5058,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6056,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2866 u52 52),(R Z6908 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z697,Z4164,Z7777,Z697⟩,⟨(R u89 Z1509 89),Z5211,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2235,Z6234,Z2235,Z2235⟩,⟨Z3055,Z7097,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3326,(R Z7271 u74 74),(R u2 Z153 2)⟩,⟨Z1042,Z4889,Z1042,Z1042⟩,⟨(R (R Z1733 u33 33) u50 50),Z5646,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6486,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z356,Z3595,Z7454,Z356⟩,⟨(R u119 Z1193 119),Z4983,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1963,Z5871,Z1963,Z1963⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6784,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z599,Z3852,Z7604,Z599⟩,⟨(R u89 Z1400 89),Z5083,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2136,Z6100,Z2136,Z2136⟩,⟨Z2946,Z6949,Z2946,Z2946⟩⟩,⟨⟨Z747,Z4404,Z747,Z747⟩,⟨(R u96 Z1546 96),Z5259,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z6290,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7175 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3399,Z7313,(R u65 Z227 65)⟩,⟨Z1101,Z4923,Z1101,Z1101⟩,⟨Z1845,Z5712,Z1845,Z1845⟩,⟨(R u112 Z2437 112),Z6594,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z391,Z3663,Z7504,Z391⟩,⟨(R u96 Z1238 96),Z5006,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1999,Z5974,Z1999,Z1999⟩,⟨Z2764,Z6810,Z2764,Z2764⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3872,Z7649,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1431 32),Z5139,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z6162,Z2179,Z2179⟩,⟨(R Z2993 u114 114),Z6974,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z775,Z4664,Z775,Z775⟩,⟨(R u32 Z1578 32),Z5293,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2311,Z6338,Z2311,Z2311⟩,⟨Z3158,(R Z7195 u74 74),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z281,Z3449,Z7362,Z281⟩,⟨Z1129,Z4939,Z1129,Z1129⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5749,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),Z6718,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z475,Z3704,Z7538,Z475⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5030,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u48 Z2035 48),Z6018,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2821 119),Z6848,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z666,Z4016,Z7736,Z666⟩,⟨Z1480,Z5173,Z1480,Z1480⟩,⟨Z2209,(R Z6196 u74 74),Z2209,Z2209⟩,⟨(R Z3022 u57 57),Z7034,(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4755,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1627 32),Z5379,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,Z6376,Z2340,Z2340⟩,⟨Z3206,(R Z7218 u74 74),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R u48 (R u32 Z3274 32) 48),(R Z7255 u74 74),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u116 Z1022 116),Z4854,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u96 Z1653 96),Z5537,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),Z6448,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z330,Z3527,Z7415,Z330⟩,⟨(R Z1173 u55 55),Z4969,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1937,Z5852,Z1937,Z1937⟩,⟨(R u116 Z2673 116),(R Z6757 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z554,Z3813,Z7588,Z554⟩,⟨Z1379,Z5063,Z1379,Z1379⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6068,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z6914 u74 74),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z721,Z4212,Z7790,Z721⟩,⟨Z1516,Z5224,Z1516,Z1516⟩,⟨Z2239,Z6246,Z2239,Z2239⟩,⟨(R Z3078 u52 52),Z7102,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨Z184,Z3335,(R Z7285 u74 74),Z184⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4902,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5662,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u48 Z2409 48),Z6534,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z366,Z3615,Z7466,Z366⟩,⟨(R u32 Z1203 32),Z4991,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1970,Z5883,Z1970,Z1970⟩,⟨(R u113 Z2726 113),Z6792,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z613 u74 74),Z3860,Z7610,(R Z613 u74 74)⟩,⟨Z1404,Z5100,Z1404,Z1404⟩,⟨Z2145,Z6110,Z2145,Z2145⟩,⟨Z2965,Z6957,Z2965,Z2965⟩⟩,⟨⟨Z762,Z4496,Z762,Z762⟩,⟨(R u96 Z1556 96),Z5263,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z6300,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3132,(R Z7180 u74 74),Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3427,Z7323,(R u65 Z237 65)⟩,⟨Z1112,Z4927,Z1112,Z1112⟩,⟨(R u116 Z1850 116),Z5724,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2459 48),Z6612,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z404,Z3670,Z7522,Z404⟩,⟨(R u96 Z1245 96),Z5012,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2007,Z5982,Z2007,Z2007⟩,⟨Z2774,Z6816,Z2774,Z2774⟩⟩,⟨⟨Z648,Z3876,Z7653,Z648⟩,⟨(R u96 Z1445 96),Z5143,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),(R Z6174 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z2998 u114 114),Z6992,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4708,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1582 32),Z5305,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2315,Z6350,Z2315,Z2315⟩,⟨Z3167,(R Z7202 u74 74),Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z288,Z3455,Z7368,Z288⟩,⟨Z1137,Z4943,Z1137,Z1137⟩,⟨Z1900,Z5785,Z1900,Z1900⟩,⟨(R u112 Z2480 112),Z6733,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z518,Z3715,Z7544,Z518⟩,⟨(R Z1328 u25 25),Z5035,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2045 48),Z6026,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2828 119),Z6854,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z670,Z4056,Z7741,Z670⟩,⟨(R Z1488 u25 25),Z5185,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2218,(R Z6203 u74 74),Z2218,Z2218⟩,⟨Z3031,(R Z7041 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z967,Z4766,Z967,Z967⟩,⟨(R u32 Z1633 32),Z5453,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2345,Z6398,Z2345,Z2345⟩,⟨Z3211,(R Z7224 u74 74),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),(R u112 (R u96 Z3300 96) 112),(R Z7260 u74 74),(R u2 (R u1 Z40 1) 2)⟩,⟨Z1027,Z4871,Z1027,Z1027⟩,⟨(R u96 Z1657 96),Z5580,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2387 112),Z6462,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z346,Z3533,Z7422,Z346⟩,⟨(R u119 Z1181 119),Z4973,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1950,Z5859,Z1950,Z1950⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6763 u74 74),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z562 u67 67),Z3828,Z7594,(R Z562 u67 67)⟩,⟨(R u89 Z1388 89),Z5067,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2113,Z6076,Z2113,Z2113⟩,⟨(R u113 Z2927 113),Z6919,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z736,Z4236,Z7852,Z736⟩,⟨(R u32 Z1522 32),Z5236,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z6260,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3088,Z7128,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3382,(R Z7292 u74 74),(R (R Z188 u66 66) u67 67)⟩,⟨Z1077,Z4907,Z1077,Z1077⟩,⟨(R u51 Z1782 51),Z5694,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2429 112),Z6552,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z377,Z3619,Z7493,Z377⟩,⟨(R u32 Z1216 32),Z4995,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1974,Z5951,Z1974,Z1974⟩,⟨Z2750,Z6797,Z2750,Z2750⟩⟩,⟨⟨Z618,Z3864,Z7617,Z618⟩,⟨Z1413,Z5110,Z1413,Z1413⟩,⟨Z2159,Z6120,Z2159,Z2159⟩,⟨Z2975,Z6963,Z2975,Z2975⟩⟩,⟨⟨Z766,Z4568,Z766,Z766⟩,⟨(R u96 Z1560 96),Z5267,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),Z6314,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3150,(R Z7186 u74 74),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z247,Z3436,Z7331,Z247⟩,⟨Z1119,Z4931,Z1119,Z1119⟩,⟨Z1857,Z5738,Z1857,Z1857⟩,⟨(R u48 Z2465 48),Z6678,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R u65 Z447 65),Z3680,Z7528,(R u65 Z447 65)⟩,⟨(R u89 Z1284 89),Z5016,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u119 Z2015 119),Z5992,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z2781 u114 114),Z6828,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z653,Z3880,Z7659,Z653⟩,⟨(R u96 Z1452 96),Z5147,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2192,(R Z6179 u74 74),Z2192,Z2192⟩,⟨Z3006,Z6999,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4736,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1602 96),Z5310,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2326,Z6362,Z2326,Z2326⟩,⟨Z3180,(R Z7207 u74 74),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3465,Z7398,(R Z295 u66 66)⟩,⟨Z1141,Z4947,Z1141,Z1141⟩,⟨Z1911,Z5809,Z1911,Z1911⟩,⟨(R u112 Z2484 112),Z6739,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3733,Z7550,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1335 89),Z5044,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2058 112),(R Z6036 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6876,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z678,Z4076,Z7747,Z678⟩,⟨(R u89 Z1498 89),Z5193,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2226,(R Z6214 u74 74),Z2226,Z2226⟩,⟨Z3038,(R Z7051 u74 74),Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4782,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1640 32),Z5476,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),Z6410,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3235 u55 55),(R Z7229 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3318,(R Z7265 u74 74),(R u2 (R u1 Z44 1) 2)⟩,⟨(R u116 Z1031 116),Z4881,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5603,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2401,Z6474,Z2401,Z2401⟩⟩,⟨⟨(R Z351 u67 67),Z3564,Z7446,(R Z351 u67 67)⟩,⟨Z1188,Z4978,Z1188,Z1188⟩,⟨Z1956,Z5866,Z1956,Z1956⟩,⟨(R u113 Z2712 113),Z6769,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z586,Z3832,Z7598,Z586⟩,⟨Z1395,Z5071,Z1395,Z1395⟩,⟨Z2131,Z6092,Z2131,Z2131⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6936,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z740,Z4296,Z740,Z740⟩,⟨(R u32 Z1532 32),Z5253,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z6276,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,Z7138,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3393,Z7308,(R Z192 u67 67)⟩,⟨(R Z1091 u81 81),Z4914,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5701,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2433 112),Z6572,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z382,Z3654,Z7499,Z382⟩,⟨(R u96 Z1229 96),Z5000,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1981,(R Z5962 u74 74),Z1981,Z1981⟩,⟨(R (R Z2757 u50 50) u53 53),Z6805,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z634,Z3868,Z7643,Z634⟩,⟨(R u32 Z1420 32),Z5127,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6142,Z2167,Z2167⟩,⟨Z2984,Z6969,Z2984,Z2984⟩⟩,⟨⟨Z771,Z4628,Z771,Z771⟩,⟨(R u32 Z1574 32),Z5284,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2305,Z6322,Z2305,Z2305⟩,⟨Z3154,(R Z7190 u74 74),Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z263,Z3443,Z7353,Z263⟩,⟨Z1125,Z4935,Z1125,Z1125⟩,⟨(R u116 Z1864 116),Z5744,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2472 112),Z6688,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u2 Z470 2),Z3697,Z7532,(R u2 Z470 2)⟩,⟨(R u89 Z1296 89),Z5020,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R u119 Z2020 119),Z6000,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2786 u114 114),Z6843,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z658,Z3884,Z7672,Z658⟩,⟨Z1466,Z5163,Z1466,Z1466⟩,⟨Z2203,(R Z6186 u74 74),Z2203,Z2203⟩,⟨(R u51 Z3016 51),Z7004,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z920,Z4749,Z920,Z920⟩,⟨(R u96 Z1606 96),Z5362,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2331,Z6370,Z2331,Z2331⟩,⟨Z3189,(R Z7213 u74 74),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z300,Z3514,Z7403,Z300⟩,⟨Z1145,Z4951,Z1145,Z1145⟩,⟨Z1922,Z5815,Z1922,Z1922⟩,⟨(R u113 Z2516 113),(R Z6748 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z539,Z3758,Z7566,Z539⟩,⟨(R u89 Z1342 89),Z5053,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2067 112),Z6046,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2840,(R Z6903 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z692,Z4100,Z7768,Z692⟩,⟨(R u89 Z1504 89),Z5197,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2230,(R Z6224 u74 74),Z2230,Z2230⟩,⟨(R Z3047 u115 115),Z7085,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z1010,Z4808,Z1010,Z1010⟩,⟨(R u96 Z1645 96),Z5484,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),Z6420,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u119 Z3252 119),(R Z7235 u74 74),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R u119 Z3257 119),(R Z7250 u74 74),(R u65 Z30 65)⟩,⟨Z1018,Z4848,Z1018,Z1018⟩,⟨(R u96 Z1650 96),Z5505,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),Z6440,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3522,Z7411,(R (R Z321 u3 3) u5 5)⟩,⟨Z1160,Z4966,Z1160,Z1160⟩,⟨Z1931,Z5840,Z1931,Z1931⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6754 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z548,Z3763,Z7575,Z548⟩,⟨Z1368,Z5059,Z1368,Z1368⟩,⟨(R u112 Z2076 112),Z6062,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z6909 u74 74),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z705,Z4172,Z7779,Z705⟩,⟨(R u89 Z1510 89),Z5213,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2236,Z6236,Z2236,Z2236⟩,⟨Z3056,Z7098,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3328,(R Z7273 u74 74),(R u2 Z154 2)⟩,⟨Z1044,Z4896,Z1044,Z1044⟩,⟨Z1749,Z5649,Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z6487,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z357,Z3596,Z7456,Z357⟩,⟨(R u119 Z1194 119),Z4985,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1966,Z5872,Z1966,Z1966⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6785,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z600,Z3854,Z7605,Z600⟩,⟨(R u89 Z1401 89),Z5091,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2139,(R Z6102 u74 74),Z2139,Z2139⟩,⟨Z2958,Z6950,Z2958,Z2958⟩⟩,⟨⟨Z748,Z4408,Z748,Z748⟩,⟨(R u96 Z1547 96),Z5260,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),Z6294,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7176 u74 74),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3422,Z7318,(R u65 Z231 65)⟩,⟨Z1102,Z4924,Z1102,Z1102⟩,⟨Z1846,Z5720,Z1846,Z1846⟩,⟨(R u48 Z2456 48),Z6596,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z392,Z3665,Z7505,Z392⟩,⟨(R u96 Z1241 96),Z5007,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2002 u55 55),Z5976,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2768,Z6811,Z2768,Z2768⟩⟩,⟨⟨Z645,Z3873,Z7650,Z645⟩,⟨(R u32 Z1432 32),Z5140,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z6166,Z2183,Z2183⟩,⟨(R Z2994 u114 114),Z6975,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z777,Z4676,Z777,Z777⟩,⟨(R u32 Z1579 32),Z5298,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2312,Z6342,Z2312,Z2312⟩,⟨Z3163,(R Z7197 u74 74),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z282,Z3451,Z7363,Z282⟩,⟨Z1131,Z4940,Z1131,Z1131⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5750,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2477 112),Z6721,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u2 Z476 2),Z3706,Z7539,(R u2 Z476 2)⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5031,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u48 Z2038 48),Z6020,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2822 119),Z6849,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z667,Z4028,Z7738,Z667⟩,⟨Z1481,Z5178,Z1481,Z1481⟩,⟨Z2210,(R Z6198 u74 74),Z2210,Z2210⟩,⟨Z3026,Z7036,Z3026,Z3026⟩⟩,⟨⟨Z936,Z4757,Z936,Z936⟩,⟨(R u32 Z1628 32),Z5380,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2342,Z6383,Z2342,Z2342⟩,⟨Z3207,(R Z7219 u74 74),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),(R u48 (R u32 Z3280 32) 48),(R Z7256 u74 74),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨(R u96 Z1654 96),Z5540,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),Z6455,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z340,Z3528,Z7416,Z340⟩,⟨Z1175,Z4970,Z1175,Z1175⟩,⟨Z1943,Z5855,Z1943,Z1943⟩,⟨(R u116 Z2674 116),(R Z6759 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z557,Z3823,Z7589,Z557⟩,⟨Z1380,Z5064,Z1380,Z1380⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6070,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z2885 116),(R Z6915 u74 74),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R Z723 u74 74),Z4220,Z7796,(R Z723 u74 74)⟩,⟨Z1519,Z5225,Z1519,Z1519⟩,⟨Z2240,Z6248,Z2240,Z2240⟩,⟨(R u116 Z3080 116),Z7104,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨Z185,Z3337,(R Z7286 u74 74),Z185⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4903,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5671,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u48 Z2410 48),Z6536,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z372,Z3616,Z7489,Z372⟩,⟨(R u32 Z1209 32),Z4992,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1971,Z5895,Z1971,Z1971⟩,⟨Z2734,Z6793,Z2734,Z2734⟩⟩,⟨⟨(R Z614 u74 74),Z3861,Z7611,(R Z614 u74 74)⟩,⟨Z1405,Z5101,Z1405,Z1405⟩,⟨Z2146,Z6112,Z2146,Z2146⟩,⟨(R (R Z2967 u50 50) u57 57),Z6959,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z763,Z4500,Z763,Z763⟩,⟨(R u96 Z1557 96),Z5264,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),Z6302,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3133,(R Z7181 u74 74),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3432,Z7325,(R u65 Z238 65)⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨(R u116 Z1852 116),Z5727,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2461 48),Z6622,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z405,Z3672,Z7523,Z405⟩,⟨(R u96 Z1247 96),Z5013,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2009 119),Z5989,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2775,Z6817,Z2775,Z2775⟩⟩,⟨⟨Z650,Z3877,Z7655,Z650⟩,⟨(R u96 Z1446 96),Z5144,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),(R Z6175 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2999,Z6993,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4716,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1599 96),Z5306,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2316,Z6352,Z2316,Z2316⟩,⟨Z3175,(R Z7203 u74 74),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z289,Z3456,Z7369,Z289⟩,⟨Z1138,Z4944,Z1138,Z1138⟩,⟨Z1901,Z5788,Z1901,Z1901⟩,⟨(R u112 Z2481 112),Z6734,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z519,Z3716,Z7545,Z519⟩,⟨(R Z1329 u25 25),Z5036,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2047 48),Z6028,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2829 119),Z6855,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z671,Z4060,Z7743,Z671⟩,⟨(R Z1489 u25 25),Z5186,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2223,(R Z6204 u74 74),Z2223,Z2223⟩,⟨Z3032,(R Z7043 u74 74),Z3032,Z3032⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4767,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1635 32),Z5455,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2346,Z6400,Z2346,Z2346⟩,⟨Z3223,(R Z7225 u74 74),Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R u112 (R u96 Z3306 96) 112),(R Z7262 u74 74),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u116 Z1028 116),Z4874,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u96 Z1658 96),Z5583,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2388 112),Z6464,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R Z347 u67 67),Z3534,Z7432,(R Z347 u67 67)⟩,⟨(R u119 Z1184 119),Z4974,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1951,Z5862,Z1951,Z1951⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6764,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z563 u67 67),Z3829,Z7595,(R Z563 u67 67)⟩,⟨(R u89 Z1389 89),Z5068,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2116,Z6084,Z2116,Z2116⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6923,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z737,Z4240,Z737,Z737⟩,⟨(R u32 Z1523 32),Z5242,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6264,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u116 Z3092 116),Z7129,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3384,Z7294,(R (R Z189 u66 66) u67 67)⟩,⟨Z1078,Z4910,Z1078,Z1078⟩,⟨Z1796,Z5696,Z1796,Z1796⟩,⟨(R u112 Z2430 112),Z6560,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z378,Z3620,Z7494,Z378⟩,⟨(R u32 Z1218 32),Z4996,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1975,Z5954,Z1975,Z1975⟩,⟨Z2754,Z6798,Z2754,Z2754⟩⟩,⟨⟨Z621,Z3865,Z7624,Z621⟩,⟨(R u32 Z1414 32),Z5114,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2161,Z6122,Z2161,Z2161⟩,⟨Z2978,Z6964,Z2978,Z2978⟩⟩,⟨⟨Z767,Z4596,Z767,Z767⟩,⟨(R u96 Z1561 96),Z5268,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),Z6316,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3151,(R Z7187 u74 74),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3437,Z7334,(R u2 Z258 2)⟩,⟨Z1121,Z4932,Z1121,Z1121⟩,⟨(R u116 Z1858 116),Z5741,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2466 48),Z6680,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z3682,Z7529,(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1290 89),Z5017,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2016,Z5994,Z2016,Z2016⟩,⟨(R Z2782 u114 114),Z6839,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z654,Z3881,Z7662,Z654⟩,⟨(R u96 Z1456 96),Z5152,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2193,(R Z6180 u74 74),Z2193,Z2193⟩,⟨(R u51 Z3007 51),Z7000,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4740,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1603 96),Z5312,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2327,Z6364,Z2327,Z2327⟩,⟨Z3181,(R Z7208 u74 74),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3503,Z7399,(R Z296 u66 66)⟩,⟨Z1142,Z4948,Z1142,Z1142⟩,⟨Z1912,Z5810,Z1912,Z1912⟩,⟨(R u112 Z2485 112),Z6740,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3735,Z7551,(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1337 89),Z5046,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2061 112),Z6040,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6883,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z679,Z4084,Z7751,Z679⟩,⟨(R u89 Z1499 89),Z5194,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2227,(R Z6215 u74 74),Z2227,Z2227⟩,⟨Z3041,Z7055,Z3041,Z3041⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4802,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1642 32),Z5478,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z6412,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3236 u55 55),(R Z7230 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3320,(R Z7267 u74 74),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u116 Z1034 116),Z4883,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5607,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2402 48),Z6475,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z352 u67 67),Z3566,Z7451,(R Z352 u67 67)⟩,⟨(R u119 Z1189 119),Z4979,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z1957,Z5867,Z1957,Z1957⟩,⟨(R u113 Z2713 113),Z6779,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z588,Z3842,Z7600,Z588⟩,⟨(R u89 Z1397 89),Z5072,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2133,Z6095,Z2133,Z2133⟩,⟨(R u113 Z2936 113),Z6944,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z741,Z4300,Z741,Z741⟩,⟨(R u32 Z1533 32),Z5256,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z6282,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z7144,Z3109,Z3109⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3394,Z7310,(R u65 Z221 65)⟩,⟨(R Z1093 u81 81),Z4916,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R (R Z1817 u67 67) u115 115),Z5704,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2434 112),Z6574,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z383,Z3658,Z7500,Z383⟩,⟨(R u96 Z1232 96),Z5001,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1990,(R Z5964 u74 74),Z1990,Z1990⟩,⟨(R Z2758 u53 53),Z6806,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3869,Z7644,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1425 32),Z5133,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z6150,Z2168,Z2168⟩,⟨Z2985,Z6970,Z2985,Z2985⟩⟩,⟨⟨Z772,Z4632,Z772,Z772⟩,⟨(R u32 Z1575 32),Z5287,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2306,Z6324,Z2306,Z2306⟩,⟨Z3155,(R Z7192 u74 74),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z267,Z3445,Z7354,Z267⟩,⟨Z1126,Z4936,Z1126,Z1126⟩,⟨Z1866,Z5745,Z1866,Z1866⟩,⟨(R u112 Z2473 112),Z6703,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z471,Z3699,Z7534,Z471⟩,⟨(R u89 Z1299 89),Z5021,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u119 Z2022 119),Z6002,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 Z2815 119),Z6845,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z659,Z3885,Z7686,Z659⟩,⟨Z1474,Z5164,Z1474,Z1474⟩,⟨Z2204,(R Z6188 u74 74),Z2204,Z2204⟩,⟨(R u51 Z3017 51),Z7007,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4750,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1607 96),Z5368,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z6371,Z2332,Z2332⟩,⟨Z3190,(R Z7214 u74 74),Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z308,Z3515,Z7404,Z308⟩,⟨Z1146,Z4952,Z1146,Z1146⟩,⟨Z1923,Z5816,Z1923,Z1923⟩,⟨(R u113 Z2518 113),(R Z6749 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z541,Z3759,Z7568,Z541⟩,⟨Z1348,Z5055,Z1348,Z1348⟩,⟨(R u112 Z2070 112),Z6048,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2862 u52 52) u55 55),(R Z6904 u74 74),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z693,Z4104,Z7769,Z693⟩,⟨(R u89 Z1505 89),Z5198,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2231,(R Z6226 u74 74),Z2231,Z2231⟩,⟨(R Z3049 u115 115),Z7086,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z1014 u52 52),Z4811,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1646 96),Z5486,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),Z6422,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3253,(R Z7236 u74 74),Z3253,Z3253⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3260,(R Z7252 u74 74),(R u65 Z32 65)⟩,⟨(R u116 Z1019 116),Z4850,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u96 Z1651 96),Z5507,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z6444,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3524,Z7413,(R (R Z326 u3 3) u5 5)⟩,⟨Z1162,Z4967,Z1162,Z1162⟩,⟨Z1932,Z5845,Z1932,Z1932⟩,⟨(R u116 Z2671 116),(R Z6755 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z550,Z3764,Z7576,Z550⟩,⟨Z1370,Z5060,Z1370,Z1370⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨(R u119 Z2870 119),(R Z6910 u74 74),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z706,Z4192,Z7780,Z706⟩,⟨(R u89 Z1511 89),Z5217,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2237,Z6240,Z2237,Z2237⟩,⟨Z3075,Z7099,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z158,Z3331,(R Z7276 u74 74),Z158⟩,⟨(R (R Z1063 u5 5) u17 17),Z4897,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1759 u114 114),Z5652,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2407 48),Z6488,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z359,Z3613,Z7459,Z359⟩,⟨Z1195,Z4986,Z1195,Z1195⟩,⟨Z1968,Z5875,Z1968,Z1968⟩,⟨(R u113 Z2724 113),Z6786,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z611,Z3858,Z7607,Z611⟩,⟨(R u89 Z1402 89),Z5093,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2141,(R Z6104 u74 74),Z2141,Z2141⟩,⟨Z2959,Z6951,Z2959,Z2959⟩⟩,⟨⟨Z749,Z4452,Z749,Z749⟩,⟨(R u96 Z1548 96),Z5261,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),Z6296,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7178 u74 74),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3424,Z7320,(R u65 Z232 65)⟩,⟨Z1104,Z4925,Z1104,Z1104⟩,⟨(R u116 Z1847 116),Z5721,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2457 48),Z6600,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z401,Z3666,Z7510,Z401⟩,⟨(R u96 Z1242 96),Z5010,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨Z2769,Z6813,Z2769,Z2769⟩⟩,⟨⟨Z646,Z3874,Z7651,Z646⟩,⟨(R u96 Z1440 96),Z5141,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z6168,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z2996 u114 114),Z6980,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4696,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1580 32),Z5303,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2313,Z6346,Z2313,Z2313⟩,⟨Z3164,(R Z7200 u74 74),Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z283,Z3452,Z7365,Z283⟩,⟨Z1133,Z4941,Z1133,Z1133⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5751,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2478 112),Z6722,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u2 Z477 2),Z3708,Z7541,(R u2 Z477 2)⟩,⟨Z1307,Z5033,Z1307,Z1307⟩,⟨(R u48 Z2039 48),Z6022,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2823 119),Z6851,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z668,Z4032,Z7739,Z668⟩,⟨Z1482,Z5183,Z1482,Z1482⟩,⟨Z2212,(R Z6200 u74 74),Z2212,Z2212⟩,⟨Z3028,(R Z7039 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z941,Z4759,Z941,Z941⟩,⟨(R u32 Z1629 32),Z5414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2343,Z6384,Z2343,Z2343⟩,⟨Z3208,(R Z7220 u74 74),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R u48 (R u32 Z3283 32) 48),(R Z7257 u74 74),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u116 Z1024 116),Z4858,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u96 Z1655 96),Z5541,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),Z6459,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z341,Z3530,Z7420,Z341⟩,⟨(R u119 Z1178 119),Z4971,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1946,Z5856,Z1946,Z1946⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6761 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z559 u67 67),Z3826,Z7590,(R Z559 u67 67)⟩,⟨(R Z1381 u25 25),Z5065,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6072,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2921 113),(R Z6916 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z724,Z4224,Z7798,Z724⟩,⟨(R u32 Z1520 32),Z5230,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨(R u116 Z3086 116),Z7105,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨Z186,Z3339,(R Z7290 u74 74),Z186⟩,⟨Z1070,Z4904,Z1070,Z1070⟩,⟨(R (R Z1763 u66 66) u114 114),Z5679,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u48 Z2411 48),Z6540,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z374,Z3617,Z7491,Z374⟩,⟨(R u32 Z1210 32),Z4993,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1972,Z5934,Z1972,Z1972⟩,⟨Z2748,Z6794,Z2748,Z2748⟩⟩,⟨⟨Z616,Z3862,Z7615,Z616⟩,⟨Z1406,Z5103,Z1406,Z1406⟩,⟨Z2156,Z6114,Z2156,Z2156⟩,⟨(R (R Z2968 u50 50) u57 57),Z6961,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4512,Z764,Z764⟩,⟨(R u96 Z1558 96),Z5265,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z6304,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3138,(R Z7183 u74 74),Z3138,Z3138⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3433,Z7329,(R u65 Z239 65)⟩,⟨Z1115,Z4929,Z1115,Z1115⟩,⟨(R u116 Z1854 116),Z5732,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2462 48),Z6636,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R u65 Z443 65),Z3675,Z7524,(R u65 Z443 65)⟩,⟨(R u89 Z1281 89),Z5014,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u119 Z2013 119),Z5990,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2776,Z6819,Z2776,Z2776⟩⟩,⟨⟨Z651,Z3878,Z7657,Z651⟩,⟨(R u96 Z1450 96),Z5145,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),(R Z6176 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u51 Z3004 51),Z6994,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4720,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1600 96),Z5308,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2318,Z6354,Z2318,Z2318⟩,⟨Z3176,(R Z7205 u74 74),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z293,Z3460,Z7376,Z293⟩,⟨Z1139,Z4945,Z1139,Z1139⟩,⟨Z1906,Z5796,Z1906,Z1906⟩,⟨(R u112 Z2482 112),Z6735,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z522,Z3719,Z7547,Z522⟩,⟨(R Z1330 u25 25),Z5040,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2048 48),(R Z6034 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2833 119),Z6861,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z676,Z4068,Z7745,Z676⟩,⟨Z1490,Z5189,Z1490,Z1490⟩,⟨Z2224,(R Z6206 u74 74),Z2224,Z2224⟩,⟨Z3035,(R Z7044 u74 74),Z3035,Z3035⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4773,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u32 Z1636 32),Z5459,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2347,Z6402,Z2347,Z2347⟩,⟨(R Z3233 u55 55),(R Z7226 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R u112 (R u96 Z3309 96) 112),(R Z7263 u74 74),(R u2 (R u1 Z42 1) 2)⟩,⟨Z1029,Z4875,Z1029,Z1029⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2389 112),Z6467,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3536,Z7444,(R Z348 u67 67)⟩,⟨Z1186,Z4976,Z1186,Z1186⟩,⟨Z1954,Z5864,Z1954,Z1954⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6765,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R Z564 u67 67),Z3830,Z7596,(R Z564 u67 67)⟩,⟨(R u89 Z1390 89),Z5069,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2121,Z6090,Z2121,Z2121⟩,⟨(R u113 Z2930 113),Z6932,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z738,Z4248,Z738,Z738⟩,⟨(R u32 Z1530 32),Z5243,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z6268,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,Z7130,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3385,Z7299,(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1089 u81 81),Z4911,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1812 u115 115),Z5697,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2431 112),Z6564,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z379,Z3632,Z7496,Z379⟩,⟨(R u32 Z1219 32),Z4997,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1976,Z5956,Z1976,Z1976⟩,⟨(R (R Z2755 u50 50) u53 53),Z6799,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z622,Z3866,Z7630,Z622⟩,⟨(R u32 Z1418 32),Z5116,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2162,Z6134,Z2162,Z2162⟩,⟨Z2979,Z6966,Z2979,Z2979⟩⟩,⟨⟨Z768,Z4600,Z768,Z768⟩,⟨Z1572,Z5272,Z1572,Z1572⟩,⟨Z2295,Z6318,Z2295,Z2295⟩,⟨Z3152,(R Z7188 u74 74),Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z261,Z3439,Z7335,Z261⟩,⟨Z1122,Z4933,Z1122,Z1122⟩,⟨Z1859,Z5742,Z1859,Z1859⟩,⟨(R u48 Z2468 48),Z6684,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R u65 Z450 65),Z3684,Z7530,(R u65 Z450 65)⟩,⟨(R u89 Z1292 89),Z5018,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2018,Z5996,Z2018,Z2018⟩,⟨(R Z2783 u114 114),Z6840,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z656,Z3882,Z7670,Z656⟩,⟨(R u96 Z1457 96),Z5157,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2198,(R Z6182 u74 74),Z2198,Z2198⟩,⟨(R u51 Z3008 51),Z7001,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z883,Z4745,Z883,Z883⟩,⟨(R u96 Z1604 96),Z5342,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2328,Z6366,Z2328,Z2328⟩,⟨Z3182,(R Z7210 u74 74),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3510,Z7401,(R Z298 u66 66)⟩,⟨Z1143,Z4949,Z1143,Z1143⟩,⟨Z1918,Z5813,Z1918,Z1918⟩,⟨(R u112 Z2487 112),Z6741,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3741,Z7559,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1338 89),Z5049,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2064 112),Z6042,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6888,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z680,Z4092,Z7752,Z680⟩,⟨Z1502,Z5195,Z1502,Z1502⟩,⟨Z2228,(R Z6216 u74 74),Z2228,Z2228⟩,⟨Z3044,Z7072,Z3044,Z3044⟩⟩,⟨⟨Z989,Z4804,Z989,Z989⟩,⟨(R u96 Z1643 96),Z5479,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),Z6416,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u119 Z3248 119),(R Z7231 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3322,(R Z7269 u74 74),Z141⟩,⟨(R u116 Z1035 116),Z4884,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1712,Z5624,Z1712,Z1712⟩,⟨(R u48 Z2403 48),Z6476,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z353,Z3572,Z7452,Z353⟩,⟨(R u119 Z1190 119),Z4981,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1959,Z5868,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z6780,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z590,Z3845,Z7602,Z590⟩,⟨(R u89 Z1398 89),Z5077,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2134,Z6098,Z2134,Z2134⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6946,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z742,Z4352,Z742,Z742⟩,⟨(R u32 Z1534 32),Z5257,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z6286,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,(R Z7173 u74 74),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3395,Z7311,(R u65 Z225 65)⟩,⟨(R Z1094 u81 81),Z4921,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1818,Z5706,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z6576,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z385,Z3660,Z7502,Z385⟩,⟨(R u96 Z1235 96),Z5002,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1992,Z5968,Z1992,Z1992⟩,⟨(R (R Z2759 u50 50) u53 53),Z6808,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3870,Z7645,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1426 32),Z5137,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6158,Z2170,Z2170⟩,⟨Z2988,Z6972,Z2988,Z2988⟩⟩,⟨⟨Z773,Z4652,Z773,Z773⟩,⟨(R u32 Z1576 32),Z5290,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,Z6330,Z2308,Z2308⟩,⟨Z3156,(R Z7193 u74 74),Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z276,Z3446,Z7355,Z276⟩,⟨Z1127,Z4937,Z1127,Z1127⟩,⟨Z1871,Z5746,Z1871,Z1871⟩,⟨(R u112 Z2474 112),(R Z6714 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z472,Z3701,Z7536,Z472⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5028,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u119 Z2023 119),Z6004,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 Z2816 119),Z6846,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z660,Z3886,Z7733,Z660⟩,⟨Z1475,Z5167,Z1475,Z1475⟩,⟨Z2205,(R Z6194 u74 74),Z2205,Z2205⟩,⟨Z3018,Z7009,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4751,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1608 96),Z5375,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z6372,Z2333,Z2333⟩,⟨Z3193,(R Z7215 u74 74),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z309,Z3517,Z7406,Z309⟩,⟨Z1147,Z4956,Z1147,Z1147⟩,⟨Z1924,Z5834,Z1924,Z1924⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6750 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩⟩,⟨⟨Z542,Z3760,Z7569,Z542⟩,⟨Z1351,Z5056,Z1351,Z1351⟩,⟨(R u112 Z2071 112),Z6052,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2864 u55 55),(R Z6905 u74 74),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z694,Z4124,Z7774,Z694⟩,⟨Z1507,Z5199,Z1507,Z1507⟩,⟨Z2232,(R Z6228 u74 74),Z2232,Z2232⟩,⟨(R Z3050 u115 115),Z7088,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z1015 u52 52),Z4812,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u96 Z1647 96),Z5487,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),Z6424,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3254 119),(R Z7237 u74 74),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3264,(R Z7254 u74 74),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z1021,Z4852,Z1021,Z1021⟩,⟨(R u96 Z1652 96),Z5508,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),Z6446,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z329,Z3525,Z7414,Z329⟩,⟨Z1165,Z4968,Z1165,Z1165⟩,⟨Z1934,Z5849,Z1934,Z1934⟩,⟨(R u116 Z2672 116),(R Z6756 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z551,Z3810,Z7577,Z551⟩,⟨Z1377,Z5062,Z1377,Z1377⟩,⟨Z2084,Z6067,Z2084,Z2084⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z6912 u74 74),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨(R Z720 u74 74),Z4200,Z7781,(R Z720 u74 74)⟩,⟨Z1512,Z5221,Z1512,Z1512⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨(R Z3077 u52 52),Z7100,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨Z159,Z3333,(R Z7277 u74 74),Z159⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4900,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1760 u66 66),Z5658,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u48 Z2408 48),Z6492,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z360,Z3614,Z7460,Z360⟩,⟨Z1201,Z4990,Z1201,Z1201⟩,⟨Z1969,Z5879,Z1969,Z1969⟩,⟨(R u113 Z2725 113),Z6791,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z612 u74 74),Z3859,Z7609,(R Z612 u74 74)⟩,⟨Z1403,Z5097,Z1403,Z1403⟩,⟨Z2144,Z6108,Z2144,Z2144⟩,⟨Z2962,Z6952,Z2962,Z2962⟩⟩,⟨⟨Z761,Z4492,Z761,Z761⟩,⟨(R u96 Z1549 96),Z5262,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z6298,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7179 u74 74),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3425,Z7322,(R u65 Z233 65)⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨Z1848,Z5723,Z1848,Z1848⟩,⟨(R u48 Z2458 48),Z6604,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z403,Z3668,Z7511,Z403⟩,⟨(R u96 Z1244 96),Z5011,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2006 119),Z5980,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2770,Z6815,Z2770,Z2770⟩⟩,⟨⟨Z647,Z3875,Z7652,Z647⟩,⟨(R u96 Z1444 96),Z5142,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),(R Z6172 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2997 u114 114),Z6981,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4704,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1581 32),Z5304,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2314,Z6348,Z2314,Z2314⟩,⟨Z3166,(R Z7201 u74 74),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z287,Z3454,Z7367,Z287⟩,⟨Z1134,Z4942,Z1134,Z1134⟩,⟨Z1899,Z5752,Z1899,Z1899⟩,⟨(R u112 Z2479 112),Z6729,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z512,Z3710,Z7543,Z512⟩,⟨Z1324,Z5034,Z1324,Z1324⟩,⟨(R u48 Z2044 48),Z6024,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2827 119),Z6853,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z669,Z4044,Z7740,Z669⟩,⟨Z1486,Z5184,Z1486,Z1486⟩,⟨Z2217,(R Z6202 u74 74),Z2217,Z2217⟩,⟨Z3029,(R Z7040 u74 74),Z3029,Z3029⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4763,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u32 Z1632 32),Z5417,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2344,Z6396,Z2344,Z2344⟩,⟨Z3210,(R Z7222 u74 74),Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R u48 (R u32 Z3284 32) 48),(R Z7258 u74 74),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u116 Z1025 116),Z4867,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u96 Z1656 96),Z5557,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2386 112),Z6460,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z342,Z3531,Z7421,Z342⟩,⟨Z1180,Z4972,Z1180,Z1180⟩,⟨Z1948,Z5857,Z1948,Z1948⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6762 u74 74),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z560 u67 67),Z3827,Z7592,(R Z560 u67 67)⟩,⟨(R Z1383 u25 25),Z5066,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2110,Z6075,Z2110,Z2110⟩,⟨(R u113 Z2924 113),Z6918,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z735,Z4232,Z7801,Z735⟩,⟨(R u32 Z1521 32),Z5233,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,Z6258,Z2242,Z2242⟩,⟨(R u116 Z3087 116),Z7106,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨Z187,Z3341,(R Z7291 u74 74),Z187⟩,⟨Z1071,Z4905,Z1071,Z1071⟩,⟨Z1765,Z5692,Z1765,Z1765⟩,⟨(R u112 Z2428 112),Z6544,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z375,Z3618,Z7492,Z375⟩,⟨(R u32 Z1215 32),Z4994,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1973,Z5943,Z1973,Z1973⟩,⟨Z2749,Z6796,Z2749,Z2749⟩⟩,⟨⟨(R Z617 u74 74),Z3863,Z7616,(R Z617 u74 74)⟩,⟨Z1411,Z5104,Z1411,Z1411⟩,⟨Z2158,Z6116,Z2158,Z2158⟩,⟨(R (R Z2971 u50 50) u57 57),Z6962,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z765,Z4536,Z765,Z765⟩,⟨(R u96 Z1559 96),Z5266,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z6310,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3146,(R Z7185 u74 74),Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z244,Z3434,Z7330,Z244⟩,⟨Z1116,Z4930,Z1116,Z1116⟩,⟨(R u116 Z1856 116),Z5733,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2463 48),Z6648,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z3677,Z7526,(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1283 89),Z5015,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2014,Z5991,Z2014,Z2014⟩,⟨Z2780,Z6820,Z2780,Z2780⟩⟩,⟨⟨Z652,Z3879,Z7658,Z652⟩,⟨(R u96 Z1451 96),Z5146,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,(R Z6178 u74 74),Z2189,Z2189⟩,⟨Z3005,Z6996,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4732,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1601 96),Z5309,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2319,Z6356,Z2319,Z2319⟩,⟨Z3179,(R Z7206 u74 74),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3462,Z7397,(R Z294 u66 66)⟩,⟨Z1140,Z4946,Z1140,Z1140⟩,⟨Z1907,Z5801,Z1907,Z1907⟩,⟨(R u112 Z2483 112),Z6738,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z531,Z3724,Z7549,Z531⟩,⟨Z1333,Z5042,Z1333,Z1333⟩,⟨(R u48 Z2050 48),(R Z6035 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6867,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z677,Z4072,Z7746,Z677⟩,⟨(R u89 Z1497 89),Z5192,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2225,(R Z6208 u74 74),Z2225,Z2225⟩,⟨Z3037,(R Z7050 u74 74),Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4779,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u32 Z1638 32),Z5463,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3234,(R Z7228 u74 74),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),(R u112 (R u96 Z3310 96) 112),(R Z7264 u74 74),(R u2 (R u1 Z43 1) 2)⟩,⟨(R u116 Z1030 116),Z4878,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5597,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2390 112),Z6468,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3540,Z7445,(R Z349 u67 67)⟩,⟨(R u119 Z1187 119),Z4977,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1955,Z5865,Z1955,Z1955⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6766,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z567,Z3831,Z7597,Z567⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2130,Z6091,Z2130,Z2130⟩,⟨(R u113 Z2933 113),Z6933,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z739,Z4288,Z739,Z739⟩,⟨(R u32 Z1531 32),Z5247,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z6274,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,Z7137,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3392,Z7307,(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1090 u81 81),Z4913,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5699,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),Z6568,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z380,Z3635,Z7498,Z380⟩,⟨(R u32 Z1221 32),Z4999,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z5960,Z1977,Z1977⟩,⟨(R (R Z2756 u50 50) u53 53),Z6804,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z628,Z3867,Z7631,Z628⟩,⟨(R u32 Z1419 32),Z5122,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6138,Z2164,Z2164⟩,⟨Z2982,Z6968,Z2982,Z2982⟩⟩,⟨⟨Z769,Z4620,Z769,Z769⟩,⟨(R u32 Z1573 32),Z5280,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2300,Z6320,Z2300,Z2300⟩,⟨Z3153,(R Z7189 u74 74),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z262,Z3441,Z7341,Z262⟩,⟨Z1124,Z4934,Z1124,Z1124⟩,⟨(R u116 Z1860 116),Z5743,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2471 48),Z6686,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z3688,Z7531,(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1293 89),Z5019,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u119 Z2019 119),Z5998,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2785 u114 114),Z6841,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z657,Z3883,Z7671,Z657⟩,⟨(R u96 Z1458 96),Z5160,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2202,(R Z6184 u74 74),Z2202,Z2202⟩,⟨Z3009,Z7002,Z3009,Z3009⟩⟩,⟨⟨Z894,Z4746,Z894,Z894⟩,⟨(R u96 Z1605 96),Z5353,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2330,Z6368,Z2330,Z2330⟩,⟨Z3184,(R Z7212 u74 74),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3512,Z7402,(R Z299 u66 66)⟩,⟨Z1144,Z4950,Z1144,Z1144⟩,⟨Z1920,Z5814,Z1920,Z1920⟩,⟨(R u113 Z2515 113),Z6747,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3756,Z7564,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1340 89),Z5050,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2065 112),Z6044,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z6902 u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z681,Z4096,Z7753,Z681⟩,⟨(R u89 Z1503 89),Z5196,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2229,(R Z6223 u74 74),Z2229,Z2229⟩,⟨(R Z3046 u115 115),Z7082,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z992,Z4807,Z992,Z992⟩,⟨(R u96 Z1644 96),Z5480,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),Z6418,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3251 119),(R Z7233 u74 74),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3324,(R Z7270 u74 74),(R u2 Z152 2)⟩,⟨Z1036,Z4887,Z1036,Z1036⟩,⟨Z1723,Z5645,Z1723,Z1723⟩,⟨(R u48 Z2404 48),Z6482,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z354,Z3589,Z7453,Z354⟩,⟨(R u119 Z1192 119),Z4982,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1960,Z5870,Z1960,Z1960⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6783,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z591,Z3848,Z7603,Z591⟩,⟨(R u89 Z1399 89),Z5078,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2135,Z6099,Z2135,Z2135⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6947,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z746,Z4400,Z746,Z746⟩,⟨(R u32 Z1535 32),Z5258,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z6288,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3121,(R Z7174 u74 74),Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3397,Z7312,(R u65 Z226 65)⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨(R Z1844 u52 52),Z5707,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2436 112),Z6584,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z386,Z3661,Z7503,Z386⟩,⟨(R u96 Z1236 96),Z5004,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z1998 u55 55),Z5970,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2763,Z6809,Z2763,Z2763⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3871,Z7647,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1430 32),Z5138,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z6160,Z2176,Z2176⟩,⟨Z2991,Z6973,Z2991,Z2991⟩⟩,⟨⟨Z774,Z4656,Z774,Z774⟩,⟨(R u32 Z1577 32),Z5292,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2310,Z6332,Z2310,Z2310⟩,⟨Z3157,(R Z7194 u74 74),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z277,Z3447,Z7360,Z277⟩,⟨Z1128,Z4938,Z1128,Z1128⟩,⟨Z1873,Z5748,Z1873,Z1873⟩,⟨(R u112 Z2475 112),Z6717,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u2 Z473 2),Z3703,Z7537,(R u2 Z473 2)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5029,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2025,Z6012,Z2025,Z2025⟩,⟨(R u119 Z2817 119),Z6847,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z665,Z3984,Z7734,Z665⟩,⟨Z1476,Z5172,Z1476,Z1476⟩,⟨Z2208,(R Z6195 u74 74),Z2208,Z2208⟩,⟨(R u51 Z3019 51),Z7020,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4753,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1624,Z5376,Z1624,Z1624⟩,⟨Z2334,Z6374,Z2334,Z2334⟩,⟨Z3205,(R Z7217 u74 74),Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z310,Z3519,Z7409,Z310⟩,⟨Z1148,Z4958,Z1148,Z1148⟩,⟨Z1925,Z5837,Z1925,Z1925⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6751 u74 74),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z544,Z3761,Z7570,Z544⟩,⟨(R Z1359 u74 74),Z5057,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2073 112),Z6054,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z6907 u74 74),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z695,Z4148,Z7775,Z695⟩,⟨Z1508,Z5203,Z1508,Z1508⟩,⟨Z2234,(R Z6230 u74 74),Z2234,Z2234⟩,⟨(R Z3051 u115 115),Z7093,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z1016,Z4827,Z1016,Z1016⟩,⟨(R u96 Z1648 96),Z5501,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),Z6432,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3255 119),(R Z7248 u74 74),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37941 ok37941)
