import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s29042 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 133053122248883) (lf 1107974028549603342) (lf 133053122248883) (lf 133053122248883)) (node (lf 1522266157712302098) (lf 135249460641806) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 68727329169461) (lf 882803390747803698) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44531361898509) (lf 9371864809538799108124) (lf 44531361898509) (lf 44531361898509)) (node (lf 138001394393267) (lf 1157562556342026308) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885001) (lf 91269800181786) (lf 16711885001) (lf 16711885001)) (node (lf 2072701) (lf 1071965570348187718) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 9371909854331165917228) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 135249057988616) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 134154512400466) (lf 14967070927) (lf 14967070927)) (lf 3293455)) (node (node (lf 6789194545579406164104) (lf 9371927876426256826426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 51132458688525) (lf 90169349013516) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 7305793448880598712356) (lf 16846250187) (lf 16846250187)) (lf 3424585))) (node (node (node (lf 13745036271621) (lf 9371864802941729341456) (lf 13745036271621) (lf 13745036271621)) (node (lf 134702859460773) (lf 14094180434) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206611) (lf 8781388847497343172622) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 9076707909254282559538) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5570453523) (lf 8043564129339985739806) (lf 5570453523) (lf 5570453523)) (node (lf 4094074925) (lf 1157555960211685458) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 115459727441956) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634747966) (lf 9076897073632771997770) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270365) (lf 9298077843139431333934) (lf 270365) (lf 270365)) (node (lf 11953868503918762827780) (lf 9224110701968642834440) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1827037) (lf 738675008532152346) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 103365905588388) (lf 9371927887421373104206) (lf 103365905588388) (lf 103365905588388)) (node (lf 61028197556295) (lf 9002704739286475030540) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 909817291930681380) (lf 69826438094895) (lf 69826438094895)) (lf 3342675))) (node (node (node (lf 900812294652559497) (lf 6346391615862070296604) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 9076653869361651925158) (lf 1157559254988521498) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104422856315822162) (lf 9002812826777043746830) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372058511608756486326) (lf 8781541999571487998020) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269787) (lf 9371864810638310735902) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 1126035157578367094) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 107764085456946) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881518900173848766) (lf 9224480056511715786868) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517413531813) (lf 9371864822732938641460) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 7453367386077380771848) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 7748524308352129875994) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 1071953480082833550) (lf 9372081028500401651824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439694991) (lf 7748434228663000907788) (lf 122609439694991) (lf 122609439694991)) (node (lf 9372026984762366017710) (lf 9224443983734231646244) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3244399))) (node (node (node (lf 918828892453732493) (lf 8043555121041219354652) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416639129) (lf 1157559255793827878) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 7748542316153569624078) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 1098986069003436100) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983952629915) (lf 8855220876281263800364) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819226783) (lf 7748272096877392019464) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 137452107808836) (lf 14832804045) (lf 14832804045)) (lf 3285391)) (node (node (lf 1384489) (lf 9372062982216054931510) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 9076743914961557405704) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 7305658340891777351716) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 16174686381) (lf 141296640294924) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 9002956940865608237068) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 7748524314949199642662) (lf 16443662547) (lf 16443662547)) (lf 3424633)))) (node (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 64324987412517) (lf 11006148641) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970954121427) (lf 7305604285601620901902) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028053) (lf 9224254840246463135794) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82209907429036952849055752) (lf 9150566931048665137180) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001528610971) (lf 1157555959406379078) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978075) (lf 111061009776666) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 9003083073541012045894) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10551960982613844549646) (lf 9372026947921477763116) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1450145) (lf 7748326140072920563720) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 16509747308) (lf 17114587351) (lf 17114587351)) (lf 3490065)) (node (node (lf 19998916652) (lf 9372062984415078187066) (lf 19998916652) (lf 19998916652)) (node (lf 114912724082885) (lf 108861046964236) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194605) (lf 8781532974780047196196) (lf 7584194605) (lf 7584194605)) (lf 3244363))) (node (node (node (lf 40134925950981) (lf 6862891440528599253016) (lf 40134925950981) (lf 40134925950981)) (node (lf 31339772796967) (lf 15973228654) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416787) (lf 7231871352502177021966) (lf 16443416787) (lf 16443416787)) (node (lf 136905775538391) (lf 9002956961756329164850) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295670941) (lf 9371765731446508404766) (lf 14295670941) (lf 14295670941)) (node (lf 8389107757) (lf 141303216980076) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 135250937036836) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889967) (lf 1108000964973789266) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319069) (lf 9371873826633658515502) (lf 1319069) (lf 1319069)) (node (lf 14228717765) (lf 7748380183268449107976) (lf 14228717765) (lf 14228717765)) (node (lf 1826977) (lf 9224110711864247484442) (lf 1826977) (lf 1826977)) (lf 3522847)) (node (node (lf 846773498580074636) (lf 9372026969911710318676) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197523471) (lf 7453223273088327909388) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735787) (lf 9224281854147646013476) (lf 140203907735787) (lf 140203907735787)) (lf 3424599))) (node (node (node (lf 42334217707533) (lf 6862900449926877265948) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974220161190) (lf 1157533966891794468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804250415315) (lf 7453367389375915655182) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 7748542345840383574084) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738724379) (lf 8855419026968287068190) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 5682227753418909384712) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 11946262578) (lf 6241869901) (lf 6241869901)) (lf 1056889)) (node (node (lf 12081004709) (lf 9371846809433940754486) (lf 12081004709) (lf 12081004709)) (node (lf 13490512069) (lf 9002893888271801679880) (lf 13490512069) (lf 13490512069)) (node (lf 892997) (lf 945840591391571994) (lf 892997) (lf 892997)) (lf 3195187)) (node (node (lf 3288719377) (lf 137449759055994) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297862) (lf 7305793435686459179020) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 7231925408891845099558) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3375473))) (node (node (node (lf 43433863553039) (lf 6863008536317934354460) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 1157532868319674418) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 945833994321805326) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140459) (lf 9076897070334237114436) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 33537051025421) (lf 9371765739143089799212) (lf 33537051025421) (lf 33537051025421)) (node (lf 516153) (lf 9076437670186895654920) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 130855172161606) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 10920724719606218129416) (lf 9298077849736501100602) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410416455883) (lf 9003083039456151584776) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711999657) (lf 8781397866791225835556) (lf 16711999657) (lf 16711999657)) (lf 3506497)) (node (node (lf 1466419) (lf 10805690382) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 9003083041655174840332) (lf 16174948559) (lf 16174948559)) (node (lf 16577880243) (lf 909818391442309158) (lf 16577880243) (lf 16577880243)) (lf 3539321)))) (node (node (node (node (lf 1171593) (lf 6862891436130552741904) (lf 1171593) (lf 1171593)) (node (lf 103915996995749) (lf 17248337958) (lf 103915996995749) (lf 103915996995749)) (node (lf 133055538446547) (lf 9002704740385986658318) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135043461982863572) (lf 8781541989675883348018) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 97316510998665) (lf 9372080982320913285148) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227824150620029082) (lf 1157562556476244038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072694859) (lf 134150754304026) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 8781596046065551425610) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365592719) (lf 9150404811357684154414) (lf 122608365592719) (lf 122608365592719)) (node (lf 1613893) (lf 7231862342004387381256) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 137454926381166) (lf 17114587295) (lf 17114587295)) (lf 3473689)) (node (node (lf 4094009381) (lf 8855419052257054507084) (lf 4094009381) (lf 4094009381)) (node (lf 121509793849485) (lf 134149814779916) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389501005) (lf 7453376408669798318116) (lf 8389501005) (lf 8389501005)) (lf 3391821))) (node (node (node (lf 10268844169) (lf 7895981166252251250712) (lf 10268844169) (lf 10268844169)) (node (lf 101717107957927) (lf 16510099574) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 8781397854696597929998) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775308983) (lf 1107983372787744818) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14228553884) (lf 7822257243650597011486) (lf 14228553884) (lf 14228553884)) (node (lf 12685107373) (lf 137449758998636) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356763) (lf 108862791794726) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578824383) (lf 9076897078030818508882) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 24741763391493) (lf 9371927869829187059758) (lf 24741763391493) (lf 24741763391493)) (node (lf 179226167279687) (lf 7453286321284087955464) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 7305712378589747757082) (lf 1810593) (lf 1810593)) (lf 3227943)) (node (node (lf 7449468967) (lf 9298239994716249522262) (lf 7449468967) (lf 7449468967)) (node (lf 131405666967755) (lf 9002749775282748817420) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 9076743930354720194596) (lf 140203907735759) (lf 140203907735759)) (lf 3375457))) (node (node (node (lf 95118293082253) (lf 7822131141761518780444) (lf 95118293082253) (lf 95118293082253)) (node (lf 8120639543) (lf 1157560355171254308) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 9002893891570336563214) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130777) (lf 9076707919149887209540) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738707987) (lf 9372080983420424912926) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341855) (lf 630578721870413832) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 137450899849266) (lf 8389369941) (lf 8389369941)) (lf 2105593)) (node (node (lf 161631296618535) (lf 9371873831031705026614) (lf 161631296618535) (lf 161631296618535)) (node (lf 13490512009) (lf 891787500258377736) (lf 13490512009) (lf 13490512009)) (node (lf 565285) (lf 1071941381092376602) (lf 565285) (lf 565285)) (lf 3326259)) (node (node (lf 3288670225) (lf 141296371859464) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 7453376395475658784780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 9224173768856100552742) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3482023))) (node (node (node (lf 10671497359) (lf 7600896313666168111132) (lf 10671497359) (lf 10671497359)) (node (lf 1531963) (lf 1157560356110778418) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1071934784022609934) (lf 8120901657) (lf 8120901657)) (node (lf 138005018534075) (lf 909835983628353606) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10537361549) (lf 7600977387255553949740) (lf 10537361549) (lf 10537361549)) (node (lf 1564861) (lf 97865662087176) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 115462277578826) (lf 8523604059) (lf 8523604059)) (lf 3514795)) (node (node (lf 11879653543) (lf 9371873833230728282170) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398221003) (lf 6567680478356856487948) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16711753897) (lf 7305712384087305895972) (lf 16711753897) (lf 16711753897)) (lf 3195205)) (node (node (lf 1378133375302656018) (lf 891801246435426318) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 16174948553) (lf 91268994875406) (lf 16174948553) (lf 16174948553)) (node (lf 9224480056519836713138) (lf 1071947978162143270) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277179)))) (node (node (node (node (lf 1630351) (lf 6420241635954756255760) (lf 1630351) (lf 1630351)) (node (lf 16443154611) (lf 13288874054) (lf 16443154611) (lf 16443154611)) (node (lf 119311307530437) (lf 7305649321597894688782) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982617780) (lf 7748542335944778924082) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7674638256168252850312) (lf 6862963501421172195358) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094124085) (lf 1157555959674814538) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 97867541135396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204125884) (lf 1098989367538319434) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 8191210140627843104910) (lf 9150422825756193669166) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899512325) (lf 738665112927502344) (lf 4899512325) (lf 4899512325)) (node (lf 761945) (lf 7231862351899992031258) (lf 761945) (lf 761945)) (lf 3293467)) (node (node (lf 59926403915789) (lf 9372081008709192351820) (lf 59926403915789) (lf 59926403915789)) (node (lf 990906280989769868) (lf 7231817308207136849932) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 9002902910864219226148) (lf 1957999) (lf 1957999)) (lf 3195219))) (node (node (node (lf 13490135177) (lf 9371864807339775852568) (lf 13490135177) (lf 13490135177)) (node (lf 135802505322675) (lf 1157522971104264218) (lf 135802505322675) (lf 135802505322675)) (node (lf 1761367) (lf 7453286324582622838798) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 9224471013028577312818) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028833030774792) (lf 9150422816960100646942) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058205) (lf 1126030759531855982) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 130853024677926) (lf 138003407790235) (lf 138003407790235)) (node (lf 140203773386943) (lf 1126030756914511980) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3557138469) (lf 9372080992216517935150) (lf 3557138469) (lf 3557138469)) (node (lf 14430052551) (lf 9002812823478508863496) (lf 14430052551) (lf 14430052551)) (node (lf 2105553) (lf 7748515301152875118618) (lf 2105553) (lf 2105553)) (lf 3424553)) (node (node (lf 131404458746023) (lf 9298239996915272777818) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439695047) (lf 7305658327697637818380) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773452495) (lf 1107975676206350372) (lf 140203773452495) (lf 140203773452495)) (lf 3490145))) (node (node (node (lf 94568470151309) (lf 9150296715071022415900) (lf 94568470151309) (lf 94568470151309)) (node (lf 8120639529) (lf 1157533967026012198) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568621101266) (lf 7748524301755060109326) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056315) (lf 9002956971651933814852) (lf 2056315) (lf 2056315))) (node (node (lf 102815008792731) (lf 9372026945722454507560) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 6051171642093026263048) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 13154222148) (lf 14832853205) (lf 14832853205)) (lf 3219847)) (node (node (lf 11745435815) (lf 9371909859828724056118) (lf 11745435815) (lf 11745435815)) (node (lf 119310502109321) (lf 909801898767892488) (lf 119310502109321) (lf 119310502109321)) (node (lf 1892519) (lf 9076870025646728658970) (lf 1892519) (lf 1892519)) (lf 3522871)) (node (node (lf 11879702697) (lf 1157515273583230988) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 9002902897670079692812) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 882796793678037030) (lf 16174948529) (lf 16174948529)) (lf 3277175))) (node (node (node (lf 13892837519) (lf 8855274910680699322396) (lf 13892837519) (lf 13892837519)) (node (lf 67623924949019) (lf 1157555959272161348) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 9076870019049658892302) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501002938) (lf 945864780647383110) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12684861581) (lf 9371873825534146887724) (lf 12684861581) (lf 12684861581)) (node (lf 2105535) (lf 115457848393736) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 135253487173706) (lf 8523604047) (lf 8523604047)) (lf 3244301)) (node (node (lf 11879653541) (lf 9371909862027747311674) (lf 11879653541) (lf 11879653541)) (node (lf 128657491869899) (lf 639588120148426764) (lf 128657491869899) (lf 128657491869899)) (node (lf 136354878521512) (lf 8781451909986754379812) (lf 136354878521512) (lf 136354878521512)) (lf 3260743)) (node (node (lf 133603213615283) (lf 141296774512654) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618231379) (lf 115458251046926) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867061) (lf 9224471006431507546150) (lf 68727597867061) (lf 68727597867061)) (lf 3416479))))) (node (node (node (node (node (lf 17314234372) (lf 3383707) (lf 17314234372) (lf 17314234372)) (node (lf 133053390684339) (lf 1157560353694859278) (lf 133053390684339) (lf 133053390684339)) (node (lf 1522266157846519826) (lf 137448483930126) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 136905641320629) (lf 8781532982476628590642) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44533509398537) (lf 8043708243428550230044) (lf 44533509398537) (lf 44533509398537)) (node (lf 138001394393243) (lf 1157536168196784198) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 97866870046746) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084845) (lf 1098987168515063878) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52228882915343) (lf 8855419034664868462636) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 137448081276936) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 135254024044626) (lf 17114587355) (lf 17114587355)) (lf 3408145)) (node (node (lf 3959808045) (lf 9150666026733141884986) (lf 3959808045) (lf 3959808045)) (node (lf 59928551710733) (lf 91268860657676) (lf 59928551710733) (lf 59928551710733)) (node (lf 137454927306954) (lf 7453367401470543560740) (lf 137454927306954) (lf 137454927306954)) (lf 3457353))) (node (node (node (lf 22541129293829) (lf 9372026932528314974224) (lf 22541129293829) (lf 22541129293829)) (node (lf 16443154597) (lf 17248698450) (lf 16443154597) (lf 16443154597)) (node (lf 14832804051) (lf 9002749776382260445198) (lf 14832804051) (lf 14832804051)) (node (lf 69826975031351) (lf 9224281861844227407922) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12147990681) (lf 6862999530218191224862) (lf 12147990681) (lf 12147990681)) (node (lf 4094074909) (lf 1157559258746617938) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 11006738468) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 9224471026222716846154) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270361) (lf 8855364992568851546158) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 6567788562548890320904) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 8781388854094412939290) (lf 1827033) (lf 1827033)) (lf 3408159)) (node (node (lf 96768634421388) (lf 9298239990318203011150) (lf 96768634421388) (lf 96768634421388)) (node (lf 43435743043599) (lf 6567779557548658819084) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648379043718479918) (lf 8781559996377811468324) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3391829))) (node (node (node (lf 1155085) (lf 6420178592157042720796) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311026) (lf 1157562553523453978) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 12618104422856315822150) (lf 9076599803072016171022) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 2039929) (lf 9002902928456405270596) (lf 2039929) (lf 2039929))) (node (node (lf 17044376608787) (lf 8043708244528061857822) (lf 17044376608787) (lf 17044376608787)) (node (lf 4228341807) (lf 1157562559697469558) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 108863597101106) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 2105473)) (node (node (lf 98967590600869) (lf 9372026952319524274228) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101460473106039078920) (lf 7748515291257270468616) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1990891) (lf 891797395863027738) (lf 1990891) (lf 1990891)) (lf 3260715)) (node (node (lf 1071961176731410574) (lf 9372081032898448162936) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717199) (lf 801717706734059532) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 9076897052742051069988) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391))) (node (node (node (lf 1171471) (lf 6862972507520915324956) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 1157560355305472038) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 909805197302775822) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936701104186) (lf 1107993268392394820) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 119859250954395) (lf 9297942734051098345516) (lf 119859250954395) (lf 119859250954395)) (node (lf 17114325167) (lf 639585921125171208) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 111063962566726) (lf 16980353237) (lf 16980353237)) (lf 3293443)) (node (node (lf 31338833174565) (lf 9372080996614564446262) (lf 31338833174565) (lf 31338833174565)) (node (lf 181424653697099) (lf 1098953083654602760) (lf 181424653697099) (lf 181424653697099)) (node (lf 16577781927) (lf 7453232293481722200100) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 11879653521) (lf 1157555955514064908) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 9076743917160580661260) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 891803992932794406) (lf 16443662515) (lf 16443662515)) (lf 3449251)))) (node (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950966136868) (lf 11007172644) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119861130461395) (lf 7748326143371455447054) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104933028021) (lf 7453376416366379712562) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 79724190736521) (lf 9298140883638609985564) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001260109979) (lf 1157559257941311558) (lf 138001260109979) (lf 138001260109979)) (node (lf 52232909905947) (lf 115459056353306) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366077) (lf 9076897071433748742214) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 105014032031887) (lf 9372080991117006307372) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 693629116653715464) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 16778215532) (lf 14967038111) (lf 14967038111)) (lf 3522833)) (node (node (lf 19998916654) (lf 9372026963314640552008) (lf 19998916654) (lf 19998916654)) (node (lf 114912724082829) (lf 115458116829196) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930637) (lf 9002893903664964468772) (lf 68727060930637) (lf 68727060930637)) (lf 3260747))) (node (node (node (lf 22541666230281) (lf 8043483061248158040088) (lf 22541666230281) (lf 22541666230281)) (node (lf 34638307680295) (lf 17248927854) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 7305658328797149446158) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775538359) (lf 9224317890641246437426) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12080873624) (lf 7379535385880762466334) (lf 12080873624) (lf 12080873624)) (node (lf 8389107741) (lf 134151224066156) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 137449960325156) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578889951) (lf 1126015363751706706) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1319065) (lf 9150548926545760272430) (lf 1319065) (lf 1319065)) (node (lf 14228750533) (lf 747672312182259720) (lf 14228750533) (lf 14228750533)) (node (lf 1810649) (lf 7305658335394219212826) (lf 1810649) (lf 1810649)) (lf 3309861)) (node (node (lf 1433647) (lf 9298140915524447191126) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 7748371178268217606156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 945846088949710884) (lf 132507192090831) (lf 132507192090831)) (lf 3539287))) (node (node (node (lf 42334217805837) (lf 7379409283991684235292) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 141298250907684) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415303) (lf 7748515294555805351950) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070710259286072) (lf 909834884116725828) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 32437673615379) (lf 9150566932148176764958) (lf 32437673615379) (lf 32437673615379)) (node (lf 8523341879) (lf 6051162634893771505672) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 130853829984306) (lf 8389369947) (lf 8389369947)) (lf 1056881)) (node (node (lf 1368103) (lf 9371864823832450269238) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 9076680864566774104072) (lf 110514274869385) (lf 110514274869385)) (node (lf 892965) (lf 8781596019677272358938) (lf 892965) (lf 892965)) (lf 3227955)) (node (node (lf 7583703087) (lf 1157503178686709768) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 7748515293456293724172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 7305712385186817523750) (lf 1974385) (lf 1974385)) (lf 3408241))) (node (node (node (lf 43433863667727) (lf 8043600157037493141532) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524441) (lf 141299190431794) (lf 12416524441) (lf 12416524441)) (node (lf 5973385241) (lf 8781596013080202592270) (lf 5973385241) (lf 5973385241)) (node (lf 139105067163867) (lf 9224471022924181962820) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10478164998020239958042) (lf 8043618180232095678508) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516145) (lf 84671522357256) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 134153707094086) (lf 1826911) (lf 1826911)) (lf 3416479)) (node (node (lf 97318121824421) (lf 8043708259921224646714) (lf 97318121824421) (lf 97318121824421)) (node (lf 129206509478091) (lf 9224479997138087886856) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081609) (lf 9002758795676143108132) (lf 16712081609) (lf 16712081609)) (lf 3522881)) (node (node (lf 32439284441139) (lf 17248141326) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 9076870017950147264524) (lf 14027432137) (lf 14027432137)) (node (lf 16846315731) (lf 8781559997477323096102) (lf 16846315731) (lf 16846315731)) (lf 3187075)))) (node (node (node (node (lf 1368201) (lf 8043483056850111528976) (lf 1368201) (lf 1368201)) (node (lf 12685058227) (lf 11946696754) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 6125057700878335901710) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863540) (lf 9002902918560800620594) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 114908697043081) (lf 6862945487022662680606) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004373065261210) (lf 945866983227408458) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 50033349713947) (lf 135250265948186) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245757) (lf 9002956974950468698186) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 855771900802187406) (lf 7896044228741662457902) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 46734412161093) (lf 7305649318299359805448) (lf 46734412161093) (lf 46734412161093)) (node (lf 9371950412022486253726) (lf 135256305746036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3490073)) (node (node (lf 3020201997) (lf 9298140910026889052236) (lf 3020201997) (lf 3020201997)) (node (lf 114912724033677) (lf 135249326424076) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 7748524313849688014884) (lf 8389500973) (lf 8389500973)) (lf 3457357))) (node (node (node (lf 11342585993) (lf 6862972505321892069400) (lf 11342585993) (lf 11342585993)) (node (lf 135802102669491) (lf 17248993398) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804037) (lf 9002758783581515202574) (lf 14832804037) (lf 14832804037)) (node (lf 140204310421719) (lf 1125997771565662258) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 116560313417880) (lf 7896044219945569435678) (lf 116560313417880) (lf 116560313417880)) (node (lf 12685107357) (lf 141304022384748) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 111061815083046) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204310388959) (lf 9224471030620763357266) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3020234789) (lf 9298239972726016966702) (lf 3020234789) (lf 3020234789)) (node (lf 179226167328839) (lf 7748434226463977652232) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 7748434236359582302234) (lf 1777873) (lf 1777873)) (lf 3260711)) (node (node (lf 7449468943) (lf 9372026971011221946454) (lf 7449468943) (lf 7449468943)) (node (lf 114912858300559) (lf 9076536751577721241612) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 9224317882944665042980) (lf 140203907735727) (lf 140203907735727)) (lf 3408225))) (node (node (node (lf 112710479126669) (lf 7895918118056491204636) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639449) (lf 1125990077601628196) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068487) (lf 9076680867865308987406) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130745) (lf 9224281871739832057924) (lf 16712130745) (lf 16712130745))) (node (node (lf 10404368998033204142098) (lf 7527046293573482151976) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12819325111) (lf 9002641686692668473352) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 108864805060676) (lf 6241820701) (lf 6241820701)) (lf 2105585)) (node (node (lf 161631833489447) (lf 9371900852629469298742) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399365) (lf 8781541966586139164680) (lf 14027399365) (lf 14027399365)) (node (lf 1958119) (lf 1107970178648211482) (lf 1958119) (lf 1958119)) (lf 3391797)) (node (node (lf 7583703081) (lf 1157559253780561928) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 7748524300655548481548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188794928) (lf 7305793449980110340134) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3506545))) (node (node (node (lf 11745239183) (lf 7822257242551085383708) (lf 11745239183) (lf 11745239183)) (node (lf 4228341811) (lf 1157562555134066738) (lf 4228341811) (lf 4228341811)) (node (lf 14564384981) (lf 1098956382189486094) (lf 14564384981) (lf 14564384981)) (node (lf 138004481663163) (lf 8781560015069509140550) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12684861595) (lf 8043699245025388494892) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 107761266884616) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 13556875338) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 12416524455) (lf 8043735281518988918842) (lf 12416524455) (lf 12416524455)) (node (lf 119860593524939) (lf 7231763265011608305676) (lf 119860593524939) (lf 119860593524939)) (node (lf 136355549855944) (lf 7453286336677250744356) (lf 136355549855944) (lf 136355549855944)) (lf 3162439)) (node (node (lf 1378133375436873746) (lf 1157533965415399438) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14027399313) (lf 97866064740366) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 1098969576329019430) (lf 2007157) (lf 2007157)) (lf 3309947)))) (node (node (node (node (lf 1630375) (lf 7895981161854204739600) (lf 1630375) (lf 1630375)) (node (lf 12416622757) (lf 17248600134) (lf 12416622757) (lf 12416622757)) (node (lf 134704738771155) (lf 7453223274187839537166) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 909824988512075826) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252833928) (lf 7895981169550786134046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124077) (lf 1157559258209747018) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 107763145932836) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 1126010965705195594) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609742) (lf 9297996778346138517550) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 5704884293) (lf 8781388844198808289288) (lf 5704884293) (lf 5704884293)) (node (lf 1056857) (lf 7305649328194964455450) (lf 1056857) (lf 1056857)) (lf 3391773)) (node (node (lf 97318390243469) (lf 9150548944137946316878) (lf 97318390243469) (lf 97318390243469)) (node (lf 990906280989720716) (lf 7305604284502109274124) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826572574799) (lf 9076689887159191650340) (lf 69826572574799) (lf 69826572574799)) (lf 3227987))) (node (node (node (lf 13490266249) (lf 9372026936926361485336) (lf 13490266249) (lf 13490266249)) (node (lf 135801968418983) (lf 1157533966220705818) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 7748434229762512535566) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372063017957968232630) (lf 7453376426261984362564) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10330573028833030774792) (lf 9297996769550045495326) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091061) (lf 1157562559160598638) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 134151559610406) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106334) (lf 1108019656671527020) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3020201989) (lf 9371765743541136310324) (lf 3020201989) (lf 3020201989)) (node (lf 14430101703) (lf 9076599799773481287688) (lf 14430101703) (lf 14430101703)) (node (lf 1712289) (lf 882790196608270362) (lf 1712289) (lf 1712289)) (lf 3457321)) (node (node (lf 131404458745999) (lf 9372026973210245202010) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717255) (lf 747674511205515276) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773452463) (lf 1125990074984267812) (lf 140203773452463) (lf 140203773452463)) (lf 3514795))) (node (node (node (lf 112160656195725) (lf 9297870667660967264284) (lf 112160656195725) (lf 112160656195725)) (node (lf 8120639513) (lf 141298385125414) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068102) (lf 891790798793261070) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69827377979483) (lf 9076743947946906239044) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073901723) (lf 9372080988917983051816) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292335) (lf 6567680476157833232392) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 130855037943876) (lf 14832853197) (lf 14832853197)) (lf 3227907)) (node (node (lf 12282306727) (lf 9298239977124063477814) (lf 12282306727) (lf 12282306727)) (node (lf 13490495625) (lf 8781559980984648679432) (lf 13490495625) (lf 13490495625)) (node (lf 16577847527) (lf 9076897047244492931098) (lf 16577847527) (lf 16577847527)) (lf 3391803)) (node (node (lf 16174686383) (lf 1157516373094875148) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 9224263826554996965388) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731607728) (lf 8781532975879558823974) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 3342711))) (node (node (node (lf 13892968591) (lf 9150422815860589019164) (lf 13892968591) (lf 13892968591)) (node (lf 8254873627) (lf 1157559257807093828) (lf 8254873627) (lf 8254873627)) (node (lf 14564368585) (lf 9076897040647423164430) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034554964132026) (lf 9002956972751445442630) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14832345229) (lf 8855401020266358947884) (lf 14832345229) (lf 14832345229)) (node (lf 1548473) (lf 9127690248) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 137452510462026) (lf 6375989279) (lf 6375989279)) (lf 3293453)) (node (node (lf 101716168319113) (lf 8855419042361449857082) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 8781289767206029213708) (lf 1679437) (lf 1679437)) (node (lf 136355549610152) (lf 9002812838871671652388) (lf 136355549610152) (lf 136355549610152)) (lf 3293511)) (node (node (lf 133603213631667) (lf 1071945231530573838) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033618214931) (lf 9530343438) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121131093) (lf 7305793456577180106802) (lf 8121131093) (lf 8121131093)) (lf 3473789))))) (node (node (node (node (node (lf 872488965) (lf 3441023) (lf 872488965) (lf 872488965)) (node (lf 133053390700723) (lf 1125988427059118094) (lf 133053390700723) (lf 133053390700723)) (node (lf 120410953392339) (lf 6051225688587089690638) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 9002893911361545863218) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849072140) (lf 8043735265026314502172) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015911276699) (lf 141300532609094) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 107762474844186) (lf 16711884953) (lf 16711884953)) (node (lf 68727732019261) (lf 1107994367904022598) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 52231030431771) (lf 9298140892434703007788) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 6051225685288554807304) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 15972810860) (lf 14967070879) (lf 14967070879)) (lf 3440913)) (node (node (lf 163831125229612) (lf 9298239979323086733370) (lf 163831125229612) (lf 163831125229612)) (node (lf 100344237589254090412032012) (lf 97865930522636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8389533805) (lf 7748515306650433257508) (lf 8389533805) (lf 8389533805)) (lf 3162443))) (node (node (node (lf 40133315338245) (lf 9372080975723843518480) (lf 40133315338245) (lf 40133315338245)) (node (lf 9002857885867424759972) (lf 1319020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 9076536752677232869390) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684412239320891446) (lf 945853785531105330) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295474329) (lf 8043591150937750011934) (lf 14295474329) (lf 14295474329)) (node (lf 8389107765) (lf 1157560358258262098) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 130852890460196) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186097745982) (lf 1071972167417954386) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270353) (lf 9150512897748741242926) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 7231871349203642138632) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827025) (lf 9002749782979330211866) (lf 1827025) (lf 1827025)) (lf 3440927)) (node (node (lf 103365905588364) (lf 9372062995410194464846) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534031) (lf 7231862344203410636812) (lf 52232104534031) (lf 52232104534031)) (node (lf 13503584177088541343790) (lf 9002920925262728740900) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3473749))) (node (node (node (lf 24740957921293) (lf 6641539521041959993372) (lf 24740957921293) (lf 24740957921293)) (node (lf 1107986675685277862) (lf 1157516374705487908) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12618104422856248672326) (lf 9224173755661961019406) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393817) (lf 9076689904751377694788) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 32437673631771) (lf 8043735266125826129950) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341791) (lf 5239505895649074839560) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 111062620389426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056895)) (node (node (lf 11544101029) (lf 8043618185729653817398) (lf 11544101029) (lf 11544101029)) (node (lf 114912455614661) (lf 882780301003620360) (lf 114912455614661) (lf 114912455614661)) (node (lf 16242262246) (lf 9002902905366661087258) (lf 16242262246) (lf 16242262246)) (lf 3309867)) (node (node (lf 8781505959783715618958) (lf 88520216551438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606491847) (lf 8781451896792614846476) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762365821102) (lf 9224471005331995918372) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309935))) (node (node (node (lf 25840603766799) (lf 8043564128240474112028) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416622761) (lf 1125991177113255974) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 9002920913168100835342) (lf 8120901719) (lf 8120901719)) (node (lf 1702428837122097210) (lf 1126007667170312260) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 119859250970779) (lf 9371729710346070769708) (lf 119859250970779) (lf 119859250970779)) (node (lf 17114325151) (lf 8781289765007005958152) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 115462009143366) (lf 14832803997) (lf 14832803997)) (lf 3318163)) (node (node (lf 22542605918217) (lf 8043681238323460374586) (lf 22542605918217) (lf 22542605918217)) (node (lf 181425459003467) (lf 1107960283043561480) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175128777) (lf 7748380198661611896868) (lf 16175128777) (lf 16175128777)) (lf 3440961)) (node (node (lf 16174686377) (lf 1157560353560641548) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 1098955282677858316) (lf 14027448525) (lf 14027448525)) (node (lf 16846348531) (lf 8781541983078813581350) (lf 16846348531) (lf 16846348531)) (lf 3473785)))) (node (node (node (node (lf 4630618117) (lf 7379382255796850196496) (lf 4630618117) (lf 4630618117)) (node (lf 101716973740197) (lf 11006910500) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055269994707) (lf 693632415188598798) (lf 133055269994707) (lf 133055269994707)) (node (lf 136905641074869) (lf 7748524321546269409330) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97316511015053) (lf 9371927859933582409756) (lf 97316511015053) (lf 97316511015053)) (node (lf 855787295844221082) (lf 1157560357452955718) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 10335649818) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658288700) (lf 9224471024023693590598) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076303) (lf 7600878309163263246382) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 6125057697579801018376) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 134156391448686) (lf 17114587343) (lf 17114587343)) (lf 3408153)) (node (node (lf 1417261) (lf 9372081006510169096264) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 9396125708) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727060930605) (lf 9076680879959936892964) (lf 68727060930605) (lf 68727060930605)) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 6862900447727854010392) (lf 40133852274697) (lf 40133852274697)) (node (lf 65424633258023) (lf 16375881844) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368581) (lf 7453232281387094294542) (lf 14564368581) (lf 14564368581)) (node (lf 140204444672215) (lf 1071954575231909938) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14228357272) (lf 7527109338470707314718) (lf 14228357272) (lf 14228357272)) (node (lf 95509714816837451367415836) (lf 141303619682412) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 138003676356811) (lf 97867675353126) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889919) (lf 9003083080138081812562) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1319057) (lf 9371909855430677545006) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 7231925392399170682888) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 747682207786909722) (lf 1810641) (lf 1810641)) (lf 3162407)) (node (node (lf 3288719375) (lf 9371927891819419615318) (lf 3288719375) (lf 3288719375)) (node (lf 100949364644900102929432590) (lf 738667311950757900) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 8781596025174830497828) (lf 132507192090799) (lf 132507192090799)) (lf 3539291))) (node (node (node (lf 9887797121270329483268) (lf 7526983236581629083676) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3825655849) (lf 1157555957124677668) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 882783599538503694) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710125068344) (lf 8781560013969997512772) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 50029859659795) (lf 9298140884738121613342) (lf 50029859659795) (lf 50029859659795)) (node (lf 4228243487) (lf 6567671468958578475016) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 134152364916786) (lf 6241869853) (lf 6241869853)) (lf 2105599)) (node (node (lf 1324087980348211239) (lf 7896134305132256542774) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14027399367) (lf 7453376393276635529224) (lf 14027399367) (lf 14027399367)) (node (lf 958533) (lf 9002956948562189631514) (lf 958533) (lf 958533)) (lf 3277107)) (node (node (lf 3288702993) (lf 10805641224) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 9002893890470824935436) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577380161132323242032) (lf 801732000385220646) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3441009))) (node (node (node (lf 1216014783430656015) (lf 9371765730346996776988) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622825) (lf 1157555958064201778) (lf 16711622825) (lf 16711622825)) (node (lf 8120901705) (lf 9002956941965119864846) (lf 8120901705) (lf 8120901705)) (node (lf 139105067163835) (lf 9224480030123436720196) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 85837127663781805736280076) (lf 8855274919476792344620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466993) (lf 90169080578056) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 135253218738246) (lf 6376087639) (lf 6376087639)) (lf 3449251)) (node (node (lf 101716168335525) (lf 8855364999165921312826) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314784459) (lf 5682236762817187397644) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081577) (lf 9224119724561060380708) (lf 16712081577) (lf 16712081577)) (lf 3547567)) (node (node (lf 32439284424723) (lf 747686058359308302) (lf 32439284424723) (lf 32439284424723)) (node (lf 16174948557) (lf 9076897039547911536652) (lf 16174948557) (lf 16174948557)) (node (lf 16846315699) (lf 9002920926362240368678) (lf 16846315699) (lf 16846315699)) (lf 3219847)))) (node (node (node (node (lf 1630345) (lf 6862900443329807499280) (lf 1630345) (lf 1630345)) (node (lf 12148170917) (lf 17248436274) (lf 12148170917) (lf 12148170917)) (node (lf 64327135158341) (lf 6567779558648170446862) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027414004367540) (lf 9076689894855773044786) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 7674566190327676371080) (lf 8043537107742221467678) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126003273486450842) (lf 141300801044554) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 67626072694811) (lf 137449289236506) (lf 67626072694811) (lf 67626072694811)) (node (lf 1153060609606975676) (lf 9076743951245441122378) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 999887088878043278) (lf 8043618181331607306286) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5167980613) (lf 7453223270889304653832) (lf 5167980613) (lf 5167980613)) (node (lf 778329) (lf 137455329034356) (lf 778329) (lf 778329)) (lf 3522841)) (node (node (lf 7315234853) (lf 9372026965513663807564) (lf 7315234853) (lf 7315234853)) (node (lf 121509793800333) (lf 6051225687487578062860) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315497005) (lf 891802893421166628) (lf 7315497005) (lf 7315497005)) (lf 3359055))) (node (node (node (lf 13490069641) (lf 9371765728147973521432) (lf 13490069641) (lf 13490069641)) (node (lf 135802102669479) (lf 16778535034) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416773) (lf 7231925395697705566222) (lf 16443416773) (lf 16443416773)) (node (lf 140204310323415) (lf 9076870038840868192306) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1261038684137005064) (lf 8043618172535514284062) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 16980091067) (lf 1157559260625666158) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 115459861659686) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388927) (lf 1099009158747635820) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3557105701) (lf 9298276001523035996206) (lf 3557105701) (lf 3557105701)) (node (lf 118211393167559) (lf 801715507710803976) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 801725403315453978) (lf 2105561) (lf 2105561)) (lf 3309863)) (node (node (lf 61026049777679) (lf 9298276023513268551766) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 9224110704167666089996) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 1071946878650515492) (lf 132507191861423) (lf 132507191861423)) (lf 3440993))) (node (node (node (lf 112711552868493) (lf 8043492070646436053020) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 1157562554194542628) (lf 8120639541) (lf 8120639541)) (node (lf 9076798002144061571270) (lf 9224254820455253835790) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114393) (lf 945863681135755332) (lf 16712114393) (lf 16712114393))) (node (node (lf 10404369013426366930962) (lf 9371765736944066543656) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12819325103) (lf 9076428662987640897544) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 111063828348996) (lf 8389369933) (lf 8389369933)) (lf 3187075)) (node (node (lf 161631833538599) (lf 8855401025763917086774) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455598217) (lf 9002902895471056437256) (lf 114912455598217) (lf 114912455598217)) (node (lf 2023655) (lf 1125984577426128922) (lf 2023655) (lf 2023655)) (lf 3424565)) (node (node (lf 7583703057) (lf 1125988426656464904) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 891789699281633292) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 7453367402570055188518) (lf 16175194321) (lf 16175194321)) (lf 3539313))) (node (node (node (lf 13892722831) (lf 7896044218846057807900) (lf 13892722831) (lf 13892722831)) (node (lf 3959840795) (lf 1157536168062566468) (lf 3959840795) (lf 3959840795)) (node (lf 14564384969) (lf 1107963581578444814) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134042) (lf 9002920943954426413126) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14832345243) (lf 9371864818334892130348) (lf 14832345243) (lf 14832345243)) (node (lf 1564849) (lf 108860778528776) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 130855440597066) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 11342766217) (lf 8043744288718243676218) (lf 11342766217) (lf 11342766217)) (node (lf 128656686547147) (lf 7305550241306580729868) (lf 128656686547147) (lf 128656686547147)) (node (lf 136355549855912) (lf 7748434241857140441124) (lf 136355549855912) (lf 136355549855912)) (lf 3211591)) (node (node (lf 102816619602099) (lf 945844441963970574) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948497) (lf 107761669537806) (lf 16174948497) (lf 16174948497)) (node (lf 8389599349) (lf 1107976775717978150) (lf 8389599349) (lf 8389599349)) (lf 3342715)))) (node (node (node (node (lf 108862792384648) (lf 9371765723749927010320) (lf 108862792384648) (lf 108862792384648)) (node (lf 16443187381) (lf 13557309514) (lf 16443187381) (lf 16443187381)) (node (lf 14564368595) (lf 7748371179367729233934) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511255) (lf 8781560004074392862770) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3422773267) (lf 8043555122140730982430) (lf 3422773267) (lf 3422773267)) (node (lf 4094124061) (lf 1157562556744679498) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 108862657576996) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 9003083075740035301450) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1318945) (lf 9371783754641110941742) (lf 1318945) (lf 1318945)) (node (lf 5167947781) (lf 9002749773083725561864) (lf 5167947781) (lf 5167947781)) (node (lf 729121) (lf 7453223280784909303834) (lf 729121) (lf 729121)) (lf 3440925)) (node (node (lf 103915460010125) (lf 9371909873022863589454) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 7748326142271943819276) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 9224263839749136498724) (lf 69826572574767) (lf 69826572574767)) (lf 3277139))) (node (node (node (lf 110512261177481) (lf 9372080980121890029592) (lf 110512261177481) (lf 110512261177481)) (node (lf 135802505322663) (lf 1157540563290570778) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470535) (lf 801718806245687310) (lf 52232641470535) (lf 52232641470535)) (node (lf 9150697582724241866934) (lf 7748524331441874059332) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14563877001) (lf 9371783745845017919518) (lf 14563877001) (lf 14563877001)) (node (lf 12684992669) (lf 1157560360539963508) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 135251071254566) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099733975230) (lf 1126034055449444460) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3557072901) (lf 8043618184630142189620) (lf 3557072901) (lf 3557072901)) (node (lf 1035945575865450695) (lf 9224173752363426136072) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9445732885817342951584) (lf 8781532969282489057306) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506473)) (node (node (lf 855780697969049742) (lf 9298276037806919712880) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 113813078204559) (lf 7231925394598193938444) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773255855) (lf 9003083054849314373668) (lf 140203773255855) (lf 140203773255855)) (lf 3539297))) (node (node (node (lf 112161729937549) (lf 9371657643955939688476) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416639157) (lf 1071947981584711718) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101254) (lf 9002902898769591320590) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69827377979451) (lf 9224317900536851087428) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102265185861787) (lf 7527055302971760164908) (lf 102265185861787) (lf 102265185861787)) (node (lf 12819292319) (lf 7231763262812585050120) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 134153572876356) (lf 16980353243) (lf 16980353243)) (lf 3252619)) (node (node (lf 12282355879) (lf 9372026953419035902006) (lf 12282355879) (lf 12282355879)) (node (lf 7969930299079227113608) (lf 9002920909869565952008) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 9224470999834437779482) (lf 16040911047) (lf 16040911047)) (lf 3277117)) (node (node (lf 11879686313) (lf 882794047046451212) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 8781559983183671934988) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 9224254833649393369126) (lf 16577896691) (lf 16577896691)) (lf 3375481))) (node (node (node (lf 927837191354318991) (lf 9297996768450533867548) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 94905178124558541550665754) (lf 1107993268392067105) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 9224470993237368012814) (lf 16711885013) (lf 16711885013)) (node (lf 9298289549712696230074) (lf 9076743949046417866822) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939724) (lf 9150548925446248644652) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 130851011411976) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 14093746258) (lf 8523603999) (lf 8523603999)) (lf 3211535)) (node (node (lf 12416524453) (lf 9150566947541339553850) (lf 12416524453) (lf 12416524453)) (node (lf 59928551710789) (lf 9002650696090946486284) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846282987) (lf 9076599815166644076580) (lf 16846282987) (lf 16846282987)) (lf 3342663)) (node (node (lf 102266796671155) (lf 1157555955648282638) (lf 102266796671155) (lf 102266796671155)) (node (lf 1522266157846528083) (lf 130851414065166) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 66528305913909) (lf 7453367409167124955186) (lf 66528305913909) (lf 66528305913909)) (lf 3506557))))) (node (node (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 10805788698) (lf 1482805) (lf 1482805)) (node (lf 133605361361107) (lf 7231817309306648477710) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576181) (lf 9076680887656518287410) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82209907429036952849072136) (lf 8855419025868775440412) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001528610995) (lf 1071965573770756166) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 108861986488346) (lf 1794139) (lf 1794139)) (node (lf 68727731888189) (lf 1126008766681940038) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 10551960982613844549658) (lf 9371927868729675431980) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105529) (lf 7453178234893030866952) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 16375513196) (lf 14967038159) (lf 14967038159)) (lf 3457297)) (node (node (lf 19998818348) (lf 9298276008120105762874) (lf 19998818348) (lf 19998818348)) (node (lf 100344827939109294114897932) (lf 107761535320076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194637) (lf 882795694166409252) (lf 7584194637) (lf 7584194637)) (lf 3195211))) (node (node (node (lf 22541666164741) (lf 5829873772398985314328) (lf 22541666164741) (lf 22541666164741)) (node (lf 1499191) (lf 2105452) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 9224110705267177717774) (lf 14295916741) (lf 14295916741)) (node (lf 1684415537855774774) (lf 8781596032871411892274) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14295670937) (lf 8043600158137004769310) (lf 14295670937) (lf 14295670937)) (node (lf 4094009373) (lf 1157562557281550418) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 134151425392676) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711701987074490430) (lf 1098993765584830546) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319071) (lf 9298086850338686091310) (lf 1319071) (lf 1319071)) (node (lf 13691846853) (lf 7305658325498614562824) (lf 13691846853) (lf 13691846853)) (node (lf 2105567) (lf 9076536759274302636058) (lf 2105567) (lf 2105567)) (lf 3490079)) (node (node (lf 103365704188044) (lf 9372081009808703979598) (lf 103365704188044) (lf 103365704188044)) (node (lf 61028197556239) (lf 7305649320498383061004) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648386740299874350) (lf 9076707901557701165092) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3359063))) (node (node (node (lf 42333143965709) (lf 6715326497336932417564) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989974287311014) (lf 1157522971775352868) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311441748167) (lf 7305793436785970806798) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440393785) (lf 9224263857341322543172) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029859676187) (lf 8043744273325080887326) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341883) (lf 76974940848136) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 115460666966066) (lf 6241869909) (lf 6241869909)) (lf 1056893)) (node (node (lf 12080971941) (lf 9297996782744185028662) (lf 12080971941) (lf 12080971941)) (node (lf 119310502125765) (lf 8781532959386884407304) (lf 119310502125765) (lf 119310502125765)) (node (lf 958573) (lf 9224263834251578359834) (lf 958573) (lf 958573)) (lf 3326251)) (node (node (lf 1071961176664227982) (lf 17247862817) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122609439662223) (lf 9224173754562449391628) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762097385646) (lf 9224480012531250675748) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342703))) (node (node (node (lf 43432789811215) (lf 8043591149838238384156) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416622745) (lf 1157562554328760358) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 9076707889463073259534) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936633724986) (lf 9076870048736472842308) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1286173) (lf 7896026213243641315372) (lf 1286173) (lf 1286173)) (node (lf 9371806279240076607646) (lf 9002650693891923230728) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353229) (lf 13288439878) (lf 16980353229) (lf 16980353229)) (lf 3326211)) (node (node (lf 10920724719606218145800) (lf 8855355991966666555450) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181425459019851) (lf 1125974681821478920) (lf 181425459019851) (lf 181425459019851)) (node (lf 16711999689) (lf 747687705345048612) (lf 16711999689) (lf 16711999689)) (lf 3473729)) (node (node (lf 16174686353) (lf 1157562552583929868) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 1107962482066817036) (lf 14027448521) (lf 14027448521)) (node (lf 16577880275) (lf 9002902911963730853926) (lf 16577880275) (lf 16577880275)) (lf 3506553)))) (node (node (node (node (lf 4630814725) (lf 5829873768000938803216) (lf 4630814725) (lf 4630814725)) (node (lf 12416622771) (lf 11141390374) (lf 12416622771) (lf 12416622771)) (node (lf 133055538430163) (lf 8781343811501069385742) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664330421) (lf 891810590002561074) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 114908697059469) (lf 9372026939125384740892) (lf 114908697059469) (lf 114908697059469)) (node (lf 1126004373065261234) (lf 1126008769299300422) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626341195803) (lf 130852219371546) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672121417788) (lf 945866979670638666) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 122608365592731) (lf 7896026214343152943150) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 6567779555349635563528) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 135255903092846) (lf 14966972575) (lf 14966972575)) (lf 3424537)) (node (node (lf 7315267629) (lf 9371900864724097204300) (lf 7315267629) (lf 7315267629)) (node (lf 112713566560397) (lf 130851279847436) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 9224254832549881741348) (lf 62129722466349) (lf 62129722466349)) (lf 3342667))) (node (node (node (lf 9740205152083120300036) (lf 8043492068447412797464) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11437512784544570728498) (lf 17248977012) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 16443449557) (lf 747675610717143054) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672183) (lf 1098976173398786098) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14228553880) (lf 7600896314765679738910) (lf 14228553880) (lf 14228553880)) (node (lf 12685107381) (lf 141303753916524) (lf 12685107381) (lf 12685107381)) (node (lf 122610245001371) (lf 107763280150566) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578824415) (lf 9076870056433054236754) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1351717) (lf 9298140893534214635566) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 7305712368694143107080) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 7231925402294775332890) (lf 2105565) (lf 2105565)) (lf 3211559)) (node (node (lf 3154436111) (lf 9150666042126304673878) (lf 3154436111) (lf 3154436111)) (node (lf 114912858300615) (lf 8781388846397831544844) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 9002956954059747770404) (lf 140203907735783) (lf 140203907735783)) (lf 3318163))) (node (node (node (lf 9887797121271134789636) (lf 7600770212876601507868) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 3825655833) (lf 1157559255659610148) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 8781532962685419290638) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712130805) (lf 9002920942854914785348) (lf 16712130805) (lf 16712130805))) (node (node (lf 50031738740763) (lf 9371927861033094037534) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 7231754255613330292744) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 135251876560946) (lf 6241820749) (lf 6241820749)) (lf 2105597)) (node (node (lf 1324087980348211239) (lf 9150512902146787754038) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14564270279) (lf 7748524298456525225992) (lf 14564270279) (lf 14564270279)) (node (lf 958501) (lf 9076743924857162055706) (lf 958501) (lf 958501)) (lf 3309875)) (node (node (lf 7583703085) (lf 17248092168) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 9076680866765797359628) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991998988336) (lf 9002812839971183280166) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3457393))) (node (node (node (lf 1216014783430770703) (lf 7527109337371195686940) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16711622809) (lf 1157559256599134258) (lf 16711622809) (lf 16711622809)) (node (lf 5973286937) (lf 9076743918260092289038) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 7748542346939895201862) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10478164998020239958028) (lf 9297996777246626889772) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788214909369626001440) (lf 91268592222216) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 137452242026566) (lf 6376087631) (lf 6376087631)) (lf 3482023)) (node (node (lf 11342766245) (lf 9298086856935755857978) (lf 11342766245) (lf 11342766245)) (node (lf 129207314800843) (lf 6051171644292049518604) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174882985) (lf 7231925407792333471780) (lf 16174882985) (lf 16174882985)) (lf 3178821)) (node (node (lf 1378131176279400466) (lf 1157516373229092878) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14027432081) (lf 90169483231246) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 945847188461338662) (lf 16309182643) (lf 16309182643)) (lf 3244411)))) (node (node (node (node (lf 1368207) (lf 8043492064049366286352) (lf 1368207) (lf 1368207)) (node (lf 134702322573477) (lf 13154656324) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262711230532) (lf 7231862345302922264590) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1135041812513849524) (lf 9224263847445717893170) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7674638256168252850316) (lf 6420241643651337650206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004372998078618) (lf 1071967772794011722) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 67626072629275) (lf 91270471270436) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606779068) (lf 1071967769371443274) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 999903581619609754) (lf 8855274920576303972398) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 5704851525) (lf 7748371176069194350600) (lf 5704851525) (lf 5704851525)) (node (lf 778321) (lf 6567779565245240213530) (lf 778321) (lf 778321)) (lf 3277083)) (node (node (lf 7315234829) (lf 9372062994310682837068) (lf 7315234829) (lf 7315234829)) (node (lf 990906280989769924) (lf 6567734521552385032204) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68726792233005) (lf 8781541981979301953572) (lf 68726792233005) (lf 68726792233005)) (lf 3539279))) (node (node (node (lf 11342651529) (lf 8043618169236979400728) (lf 11342651529) (lf 11342651529)) (node (lf 105015642841255) (lf 17249026170) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 7305712371992677990414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9372063017957968363734) (lf 9224443991430813040690) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1261056277933719577) (lf 8855274911780210950174) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685058221) (lf 1157560360137310318) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 11140956198) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204310257855) (lf 1108016358136594540) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2751766533) (lf 9372062977818008420398) (lf 2751766533) (lf 2751766533)) (node (lf 13893181639) (lf 8781451894593591590920) (lf 13893181639) (lf 13893181639)) (node (lf 1777825) (lf 7305793443383040573466) (lf 1777825) (lf 1777825)) (lf 3326247)) (node (node (lf 131403519221927) (lf 9372081014206750490710) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 7231871351402665394188) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 1098968476817391652) (lf 140203773485231) (lf 140203773485231)) (lf 3473761))) (node (node (node (lf 112711552966797) (lf 8855148809891132719132) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 1157532867514368038) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176198) (lf 7453376396575170412558) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854497302812229816) (lf 8781596042767016542276) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404369013426501148690) (lf 8043618178033072422952) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 12819325087) (lf 78074452492296) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 115461874925636) (lf 8389369885) (lf 8389369885)) (lf 3195139)) (node (node (lf 100617059377319) (lf 9298122883533751631926) (lf 100617059377319) (lf 100617059377319)) (node (lf 14564270277) (lf 9224263824355973709832) (lf 14564270277) (lf 14564270277)) (node (lf 1892551) (lf 9003083049351756234778) (lf 1892551) (lf 1892551)) (lf 3359031)) (node (node (lf 11879702701) (lf 10805673996) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 8781541968785162420236) (lf 7583965263) (lf 7583965263)) (node (lf 16175194289) (lf 7748515307749944885286) (lf 16175194289) (lf 16175194289)) (lf 3252619))) (node (node (node (lf 11745353871) (lf 8043618171436002656284) (lf 11745353871) (lf 11745353871)) (node (lf 8254873651) (lf 141300398391364) (lf 8254873651) (lf 8254873651)) (node (lf 16711885015) (lf 9003083042754686468110) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501134010) (lf 9224281872839343685702) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 121506572230797) (lf 8855364991469339918380) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564833) (lf 111059801817096) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 134153975529546) (lf 8523604055) (lf 8523604055)) (lf 3178765)) (node (node (lf 97318121808009) (lf 9298122885732774887482) (lf 97318121808009) (lf 97318121808009)) (node (lf 128657491853515) (lf 7748272099076415275020) (lf 128657491853515) (lf 128657491853515)) (node (lf 131956832010408) (lf 801730900873592868) (lf 131956832010408) (lf 131956832010408)) (lf 3227975)) (node (node (lf 133602945179827) (lf 88520216379406) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728595) (lf 108861181181966) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 1125991174495895590) (lf 68727597867093) (lf 68727597867093)) (lf 3391869)))) (node (node (node (node (lf 1122313) (lf 8043618164838932889616) (lf 1122313) (lf 1122313)) (node (lf 12685058213) (lf 17248632906) (lf 12685058213) (lf 12685058213)) (node (lf 121510330785989) (lf 738668411462385678) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 9002920932959310135346) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5570256915) (lf 6862972508620426952734) (lf 5570256915) (lf 5570256915)) (node (lf 8389107771) (lf 141301337915474) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 111061680865316) (lf 121510733439131) (lf 121510733439131)) (node (lf 69826975227999) (lf 9076870052035007725642) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 270367) (lf 7896125293534955274286) (lf 270367) (lf 270367)) (node (lf 5704818693) (lf 9076536749378697986056) (lf 5704818693) (lf 5704818693)) (node (lf 106390194915959185433296928) (lf 7748371185964799000602) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490077)) (node (node (lf 846773498580074636) (lf 9298140911126400680014) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535523139599) (lf 693631315676971020) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856700463) (lf 7748542328248197529636) (lf 62129856700463) (lf 62129856700463)) (lf 3293523))) (node (node (node (lf 110512261243017) (lf 6198817663272125448220) (lf 110512261243017) (lf 110512261243017)) (node (lf 855785096552530086) (lf 141297579819034) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 65426781003847) (lf 8781451897892126474254) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957162926262) (lf 891820485607211076) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 972878685320454280) (lf 8043681222930297585694) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091053) (lf 1157562559563251828) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 137450094542886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099197104318) (lf 1126035154961088620) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773132750418941878276) (lf 9371783757939645825076) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1646665) (lf 7305793433487435923464) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 9224254827052323602458) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 1071961176731410598) (lf 9372063014101892137072) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131406606491851) (lf 7305712370893166362636) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017742) (lf 9076870031144286797860) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3211631))) (node (node (node (lf 112161730035853) (lf 6862945485923151052828) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416639145) (lf 1157555957258895398) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951430) (lf 9224263827654508593166) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727731871803) (lf 1071964470836559940) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119857371906203) (lf 7600842279266732589100) (lf 119857371906203) (lf 119857371906203)) (node (lf 17114325175) (lf 7305550239107557474312) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 135253084520516) (lf 14832853149) (lf 14832853149)) (lf 3260675)) (node (node (lf 1035927981531660455) (lf 9298276005921082507318) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1663051) (lf 9002956938666584981512) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7231871364596804927524) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 11879686289) (lf 1157532865769537548) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 945832894810177548) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 7453376409769309945894) (lf 16846332147) (lf 16846332147)) (lf 3408249))) (node (node (node (lf 9346855575561) (lf 9371783744745506291740) (lf 9346855575561) (lf 9346855575561)) (node (lf 103916399648923) (lf 1157560357318737988) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 90170288537626) (lf 14564368537) (lf 14564368537)) (node (lf 9372076526007534436538) (lf 9224317901636362715206) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1302559) (lf 9298122878036193493036) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 134149546344456) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 130855977467986) (lf 14967070935) (lf 14967070935)) (lf 3244303)) (node (node (lf 11342749833) (lf 9298140900131284402234) (lf 11342749833) (lf 11342749833)) (node (lf 42336231399437) (lf 9076437672385918910476) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 9224173767756588924964) (lf 16040943819) (lf 16040943819)) (lf 3375433)) (node (node (lf 1089973376620331187) (lf 1098966829294845966) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1522263958689046546) (lf 134149948997646) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 8389566549) (lf 7748515314347014651954) (lf 8389566549) (lf 8389566549)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p29042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x51a7c7c4e70d31373e6e785471b993e362ac85449f17386c2a38e1e9f130b4c1464f87843605b40a34f7d81563df40584dc59b8a151c6dd4f8584d63df27c1c7c30e853e066d28f7f8a8e36827bec47f1eed3dee10a80aa9ef304ac24180be9eef04ac05f4f758ac6158400e47418e821cba7b9c5fb0f351fce3d787f29ee33b343c34f6f8aba15127b6c06f0e623dae3eb86fe9ed3156c2a24f678eea1b643c383629ecb15f42a24f638aa61aa432046a78d8a1a9a7b0c7f90e353d7e36585d11ebb0bbc3e787d10ecd3d6e213840e9eb3179c20847ef8f361f5c3f74f5786920cf25d8c21504322ec27aac5e90a891e9e40187a68f2b1f2440187949ea73bfc1b24f51835e3bde77b81869e9f088c0a449a38da61b3c36689a70b3a268a796c30b05f215fc0df4935892a24d251dc5e71e59053e0a7857d147617b47a785448ef71ebc3bd4f4f8aa6053a7a6c1af03151ba637487469e7b1d14372c0030dc71b943714f3986ce3cde77f818a9e133c241974f2b8dd21cda774c737066629a6374877c9477053c2be86cf0d9a0c0417c8a3b0bca3cda37ec7ed0df928fe79581549477053c2be86d30d9a28fc17c814f0afa1b3c366830114760a3433d4a3d8da61b442b98575067e058419781510ef61ebc39a4a3b873a29a40a786d30da2121c77484b307760da451e8a3b1e722a9479e86d90eea0cbc19f8f4b8aa615ca79ec6d10d9e1e642008413065629fc20a8abd0bbe184279cc57d0da61b4436786cd045a3ce436c874903e609c433b85410b8206ac0aa87350dca1dec76aced5065d3ce636986d10e5e1dd40a9832f02c20cfc2bd4a3b947a053c36986d1151a28ec11682750dc21d2436c85530aea1cbc7a04ee985f2053c2be86cf0d9a14bc29383011dd212f2534c14f0afa1b3c366830105f229a42ef8f369de3100c777c78906653ba62f58f369517154c2a24a758afa291e36986cd147f154c2df4935887e0ccc76287898eea1d063f687988bf71f5c3c4414f8d9e1b340a785fb0cf619d42f68f388dc308b40f945fb8bf61b840a785450bbe17b453446dd8bda15122fdca750a82291c2fd8ef11dad17fe1c7832a8bf7053c36786cd0a8219dc52386d11dde3bec13884870bf6290476387410dba1e6c5458ec48bf709c4243854702960be418581bf0da21b3c51f8ee9013e06c43a086dd0f3610042fd85ff1269291e3708a4714d329bc2a38a6a948f1b3c2a086e10da218443098435044629a42a88a468dc3053c36786cd0dc2150479e86769517155455e843f0aae2a2a7a4c22d087e3cd27a3c5f90bee3d160f88f3308011e7e3d7879e9e8701244f04f3d83d23ce618082f90519257e3e1879c8dc329d479c85df0bca1b8476b4957869215ca370cf3d0dc22ab40a581e905f20c1c1208abd0da61b4436785350a4e152453d857306921154545843f12aa16144ab46e1947a3cf40a581e905f20c1c12084870da61b444af86e10e6615d47a0c16102a53cfe0d8818692bf1b44367874d0f3a07bc4af84009e7b08b455e8f3b8a8e2aba79cc1e9029e1b3c366830105f23cde1468676947b028451e4f35880607cc799c79f0f5e1d3a798c1b502a929d60a786cf0d9a17ac2598a750ced3cbe55b83a115193cb636886cd060e0be411f863892bf17f4300895e9e571cbc36c874903e53ca636986d10a7214d42ab8f2786ba15ea792cecd0e913c8e2a58a4e9e43153c55647eb841207c237bc7eb0ded3c7e21380b09e3b1b4436784290c213c6e3e1874c9e330d9478ac0030f123be63eb86da9ddb00d404c4a7584e2121c185830105f20a3453a8a991dda2aa478a8ef903413c5678a81890e8a1b943c6836506fa29e478bc42706553c560ca8a4d042a0522776ca9906f60d943c686e50e8a2aa47768ef99e263c1253ac54506020be41468271090e29d249bc623126d269631089a49dbb151c5454a759df23c4c2ab8edd1d8e29d43a283a11e213c4e36886cf042e184a788cef306cd3be653a8ec70e8a1b943c681b106020c2c0d0814b05f206fc1b2836707422a6c2ab8a8495371b4c3678a9b1df13bfe3a28ef38f5e1e3254ac37d06c9053e36786cd0a8616047798679152a121c2a1853f0da61b4477f8a3f155206c478883670f0e1e3436c86e50e5e1d14774827514d6053c1024f11874e0e844fc801915093c3e1d08f0d86ce3c2e1998f099dc21e1a77fca950a5e149c25e814b05f20c2c0df85430da21b3c77f8547156a18442128f078a9229e2782c54715693bfe243853f03623bfc36c872f1dc71b4c3688ee29e0705840a84ee39dc60542780c323072d053e1138ee3029d3bfe39f8787030e0d9454dc6d30d9e163c2cb8932952b14bc29384bd0a8629d654a86d10d9e151c54d8611084a152453a4ef991c6162c4704ef384e214fc36886d31de63bec7718ef89dfb151c55e4efb9db62ad277cc1b11d8e3bde39f8ef58db21cbc0a84edd9dba2a2a779c54306020be41468ef18da21b3c777c2190c253bb676381891dd706545264ee99d8e2aa2773cecf03153b963a2818a9dc705842ba4ee18fda1dd276fc7d70e813b762a38a849db7151c5544ed98b1e165c4dc4ed79546151c54f4ed5867e15ca769cec71da30554767c73f1d9b1fb43974ecb87420cca764c1b114553b1e0d8818a9d8b027c2014a3d813a28f2761c5630c71) (ReplayFast.packedGroup 6 0x258c1858301055217e449d81a10da61b440a0857a85531b343688961062620d412d82a90da62574045894908da0f7c36789630d8614e42978aad0c9a162c3f2894b0dde1e0c23283430b9a0c441cd44658d9a0c4c41a808b1292007c0168fed10390c4e18986cd0da22584045894908da1b3c4b186c306160c0436a8691014e029449d886d054a095432684650fbe06a4375812f1fa11a4618986cd0da22584367869112c51b5615483130d9a1b4c4ae86d112c21b3c4b188e90b1a2ab4348c5f9014e24ea154c3130d9a1b4c4ae86d1011625241ef86cf12c61b0c2f985730a82184c36a88e9039e163415485d30f961bac3fb869109ae02a443646d58da21b3c369808b0ae6150430985590af617cc18986cd06160c1c1808fd90282007c0d48fef0b9b010c36686d312ba1b444b0808b129211b41ef86c304b619343f086ed08ca048c382886d00a220740ea808888cb010c36686d312ba1b444b0808b129211b436789630d863fcc454858b103a01544a5431381160ca436786cd12c61b444b089530bee1b4c4ae808b129214e429a852f060e0c4c4a5839b00860f6c556858d11d2015402b881d10da271c12c825b11aa20d401b8f7687b71b4c36886cf06a318442a085728627162c1898a7681171b34369895d0d9e258c045894b0643162c513408b8116007c36986d106420d441918f2886a31b34369895d06422354045801f0d9e258c29a830706a216344748fed103a00ac1ed43518d9e1b344b186d112c2254c2fb85cd15590c861a88465155a0c842e6c6cd0da21b3c29a85270c3218442ee85e1155e2a7c2e68a7706922a1422a843f12b117362a8822314950c861a8816106f6022c00f833f0a6a104c1918fcb14ee0024190876f0ee21b5436c872d0dea022c19f86cd0032006c19b802f13f2296c4a8806902991196045801f0d9a1b444b086cf12c614e429a852f061a0c2c18385f70bf2254c49d83231f9602a41cd8019003602647ec805886a3022c00f86cd0da22584369895d0d9e258c29c85350a5e0c1c2c685cd11d23fb440e835107360d74021805710da119445485f91276006c7ec44658d9a1b444b0846506722562454c6cf0d9a258c15584d70da625741f181d5024a1b444b086c3061a22a24e3c6cf0d9a258c15584d70da625741f181d5024a1b444b086c3061a17dc23488a98c9a1f7c3f086eb0dda1c6c38287b501da021428f80c10206018c7eb88a886a31b3436789630b9a1b444b086c306220c8c4a985f708d213440e9c64d0fbe1bac3d1841681171b34369895d0d9e258c29c852f011616342c588e9129617340e98ff90736010c02a8057103a21b409281d509ae0aac1a887030dd61c6c07745cd8d9a1b444b08535060e096c2e683db9eee20d20e9c6cd0da225844a984690d9e258c2fb86d312ba022c2c5894b0b1a23a4361830b060219343f086ed0e0a074c7f689d3103a075430c861106a215047f581a883a71b34368896112a611a436789630bee1b0c32687e10dda1c14369895d0116162c4a5858d11d214e429781d306a20d6c1cd43518086015440e81251fed022e36686d112c21b4c4ae86cf12c61b0c4e8835106b6074c04587cd0dda1f842e683db12a617dc234864c87b71b34368896113a217341a8835b0da625740e9808b0f9a1bb439c8a7707b611c441a803f11aa15440b445cd84b2096c46a803f10690f6e4e8835106b61b34369895d03a6022c3e686ed0fc21c3c4e386d112c21b3c4b186c30c9a17e449d80b91fdd022e36686d312ba1b0c29c852f0a4e174c2e683db07ae0f8c2cc894b12a220741cd808b07a1074e0e981d511aa00f440e4ff98d9a1b4c4ae86cf12c60c8c4a5858b06b627427fbc3e301113fd60ea83e30ba53fce15584d70c9a1a443ef8ff18ff21fda7f7c0a710693fb629c830d06163fb2794cf290ae93fb602a809a9e3b178478e47158de61c527f5c1410ae93fa626b80ee9fcf2afc13b8a6e8b8f27840c98a4a8b8b171c29f85c49fcb17b414582049fc72aa40d88a5a9e27178c7894fe184ee3cd60508f349fbf100c3cec0030f3a1f0c36f4fc38ab616fa534c6d30da21b342ad8fc30b7d1cde39b8a6906613f7618582f9003600640de4fdb892210027ecc1dd028206027e5c3eb1f953eee29386cd1f753f5e17c852702313f562f4823e9f63147c7d887b49f53147c7d484169fa7147c35188010f613f463a9820a9f833f0425e4fcf8bbe15127e6c1d703493f2e191835c9f7b1dd419849df87ce14047e48fbd0a7a0da423d832a93bb27744ef830e9f93136426d832a9f8f0da41e54fc58ec60bba7e1c5430c6d3ef61f38fbd0a793f06205840d0bd613027d3cfa705dd3dd631d8f750c72179c19c84569f7f177431c4fbd868e0f2a7ddc3cb07a215fc2e0463b8c76150431f4fb9847e091c7dbc5e904053ed62f286369f671bcc3de4fb18c963ebe37687e09f5b05640de4fab825213a402b80fc9f531ecc3fc87a28f731bc43dc851e8d4f0cdc00e424b8496188c17786a71f4f1d84400c80310013e966d984931b513e8e00d835c9f4311a420b4a5583ba0adc0cfc141033d294e5298a55061d3e7e0958f770a6a0c3a7cec14103413e6e077820b0e3a1f8c3aa4f998bca15127cbc141056e08927cac2f105ea0682089c12702253e4e2be855f03721ac42e44f9184d6)) (q (ReplayFast.packedGroup 6 0x14bc07780470e1b0e6c02840ef824203ba128c6cd0da6048436889bf0e1a094441d847104b602da128c6cd0da61cb44a187df0da226fc367830705f222040538a2f13520864234877104a2022c12185dd0c211dc61838881145e0be436686d10da626fc36186490c36090c0458f1d0ee11cb638686cd0da61b444df895310761cb4236898b06160c1c18082f900723e7a396c6cd0da61b444df82550d9e27042fc872c92b326cc310808a92a709540908471016d254609184d71039252e36886cd0ac608ec2f486388e771f4439d44d18d9e1b3436989c109ae134444780a91351252636886cd1f7d1dc636686d10da626fc29a8527146611643b849418da21b3c21285e10c211c3e3f1870e8ecb1d94177493b8da21b4c29c830d0616026401a80330af5242e36986cd0a723eec2e248f58da61b447a5489186160be47d647538aa615d2378c6cd0da21b4c4df87531076096c23886cf13821b0c44884d709a2223c4d480a9128617e4378864c91d3048c05d808911ab1c3c3f1870491231b3436886d3137e1d4c41d825b08e21b0c46a864d0be6224246ac6cd0da21b4c4df87531076096c23886f182461f9c3788713016d23064d480a9128522a624b89ba91231b3436886d3137e1d4c41d825b08e2048c02186cf138228bc05b85f70bf21c344d489430dd602a438d881d111d220636786cd0da6270436889bf0bee17e44d480a712851d663798758900706cc52f475790061d5a3a9c30b060e0c0417c8f9f0da61b443a9486d84b6192405d87e710731eec389483594b206c4544482194f206c452b481d855603ba3f0c573007615d23e6c7210f611c1e38787e30f691bbe37787068f5b004408d47838de61eb23a9c039006e15ea390c8030e411c2e05086d10d9e1b342ee86370c72184c21c8227040e0ffc79981ee8b9b1ccc78d81ee87b705fc0a34321950a2a7c21f8aae86271b4c36786cd0e160f6c4e040a594d62abc18382f90b99028e36886cf014a028c30c40618dda0c4c3c187cd0daa14e429a830705f201843a9835d0672177400d8247011628cc36986cd0fc20c844d947e18da61b443668621064226fa3e6c6cf0d9a14e4293830d06160be43e680190036026408d882511a2018435389a700ce27aa3e6c5390a6a0d740304783802a004c18986d50da61b4436685350a4e0c1c17c87530bba178422a8247144e022c519876f0b1626fc3b8c62113651dbe36886cf0d9a270c31089b68ea71b4436786130152184238ec51f0c9a3ebc3da431386261d4c3b186cf0d9a1b4c38e89c10daa1b4418583010af600d402d81a9144e0f6e2c7890a86271d4c3b18011002a004c36786cd0e3a224436989c10dda1b5436885390a4e0c2c17c8313007615cc1ed88250aa6011c0e283d113c624e42cf89a68ec7088c0558037028d1d4e38e86ed060e1d4c1118f7c8ea71b543b1805b0ea51d8e36886d30a7214d4186830b0626026400c8f268ea71b3c36686d3138214e4186830b0602026c0d48825121601242c789e08e3b1b543a980ab0ec600dc018805b0e391c2e36986cd0e151c7636986cd06160c040a3871c8ec70c2c183830105f23e7a3a9c6ed04461d4c3b1801b0e061b4c36885350a723c9a3b1c6d30da20c2c18381811e511d4e37686d50da61b3418583010ea61d541ed871c8eab1b4c368857a8ea71b5436986cd06160c0401a805b0e3b289c0d4870b8b16165c48443db8a7214d418583070626016c030803b1f460602030c6d30da21b3c1ed857301520182381c6d30da214e429a830b060e06041ae85590ae51bb621a832a862714e4186830b060e00cc18981808dab1b4c36689950d9e2664348c585144d0a961ad832682eb1b4c368855902ea15d2105c6f30e15014618580510d9a1b3c4cc86d3132a0c040d488f50b1a171a028c6cd00a21a42030c5410c25014603086cd0da2265c367899900a217e42fb8941131e0504054805e80a30184021812f0da21b344cb86cf1332082c41080511102017c26b82ab0282250412a81211f35014603086cd0d9e2664369899500a223d42c68f4f1559082e36686cf13321b4c4ca820b028223d42c682231559082e36986cd132a0f8c0ea812500c2010c09786d1132e1b3c4cc86c312820a9412a86d51072082c3a987550dd61bb438187630e3a0214177876f1fd222023b7c0630da21b3c366830d01e202947eb861911820404520472d8d861f7c32646d58da21b344cb847104aa1b3c4cc82a5024a04bc10587530dd61c3405b40618da21b344cb86cf13321b4c4ca86d512821cb43b7814100c223d4440858d155a02a42fb898e8edf1b34348c6d1132e1b3c4cc85f50da61b442ba86cd0e5a1b544a08691042a29ba396c6cd0daa088c4a040618d9a1b544a086cf13321b4c4ca8539061a0c2c0a0817f11ea026c03088208db31b4c368855902de15d236ac6d10d9a265c36789990da60c1c17c82070bf21b545568f130c2629ac2a085dd0aea2abc0b785cd8b9a296a36ac6cd0d9e2664369858513291a460f4830705f215642aa8a61157a1736120822d0115119637787ce8627005c04c406181ce06342c6804500c22782154c5550c71022e36686d312ba022c4a483df0da225843678963055223a42c686c3039e174c3e686ed0e1e0c4c41a825b024611b405b42a98d9a1b444b0808b0d9e) (ReplayFast.packedGroup 6 0x245e113820492230ccc487c0030eea1fb436b49098fda3ef247aca33045a2852478c22d147d1f3e2aa87ce91c3245c32e893291bf197432d8f388f9f15643e748db8d3a169a310c6d10d9a18823e7c5530da21b3429a852706160c1c17c81bf0aae117412388db146618863e786210c3e187448746218d9a1b443e7808b0c4224b246dca2b0362284246cc7870b4e1efe3f687be91a33ba40aa48cf957a2a944a08a7e918326ac32e89ac917b10e419948a98cc2197c00f4891911a268432e899e911f2aa41d08a84911b1b3c366896b12e2196c4b7488191c2166c46f487f93b6065c52d486d8d9a23e429c835f0a5e0e6436988f111ee237c2ce883c90bb278c0cb8aa8907b278c1c18aa8907723ac32e89048b433d4c0c4459f8b42167c025482580ce01a44504823932626442c688f28dff01bc0018ef90dfd02ee0908257017518163028544812f077c04b48218b460d8c77987c48fef140c36047cf922224dc49547cd9d9e06123d6c3f503ce02623d1c3e51f8d1e461f584db0a79174636585d08b9f072c2e747838d9e09a430586568edf0aac34747378a4214941cc472988ea141c1f3853c8e3f147c3e681088e2714c429082d70f59126608384990f061ca2385c467016d1c1e2f08429081d02fe12d84710a3e1c1c05b401f817e007c36786cd0a7214d418582f90022006400b835d131a23d40df8939104220d41a089ce861b179433b42a98e6e054a05fc30d060e007c29a8011017e005c23686d30da2149c18582f90e260aa412385550bd215d438f818108ae085421380ae85531b34367846d0da2258c38586d10d9a14d4293845708ba17bc15447138d9a1b3c1868307003e14d400880bf107a005c36889c305f208fc38989628eab155451d471388e2096c09186c3016e28545088713045a1eec3f3864a89a3155c4ab446d869211b212cc25902d111b636986d10aae15ca19bc38f00b5007e36786cd0a4e0be418687550236234408f8013002a007c02586d1066e26341ef86d30d8614e4185893b0af6209401b81d5107a11b42e8859907a20714268446d8d9e1b3436889c304b611b43e787d10e2202e23aac6cf0d9a0cdc4c6830d0a7214d4293830b060e0be404c88250eaa006c05f811b107a234401689cb00ca23d40e289388eab1b34367853906160c3404c8825066e1b4c368852705f215ec47a83d109a205640e244d18d9e1b344d3804b1272167c3b743378da614e426883370eaa154c7dd86d30da20c2c17c87719f5a15d23b7c6cf0d9a269c36989390b8a01a44fe44d18d9e1b344d3877109a21dbc41286d3061a14d4293830705f202fc08d883d11a2019c4e589fd0056171444888da8ee3134402583d70d9a1b3c3b7882503aa0494361830d0a4e0be400f811b11a2019c2e880870fa61c263dd87088edf0c3429c830b1dd9134636786cd00961b4429a852706160be42cc859f127207140ae80130036258c7ba84d08eab14e4293833707a11cb60ea83e301091c7e36886cd0aaa18da268c45d09a11c6e21a83288e1b06042ba470b8c761342379c5dd0de315542a246eb8da61b4429c8527079e0f2c2a983370ae513463b78a3288d3177438584130c210f763dd871e870b17742a240eb81d6223443f80cf10b903ae07588bd018e2602189c5570a890946191839a833f067c13d827514e5074e3798728833f290c13b8a3881db3d742e940eb8192031446740a384f60622030c55d0b7d01461a483288097014400a86cd0da21b4c4df804b111e03ac03080a31076048c028801f0d8611c4436861b0a6a149c18382f90026091c22e895880a3018402886f10a5e1b3c368853901da186421a839a81db1b4c36686f10a5e012c44780a91352134436889bf014620ec12d847100a203ac361853907360c440e9406181d628ba028c6cd0da614e4185830d0de2026c41180eb0a6a0c1c03089d300a223640158f77107503ae36686d30096223c36789c10da226fc2fb85f91181014636686d30a720c2c18686f10136208c07586cf13821b444df8051128617e40308a2e81d71b5437886d30d9a24241898f4280a30c2c180819e80970944375871b070a014436686d30de20c04185804b0352065c48440518d9a1b4c37883010616012c0d485c71211012e02882510dd61e8c36786cd0da6270426b86f10da226fc29c852f00960e6c1888323135217dc7d0404b8daa012c12886eb0e360e12025c6f10da61b34185830100960694484405180a205fc3aa405184a21bac38d86cf0d9a1b4c4e084d702421bc436889bf0a720c34185809b104601442fc8943103a011448481410eaa1b3436982510dd60f7407689a880a31b4c36682510dd60f744d487f70e361b3c4e082ab09ae1b0c34686590d9a1b4c29c830b061a1bc404d88230d9e270415584d7024214bc293881d01d6011c0608051073610d421384bf154612544dd43dd8d9a1b4c29c830b061a1bc404d88230f461c6c36789c109ae048436889bf0a5e17dc234881d082e011c188870c870b1b3436986cf13820aac077c4d701dd03b636c86cd0da614e4185830d0de2026c41182510dd61e4438d86cf13820aac26b81210a5e149c396831106461b5402383dd01da276c1c280c1029e0d7c4f384c111511cb636686d30a720c2c18686f10136208c12886eb0e361b3c4e082ab09ae))) (q (q (ReplayFast.packedGroup 6 0x3062804c3610a96006c508500787d2176a802c36720073dcc2004fff8ab20bd418181b702e23fde121815e9feb0d842ac854b1fee3fe400b8fff06f63fd477c8c210afa3f3c800c54718453ffe2a5832b0a8e10d46534ffd86620cfc1944ffb8afa3f3a7fcc01b06c13fde1b085590a9610fc00d8ff59b2e15f47e785471b3103de06f812901ee14f27f9c7010e893f6632b85749f4302846614f538f3a0ffa1b0cfa106c23d4c2a58fd103623f642a48fed1fd30e9c60b83a1003236027ecc3610a960df464d4fd18a9236227a9cf5306c33e847e8854b1fb23fa47f983611fee1d147798ff506c53fde0d881870b1220847fac3a119390d860d8837b0b2a161c0c3873f0e8a1efc3cf83610b453fce7f48a109fdf0d6c1944fed86c620843c785890cf71ba40c3434b86960ca233cc67b0a8619e27f4c54706921c6c6534fd98a9632927ebc3490e353f462a58c969f9706cc0c34fc786f61bb27dfc3e5064d3ef600386e49f7700645f74fb38a92151c2a285df1b153eb600c8bf49f5701c408d4fa18afa154c7e7854b1f3f151c6534f9b81e20372393c72705dd3e5e2a48c169f1f124c3da87990f363b842fd83310f860d927c1c1af02a93dd676881869edf151c6b54f6d86520c9c23984e10a793d762bb857304da11de23b86569ea7152c7a5c5491abd2c96007800716493d261ff8f43867e104c1944f299dbe061a48bc271122d07fe13881fe9e4f15f47b74f1d835e061a1b0c3610656104c1fe49b58f3e3bcc249809f13693c2e0b081449df30e8c78583629ddb0c9c195833f08260cc43c487f295331b94544c74f03dd290e1418a428d63177c2be867f0cfa1ac4349830e95070fbc04c4a4385120c3a520c485015d28f613881888fbf1f7c7f8868c94770e541954a3985ba046a517c07f0099288e24387ba94372bb40048c9a942b08643eb4a11887e32724fcc0a11add27ae7b9836493cf1bec3a249e3857e1a624edc1ab030d274e03f80050db61be4026494384ea26fa484c275103b07c40c48207031a05223fcc57d0aba3f3a3f6c2b103491f8e3dc88088faf17b414582028fa30d8c3e1c33f06f60c9a3dec9090dad1eee07880e28f6f0e0c1b147b589263b123d9c3a30665189e23287b08933189c201869b090e19fa125c2cb0495048e08f8498817f048c05f463f8eaa18fa05dc46b0175173e36585ce8f5f250c025470b82461c2a3b7c6c70edd1d7e090881c8c9b1b24326464b8d92192a351c6c50d451a9636286a48d431b1435046498d921922044c1250111021609280848ba71b2c2e940b7824602da05ac123016902e609180b88d1b1b1c346468f8d8e1a3a393c7bb0e4d000e3af80028ea31d7c3a847198f5e1c6237dc7af0df51e4e3e887928f531f8c3d447818fc61e023adc7f90eb50ab63e182ac8e2f1f0c38b46f98fae1be237ac7ed0de9147e3de851e8f631edc28f47698f6a147a3b3c7b30a3d1d763d8851e85df1da417746e78ece0bba156c75d0559000e37380028daf1b5c0014107823e041a043c125010d042608f8108935316044d447a38a021e8a3fbc6cd0fed025e09680968e5b049439649d18d963fd2485c7cf1215273e23d8fca939709947ec49c78d9e3e3a4e1c2651f2d268e2cf89a2813704b404d4095825a025204cc12d013103f609480fc8237049c08d4117824e045a2edc6d30bb51a6636786988d831b3436046578da2195a08ac1270229046609381188d7f1b3435f46bd8d9a1af235dc6cd0d751a5e36786968d2b1b3c34a47ad825a1eb24a4c7cf1291270615e8faa8e731f8c39c49bf83e61d340c4476b85de147c7d9876a9377152c74747618ec20bba3b6c2ef0eda1daa4dbc1f303161d367c1874c936b0d9420089b386f6104c19549af8826121c200470386ce3dcc20143d3887e124478643cd81423d220e3c3d30a4a0f320e0c1c105ea071a0bac6d90f9e1b4c368857502ea1c0a3bac7ed0eea3b52045c5270a720f4455b89fd12f2022a4d6c08b0b3e18824a6c9ad14bd22460ab85748fe702841ff478d8bd61512045c08b0da21b344a646678cce1fcc3c646df8dbe000a186c6cf0d9a0c32446c88d11521b3c3668890935b29b41168ab6935701fc03649a98d9e1b3425c85e50ce918fe3e786d10d9a14d4293830705f208fc22b863e934f296c4d2c54714c1267e30089b4933b1f3c51e499b892a10024ccc227087223424cbcf6d02a91c063d78700929f1254762408b8da21b344a789a50115253e30e8623129d1b6e36d8002932b12d41bc498f8d9e1b3425986748fb31f0c3ec47f18f861fc20a7c4b9029d25364a6899c9317262c55b498d952226345614979931e25e45444803835e200a4c9c33313233b8439f498f874e0ea4541498d887e2a9a4c5ca89087e2a824bcc3a3153125de36986cf009626e432e897a8f830ccc2d187c10eed230636786cd118222a44bc865b12ed1f063eb87c092e33c541b3496d8d3a258e00f89618b0a012a4aec49706cd230636786cd118225d24acc54715451b8e00186e30e69255634e87d70f82169a49cca1b127228ca4a9c193031125364a6861f1335250e36986d1135e187c4aa4939887e288a49bc61f1e6924b61ce81ab0b8923d647a8a108fdf199c3f784028feb167c36986cd12da16744b847478e8e199c3af87f48e5f1fb4397892b82aa) (ReplayFast.packedGroup 6 0x72e3e786d30da214e429a830b05f2173c0a48771002e0064008857306ba072c0df807b148e150c418843914d2206a418c5350f9e1b443668527106218e422e890111fa239c30f8a3290630c1c17c8215047d072e29c87710022006429a86d30f9e1b442e781450ae60d741838f77002e05840a486cd107a23742cc85c10b8a150c2be807900ea072c31fc2150c7d072e29a852708ba072c40dc9390d87109c20641cb8da61b4436786cd0d86226c40d890111fe23f447d8831023e0b4427e83e303aa11c412d8f5f03961a1451b48dd8a72149c1e48881145520f650f85390a4e061c39f8ecd107a0f24440886d82a2297a41ec6cd11ca1b3c47187cf0da617042e2857d073a19ec46f8a9b15651dc650f86d30d9a14e4297830b0ee2006c7ee8015013211b437583970b8a220402e89fd100620f446e45cf8f9e1b4c368830b060e173c00b80110e19173e3e786d30da21dc42e785748ee31f3c36986d106160be44368771121521b629c85270796287c18582f92126070c4fe8aa912f224ec436908100b93f563e786d10d9a0c1c17c863b1faa18da84ac5e30a892a764bf80c51115278654e8ab290471b4c367882293bb0c2c183830105f227841c189dd06fa278653b837f13c1424e29c852706160be41e781c3110142462498400a11f03c402f45cf86160c1c00a85cea11b2abc0ca8a50a0df007c36986cf20de249a845c0f101614226025858b003d421e25a83769fe73fcc0375085871e0dd22c7c58f0b1a25a2841c33f157542061bd89fd0cf6200c36c907f8a962932784c68b0ed52aee1d1898b9e120d8a460c5270a6a11544c588c11575276640189fc8b8f171c0ca819713b12a7654e837d150141f634e8ab495872b0c496c6d30d9a061c496836691a308b44684f379e6e0d8a81ac0051e793d160508f449353058481a467b8cf60d8a2dfc7cf0da61b3418582f9037e06f41e185be861b0c0417c830d13520a324c7c5eb131d41ee3e786d30d9a0eec2df47478e8e062a83cc7f10e8541de36c81bea0eb06d40a848e18da61b3c470403d807a0262839cff10ecd41c67888744949f1b64527506f8b3624ca561c8a903112a962368a8093e7299c561822d14e51f261b484ba8d0f2a9434e8aa68b9f006c0c041cb8396173c3e487d30faa20043b687b90d0e1a924f7c3a7074227ca47cc1b3036227ba440c6d30d9a2202403c465100d23de1388678910323dc44088e491ef167c36986cd11ee167447c506d84ee26fa176c1250f621da4377870f010e0bb405c506b81fa0ae4057506989b21302833c2bd0349419623d84730679418e2f584b7081d243e487832ea0c30cfc2bb48f1813a23c2769c203040209c41138ed28c4b190c312505f87420d8a82ec1b10742165282dc14520b3051c0c68207204923c613a88f0a0af14341e44d6b8bbe35aa82ac3a720a706cc2ca503f814240fa828c68d1fe23f12805c2272015413e79e8188a09b013c37c86da9ee33dc41b1504984464122825c4b70e0d41260a385710c29411e25b8ef89e17063478550458446051a821c2b703ae0c3a3cac7950ba1410679e8186a07f08b40f7503d8a6214ec094812d072e016a5dbc38306fa2eda81dc437015940e60a38145040e06340f7874d030d40de0f085daa06b081c0a350338a9238f2818c217028d3ff634584cb0ed53fb60c681449fd310fc1984fbb8a92151c72c4fa79f4e1a927d9c5fb06c935ae10b820082fb05f410d8146812f0fbc04b4909814226d43a2874f121101360cb804c8cdb080c336861689530274484436186c23ecc2a59031095215246b58fe90b2935ae0d881b31abe005c60b44a98a8e186c6b5859507420e9c7dd84a91b3135ae2f581b103663ff46b58017184612a621284a89ad735ac7f68425204540c6818859507420e9c6c98019183940c60d881b31aca005c60e4ffd80360064609467b8cf61e3a7f6cd611ad60e842128ffd06c52c360048b0c8b2b3fb42c385950b46061c37487c6a05f3c6c36f502d8bd6103c20684471ff112a62f5840f081a0ca4254835708b940ae33f8675056a1a62814c2bb0d31098e1318656a04f0e8c3e85025831240863a681f09f67152c7d985490a8e40842f590171b12365c6de8425081e121c7fe836520470dec1954ffd8f0e3b8420684391ff940861b0854b0a8e36bc2ef8dad0493154c7b2424584920bcc12247d18fa20cba80fc57d0aa63f3a80dc09d04ea1b8280bc57d0bd62a2a7d9c5490a96405c6c4857d0aba3eca80bc54b202e17ac2a385570a8a15f480d501d884a0ca280dcdbd20331094028412389e6048a80bc3611b5a15f42ae8fcf0a8e36ba80ac349064d404e211840ea023121c21c8ef884db09b432b5009867e0c9a7fcc49d095214f27facdd7035e312a7b3c42506553be62f5841086c315241b049eb811a01623e0c9eb08050d863e090091ece152c1b080170036305c77c8d808f8340247b3854b06c20df47fc8d811fea0e8400b8c170b0e06cc3e04ff58a963d9c1be83611b1215647fa500b840e07ba7fac57d1f653d9e2a583611fea006c8059009002e404460c83a11ece3b2a808c3a703663fb2807c3ed0bb5402e1b0854b1fea006c1bd83832012005c19585950826402c3f983fd1932121c5c0900d0f6a31fa806c28b0f75402e3cc879b1dc23b7c76581870366)) (q (ReplayFast.packedGroup 6 0xa3c4b18a6b155a029413b86d9131208942fc893e8d0f17744ac45cf8d3a29c22cbc687154114e654e88cc807b14e4185803c8b1f031c43e452f8afe15120c2cf0b030911a60df801703850f5e1eb891a831f063c51343d7923a196c48a418f88d201d43e785450afe41fc23480750f9e063c2a2857f1e263c120c7c7cf0a8a067c234830105f20a3c0c780750f9e1b4c36886cf061615fc536827707ae1a0c55a86130a5e23b42c3cfeb034114be2c283d788d201d42bf819f14da09dc18082f9051e063c367830b11de0694367819f04ee1b4c4c286c300ea15fc1c78f0686d7201c2e8418f80ea1b4c367852f0afe173c5368277031e161c4c2858f06d60db4446897f09de1b6436786d3130a0f5c03a857f06be3cb448d88030f2a0eaa2c3c0750da616342cb804b12ce196c1b689768a5f1f3c2a244698f9e15140cf84690a5e196c4b0452f8b3201d436986cf06160be42978755037e20f4499836b0b0e24823aac59f003e067c23488a900ea1b4c367830105f2252c14789850b3625bc1b586c38b0e25a22cfc19f003e1a7436c87ae8a5f067c00f869d08d222a436986cf06020be40d8859d03662614147852f1296005c501452f8f9e1b4436786cd14c618e40fa86c288d3166403a87cf0da61b4436786cd06160be43aa85450a5e167c31c894b044e06fc2348f13106220f41b7892f0b3a26e241ec9a320dd20c60cf86830cba29840d881550e623b7c2c9818488d3166418582f90eaa167c4a581bf0da21f3c3668639044e067c2a2852f060206842348881032a29140d8815520de1974773459f833e1d543e785450a5e1a742cf87af8a9629422cfc19f0a5e1a747898efc8a5f166403a86cd06160c0417c804b003e14bc2c6836b06da2684483859f034241dc49847558a8e067c3e786d10d9e1b343aa86370f5e18443098413040e20c453882771e8a152446748318f9e1b3436886370b3201d4185830705f21a74025801f0a5e16344188241037e26b441ac36b0a8920c603a87cf0d9a0c2c180854506da072c48347558eaa15244b1819f0a6a149c34e88cf14fe0fdc23684548f5f067c4b68abc8eab10e40cf87cf0da21b3431c82270f5e29bc7f08aa30eaa208e2a58a4e8f5f1b443e786cd0c720be418387af047d1f86470804a8f5f006c29a852708ae25040ba45cf80ea15fc775446980ea0dac1b78468833f2acc2e787af15222acc3e786d30da20c2c183830105f215cc19f85490a962a0452989411e261f845538a730e6a067c3bd898d0661206e1c782a48fc31b4436987cf0aea058436c8f1314ce054c113894913e51ebe559854915491dc60cb81868e1b13f41688fd2879715241e546738ce60372375c4b701bd1b56420889d0192226231fc06700ca19ea2e7c547157d162636c8a4a8a5f422436a44698da61b3c23488f3120a162c4814469831a1b4c3678ed910450f2e2a38a7a833f1f3c36886cf08d1022e13d818a80f7152c52440758da61b3429780751fba006403d870d0dd6171203dc0750a5e01ec52d846d0a92295a03dc08b031a061c39f8ecd0f9e3b8a03ac52f01160c2c17c83cb00ea06ac0df807b148e150c0c681870e7e3b34180830b03421f3c36986d10d9e15d40b081410c2605444d34075879614bc180830b011606840c68a1f0f9e1b4c36886cf0d9a173c31f85890b8217142be854300f201d40cf87770ee215d40a086131db91dc63e786d30da23b520cfc30b0602022c0d2818d143e3b7c2fd8189125a0d8c138848711520dec07289e10656016c0cf80a904051b0e30989a48b1318fc50f85cf0f9e1b4c36886cf0d9a14e429383c90b1220d42b9833f1d920cbc3bb8edf0bf606241b38271090e22a433c8a668b131b4c3678589124d18fe50f87cf0da61b44366839d0b8a15d40b0863f14b220d477b463f874228aa2e7c6d30d9a2a142e7839d0b8a223a2e7c6d30f9e1b442b9833f14b61b344ce832f1fc61ddc2e0857d1dbe17ec5618ab2879714bc045818d143e1f3c36986d10a72149c18582f9037a0f2c485870d030e1cfc7708ecd0aea15cc0b0833f10da41bc4f78589065e2a122c4c67b0b16248a297c3010616022c0e5c6d90341022e29786d90a5e006c2c481cb0f9e1b4c36886cd0a6a149c2ba815b02b2022c22e84570bce18e2045c90b0a72149c1e586d10d9a18ec84689ad011514be3e786d30da21b0c31f84390b120c2c17c81bd03961b4c36685390a5e0c1c2e780151faa0264123846d0dd60e5c2e2805d0e1a188440d463f8c7e1f3c36986d10d871f84361470d91f2276231fc58906160be40de81cb143e1f3c36986d10d9a14e429785cf002a02642b9846d0dd60ce41cb85c500ba277442e887f0362247a2e7c14502fe00742c4c1cb0f9e1b4c36885350a4e005c00c80110d8605140a481610b9e15cc19f85890c7e11722c4c30705f23f54123870d0f5e1624513470d94c62a34154821511e91b0e3e786d30da20c2c183870c8b9f0c1c17c801708723f541238019143e14e429386c30ee2173c1e48a2b036226b453145cf8d8614e400880190a6a1b4c3e786d10ae60d7400b84391faa24e436685cf0b81206e557819713c91dc636986cd0c42298c546899d073a171479746c38032005c21c8fd5127214e400885350da61f3c368857306ba0be418581bf00f6291c2e7c5430d85) (ReplayFast.packedGroup 6 0x59450548918ab6179c2a2488f8e1e1d92446c2ab0d192206327857890ff178c10041a7842a051a0d1c1a305fa069a436c25d028d21760ea83e30ba1117e12d847101722354043445b88be148c22d484180ca0b34084464984b61922288c511023520f604f899a90630e3c19348238336067402548038afe0f0c1ba47f582de156400987ad012a0fcc2bb47e182de156400981450f5a066c2bb83f301311ebe3d787cf8f9e0e9c1d48e0a8f9f38741d18e1082330b94288811889bb137434b47af987e30dc1d08c388f2b05bc13481468f2314841cd47758cf219fc2ef86988eab13fc02e847508e60ca2394c07b0a0e0ca4239805c8e070cac1bb832708f6140426c83e700b9188627f86208db3124480246d3a0e61a32368c14904ca05120bdc17b028d03e610f80f88d9f051415b81468d9b05bc0a246c38922100a358c3e5079d1a4628686be8d0f1244381467789663be2310c4750149181e1d383668bfb0e341a3805c8b9f097c2e3c1dd0562012a2dfc16f0ab215e22cfc12902563dea2cbc28f01b9164e2f7840c822b142c08a459188e61626283805c8acb156c35486368a7b12cc1bb45358bda080a293c473080a116228ec5190a36147432e82c720a1095612a85f90c9111b615f869683cf079c04d446988aa15942a244558b5a176a1e5c5db0d2e15942be83219f9e1a6207cc0f901550c3e0cb804d13ce061a186c607057615142be8696861717947b4430789b61384207430180be016c0ef809881f714ac07d82f988460a5e05880ad04ce3dda14ac57f07220dd200fc01f2085072e00f86b0833f007c7b640f7803e03da0c7c01f205905d600f8ff8829f007c52140a5803e1e4203dc01f0e5101d600f89de80bb007c29e404b803e0c3a01ec29505e20a5a00fc01f0096177c05281751e4601ec00f804b0bbe00f40ba8a6f014201d42c0830d157a017455a86cf0d9a1b64530814f036208b433c8271147d05d62a380a580ba007c02585df00ea160401e830d131e14d4293830705f22abc55680a51496153453b86d908da3f8c2df824108aa1882052c01f0096177c790405d803e29d41ce852700ea16044c78535007a0c3483d845500f6012c2ef86cf0d9a02945428a6b06422ab405083331de21de424388f700b9029603a801f0b021b4c36687cf0b8216fc02585df0a8e208a03dc01f0096177c03a8581131e3b5a02ec0a10da21b3c78d895f03e21fcc2fe899e809700f403a801f0b021b3c366830105f219d433b84b9051900f603a801f0b021f3c36e401f80960c041858075031e150c36986cd0f9e007c2e085bf0db2068452383c30da215cc2ba803d20f605d42e3838f00b9012e0c786d30f9e1b442b9833f00ea150c366801f0b8216fc36c81ab148e0e7483d81870e7e3b84025832f1491012e2a5819f009601d40c785430da61b343e7801f0b8216fc13b8a6b0bc6072c556404b80ea063c2a186d30d9a1f3c00f85c10b7e1b64052818f0a86007c03a907b00f6063c2a186d30d9a1f3c00f85c10356291c1ce86d1009502960c785430da61b343e7801f0b8206ac03a8a47073a41ec3688a850097062c3ba873e803f029400f8691009507ee243839d06f1072e36c854f149502960cf818f0da61b3c185830105f2072c2ee85e9051e07ec1e58a6b155a09dc05289850b3a246c2a78589037d02961e5819f031e072c2f48a6b04ee029405085dd155a07ec18082f9051e1b4c368830b0cb63d1c4c1859d08d224621e5c18f039617a418082f9051e17740cf859f0b2e197403a86d306160c041e585930b2223b44b3838f0349167e2c28597831e072c2f485970bba151c7f3459783f60c0417c818f039617a414780a507ee01d43e786d30da21b3c18589850b3a166c48d896f037e070c1de88910da21b3429a852708ae18ea0fdc18f0396177477d41cb833e063c0e58aa90b2e072c55b81fb0c3e18742cf8aa9014a0fdc0cf830105f20a3c2e78f35090e1524460846d14f107ee2cf81fb03962aa40c786d10d9e0c0417c8687156a178c1478585130d1a1e0e58eda8b3f067c0e58aa9031e09dc53685978bc6151c36141fb83962adc05283f7033e1b4c36886cf0a6a149c0fd865d137a187422c89b083f7072c55b8aa9014a063c0cf86d30da20c0417c81fb0cb61a0c55a85e3051e173c4c1861d126d07ee0c786d30da21b3c18082f9130a26f414781fb0c3e256a0e5c19f031e01d4369830105f21a74557859f157a178c14785cf04ee165c32d858512ee072c3fa83690b22259a0e5c19f0b2e1a74557859306160be40cf869d155e063c2cf8abd0bc6173c13b85970b0a0c0414787e1037e1b4c0e588ec8b2f067c0c7869d0b3e2af42f185cf04ee0c0417c828f155e1b4c367830b0b2d167e0cf869d1e75165e4c2859d0b3e06fc48d40a5831e067c05285970bc2179c361868715521a7455746c3a0fa2af2343c0a5031e165c2f3819f0bde173c13b86830d0d173e2e78a6c8d0f0c0417c818f0b2e17bc14785e7014a1b4c367830b060e261434386d9037e090448d89470b3a2532343c30105f2063c2cb85ef051e02942f3819f0d9e0c2c0d088ef032a423434e8a4c8b2f02940c78a9f0d0e165a052c18f033e007c05285dd0bce2a8c3418a9e814b007c02580a50b0a2a7a052c01f031e067c36886cd060e0c0417c85e10bde)))) (q (q (q (ReplayFast.packedGroup 6 0xbfc29883ab09f20ba4127825b04a6229c46588a50ada23241f1862f01d6119430d8631118e13dc35188090f72196c344c60b0d3111960938129018a18bc075812d102e0f8c14e8537023a1e0c131865b119a19e42f98ac10d1a1fec3fe84650f721a7c42e462f8a6e14a417b862f120a098a27cc1cd018a049c041812909f20b0c16082c71142229c07581570b0e232434088cd0d0a16dc34482418a520c1417b86bd048217b433e46898d5216162c28ab08d0b0c2417b81be8d030bfc29886970cbf0bb434c45878a760c242d985da89f3073406283ab025a049c40b8083023a04a417f853b0a620c242c381c903aa228446484550bb615bc2cc85b50b6622fc46180eb0eea0f8427c86970d4a196c3f14587839a03141d5812d024e205c14e85f5023a1d94387848f117e161c2b888ca8cbb1a344664587839a031409385f5025a205c08e83ab053a1d94387848f117e15bc464876d0ffe1fa417f85310b0e1a642f9864c8b0f073414e80c50106049c09482ff0612196c466876f0d1a17e42c688a51f3a1b52247c02d01710eae09386cb0d9223242b688ca839b04a417f853102560734445869907561226305860901650eb601581d1111e02e21d5c129039a222c2fa888904b611c409488890d9214c417f86970d32177c2f9812710aa0b140968813023a14ec184901f0c9a176c3f4888703aa1db414d829910c2219c176867f0a7e161a176c52905ee19a43798904839b049c0948855058a04b440985f50a761a0414f82ed1112096c23884890cf20eac0e681c903aa218443288870b6640da1d5c6810cf211c412d86c7025204b4409812710aa14dc294811d0a620bdc3b682ef0fd21e5c3ea88390c96193430d85f30bee1b0444285990afa19747af867d110e17ac2d885b3086e220c03e84fb00ce0eb44fa870b1f1e0eaa244c129024e020c29482f71562122435e80eb024e04a442a84fd0d8e04b4409811d091e221c0ea83e30eda1dac3f486890c99123e093812910aa13f4363812d1026047429d83090bb6166435288051012202c7d7876d0c9a072434488650f7216d41ec888289131b1c094812d1026020c093811d0a76186c32587dd0fd220043b681cd039207544308865110e40dc2d985990d4203aa176c68105da110633c808314690f5e020802b13a90bb634085370a520c1417b82ed0d821af432b857d0bbe19f2176c29f0d8e049c0948855058a04b440985f50106047429d83090c3618bc435824f146a1aa42ed888703aa09d43b08757045d020e29482f70cb20bb435e83d70c5e18b4041827b0a620bfc32c869712fe2894341864f1459020e32c852905ee1af430d86bf0a620bfc34b8127023a122424a848f0cbe1c9c2c786c70106031c3f288b308ce1da43d4844081071b1c093812d023a04a4424881110d221d412782c908ce110451287ab0f4e1a1438a87610eba020c05c465f824e04a432f43d785da14c417f86590d2e049c09483d70dce197e06780c90cbe216a373c6590a520bdc35e861b0d7e04b409488290dce1f94063881107c60f6443c85b110e11b9e3738726905704b4093881503aa22da414c127025222e4063887a8b1f049c094858e8fcb04b4093881507c60f6445b85b1115d1c9e0938129025620a4063882c8dcf123c2448661823a14e21ebc6590a520bdc17686bd0c361afc29882ff0d2e09ec1eb465d8b3204b4094881310ba0f6444385b11105196e06284d7119917d60938129025620bc062882a8a731b2412d84711f610f5e2cc812d024e0474094812b116a207c4bf8877106e25f436384d704b611c432587e50fce119442e897b0b6225ac27d83d90f710bb629882ff0cb21a5c0968127025214ec09580eb0d8a14e432d88b5103e25fc43b883709fa135c32e85f5039a07540e881c9107625ec46b83d7206e15b42b785b512fa25944b58471005a0f8403382ec8beb04a443b853105fe196434b897f09ae0aac09388b509fa0b440958837025a207c362811d0cc21db43f486e712f617d44be856b12ca0f84237876a8beb14c417f86590d2e25fc095883708e217d432646e7823a1db43ea812d10ba207a330c127116a13f40958837025a207c362811d04ae096c46b897d0ada25ec1f185710ba225943e9846f0f71197629882ff0cb21a5c093812901d614e432d887712fe0aac45a84fd05a204b440f86c50a760c242cc85db12f616740ea83e307ae04ac41b812d103e049c45a811d06120bdc0df81c300c619744a2815711ae00ac12b8087810e1bbc373465d849e1c9c0844539824e04a4330865d0a71196e09381290cb6163e2c788ba923b06c4478427984f2125c4ae869d0ccd071617185bb038a158c360491b84fe080a48cc4ff08ad242e0d985a2920f137c07e49058d7a407c360490383be026a480c47f086d10c604e8002885710ac218805c91ff02847ef48fd9fe6062a47dc37707ca0de247cc4db073123de1d3897091eb265425a8543082123ce2c0902a8b9f0b4c0a485cf028d16461a38328860f0f942f583070bd63be42c8840e91df106419448ed8afe0de2473c557069215da471c16f0aed2386804832e91bf04b4094805a91bb1aa47e148d5825a049c18482f700fa005c0df48cf942e152451248c1887e28c2454c54d0a922aaa44ec129024e0bfc17b85969137151c5124899939a) (ReplayFast.packedGroup 6 0x4a417f85310d8a1b1c4e480eb0cbe22ea05dc127004204a4022872708d6119c23788b1116622ac17480eb008e15ac4158127116e021c096881506120bdc2b888930056095c04487050e121ce43e981670ba2052c2cc859d037e227a023c127025a205409488490a7614c4021804704a222b2043c127025a20541f183e1116e15ac4554065808a049c09480211092133409688150e4e04743dc87670a3e1ff439e8f610e2a019445b856d0ad6224c4558257091d019602281270252008442484cd025a205439380830a6e0c1417f853b0a62172c0ea80650be61a6432b858f0aaa1dbc2c5858d115a1b5404388b1016e228c1298951091e010c12888aa816f049c0948849055602dc02180ee816f0bfc29d8531061206a41cd8141064615da043c127025a2054094884905fe0c24300875f1146010c0d4812f0282224c015825702d10196093812910920bfc298812b111a22ec24486988043011409482ff0a6204ac043869900421224414402182520114063802109e6049c03280eb0d8a14c417f80870d3217cc34b87750b021c9c12d84710a7e190c0968129102221e41f1811d0a7614c42b9864d0fce1ee426484c710de3c04439408780ca1102033c36b0d490086093812900ca03ac3628021025a0114063881109e61c9c041853b061204ac2ed8599017e1a942c78679100a202440584cb15623ebc03388290ada15ac1eb885e80cf04b40948811023a096c238864d0f721a2c1ec876d10e207242da886280cb00840968129008a031c40884f3010614dc1828127023a14ec184806710f2176c2c385af0b6216a405f886310e201f405d858f039201941ec89f7140a1b1c354901f1402195c4ff88290c8a191c7844067808a020c29b8529060a0bdc0338087105228d43548258810f16640968129018e20441f181d50d9613cc393811d08e2021c09484cb017e21f2033c045018e04a40338863004204b440884f30e4e14a417f853105ee1b0405b861b105211c407484cb10fa1a642f986490fba1c8442040678042011427980c70e4e14a409482ff0a620c2417b80670d821afc30d80b7105211c407484cb10fa1a6433485f3017619240e287dd00c61c8408440e9808a1c9c0968129018e20441f184f30cc102de29482f70d8204b409480c710220f8c0ea86cb09e61c9c08e82ff0a6218bc174886910ea093c51284670c9e1a645168ffd0b1d019e0968129018e20441f186cb09e61c9c08e85990b6e16ec2de887100ce02ec05b882905d221d4233871e816f11c405b40bb82520bfc29884cb098e21f443986050d3102de096812910220f8c0ea86cb023a021e3dc87d30ba100860968129008a031c40880cd0e4e020c09382eb05a2040416682c901d6218c43485870c5e21e441483e308be00ac01086e510be1cd43408157029a1a1453285b70d520902022c1270252011445a80b712f6021c16882cd01d6161c48a40878252011443b8127116a14ec18480b712f6176c05f8a9d0556135c2cc812b106e021c4be847104b602ec096881f0106047407480eb09fa1a94404880b0f721db41ec81c912d616d448a40e98a760c242ed812d103e049c45a811d0b0e16c448a896b039213ec1ec876a818b1f7c32640bf85fe14c434b901f0d3102de0958045106e021c4be847104b602ec0948877025a207c09388b5023a0bfc298830903aa0f8c05f8a9d0d2e1a6406280b705460a9c074893d11d623a40158f9d11ad031609388b502520b4417680ea816f075405b40bf83aa11c412d82ab017e041405bc2ef107202da05fc4d707c602fa043c0bb008a04ac41b812910ee04b440f8127116a020c29b8305023a0bfc298829d010e095c127825311ae251449e856d0c5e25ec07583e309fa031434c86570ae22a7430d896509ae11bc38640c5825620dc0948877024e22d408e85f30c1a182c4b98a9d09a611ac36940bb808a049c45a808302520bfc29d853106121b2c36286c7139225ec0758a9d0cd2176c2d78320810f01141d5829d010e04ac41b812910ee04b440f8127116a020c08e82ff0a620c241778fc50eca1c2441c81cd1fe21ce44b281d111ae00ac05d8973018a1a6454e856b09ae1dbc0b4897b025e0f8c2c6808911d6010c0d441d1808a0eac14e808703a10eae09388b502520b4416480eb0c5e251214ec129008a21dc09388b505fe14c415182ab127a1a2454e41d1825620dc096881f023a0bbc0e6857112c9073641c846f091d03162f98609153a135c3464087825a207c0e881d511ae15b44bd4045810604b4093811d025217d40e680c5053a205c02285150a361464235846708de11c446288c7117e232c04382e901d60eac1d6876d03a2075444a856f11910eb609382570ae222521d5c537060a049c40587ff0d46186c32b85f30c121972174c5370a520c1417b862d04b3241432b4087824e04a416082c7114e18bc0754045824e0734062812d102e0a742fa811d02520ba444a802b03a2095c1d580eb010e232436583e3075a0b04453862f119623a412b81d10056049c09482ff0612010c02286d5017206a4388812f0e7609621d6c2570759021e0968127102e047429d83090bb616c42c388c300fa22841ec88250586271404343ab8bea095c0968127018a205c14e811d0d8a0b1c1d642e9824e0734062812d102e17d4041811d0252)) (q (ReplayFast.packedGroup 6 0x1a5a074c3e7064d038617a8303047d03262628521098503162f18614817f00543d140bb8a061afa05cc1d507c603b205bc3e30c4e2742044c43f1dd9021e2b18544810b156c1c240838bce11442084067878623b2032c30905ee06f42af81c28093178c10c820280430084093812901c2281a023c17f0289011632785728087193c2ba402d887e2342015c3a7036619ea010c12d024e04a404180450042033c064880f005a215c0ea83e3008e00ac2cc804301d60b1c0334043805616640238129008a0084067812d024e0324407802d10ae0f8c365811d05fe14c4042855310ba1f4c3dc84cb098e216c42886970d3219a4302402b8a520bdc024853f0056010c37986c0808700ac2f980490a7e011c09480450042033c09681270192203c016885707c60754365812b104e020c08e82ff0a6203ac3ba82c70d2e216c265829f0d1a1ff43ff85590aae1ee43b68a65151e119c2378257049e0aa2015c049008e04a40228021019e04b409380c9101e00b442b83e303aa1b2c0958827010614dc18282ff0a621a64015885b01d6132c14f82c7008611c42aa865710b101260238129008a0084067812d024e0324407802d10ae0f8c0ea86cb0256209c0418537060a0bfc29d853100921a6442d84cb053e00ac0758679058e2ac455c858b0b362134427804308d6119c237847110a2214c42588590646195c3148835072d010e093812b0252209c29b811d0eba1dac400824f04b61a8c42388590c36098a015c129008a0084067812701920194422853105fe1a6442d829f0996011c096880f005a215c1f181d50d9604ac41380830a52047429d830905ee1b0435f80850bca19f43b387b10b023fc4377868f0b16163442686d5073206840218141011200ac41f40658042049c02280cf019204a429882ff0d32216c14f84cb008e04b4407802d10ae0f8c0ea86cb0256209c294811d05ee094c03286c10c3602143b4876b1f5e0b0412a88470c5e2162042c129024e04ac413846708e2214c174885880cb011401080cf024e04a4064853105fe1a6442d802d10ae020c33c85848093011c09480450042033c09681270192203c016885707c60754365812b104e020c08e85f30092216c265829f0d1a1ff43dc846b08ce11c4428885310b21834174884501d6094c28e40498be6011c09480450042033c09681270192203c016885707c61b2c0958827023a0124305860f10b2214412d8471098e1c72024c53105fe1a5c0238129008a0084067812d024e0324407802d10ae0754365812b104e020c08e853b06120bdc422829904a601940758775058e1604177876d0e12202c352859d1086070c031872d00860e640d2884d00921b52032c53105fe1a5c2ef86690a89011e0228021019e04a409380c90a520bdc27684f1091a122c277885301d6213c05d8129008a008406480cf024e13bc42784f101d60bfc29885b9008e0a7c14c885b108a0c3434c40478042011406780c9024e04a427880eb09de213c2de884305861664095882709da214c174885904b604b4407802d10ae0f8c0ea811d1ebd00b602280210192033c09381290a760c242ed802d09e213bc07585b1109d00b60228021019e03240328047024e04a429d83090bb602fc42d829f09961b1c096880f0256209c0418537060a04743dc851f0ffa1c5434685f3010a212c016808710b215b432b804113aa1aa433c4087824e04ac094882704b602e2042c065024e04a4096880f0256209c2b5856f10b220fc12d802b01710196093812b0252209c2378471109615ac42c40478042049c02280cf019204a429d83090bb602fc42d829f0d8e1664096880f0256209c041811d0a2e0f641f0884f1096021c2da856b01d6210c42c82c70392096c7d34021808a020c0968127023a04a417f853b0a620c2439380211092205407480651052096c023851707c60f641f088b7115e22ac2ed80870b6a0f2c2cc80eb113e163c16781c905563e9a023c0450e4e0194414847104b603a4093812900422124266812d102a047402380eb09e2147c38a8085091e0314455802b0ade224a042c0450e4e01944148471023a049c094802110921334074804701d613c43dc87d30fce096c0968815116e19342a389d0808f011439380651052049c094802110921334294811d05ee02dc02386c10c3614e2023c0e9008a1c9c032882908e2049c09480211092133408e80b70a3e1c5410587b90fce096c0968815020a22bc0778587017e227c326858f039201a42fb848f010a22c402388aa81df049c010859901d201143938065105211c40948849099a047405b87b90fa603ba082c59901d201143938065105211c4093812900422124266811d016e1ee43e9808701df22dc41585d0818b1c5405c40bb8d821afc31a8633017616042a240bb8a5214ec1e48451152502de0108127008a13bc457808709da22cc3938065105211c412d812d102a14a417f853b0a620bdc05b86c10d7e186c319864b0fce0734455833520ae160437986990cf902de0108127116e01143938065105211c412d8129109213340968815010616642a980bf10ba163c3e987cb05560f747f880c50ede17dc2fc858b0b1a22c445188ad016e1b52043c53b061216c42ed406581d2049c01080450252021c05d806509da13c445982e901d503a609380210106) (ReplayFast.packedGroup 6 0x9d43a2874f08d2202609c81f0900b40bc80d42338466083c100448b82920514103816109150aa621f82a88fff178c10147fd8a923a6a3fdc3530aed06de26c850300b905c60db817102bd1fd63fa8d291a3e124468e47f59f4a125c24a8d9e8fd317bc20747d385561f4a3f3c5e90476158c32047e58f0e1efc46d47e38aa617223f0c0dd05ba08123efc5ef04011f7627480fc8b67178c10b82010b9e080a0aec5e1081d056632785dd0ac6005c0ae81590c72010c2d982e303b6070a0d4c16f0ab21b340d4815e8fab1784212840c8fa711cc17642eb8afa0baa3e6c4d908e613fc02e47a98f520ca23e5ca410c291ee614782d701bd1ec607880de8c4318841c6807b06f11ea61958621081d1e9e7b589aa8f3b05fc0d346cb8a922b8a2fec07901c9174607883d685471df43d082a28533027414c424b89ee092a163c09f058d13361f385d087c702742fe4125813e133205bc125016d02e636580b884a70fc4129430b80320c2a0b4c58102d10b0e2f382c2854f15fc15343d987c612bc1ec425989060962052c34f01491e5e13382248f0701bc243876f84e203fc07243e387b2128c1f1476d8a922c623b5c54918b51da62a48d948ecf06bc4db42bf83ba0afc0d2476587360dca3a0c0e70e811d862a6875f8a923a0a3abc3f1206d1d362ac86648e97004c5a847498c9e055a3a0c20701611a2634486a08e7b08b47c143cd84ea0f32390c7790efa3c6c795903f0e421b82350cee11d9a0cbc35081508a73160429c44898b02122239dc5551f310c8621f832107fe1e643d08ecd0ea21c8481f473982fe4112396c1b103091c8610381eb1e82051a190c43f06421b820c2c721040e07c43a4874b1d9a3b7c0c281508e43051c0a48161031a1f340a846c7828e05240b688228d8b0fb439046638d8a1b1c33147278af21c860f285da8e3f15246fb471d8afe0212388c17f1fd91c3e111864c8e1b177432786108e17152470747098a92339a043c5dd010d1c162bf85da8e071cd483a46e78a921b9a377c54d0aa235ea373c54d1c5d1b560b088808da738cc2c08e1a8d93124c1b346bf842e0522352c1ab01151a860b090608d3f06bc63546918a9236e2347c5490a9a36da346c54d1b851a2e0d9808a8d13172c2d146858dc63cc2340c22d1e6119962c08fce8cc315246f4465f86fe2eea32ec4bd0041196e2a68c228c9b05bc0a3464b80121b92163c49320060b1a324c1b30315191e24882771e71110e3d384428c8b153475346438a9a31ca31ac7c70b4d18ce2a48d0a8c5f09dc2c346278a92153468346258a9a3452307c549196d0a462a68cba84bf0bdc29882ff0522097a305c1b11e5118260d883c68c0b09ec7a646018afa1e322fec1951285144628886368bf326a481f45f7801a1b922fac58106f112a63a284a88ba314b429283eb097e0dca2ddc5dd0b75074e0e9880a8b7b16047cc45bb8c9e18522dcc2230b723d3a2cdc79b0b361e822dcc147031a058477b45b78362061c78581508b6b193c31b45b18bda3d92254c74f095116be24b836481d7193c0a4861501d6184a2d2c5810db91676273839a8a37160428d459b9dbe1d44254458f8c4a18522c6c5810f19162e78181448b133cf476345879e7a3d322c2c1b500dd15962928396878f06540c343b7878e0edc02e453d831a276a29cc4b906ed149e34d85a488e31b94238451f874e208228ec1950a31146e1ec84ad09420f8a28cc1b32081035e38b80d68a2f09d476343d986f20f641bb42db85b606f228ac19508d1144631e82df0d2113ee2498a9489f30e8c4b8411785ae045a278c3a31e1913be21c87b289db148c08d44d7832a09d4234874d0fd5134e13b818a899b105484844cb8f1e417a263c197031113161ce88bc89871aa433f448f871a23ca236c46d0c81123665283c317dd122e2e68152891312e41bc44718e8a3c72237cd3f04ea3822236c69b0b4d11ae77783fe88d309d40c441fb8efa1e840fd42a9845a0aa2233cee11fd111961a0832e84af124c12b445f887e0cca22ac5210a56115a220c50120d10fd607880ac87c7098c02e83af06e90c2e00a830a87bb0de41ba84ff09b612fa1ecc3b904c50f5e02c8a8300bd0f2e15b81a08573089415c80ac875b099c23c8f76875704a40968058870b039c06a430b85720adc18582fd05720adc04c805886d708ec0af43358d061992190cf3307fd0c361cb83008617017c1f7805884c70e2c13142ef86820cc2176c37911f61622175c6a90ce90ba6170811a85cb04ac09480aa859f17541f5857a859b037426042c789260d92161c23b040107ee76281fb06650b0613d8ec6855713642708376854f0ec41c5837485470ccc0fd840282d312cc0b4830706f10a7e3a08150853b124c78c429984ea40bc3f542638722017212fc4bf0041096e7bb8f7904b311e419e42578f3a100212ac1b11da5092e362824a816f1b2c05b40b9824a02e2129c1db08d109463f087f4849f0d142fe42418e060dd20e5c021039503a61f280e88417097c43641e7800a28ba0eac57d061501162aa80448087155402141d18bde10420e6c57d11b907261ab88ee838b13fc29341a983ae11520b4c5810a79059e2f28f6282af17942b2414d85ca144208ec3f503cd0426273846c820b17bc10240ef8bde080a076c48708721042075c2bf09c6))) (q (q (ReplayFast.packedGroup 6 0x240a184c3a3121d0c166fb85471bf10bfe2ab8f5685cb1144823406b80061e3c1b3806b0165097e1d1836283ef12441b241bf8bca097a0ccc5ef08521e32095c19313a504a62c481b10dae09c439741279e2a0d8a059c6e51dc901963d386da8043233c44d8a2d086a408c0108a1d113628b403280b304320b92059ca13037e0274503406580ca275c0598021143a0bfc18481270afe28a451281a50a961b9450587350e8a1b342db8a0e824f04a450b855100ca275c09389e90256274c4e6889b145a1ce4505412b80ca0da2094c06513ae04a40cc812a825b0d6c38d4129913628b40948a2914160214095818d0d9a226c5168149042e284c50786f5091504ae44d8a2d025228a40428a31024e27a403289d7016604ac4e680151432000c3be87a10b3e28842cb8f491fd104ae03289d313ad04a609389e9036601944eb8a2502521d143b8412980ca275c05986e4824f005c00c8a1900ca275c09380b3913628b4094812b001a002c50b8a0b044610d4059412780221b9439a8a0f113628b40968127139a07dc1ce807d03561b040aa8161113240c437986f483ef226c516890f12220cfc1a08a170de640742cb4065804228740968129066e07dc50b402180420d7c03283aa85ef15f41e74021860a0da4010835f113628b4338857d05ee0f3e2af8fce85ef27a41af8065025a049c18482f7141e06f40d788190c7e225a182c3cf025e0da41af8065060a14ec2988309002e0044507818111320e6446943cf86be019444d8a2d1e9e282a1b4c82913ad00861af8065113628b417f82f7079e00841b4828f13ae1afc1e7802104e228d444d8a2d0b4212443f543cf86be0f3c0938129090e0d943c786e901ba0194138882b03111afe0c986bf141520ae0968129105201644eb4829832e28923f5c70714411e3610c8616837f049c09481bf01bd06660cc8a248deb28c4507822d1425165e4608a20805f165c01746c18dc60542339c3a70d9118c60d7807f03262062146c28d1e9906fe25a84b9037d07de1d581f711bd187e0d788f08b3f04a40958427015914a63f58007205d0b361d0898a84bf160437841bf913a14a412f406580ca20e40df81d50b3e0b320dfc6c1037e01942b18839002604b409482ff0a760c2417b86f5038605bc32e836b0ce60b3430f81a50bb6016c2ba88e30c62273c20646f5802e06fa360c01b037d19ce2f385e50ce501960df80171072167c0324671906a2872032c1bf00360bdc166818d061219c40d581c300ca15f43c68a1913d2287451083a3030e23044c9467185ee0c141218839037e19760b7855902bd165e37a86d6897b0dec2d043c99e3a0a367678f82837f287414681bf024e04a406e8271090e063417f8309079216820dfc28d037e14a429883cf202e12f2146c1bf024e04a417f82f70042037c14683cf0a6f17b412443c986f6237c0d241bf8a5214ec0df83c911aa0c240c6812d02520bfc0d2805b06f614dc5438a97105227ea29bca1d005620ac4f841bf9072167c29b83cf0cba17ac79381bf14510f3e29482ff0a620bdc1e745379072167c0df8a290a6e19cc2be855d0a8a19c42cb46738a520bfc29882f7051e12ec010465d8a520bfc29882f70cb9165e17f8309034914de093812905fe0bdc3758596837f06fc00c89e8879f0a4c2608020837f20e42cf82cd0a5214ec2cc8063079e06fc2b085e50a6e114430fc5450a52049c09482ff0a620c240d288370ce612f229bc561067a0bfc1848349207a0692166c529024e04a417f853105ee0a3c1668020837f0bdc29485990d8206cc29d8063079e0c240df88390a6e0c14123883b125224345188a0f0c3e1a741168925146a284c6b5865690770e9c50e482fa0e2061a32ec28d0cb920b61d4833285d717941754603835e05420fbc129107207dc3b188a886d3008429b8529024e0bfc29d82f7105907de41c8311207a20bc0fb8603025204ac2cf80ad106e0da420385451076154c46a483b8aae0072301c3110a6e04a4298812b05ca02b4111843683ef005c41c81f710760c4481e882f00ca004c29b853b1f4605bc0a385450a6e04a4298812b0b7e180c81d483b83ee019418482f7038620e40098311207a20bc29b83050a76006c1ae8545112216fc2f0865683ef006c188903d03ee20be29b8529024e0bfc29d82f706da160441741f78a760c4429b883900260d7418282f7107640dc2af816f0b7e15140a3815f0c5607dc121483b8ab214ec188853700260d74471483985fe0c240d04835945200ac4f44671906a14a4093812905fe14c417b88370ce217ac14782cc8ce314a409381290a6212f425d867101b920de29b8529024e0bfc29d82f7004203dc14648358a6e14a409382ff0a7614c417b85ed0bde12ec417c021105b03dc149482b905227ec4f681b1074219ea414c3a3005619ec0d78a5c904f209451d859100b92096216843300b91a562f48200841b05b41068146818b10d406245c7828e171c0a4436b8ac60daa271c6950d32127427187e888431a5426e84210d2d1fde36087f70a12074223cc47908fe1032410c1e3013514d60a0861685030a0429a481f892612446a348178bc2185a3eec5410af1014e02987dc81a7124c069481583ba419a0fac1f50fd202a4071442188420572409c275204211a2408c09f0dc9203e0d881509017) (ReplayFast.packedGroup 6 0x2fa4acc959032606545bc49a38a0e14242e449a18a9630ba4cfc1b118e126766da8da1074236524cdc09d04ea02ca4c7c54f15cd26360d88c4e9313112c02e49878a9a2ce21e1c3c3091126167e88db4930705944bdc193126525e60ca8baa90f321e47be49778aa238f24b9cccd045a344a4b7cd03045a331a4b6c54b196d25ae194839692d3121c787475d81422044405417582ea3be2221c4430eb9074e0e9810690270b5400f45d3813a204a1efc4db09fe01720e7c1cf07be174a4b3c19703cd25962b084510679245648a8963895601724a4c35b1fde0f6c0bf894892c3127c211840a81e703cc13f80dc91ef027c24988f690b7216c206495b8b0212cc1b8495996de065c60f43af87720ebc02e847d112925461f690369053028c13d882887cf0cac19383e70d8d25363078caf12970a947f7835b008e0f6c0bf80551293029c020494786820e8448749458c1e32ba4a1c551195d25061488cae927f088c058493d8f6e00141c1807f0f0a1bdc026493b88fa219a1f9c3f3064d090e121804b03c2010a49cc0050dc924de078805889cb12d484383730a860ee41d7840f0822220c23984e500b924ce4078ecf1e7d24c61168152925f155c1a4857308fa0142496c3eb09020d72127c3b9075e1b1c443824f065524a621f8ef08f93148c29587c8924f154466d46a389ce1a5a168c2d10d452496292853308ad23861bd88e092470e2402e489d8b02421441885ff07ce2272490c57903ca06023b2c4a70a4a14843b2491f884a0572055c0f10155213e18184770a7e213c0f28578922b1044207890d889a240e20f805c91df15fc2ae833d10be0dd2337c32907d60e6230bc5e10cde185a3fbc7f70ce923ae2a0861491d30bcc17d820f051d237e194804507da10aa46ec42700a123661f6819e91af17bc37a48d58bd61bd2430c50b10c104862138328823f12ac42a40d38242047c06943b5878a0ed2469c4e100b91b562aa86d491a310fc1ff487f843221fa0edc57d039a17240ed82da918b08542f488c5042a3eda467c2190ffe08041388227051923362a4854d16c5232e8338f7c91930854463c203118b165c10044f1890e13c2461c9c302bd22de10c88b6863b0c7418f82c691832c642a38b1c916f153458e476d801e22dc004876c916f153445b48bf844e19722e7cf870b9d22f616982dd01b922e642982e101b922de38788b68b9f173c10f804a916f00242a48b62916b088c21485e10c2a22ce43180ae91630e8c82948af800222b613b90249157158c0b6823502bd22a62a38b54914f1b340b79058914b05e40a248a38a923232406c8d90c0d1d6e3bd8ef3204d09f63ad827c8d7714041f2805c80531aec28185090815009e24086568047009c011802910190ede1a4855708a2179c19e8051076e10422dac5550b692286209837b058d22762c0842b064612b41bb489b85e20bf40de489987460cba44ac5e7081e103424d844900b9223e2138f5b0a860ddc44783289127142c28788f4911f0c8c207840b0a861882137c5e30c2a1c6c057826f007122367e583a913220cba445c1d903020bcc0de48899a02151c67e4887864e0ca41f286c6910b06341e442b9857202ba441c0df10c2038a43dc0f10f76006443080de8d7b170c35e806090f30bf41818224891f12e429c86a9091d21de047805a90eb109c8314873a0d602b242dc3ad015913de27b885a905716044154287850e19fc16f820483873f340eb82f103851af617186bc90e3107c195486f8a96350a436c54b173d21ae2a78e1290d31784214840c90cf0d5c194486584ee391a431c26f090a3dda430c2d7023500e601c8f7890bf13841f5805c86d30fbc1b4485d890a09bc32b485b8c461a8a42cc62d08ed215e42b8d95032e2e9a42bc19503262f5242ac5e7089e1042429c2af05aa012a428c41900b9213e29f8f5c909b15fc425c38f0481212620c84830651211e04f8fde908b00240068aca906b20d46bd4209999e32a41048d128c2f101430b427384e613f413a8277020e074c3514843832a19ea420c54b1c6120fe2a78c7a90771b1c19443b5876a017241cc165000e1b0241bc1930016410241ac54d1add20ae250837690531d1438c80d4904f15447004825814207c2411cf4b1acd1bd621386f483eb12dc7f281f50fad0ede28084d908320edc02e80751f7d206606f82b3051d1f961d387e506cd1d1e13d874689af2c1c5ac8b1516ba135c59844c38bca15f426147eb86a60c9a3e9c507064e0f940cf47cd8aa2152c69d4441881a110420847a98bc21e9e21286f48f1b15246d54755835e23f237ac6f508191cbe195832906f6420a394cee902a116ce15384a100b9008601085b28deb00843d446c78042209235fc021104d19c601087d285db008417641b7804206da31fc0210f99188601086208b8f00842e340a5804202921ecc02107b1173e01086c6876f00841db451b8042146a0b4c02102d1098e010826288570084215459f8042208a2cbc0210b9d0c1e01083068b1300843aa453b80421ca2127c021049d09060108240803f008400f419f8042067a0c7c021031d05d60108174829f00840a7407b804201ea03ac02100e90176010805c80970084025453180420f3c1ba837906461f3419e43ab80420f3c1d582fe879f0d141c4832687571f341bc436980aa)) (q (ReplayFast.packedGroup 6 0x1a5c15d81488d6b1ad413a827b1c2d1ad669882771a8d1a9615d86968d070adc0d24645884e102a288c4250bc210221d7c5610bce0ebc288462d92760f7a310c0ff11f9170e23989028a071134223811d0a060d141934503889a111c08e890d06550dc61e782df06e10ce619c883089ff13fc5ef81931b5513fe0cb897889cb07743f6445588aa0e3c842837700f618fc19243bd877a13921a5c42706951326264805c89e70e4c19344c9883e28ea25fc1951ea111661a2832884d309a423b445388a626221efc55706921c9a1eececf101d0e161c280b086ab0d5402e43d99ece188480e42c58aae3f3a08ec38d1245026e04d8821023a0c0c7ec429b90e2017213ec1af1eea3e0c146899705361cd41628ef30dca0d9c1b184f30992041c0918723014209f21ddc5e70de90b3e2a082959e561ba448b42598a923482063c5491aed02962a48cc880c300340048ac68047008c052855d077615fc1ec906504b20fd2011c3bb0afe02944768487002a006c8428295018e0fdc011855d00320f7425f833d0a06172403083df0ade06ac16784590c6513362a48ebe88b31164266827b11451336451809f01651166007800915da28740a342cf99c22fd46428cdf059e32bc13d87470c460a32052c3bb014a23b2167cce10a623212052c0150046029406383f7059e13fc25f84d909be0eec2ae825a859f281426640a5818e0fdc1dd855d0afe006425784a300360dd450280a507360cf429983ed08b2170c03086b50c5a06f40ec82ce84b702c412d80ac8a63125429844cd818e0fdc01183bb0aba15fc19e84cd11da0dd426d839a8a63027c13d894f0fde1e6c34d8edf0d4a172228dc54b17bd128610282af040111be6f78e251a92201475440c7818e11bc225c54919f90f7e1dd857f06ea136c00d80230aba00641ee84bf067a140c2e480610bae15ac16d863a869f1524322415d8a9231a208ac5491c49031e2508115140a031a08ac3bb0aba419447684a7080a238a063c023077615742bf80c70a4a04544b2844b06e904561dd857f07d60dd2063c3df018e0d3c16f40c7877615fc4ca8c850046338400c840b06e21fa40ae844d088e045401e840319ba017466c868309d2139c45d887d018e25fa16fc4a705bd0f7e1dd855d0afe0cf422388ed07be0dd2250ca0519ad11be1dd857f06ea0eec2ae846f067a23b425380a488df008c1dd855d0afe1144226844711da0f7c225c3ed0d79100e237827b04ee34ba185c5490a8e152c6c542ab8aa22f2a011c3bb0afe008c1ba429f853e002c0028b10853f2e940038ace80470eec2ae84a10a36148c2fa8a0f0942146c225833908720eec24485310616157400a825b055602b402980190bea121c00d8169071e282c50c8cd71f5a32bc5798403035e008c14f44038002100a50cccd7108e3212505c169090e28645058d03143e16946634a1f996a20146454a0b800200245058b2916c22c24570821509c62cca50cca19143b002400780010c1e2b5c5758b0115da138c10a8af0943323fc4238c83042a086463f8a178a9e3242509c5491a11283e052833c9417003c0048b16940f30d40d78dc8920f2b6c0d78b22894315741dd8531002a096c24482ab0bea1284439425b84ce096a298c3bb0aba14c417d82ab015e096400a8f76855715741dd90650afe0aaa298c3bb0aba15fc4839065055705a429882ab203e10da483c3bb091215fc05780b104b2146c07e890709d20dc2502c349065215fc1dd83aa940706c47688f3e8d27177c3498612940305140a3818d040e22ba4ffc43f0f6527f66ee84911bad27ee23e859289c708b413a87668503138c15d828084df086413749179e9a245c7c1491b8426246a4fbc3a9132619224fac3a307a527ce1168277051927c605089ec93df132409149ed887e0a8a455c4270e5d1f563ea891f09e310e4278426582ca203a04bc26510a5015602a809688af00c41308f7682e7150c29f81730ca618f44dc857908ea115a129c53f02e6194c2ba85431156094c2df49e9835e1b0225ec05900b6063425e4117874e06cc79c40d980fa045c06c805a88f70aac23d89e5878201724f0c5491945277e2a68dae93bb1e346c246918d2236324edc383032e274a4ecc38f1005275e1df805c93ab001c0058acc93a3274471584971c31274624984951c4527360038af288db089c236498d814e086c7bc83288d8b15e436285728e4f1c9c2b9485b90b62634614485b835e06cc6ed449b90b602c216fc49b00b902ee32785b50c7a0b7c05d451f836a147a3a9c5d70ea506de23d81b6939300644e748ef81e221ec06f850f05fd123e2f2848e91730bd445c47cb885e1f2a402c09d1009238e1dd88ee901b0e9c406429d813e0a7212bc09f04ad0a1e2f6828684df10d413745b3895a16ca3f0c2850fc121162ac88e283df02840f747c98f921aea27ec4b5111d0b4627e82d08b6b17742da44f7801e2112165c2cb09ed27161118596818b086406241718ab205c235dc4db0d75217e23d885e8643028419049c38c9e177430882bb0b7526f62aa815902bd26e631e85090c7126c623d85e708a20d342da81b70821237e0d783a31ee20542452c04b0b3e2292022c3270aaa237c022864f0a4a1c9a4d6cc4d0a96305a31fc9250c7d26a62a58c4c934f151c6d249a58706124478c40bf8022) (q (ReplayFast.packedGroup 6 0x168e04f850909c6146e2a58be68a13152c5e144d5816e15442c08509177a027426a45098aa202dc529809d19811356271873b179d118e0d7809f106d0ab639d8e06850317ac0ffc38909c2142205bc5510b0217b40ff80b7055a26a454586f10502118c5bb42818bda1604259891f0501118e570898318d50ab62a881ff016e17b45fa82a507123fbc270850917f102de0ff85ed016e06bc23182ad158e059430187311dbe0f1c37a8bde855b17b415686f50a9e09bc5af44638aa2118c5e584b30e0e29c2231c2ad168612cc3838a72855b059431b41358752264c79f413382661b0205bc1ff0bda02dc1528fef09c20e2428480c38a9633f205bc6750aa2146c5c38193000206bc2f6854b0c6e061c1e4853702c604d439f87450e86089c66d8ee10dfa1efc37d820507522234199806f00da168c13884630206040406180b70172013c26a82ac8a3717b4528800b0fee0a947f784e10712146c284c4b3123e19dc28485c28fef05a45e545098a1223ca0ffc5ed0aa216044bf87f7000e0594408872b0e6a1d140a98227150629bc5428193027e081c0ff8188950b2a2c5bd4a83813e001c540c16513d11fde53d88110fee1d14562819315163cfc5724a7b80160a7c137854f15a504ce099847092ff154433a8a7b12fe002c53fc54b16f125fe2c0873b10221d1453d809f12fe064c79f854b0a6e31c24bfcb7f16e625fc7f74a7b8fee29e609b813b1ea11fde04f8a50882b1054468428798762014637428185020a1c3fb4a7790221d1453b880514ae30fa53bcc430a2e31e20fdc43f03f5211e21f884694eb152c5a24a6b8a962b4244ec5610b7919d644e8a6b0cea001c00785810aae3f3c00c8075002a29ce2a78b4894df204439a880e8ceb227453580230cea052c2c0801900ea154442d88110e8a0f1c52b8e5e94d722745358a6f0b023f3c53983ab80a2093c1d54a738016003c538c54f179929be33a889d14d60064011809f0b023f3c36e8a5714de31dc14c8c3e94df16047e781af0a9e20dc5f44a6d8a9e3142535c557113929a60d783c694cf0e3c8428377095a0f9a531ce0f032a298a532c22d07c5298e2388c36913b22742c08fcf14bb153c2a58e82913b227452e8a5f8016297a52eca5d0aa6293a530c19308e1297e2a58bd494bb295c33a4a5b8a9e2d5252cc1931e7d295e40887350e8a203c0998f3e94a706bc41b4a5188e204cc4f4489d8a9e15442a58e83113a38fa03ac831071e421403a837688f720c42ff908501d211ea527c54b1d0124162a88904949b152c7074a438a96316a482c54b1c7d19d652185570ce919f62a58c688ceb05a4288c54b1cf10f661ec85108b3b160447d85410aaa16741cd867d0cea148416c8904949712cc3834a498aa2153c7214a43948616342c085a50b7a3f3c304891d1a0518262a78e2887bb0f74304470382ca3ef43814a478a963892521c5811f9e16345218023148b153c7564a438b023f3c15ac54f1cf506660cc870700920ad426e49698e0e25a4434460b83620e8476587290eee04cc3054a418746262a51bc0a1191528ae5158c7e931710d438d832b067e0dec4c54969887225a251ac54b161528ce00a8b04946312444b84a2f80261db2516c911202225c224ec49d2025199e33383669453062483c83348cd3179c51444c59d9a3b84354857d02a6054411381ab02ce13142e4442b8bba15147da86ab0cd210ac308466d886a0864336444f8bce109c7ad840d0936113c2604a0f941e1eca34bcfef0d2e0a92386c54b1a691a8e376843513861a8c3864a2b8a963232495c27112550c2618f83088997000c2654a2988a202ec0414a278142320a344c1b107421a224abc3a10362255c79f4a258e7610a4383866b0e19255e39f86898f7e1a22497ca1f1a4909b64738957125e09b21e9c3a107a528861ad8120943f151c69044598a9635220c7c459031d287609a8a98943335242a38d4c92ab25543984a0f890e283a12cc2591a31283e21c81d094173b344984a0584461c6c7bc8a048a5309dc29442ef887e0bba01fc2230e3600fc50249fd844610d42dd47218e4227f2502c435015d27f619089e59e863fa24ebcf531e861ef2459c0c5043210d44594997845a2a6437282070e6a051c0b0893093130bec7be40ef842a03ba2cbc20d09bf197440986cc8983137c260426990ba09a4057435982de069a077c7df0b2e03ba0bdc21b02f50d561ac8354859b0dec19f82cc8b3b0ddc47d859c91a70f94469497f887e104c7a94979845a33e249dc27713ed206640c80e492470bd417e828e922b0abc14749038a92337a47ec1930016028482748eb99be153468948e393fa375245dc193140522560d88e9e90fb152c5a848518bce103c3388f58904306cc05947ef8fde09dc13a8d548fdf38cc13d8d348dc312441a4832700a21a5e1bd841306ca3dcc7ed463783263d42220c5610bce18dc0db8f58877b179c44a84a7081d0ec61d889d6868f0ecc4f2429b868e0a6a1b9c4b5077a0dca20fc6e11e4a24c21b8c2df06ed05d620f890d02ea2454220833c868f10641a3832485371a5c1e7837107720a6a34bc5030a860cac19383450d2e10423f6c3290d7a0fac191834712c6102a3a3c645084e136c2808fc08e47138442846a58a8223ac35286108d7b136c270840a8d2f106416f42bb8212) (ReplayFast.packedGroup 6 0x18c625c84890b0219fa1f0c5511869025601283e1012a0284318877f0016001c3e6801514d51f361f08095014200943188a5f0eff1dfc3e68023002a29fc5c78703158d1f3642b847116e91dfe29c837b091212e43bf83b91106039c0c9904c8eff298452146318b020eac5cd8a53181102562c0814b0efe122429c84b907ca19fc0d18cc30046070400a809517e62e143188af08eff0f842c083ab004a321a3b4cb9704de153c5d043e18ed202842a88cd300460f843728b8719b61d1452c47698b021bfc24484b90aa2330433fc5ed05161da4286867e8ed33f941458a3901c91bfe01287cc89c706bc37f43e78dca1efa012c76907ee138c01287f70a4616041f34769816e0fe64f08c9a850f1da46c0402587ee00942c0828707f21dfa48fc73b17650a1e1fb84e3016e0a1c00c8ba7000a00445894287804a02dc40888050e8a145c14348b78032327241ad001183d20062c08a6689c7138c05b8bee89c7009404e84e30eff02dc0df8ca88d1b160439d8d8d1b7e407c34645f78b0201d223dc581079e093c1ba8379071a12b402e86c70b210f8600a829e850f0a1c2f283e1004636fa1f0cd9b03aa365a143c58106260f82012c0b7004a32620fdc5471af5009605b8ca1016e009414381fb08f61fdc2f685810bee27641c79085073a10b4192833f065e1dec2e18ca48bef02dc64d447b850e009405b801108f616965768005170111ee2c080b70bda027c23d41fb83f602dc2f688b704aa08644ef41fb8bda0a1c01280b7002207ec00485f7106907ee04f85ed0b02000c40881fb0b86152429b873b1d6d11ee001881103f6170c29b85810efd0a1e01280b7050e00646b84287804a02dc14380191b250a1e0128287013e17b405b8581003225ec6c08d9708f62e9c0088b13000a204439a8333836224ac0594287816e1604143833287c31cec6cd4287803202dc2f685a4804b02dc5f78581050e01d41f080b70cb220046c28d6f0bda009429b8d8890030f8405b80c7100202dc65048b78a6e36b241acb1b203e2332400c801016e14dc65248018b0202dc2f683a90b861dec22f873b19511dfe39d8dbe87c302dc2c083e1182a17b41898c1887c30a1c05b83e11ae2160403a82c5106917de45b82548b4b095410c85a487c30a1c2c080750bda02dc2c083e1016e17b42c08313119e16962a68d9887c30c4c6c043338bda14dc1898d96850f02dc65085f70b4a02dc64c809f016e16042f68287182e1bc45458c251842168c2e142878bda196401285370b0202dc2f68d890dba1bc46df82cf050d00960d7809f0752170c3bd87010dca117c199832f00da01bc21d802507c20d0c3bf880105a2169c14a87c68bef02dc3c6809f123e30545d181af0bee1d143b88d76923f247c2a48c1e923f17b4415800d123e14dc5d7491f84aa15345d8482b8bda20443df45a5816e247c41585811326155c1d585a51add264e6b88d8104de25fe6cc85471b29247e05b8581013e35d44bf8d92905702dc4158581123d25fe2ab86dc92f7160401185530dba35c248fc2c50dde245e2ab85a4905735c460c8ba70bda17dc3dfc7350e8a245a156c5510f7d02de0b480b7055a20aa1f3c38f07ce4212415c5810aa2212c66b47f78b021fdc1ba8379095a098a3fbc3c1068e098c41547bf8a96395237dc5510ceb152c66c46378aa218262a58e00855b02dc33a85810c12212c2c083f90eba003c15643f983f61d4480d4385813e104c1fc83848c1302dc304858108f619d430480110c6e1b0600789cc8c1302dc2c08a670cea160431b800f198218242f686e91e56245c5fa46378aa2160404f80030c1307ec156c73b19bd0aae2a88bbc8533154414c40b78b020aac15680b70c121cec46a8be3178229945ef460985560ab405b816904de153c5f040b78cea0ab405b85810e762e4c0fd87512036142205bc5ed055a0aac18880b70cea160439d8a8b002218240038a7a8c13027c001881103f6170c5f542ad816e0ab430485810e7605a431b809d198d18de00586e50e8a291c40285151d5118260b485ed0b022a2c0088af9130633fa234c54b1d490ab633a82ad0016160404f800303f61cec00588110e8a210428a8d08855b19d400588110e8a064c79f85ed0b02002c04f800303f62a2c378854b1d6d0aae156846902d20aaa2e1c7450e6a06c44958ec688d30ab405b86750aa211a4008829e88d315442c0809f000607ec0df8bce855b02dc2e182ad0aa211a404e81691bfd11a60c9800b0dca1d1479f84691bfe380c2598066855b170c33a85510b02002c04f800303f620443a2819308d20ab22e1c0b70b8605a40088551168605944bd85371cad170e33a85810016027c00181fb10221d142a8873b03263cfc29b8e668b471dec3cf81fe89ab389c80f860888c7152c75d43e38a9e396214cc54b1cc50a1e3d0877d013e07fe4f288d0816f160405b81ff0e760a1c5b88b7f045a0f8c5bc42878b02154405b81ff08c61cec005829911aa0a1a14cc581016e07fc005873b14ee407c2378805053231ea237c54b1879118e5b98c350016201414c8c530de631420ffc0b709aa118c23781ff013a23545e041ff8b021cec0d788390b46170c2f582a503fe3fba2d1cbe309c62f02237c00b0b021cec0a580c10a96235423744638b021cec05b84630b45170e56684e315a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f3a068c3a101a2170a0c8c2a51fde0dec20982c706b61c6c0c8450d9de6170a275c64f0b6a266431c44c59a2612362a38d08882b0e8c0d7841488b329e404a443d8a9e2d7221dc5ed15151056417836702621e1c766860287933c443df43c1854a22847f742c98a9e38120e6ce1506c2383a08ac5471d11034677986c8812b0b2404a867c819f04546ff4095819e0b2404a800d039a0e8c065c1af01a21bf403780cb019a3ce2068c73f0f0e03447a640cf812a003416481cd074606bc059c97109c6033c05941cd8792386404e86d7100a3a542f285550a9e3a4c1e08e91039a1b5426244098aaa22021e4c54f0aa23a4c1378e4885930254164800d013e0964001878f0f420f2436483a10a9e152c3da8c7318e20f8e21c87488793096424988470a9631d2164c00d012a049416441cd867e243c3de839d087207342b581568787152c70d43c18aaa1b943e286d7075206d434289110d42089c21c85cb0a4e1902167ce2103fe388470f84151bf9049604f849309f1025604a81250cf902560928095059d0d0e2a5834286e3153c74942cf835e266c52340958a22025416784bf0687153c75340d181a20d9a167c165002a2be2092c125001a09641678a42860f152c2a78c72859f04d4165c55113510aae2a88c48824b0aac16581351056152c04f80030f1e19cc36f895f035e266c7008e2d024a407c71742cb801a0b26408874514d233ca162c54b0a9e3a62155c82b013e298c140c2750b0d09961138f3084b3152c63141d38a962b8c1328c708347152c74b41918a9e31920b1c54f18b904d612b841300a104b62a78e1e820f153c73040b98a9e393a006c169001902de80f80819b5e151c6d5400d810200346504081801a02dc04084b90a720e3c2448307055902062a880b70972122429c830701020f0400680b9023a0d5c44340b782d202dc0068458810305a400680b70102041c29c838f0559041e2a8858100ea34e2040c00d010212e42448539060e030a05cc2ab07c5020604080b70aa217ac37a8c848103003405b8551010216045ce8c0b03261cec6a7822d079102062c08081096602e460383d90cfd02e62f584b30b0202e45cc8411081e0a04239812c817317ac2598581032602e4208840f087211cc09a8107050204b64ad80e906e1041e69785371a7902e62f584b3017221bc14d85030502102205cc0251a6d02065ce8c0b1a66064c0d785ed06261bc436e8a8b1a82353c6a588bb026a0ea431182cf0c6900962ab858c801b00340128539071e0fe400680250a720e3c37d4025804a020463f40958bda233a040c00d0b02212c37f406d836211c4271800313d21b5c342819105921f1c0b186fd121602e4036400d812a00340318081091214241d98107170200140088aec820f2e043728745091a328c0cb8f3e8103009404a8c7e801b0b1404a80250b0200345b78b95035e1224318839d174600b448f400d812a2fbc006812d09120e7431884b906220b1404a80250b0206bc12c8001000a326401681a303a6065c3b883c90e7e1ba41158ee10dfa0a8c197806d00de10f421d8081020e0d0c3c0872483a716046dc897b1b69068e0d78539034612241f2832d0cb2052c2cc81c107a213ac286850f0786065c1e4813511ca225c11581d305950f0e2c0873b1b71096664c80a1078504b60068095004a146c12c8005160a287c0968d248a37009404a800d0142345c137892e84b3009404a8c05035e146a006c0951702025412c800d1935096612c85390c6212e404a859d014235bc15586ee8b3b16742cc82c504b212241ce8911087e0254346459d858a096429c848907ca0cb43c883d084b3025401282588a371b943a287711a410b1604a88b705890ece0508c98858b025416283b30912093c64e43b3812a00946028d1b172a245c68b80a10766008c6918685045a227469342c5812a2e0404a82c5091212e4318853906f6146c050839d055616741e1865b182d1676002800d1b020054588451b982a35c46b781af001a0054587807f061e35da1e1c1af01661dbc27142c5812a00942c08d1b1a3215341628d248767001451940958a360f0c04a853909120f0408e83b30d8e219a28dc0250a3617f44368a270b3917f61e180250efd16762c0873b0016000c2a582a3087e354a28dc0950032009443743c3812a1bfc29c83c30972142400885510b3a146c0508b2d1306380a2cec54f05562f3228dc00b03261b943a28f3f19b5142625c8489051617f2155c5810b3a3f3a04ac51b0142025415586310a110aae15580950a36028401287688557025428d80a10ee618c41554773812a00943e640958a36028404a85810ee61224318839d0e7611bc0d78ccf08be1ddc76f83c719911dce28d8025144e00943b9877f84de285a3b9c51b0142000404a86ff0c620f840df853906f612241ce86310972064c667843f08be04d43b98ccb0dee0efc02780e71105146e04a877f12561224318839d0a12160439d8a7f035e00b428d497b810a123a495c77f004a2db449581af10722b247f78435142d24ae012877f0f9b15445cc477f812a1dfc3e68489073a002c37289110e8a10fc0c98a611e7e152c6388c75203e123a3e6c77f091202541ce800b122210fc0058a610b021cec2a88c528eff0094005819314c21b943a28f3f181e407c33fc54f1821) (ReplayFast.packedGroup 6 0x32a096c0b901a228ac03681cd013a04b400c826f05690736515806d01a2032c09686e50e8a145400c8e78825b00647064129901e145c0b28b32819714dc23485ed025102e62a8812d019628ac05c809d03da182205cc00d00da02e4339854b039907b630b859c839b405c72f40b9839a02746fe861701710736372873500222d040b2880f0c4503b60768366830f027409ac6e51015032e0368019019504b606882ac8197032c0968551167e04d480b8e40826b05941ee8e3e825b03444bb412380322cfa068c12301a2146c515412381a21d7451540d1801a28ac03680d1025a001c091813507822bc209ac12d00da003c068800700222cb2096c0d1001a28ac04f812d00061e3c09a84930cda211c0c381d51081061e2a58e2c826b027c00187a10efa295c70e85531ff60754167412d801a01b451580d1025a061c0e685531ff604d443541cd94ae0064708419380322cba0c3c0191c1504b60968551203e0b22096c55114ae380a068c00d145601b42f6812d000e061c0c9826f0a6e073406883c115f9073600380110879064e0c38007001e17b40068a2b00da064c06885370399074e26d8396839b00445a34193800e003c0088b40830f001c0068a2b00da061c00c8007032609bc1e08a5a8327001c0078011167d061e00c8011169904b651585510a6e17b404f88110a961cd41998e5f04de19fa091c011166101b60368123000e04b4098c54b15c504b62938fef086a0c1a091ca7900d902560d7822d0d9101b60368123025a025405088d517f1025604a806d024604b400682590dae152c2a781310aaa07543448c7082631b9439a84ef030e31ec152901f06f6132c63c409580da048c096800d0262028404a88d518b104c60368131148600543728735030e07540e9418795d205944078c79203e20fa098c4ef025902560ba8bf880db048c096800d012a196403681cd026223544dd406d824604b404a800d00da061c0ba80c2830f01b40c381930bca152c37a8e788327235473e41878cb208b42a5818704fa0e9c2a78193203e3a020c9c8d51cf5061e46a8e6e80db028437287350e8a1cf45348cf3150201b40c3801516ca07542fe418799da0754740406d8dca1d1453483a700d9048e165812d001a025451586590246061c0c981cd835e0e8c098827d045607340f68f371e7227bc3aa41cd92e2138c4f781268327048c04a8a2b025a15440c9815519ad064e0508471032a2a0471f80151689061e2a88187014205547244187835e1b943a283c71c95055607884b7208e1bac43087ba8267422c4d787ba8247048c2a88b86826306bc0508132824706bc09680951456196453081930142161c0c3873f0e8a1bf47668ef30e7a154409883a304be05541b3806f070208ac091413199ae411c669845119bd04b6346846f001a0254515812d0d1a105400383c3026206bc00686dd002a0a947f7837b072610d436384b10f7609c41418f37138e0e8c3e782eb039904c64ea81af00160a9400a837b177e237c1d181310cf51056003800b001e052c61a8dfd165a2ef407880151bf60e8c5038415090e038c06f82710c411a36096809514561b547f28227051614dc346800b16f606c436446d5812a28ac0968fe5044e06bc364c13b1ee91a368068f9b096228e225fc54b0d9104b6096868d0a96407c364412d8d1a04b400684bf065a1ebc2a5882713161b2225fc68d08de04b434686d5002a12fc0b286dd8a962cd225fc4bf19911b5670790551c211b262a78e2e8d1b04b43468307012a2854515468d8bda02541248a2b1fca089c1458659009213ac2a5867f8a9e3ad2275c3a704f90b462aa84ea8347201c168412d801a0964006867f0346387480f812c834717b412481a28cff003404a8a2b198a06d40068fe5044e3cc43988edf078e33ca33ec549187919b61d086c885570e844b840cd874e0d8a04ac66d019a02542f582ab0dea154433e42ab819a025400682aa8cfb29b42f586f5203e25a462742ab8bd61bd41554673874228b2336c095001a03343368175059519b62f585510dea311a32dc54917f5185e38388690092086430b44f18e0e13c4434449d94e625a480f8b46819b033424e8095001e001c2f586f514e9063e2a785511c9d03360c7849d012a00342f586f50cb6059433680cd202e249a066c1b5074e033483a466d8cda405c67a466d82ca0f74679465b8cb6405c57e40cd8e6a1c04779806f019a181a32dcaf701670e9c059418f8502063a31ac3b512c9063e04a849d1502063a1f3ce030a9238b20c7c5eb0dea063c59685491669063e2f583e682eb155c2f583b70692063c212841904da05d41f690148bfb2bec3818d04893b025424e800f0bd61bd433a459d8a9e337224ec281093913be36b8ecd045a28744984281813a0a0224ec09509de127400785eb0dea330224ec49d0bfa003466284ef893a02542f5859d09de16740078095001a17ac37a8cd48c47405c726459d8b3a17f61d180b28b3b025446b8587801a159e2a88cd489df10543df84870ef613bc208449d812a17ac37a80ca88b31c2c6fd40cb802a2412059c1af019602ca0c8c5eb0939025622c867d012a146c0c84527801e26a228dc13b027a174a0c8c459012a001c007819115b62b74459898e8323116404a800f001a06445fa40c58bda0314336871b0ace)) (q (ReplayFast.packedGroup 6 0x8b4123434b831e006c4a2406180c22e1c0028af284fb2bbc0028b8284f32c8c0048dc8848f221424540cb919a032a0c7c7a9048e0ad204ac083012a3264007800719820d2c5784095831e09f40038095026e0d2c5804137800208b409b813d0b9a24c204ac00f012a337a0c7c18f04f2006c65f4279869a09e400d8cbc84f3003c003800b06e200545638afd075a09e21b8ccaf00262bca13cc3a704f228aa1a6c37106990eb62138f1721160fd41d687ec86fb2c346af434d80360d321b8d019048d0d3600a8b248107020c5fd80830a8e2ffc3d4854917e90b2e2a38bfe84cb1cd43a285b682cb160c37840b3816631342a38c5081671524321408384ca02cc2b084510bd605940418265016610646828549078502ce05980ef059609941a6837d0f520dc4667809d2096324a1bec26506be05d41a688ea86e3000c265878f019a34241be8cde869b09940b283710f520fa41a6809d081a15248258c84881b412c64643e98dca1cd439e834c86e309941af81750677189c12f42cb8832099613280ef016509960b2814b06e20b2c19d83710ac2179c22881650c4e0f0c041c1b50106121c303880d0f0e1a6c76682650c810f0e1db8cda86e30cec0b28371199e334466583a7036a236c3e28ef3019a0dec66480a50a8e33047b38ccc86e30f0c19d816507d217843d38cdb19be0dc467043e987860cec15a825e87870cec0b286330a9234141b88d0886770f0c19d41b78dce06da19dc55d01660d7c1f48869044610a4383833b089a1304058433b90d2088c214833b03ea02c21f4c627048e097a172ce690a8e398a12fccdd0a8e33620fac147102a05220dbce050a8e380205dc1af0b7102ce0b280bb00da2fbc0db816501760b9412f80bb03ea05940598a2a85cb01b4652425f82ca06dc05d806d0bd6097c2b0845105ca28ac64c8ca5086202741d381b50d0a1f1c2364281874e161212fc165017601b412f83e9050223546c643e991aa35ba140c165017606dc0368659045a0a042758ca484bf059405d806d13c106de20c80bb836e097c04184510b2617bc1db810709b2114405d89b1083618d212fc25f033206da164c2990d21097e12f82c88677113443d80f1002a0cec0e2825a859715840708404836f0b2c0db840505960f0e0b2814b0ac20382165c2cb036e0f0c6bb85490f5235ba1e1d0190c6d0b2e1e181b70f52064c3d482ca87870f0c0b2827d995227cc655419f833e09f21e1c1b702ca152c1e189f31a150f0e2f08d090dea240a0dbc557036d0dc61d381b512aa1a02164c107056b0b2413683c3056a0bfa1a6c0a519810c2e66482db8a8e33320dbc30b076e041a070c5e70a8a114400a8083081a136407086a7076a16ac328857281c3020c2f38451081a25941a681b7088219042b580e105b6171215ac3e905690c2e12f810706920b241e1826d202a0cf41f682b484bf041c123c26d00a2091c2ea8370848f09b42ea825e820f0c2c12381071b0d091e2a685511b6d01a61058246809b1edc1c1877100d20132265ce670a923ada237c74f0e8a11ba25bc7a9093b151c65d446f84ee2072234c6570d89115613b86e50e8a1d3c40e443d8a9230a220cc5570c010ebe01183ae8177155405d44158bc6233a0edc6a903b503ae2ee80ea81eb14ac07a44058aaa19a2184c31706110fee050872086730ce422a43dd85aa0a3a1e1c5330c5905ce11a817287830bcc45c426d8aae09b21c0c38906550dc620c890c8577139c15d4333813a28da186c09f144d00fe01f904485f30e34438429f89ee0a7a175c4050c7d034e04f80d283b31424318409783b2025a119c5e9046501b6097806c83b7156c0ed42cf8012251a164c3b70aae1ea4136844d0692236480a42b58aae09b41ef90070606195a13ec3b70aae4064136419f8692175412f844d033d097e17f9015078a1c8c02842599286325a115c5491b9907b62a58dd883d706cc3f241cd9b1e15246dd41939f2e307a0c7c01b192d059600d81648307153c68a416591ba251207ac0f505f1054e292830c827f07546be4135843a00e2096c3a1131502e61d0802c80db02e4036800d025a411c21c88752096063c09f815302ca154409a901719b5054e825887500221544539413f8032412c43a8a48826b06c41d08728825b01b409681350186048e00381650142048a09ac011026904e605089d6826b152c57d412390721b9439587350e8a1d3c0a98123027207ac0c4412d8df604b452380c5068504b603680b90df60044006812d000e04d40c98b31027e2cec1b08b34827f15540ea8b37166a06544ab4135800e00447f28537018a089c2a7813b14062da2096c6fb00da02e400c8011001a04b409a854f1986333480f898b0742332a09ac00d017201b40088019078604b67f28537018a089c096854f15fe05940a987351de61b946868ceb0c160e841fd8366825b031416241298a963a62091c13f03062092068c4b1021a037a065cb490a8e2d1205cc0b901a201b406585eb0dea003403680d10172032c003800f024604a424e8b408253004403641238022048a065c00700222be205cc0b911aa02e4068800d145604b4065809d198e17b429b8129026a09bc52241358742170c09a877b11c104d6286905e825309bc1b840cb81a228ac036801101961b9439a8745025204d426a40cb81a2) (ReplayFast.packedGroup 6 0x15241bf8bac872b1a7424b839488e712d4207841108e6117428387648b0b10a408345738ab216322b5c0030efa10fc7f483171ea5095e18d825685370a6c12b435d86ba1c9a2b0c219020d149e4878315024d011602283f88a1b0ecc65044f793f23612273c3a3025901160228ca489ab1ea47c0441b85d6117428580de87a73b7c2fd8372872b09ec3334045808a0f4c022801717de22c465142cd926e01c47cd4045883601141668da508363dfa166c26f1ae5011602282cd0729119e6db83611b850b36213832b059a0ca2215cda913e6369a032c00500c90116022839507a7325c82e8ca2872b106c64f412d824e1f0c4874045808a106c65189a71162005c8004045883601140968d9e808b0f4c20d832d008a36844ce898a811309d42498f38808b004c2ef8f8d0a7e04b405085df065a2c5426a8ba9011213dc3278045067e0d4c21584391dda0cc41ca89cf0ef201742dd8f1b201626e2044cda7087e13dc04489f708cd02266d38089072a0e4c02e827104ea28ac25887ba89ab02840cb89390e8a3f2c233c01718350f4e20d8583088a021c650846707a604b46d343d387a6327a233c12d1b51106e26a84e708ce35e46da850d0f52106a286c41b0e9a004c6e082770a2e2c6c277844d175d13be81a84c688cf139c277844508ce143228ac3470be914363d4801316321d346dd8517089a2eb4002850c88cf111422684e709de11143d485170e9a004c5c085150e361a8c19f856104ee149c26380050e7e119c58f4561964213ac6e3452784ee3cf42634515962e40d428a45178142328228acbab1b6609dc263450d856a005c60f4509887e275a281c12103920d4c16f888e89ef14cc1ab84f38caa1c9a277c4e709aa35dc2778ba3071e1bb40fd44ef832e07ec38d833f111a005c60a44e789aa11142738d691af2003437684350f521a8c1c78fef1b5a36fc5d78b1b014213ae21f84e9800a275a273cc97088a135400684e71afe36ec00686ed0d460e3c6e38bb5045a065c50144e7801a111426a84e704ee1a8c3d481b11942028451f822d1951139e0d8800d1aee1bb4351871b0f520e3c6be833f1aea2e8c7f489910ee1138e6bd85471aed132e2658db889ab09bc22244cb8a8e370a22fc3a908bd13061c780f1066e0fcc180446d8752242a228c78911a1113621a85fe888f12544234445994e151c65144418752243a20dc5471b7910661c78f1683db3dbc6b340c3883610640f680c30882001c1b1444180da00545b580a10dc1106e061840d083307b420c800701860d8e0288413202a0dec05080031ea61e3c21c8363073a0bfa20cc01500362bba0f6c55103da030c66f840d81420ef20f6c551003607b2202c3a713550fa60d98836877b04dc27740c3801e030c65043b987261b1a061c00f01850ede505873e86e7181c1d381b30f0619221a6c6e30e790bb6050824685bb152c6f442c1819a3bcc132429b86360a72146c7511e5617e4498424d92de32d2117cea1123a3a72114cbb70cbd003e00c800e831f065405141198a963732089cafb0a922bca081c5491b91040613b8275192900960bb8144801f0d340778025001e040414d889d004610140594101831e040401282ed180e15246064101831e00945f98025001e008c0808c4f0a9231c2080c0250036300448e8bf0804b003c012829b031d03066a885471aad02d665d8547196d009601282ed11463212012c00f0046006c0e0802507ee0cb4060803d02320b7430d856108a2179c08980b5195a332c66881af058209ec489889f051a1cfc08181011d9a111483a87ab049a1d6411740b58ac2179c06084510226186c007802303820fdc196809d04ea25140d789b71336244c44f822704520024081863d088a1eac38a80b51066005443142dd8232006c1a680a5013a09d416e80e119790b7630f89448233030400d8025001e008c1a6885b080632bc660809d0309044e08c811305ba1902176c00f096a0dcc17688f508160ee420e88d285db003c1b984b5069a111c2268263110613a41768543081e0ebe05481f4804b0094007c8dd001e05d21bec6611ba90dc62a48dd48537140c14d8677071a0f3c1d7896506460ef21a6c8dd0df60fe21a5c5471ab50d162a88ce0818f031c6b74027804e15d215ac27710410a7e6c1825f8a9236820cfcc2d00da306a0cccc9f00da32ca0baccd50a9233ca030c0091629003e007819f00c2003a041c34509e501863d483b70569003e00780ef00c1003e0418061002a032c50d800f0b39032e30b8198812b151c6ec406180c200542288083076e21a412f80090195018604a806106be05d213cc6990cf103860d7818480c30054030808317ea0024365406181c2330407080610106006c4a28c850c3e0dc2070c0e101061db414f827900121db448385b9130d0a7e1a6876d0c1d018604a808302aa0182070c09501060d2c14f815506f902561af80950ac2179c00d80e102c90eb64df818d09150df6515801b06fa0fa41d6800f00122c3a1f4c3e90c3e36340038b4a87d3003c004861f163d0eb66b7800716590df6592837c812b063c00a83ad012a0f0e45a80b2875b005404a808311ba0d2e1a58ad9001e2b721a5c0070012305a04ac083012a0054578800911ba330204ac015012a020c1a5818f069b0d341b8ccdf00122c021a6c001048f))) (q (q (ReplayFast.packedGroup 6 0xac0058139008a0bdc0ea84ca82cf00ac00580450afa0e3c15381a3210a0ddc291839d090e1b1c4948325067212040ab8ca8810f002c2d2802b0016059c1d18087039e2c5c5d5893d1b55073e01583a30016028436d85fb06be28c42c9408780161434015816700161b6c2fd81cf1756021c6d541cf8056059c36b8ee1001601141d189ff03aa073c5d9893d163d073e015800b008a07546dc416782ce002c28b8b810dca1d1465184c704ee32aa0b3c02b001601140b38d9f027207546d341678056002c28b86db0df2059c58b8bab03c609d40e741e397562c5c28b84ef1b55059e36d86f9008a0bdc0b3813918fe14e4247837b176636e44b38b1e82cf0114372874f000615f417b8275104a07cc1138509054610e40b38208839f347c29c837b09fe079a0d1c5810b660ddc1bc83bf04c504c67b583d2810f0e8c3db400b8026021c003813100161b04043400b8056002c1d18087000e262c051400b810e002c00380a30a9611345ac4125829a3e6a043c0870249061e3be87a103fd04962a58cc8810f021c2a58bfa810f0494015818709e204940c385e1010e00ac3d4856702d212d432f841108720d1449d8926831f193c2f08611138610820c3c1250056061c0c78a410559063e1d180a112e212440c78345074602847e38126831f0284001877d13fe0e8c4b8848704e6170c138812d124e130c14c4187830e152c0508cfc830f00ac09281870a96170c13b8eab0e9a3a3a0c3c00304e6152c2e18277030e3ae474d871d0afe27c475f418785ee3a5c332858113da158c75b412983c624da092c307025200ac09288ab020d049609282c482530c1c08381290a9e04ae0508d008253153c015812509ce04a2092c107010e13f418383430056021c05180a1024a153c37287450a963af430b84c117c90496050800304e6160429c89f106f604ac2a78539071e2fa42478bec8147153c32a4087830e021c00386dc810f061c38681870056198404380a31872063c0928c3a831f027c1558811187e1d1417b8c45031e30f2051c187010e198405181258f520f82051c3e11876027c00187a10e9a311413d883d0c16104c2ff8b70810f061c33080870f5218da043c02b0cc2061c04380a3013e38641d1898b0aa237f40928dfe81471b943a281a313a213e471180a3032a11020d1c2f7034638740928e2683471b943a281b3078e1102043c187010e027c66340878cc2061c015863707d21b943a2874d0a96021c0d1857f1c6201d40e7827b0c162f0a0e7ce2b09d62f1a0d1c1cf034638dc2238e34810f0d7c043871d0da61a2c71641cf839e389a1f4c6e50e8a0fa47e580a3166e0bdc59e44419c36049471243e9832a2cd20e7c6e50e8a0d7c0d9868b07d20f1c369851a8347027c36b86fd00061df440887c50e8a0ea40d984410d163f2c236845f078e169c03781a3039d19860c384be8a3701d45e041878a36061c0038a348a37146c0c3444d889a2b420c3c1871455197e2af852e88cb0ea4232427381421b5c37e80030f8e1df41d481b31042117c2d3827300dd19562a58b628c5b0e8c2c3441787462572155c49305550e1e26389e712cd00ae015801b19390b5e16b85fc870b0fd43cb908a81af15fc03a402b803600ac526406b8dbe01ac06b4135886a1c6c845813507e900ae00d8a430056006c08bc11714b900ae00d864300550dce7ed89b306c900ae009801b06e600ac31683850a9639e42a8854b0a9e21f400384910dca000c4b888ff0e8a1e843c7839f1fb60d9423084cf082e1e943c98617070d18b673b8b4d000e09dc2e1c6e5209e1d3c40443738b860dcc00d844d1209189e06f8893110515de28885d10a3b06841e589888a230c0c43c4373803614441b989048a230e1400d82770c162e221c2c01b005615da1b9c09d0c8613f46434163907a0e144a7402b82c600ac00d8d7082c700ac00d8a4c8057006c0b1802b06e60bdc60c8d971b2241546ca43738056006c4bf402b8036290c00d802b0b86144408bc7a9120900ae00985c302c6006c28e81171456241417b8373000e2d445a986ed032a00aa1b9c0a10dca1b6c3a28f6b0bf60dcc52741178bbe09d424981170492293a28ec0a1169a001c17b8e730a3a39c22fbc37f1c7d00ae1bd802a8b87006c52e41638036170c0b18c188b87006c313874d1b3218b42fb8d990c5a170c0b485168b872e9c0098b130caa170c68d4655974e09d42778d948b8714e42e186548cb3422c23f80aa805f01fc01746278036189a32ac37b13a519465d2804d1b0d192658c8005175916362c68b1482c71d340b146438142339231fc4b90912037c28788828c17002c305463d80262cd231ac5e11f1918062af86008993072426446338abe16c2318c3611b61118e2a784628c5b15346c046278e9a2972311c5491bf514562568514893310fc24c46218a923aaa1cac3951d51185e13b89528c173cf44a9460989223eca303c27709dd17f614782af131115de2a58e86872b0e841ca4027804e15da2fcc54f0a96341a1abc5330ca20d5c39345f58e0a15da2e6cc2506c2307a2e1c539071e215a2dbc38f20290c5618a905e8b570e4c3f5459d896a21421cdc0df01e20e6a184c3090db1164e6d48dbb0f6e2ed22c6c00517510f262958523097504e621f8138852b0a541e4877d141d161e3be8464892f) (ReplayFast.packedGroup 6 0x1ac60c80450016304c37680c5183615fc38e838f008630944ac8c15045a028483640c5809a1c6c19f86ed06f600b4613806b183212441b287871dc23fa43518c2480d701ac016819280d73f5c026c835005b01340b2802d13b901862908152805b0594016804d1b263f5c118804d809a002c64b404d805a3274035804d088a003406280151fae26140da80c700c20e9c2ca81da818f003414f83a711ee28ac1d986e50dae1b6c4b887450dfa1be42fd84870502033407f87b101ad031600685df018a012410c8271051628ac12a8da31b1236d47a68eff09f5021e18d8fda80d711147eb806b002a286a030cd83002a0182035c445082a3f5c03581cd0c5e031a035c445082a0eca026c445203e008c2228165009a36a40358a2b0fea027c30287450e861c643cf8f1b107a104c06980871ae501ae0118da9082a35cc00a80a10c5e01ac2c6404d809a005414a8a1a81a7012443f821905a60a4c17d82b3002a3df2035c135143501360118445005a05940fd8a2b0fea0a741bd86ed00d6013414e837b0dda027c069825704f501ae04f804904e201aa0fdc44502ca105414a8273009b00540fd86e500061b6c3a2878f0df2013406b8365092236ec4ed8bb483f7028427b8b0f174635dc24b807f03f509ce2228415002a0ecc001878f04e6063484785d106f60bd417e8365051e288a069c55d0c36034c0e642959fae111213dcd8d069a35ba139c3b308e1097e0288433202a075413685d5073107fe078857683f706bc18741f189221a5a069c49100061b7c5188fdf0f421e3c38b839d074a0e7c00a8fdb06ca104c23084cf04b603c451580d3141a110a0edcd8700122c620b3c45305fd035e24b8650809b2b2c0268b18805b05940058045088a00b480f8d6501ae10546ba40d793ba36cc06b8a411b3d035e022871d13e636c2016c00b005a325a021c553212900b622280d703c600b4021841502cd010e0168043074612441b387871dc23b3444c833f081205843014043882a35fa016c3a30142010c0ed81af0059076e1d18dc70db2076c209872f1b19010e05083a3008607c42a481db1b7507c60f88d8e808717741d18045010a1d6c39a81af0c060b440b085a9008507c60d7864683b70e8c18440d7888a035c00681fb01ae003422285df008a15f405081db1b4e08b439e87670e6a1ccc138879f0fb212620edc0d7001611140d785df008a156c354864f05a218e41ce81da83c7177c0ff40d7888a035c0f881e3053e01142a9857f212a031a0f8c04503e2035e22286a304be035c0fdc4151ae5035e0228553088a15fc84a8d7f1afa068c68b81fb01ad097e22286a3014232a42d187350e79035e02280d7174610fc1d9846b09d2104c7f78b0e849707540224249808a14dc6b9423182ca02020fdc39d11da12bc1ba81ed87120e340b9c6c710ce01720b3cd7f13ea35f20b2c1670f520594007897e82cb059c005804502ca15fc0b9800d0966359c1ec8f6e82e701140b2857f02ce07b4448817283db178421283d90a8a0e0417c82df0d4a120480e417382e6002c0f684cb13e637120b9c04502ca15fc54585ef0bc2138a0b2c167001605941dd817303f617ac0ffc249008907ee455842a82cb002c0b3817309aa05946bb87a903f505ce6b187d503d9059e0b3804503fd059e0078287001605cc0ea800b02e6059c0f8c1070e3a0a7a0b3c1730bce0e8c0b38823035e031c2ad81cd020e151426982d10e7e16a43504173801e0a1c80b81731046031c0f1c2c913e607320b9c5ef0aa6059c297829e82cf208c0b2c3a30bde0a52005c01b02ca079c00581f103c6059c00d817283c7078c0f84209994207fe0078c9c83e305941fc417182e2012a0b3c16517de0594650816702ca32a20b3c01b03e2059c0b2800b0c6607fa0b3c00b02ca07c40b3844483ff327465589f5193d07c600d816503cf011464e415b846e08c40ad87530095078e46b800a82cb059437d41cf800206b62288fe882e717a411d86f102e605c434a82050942214c025836b05b21f9c76185710ada1f4c2e241678bc6197a0b2c00b04de17e203ac505023500ae2f481648017002c64c800b17de002c03a81e30016059c0e7802b002606b40f38a2b195609dc12f83a315da0d042c386e90312063455d837b06fe423c5c041e788621e3c0f3841704bd079e6d4862d1641078e0098a1a839f073c03a802b001601142bf8635020d073e0d68a2f035a002c0b3802b039e14340f180d51b3d073e0d6800b039e02843c641cf8056002c0d68ca1008a15fc0e786f30d1d073e022857f000627c465441ad801601d464d41a3926a10fc1ce853082cf00ac0058075008a407c08340d58746149a043c27501aa1d040f840758026021c03a800b00561ea44558f80810f140c03ac0750016328203ac00b00ea021c0d18001005601142cc8167074632ac5048687092209dc32383670cce06b43c5878f1e361ba40f981f103120a8412541678016327a043c1cf010d01d6043816700ea002c6cf802b008a36ac0ea863082cf00ac04381a30002059c005804505ee07547c08ca906c2328a0d1c0870016068c0e7850d0056002c2738d9e8347021c0d181cf0056002c05081e3993e0e8c5188caa839f00ac00580d70089068e043800b0056068c03a8d9f0a1a139a03ac02b001601142be80748347)) (q (ReplayFast.packedGroup 6 0x23e432240d78076052c2138fef0147003c00e40698f52109c15c88491eed018e0508cc8807701a40978063007501a606b806902ce03a4051835b10361c6c0c1854f068612fc13b88fd17c9035e051835b0e36059c03480e902ca12fc2a78343014207c474c40a382ce035c03480a30d46152c67e81bd02462cd45b281370271048e0918cc8837b383c2068e848147059c03484bf0146048c1a1416784de17e403440e98a9601a206bc3490e36035c1e7824f0756059c17f826d109e1c1206bd01506f6014420983490e36005400c8069029603a406b81ff145600542a58cfd061a0b1c26b8e9b1d3214a470d40d780a210cc1a4871b202a005400c87370732221c1f682ff09a2239c06b826d0ca618a442c86f10b8a160a074c051086610b41a4871b202a155c00a801901d20bcc18182fb041e08cc0de81a104da0fb43d6900f02e60e6449b83b505260bfc1018543134503a680a8557002a07b47aa81e50b0603a41f682ff09a2239c42c80d70b8907b62ab8015069209b432b892083cb155c7aa84530b0605de1da82fe825709941d0877b1de61f42070c49108de3bcc3cf8372807705dc01d812b19fa339c68580e10022332405082770e5a09444268d0481c3069c66480a107f609dc0c280e103ca31d40d5857f0aa60efc35985c8834f07b4193832b06a61b1a0bbc177007633f4120830d034e33242378cf3136a3232120c01104823324128c0a11a1611bc57d8939171909060be801101e23df4103821f131a22941fa810b08263e6c06f8271090e3d1466441a79d3638cc4848d5482ef052c09580578452007201dc14b00ae00ec0be81a680af05dc3ce817d042a051c0a4818d11921504462812b1efa039c0fa80570b3e03c4193832b04820d4c2b784130d8e06ec1288ea51d1e39e41ca8d4884a333cc12884911fb620a43cc8d430d12323a0ddc5430a8206ec35c85c084a3027c64642419d563a6c75f8e87053e35520bbc21503f62fea095c14b025605da0f2c18501c2267a095c12b04ad05de0a581771a15070661d8e27058238620bbc3490e3604ac02884330826405400c817d19fa07940bb83990e6e03a41f684bb05fe134421c862910b21bc42c185c505d2226c1ee80e5061a1b841ff8e1b0b3632220bbc01502fa01442168f770866006404186bf01f2114c45282ff0d6e0f14280850f07be160c0e088ef062600f431582e682570064462812a80d3328c031c06302ee01a20d1c5471a1900ee46282150076051a0bbc281034605dc128817d0022069c14082410a8e333405082770e5a095457f84ef172109564268d0c84830a0412a41a7842a3df40fa838f0482150c463417785020a7411482810346069c0bb854715ce310405082770e5a13bc63b884d16f9095e140816704ad069e114817d0502068c10a81a7029205840c68547126631dc42682a48543151c62e41a3834609462a38d008347068c150825505460944139854719222424666425180220a9c1398547199a2e4457f80a104a10a9e008817d01e23df4103821f131a22941fa810b08263e6c06f8271090e151c7a28ccc854708a415142a583ea3df2150c17d118a08543ce8f7d01ce07d407882a1042a05240c68547054e322424a82a4854f124464882a5813e20a2151c14b0a8e31945738c410922028423782510f3e1b945be84011402104c151890918210a8e0788231139602c2150c5471d1a3b047518d5d053f10fc7c741a38346006414ec54718d9068e0a5801900a204ac2168433118a05dc0d180a100a2104c00c8277030a06c414d83b505fe10e43f9879f08dd0a6e2a38c76834700645f941778a8e31f2034c06902ee3e7c137850d194200b413784350bfe1bb43518fef03da0a6c02280670afe154c2578c7f1956068c654429b9b3a35c45d38607162505de0348f9f19561a8c6508c9f09221bb41bd826f076632a450887c080d30064016403b80d200ec418406982ee08540a484e5034a07f417880688533151c73a4295852a0c9c195843306a90a561c6838906aa20ea095c28102fa014480a812b085a0e24011865707bd04ae114828102fa014480a826d08660fb41cc81e5042a052402b8f7c80c7018c095802c8517151c74e4251800a2692114c2a5008e01544a4412b825606bc114828104a20b6c4f98277030a151c0508eb0850310d438d90450dda088c2b882bb0c31094609582290296095c12885471d1a3b041fd8eb284af05f42ab834900a240540f2842d004611a2095c8c513fa06bc12b82db04ee06142a3812a84f7151c70942738a8e33da12bc9fd04ab151c68a42518a8e38e20b3c05108660f3c1278166849b05fc00e4231828a05e42e841e582fa155c00a834900a2405438d842d08663ddc12285f104da195c18983ed0af21b142d683990d7e07941da85a901f20cf402581c50a160b9c3d8803c845308540fdc149028e06340b08f5083b715541ab41cd8a6613ca0dac3110451067e0f4824c83271d1c78b40a381462302017c005005d05960c18dc482a7118c26540d78016222a069c17d0b8d030e09780c2819b03146b240c784a2002a062c017001502160078cf0809b003c68140438bc22a2a016c02d183e01340218c1d0f523e5a035c31d0535010e0168193001600b40358c19008a304c021800d033e15f402680850b99010e026802d184e) (ReplayFast.packedGroup 6 0x63411185df001a04c402b8581203e3f3c04585690c2a104c06b813901a5035e82281611e9e06340428f5101ae0c840ae4085801a052c42d85b880af003405c8131208a05847a7818d00ae021409ccf510ed502160428c46826341140bc817f0446177c0be85550b76193c098842f02ae1aa431c89c51232072a02bc0b9203e015a06bc54918e9015e05c904502fe05e40b08f4f031a088c0be800d0262015c7a880d680af3d4402b813718f203e4633405780ae312209bc321062e0aa2098c5550b76193c217869300961ab42da892506b9034e6238e450c3e34da059c0b3048e0b9204bc17d05aa034c04b88130289043e0068cd281f30e84132877b1de60c5419740c181420a344f640b9801a0cea045c581097214e424488fb07a2143c290839a810b38f41768e4480af052c42d8c4f189602e462940518ebe390a01ec54d0a8e38fa014c17d0b3e08c2006c02911aa00f4006802900da22dc016403d805200f42c0814b0756015a01ec051007a00a4056803b001a006404540638962043c06f4051805204dc056808504be40541bd8051082600ec00a804d007a3e2c39b88d305fe10e40e080c100c62fcc82a8cca81830ffc060879f04ca2cda060c3ff0f3e3d4c1328005178902160608084809b10b42c8403d826e006409b803d005202b4042847b009902161a4855702fa01442168657002a3ddc80a826d07da1b1c21980f90d8a1a64452857d076a1abc17f87e3038a0b5433c404d826e0d242ab817d005202b401e8051085a195c2bc816104da172c80a825f12a20134116893109161cc40508333010a2fe40988cfe809b40541bd813909160284026413992f2300428f8d0e8137151c5ec4057834e148404d8056826f00a4056800d022b33ac088c54719cd03a61508c5a81033a2c2a38e84807b00a40df8029007a02b404080c18aaa07540ed817d0bca005402880830d7e10cc7bb80f908a61aac45282ff0c8214041698278810300a4056800d01d20304091807b12120202060c14b00ad00f601480ad007a222205bc1b10d3d020673d85471cf100f60508081007902c65eb800516a5020601481d5005202b40068019002202c413286e51712001457a403d807a003401481d50aaa08a401480ad0102014480a841308661cdc1cc86b107da1fec17f816108721fcc3cc879f1d9a09940a881af053631c2040c08101630454740408183620994380808118b62d442028bd481034154150403d805202b4058800d007a00a4056800d003203a201ec029015a03a4050802903aa08a42aa8051202a104c219873707321ac41f687fb05fe058421c87f30f321e84766880f00062f740028b5a801b00a40368081008a15f421d8081007a00a4036800d049201146bb8361027d026e2918514810300a4056803b061600f6014806d0136011405b80c1007a020404d802900da01140958a2b203e003403681111f0104ae07880d101f604863638a3b02e5044624983cd02a50306014806d0496026e04080291002020401e80290246052c05680c10136067c0908a18818300a401e8081015a07540608110824703c406880fb002203f636380fc8183252c01481d5015a030407880fd01a210b4219805d01f70e4c43b40c181f6242409580c081f7028407d8c88810300a40368081015a078a040c02900da059c040803d02ce0044014800d00da048c09b81530a8e192409c41679112059c1fd84c482cf00a40ea81bf02cd0446058812b0221059e0b2812b034634120b2c27319e504de2338da4824700a4036824a81370fec04d83fb03d204842468972824309d404e83ac82233a942a38eac81f709d4396828b1d2d035e6308c6920ba31aa058ce930a8e3a3a056c5df086a412438d409b8696354c1fd8d4880a7179429084ad0d5623ca01ec02900da00b4114832d0296007201dc5ed119100a60a5803b084e014c78b83290dea0eec07783eb0136035c008824501fa039407d821b043e263405689c1028a003c35a803d06521324452856f0376044401482e7035602c207ec3f5131a422a07dc05300763c5c213809b01ae0044072898d015a27040a2821f043603bc01e83bb029609141c786f506520cfc1f5837b0f521324452856f022206ec01482e70356162c39a87310ef63bcc76f8331087219142438365191204dc0c585470fdd039678b814913823c7a058c18b028a1cfc0b08ef4813700ec0298f17084e0ca41dd83eb01ae048c0e486f50a821ea404d80e501621af4007852108b9039621383291e2e0fac07780f502e60434255881901ca102c16a853b00f903a614c8e70811709ec707407b9a8a151c6a140699822151c606405380a6235c01d405380761ea409180d701fa109c074806905f60e142278a2b01f604840e4832b06a6017414b837b00a6059c0b2807b0a16022a0b2c03b0246035c07e84270f5203a403482fb070a113c07d832b03920a5c029816706f604841a9805d145619140c98505011701f40d581651f0216bc3c786e90115059e09083530392017451587a9037a01ec2858166837b03f451587a90c8a064c282816780fa06ac25f88f108c502c6213887301623de2074c03b077604841a984270656072406b80fd001e1cdc22e80e881fb109c17c84fd002201a420c80b185f621cc07e8267016104de1178e1e8247288401d40e99e2e)))) (q (q (q (ReplayFast.packedGroup 6 0x136c1fa805b00620a5a0dfc1a9018901de20e80f1001e12d406c81d100ee106a0dec031126d06ee1c280f121160bc41578074836303c445e823f04c2097405541af81123dda032c1b300c906ae0d581ae81bb37a41b88de9015a03720d7cded0a8e37a20d5c1ab05ba358a0d5c0ad06f906a60788215028e02ac0a4826b0b3e0a1445e81fc81bb151c6f6407581c601d406e419f8a92378a0c9c1931bbe0e9c6f2419387520e8c6f5418f808a35820c5c5330cae16fa0bcc20d047617a434a84df04090576367820b0095020e041815d134200b4056c0ad0501058e078908b015611fc21b85210946220a07acf17084e03d4337415b831a1b3209fc15b027e058c5ff413f82b604fc0b9c173001504fe09f817882b7063c2f7800b041a062c2ac816f1f1a009c0c985bf07e219340d481450422056c81b419388ee27ec32b418b8316063e04281788317008400541858176035a0bcc15d0f52020a023c3db008e081c0c688ac82ef250c016415d82ba30ba0b3c1670016235400983c282e7083411d82c309be04120b3c0e102ce30cc0b98a4b185905ce07081671866407c618800f12d230aa0b3c5eb0dea03842a68c2881c3015c036802c8113099c7c84083887a30ba03fc3bf095e23b2031c9e320520522026cde30a8e379a015c0a101c1008e2b58319063e073a003ccb1128a00541a48aef00322fc40038cb3004616dc65c8b8304fa06cc03f832706f60c3c65b4007802a155c1a4800f196a001c0158cbf0afa16c40ea901f195a030c1368363192e17542eb827d064e0ca448484e119021afc0be80bb0d5e12c40a7877480570d240078cb5064e00ac1bd86090f3500ae0078cb50922001c1a48329064e104c27083fd087201340bb400786be00645f8800f196a32e41d381b3000e32fc248864703d632b40158cbc800f00645f88cb903660e9c1a48007195a17b465b832706f6210c4648c96800f00645f881b3074e0054577800f196a0d8c044800704fa320464b80830d7e00a607880630051058e2148a25031d05762a38c3282af153c2a58df282a3152c6f1414b94a2052a06cc0f1096a189a042c0850aa20542048c0f1211e016c04880d882a701c4047896301bd0546042805713c1052e02b89ac827f015c09cc54f005902160068675010903660d083cb0562080a042c00d00ae326a03bc2330bce12d4042891b01e207443dd88550096037c224808d00ee01e413180d88267015c08341138a9238ea076c3a30efa1e3c07687b281f30e0c2fb40eb9f7207f2067c625019d034e008822881830b2c5fd40b99f9212ea05bc53f0be902162f7823901090096025859f00490216142820480cb0e9c03240438afe010a02bc057010a02dc05c80bb0e0e13742148223102d02ce04e8c84814b10a47a790450e0e02cc2f08535057a1372042c085004202e2042c085014a003466b40a58896021604280b9014a0034660904502c2088c02b800d03f603040758cdf0032028411689310e663c6c0f9828d0fb603e42a180d310c90306050814b18aa09dc0c2885b004615fc38e8c470182314a07cc0c119a5029605280b9208a05fc05c822300ae00340fd80eb0cb60064509828d0efa152408982ef19cd03ae11180ea819f39ac2a38e64810b02e40108085001a033c042805701723d3c8228161031a088c00680eb01f2188413b81890e7e3b342a489311d5103e672e8e5b04ee0edc0c4408581f2029404240f980ae02e47a780b7044603ac1ed818d01f204e409984cd0142265c2a4800916cd04ce0508f4f031a088c02b800d1cda08b44df828d04e2100c3d0813281f3028405b80b902fa015c11180eb07b641140b0800d027e1ff407c80f11ef904fe7298e5104ee107a05bc0b904460f6c7a7904502fa077405b4139892217cc0068277014216840c489bf0e8a1d0c1168ef30f3e1fc41b386c31fb6198c1ea84f50826133c18d84610b7629f47d44137890e039c0714131801a338207cc277191212a42cd871902c6322206bc0f10f721eea05dc21f033a052205bca55119502ce214893e80af015c05c85eb08521c1c7a79045044614d430a866b0ad2151202bc03b00ad02be025814f0117042c7cd40578116015c052408b8076015c042c00d1981015e02b8085015e022c00c8549069e3aa46348f4f045a2212057c1d5010a015c0458019016e16e41a7408b80ae006400680851caa052c7fa85b91f75021602b8085015e02cc050800d0032022c3fc833a8167005400c80b2815f005405080190a9202cc0ea86e5015d02ce2a48009119a02ec57140af84ca3412042c05700320284059800d015e0212059c1d5010b0034042833a815f407c059408b8dca1cd41328d0f0e7a2ff2035c59f0289015e02b80b9208a05fc0b082231e9e0034098808b00d602bc06b89310e6a152473c8b510142192a06bc00d0262152474240af801a02e4822813100ae3d3c111808b00d6043a045c5df0b023f3c2b486150c2610bc3fb82be80d7407c00685df044641140b0808b00d604dc2a48ea501f23a3a035c00d0bbe088c8228161011601ac75780f91d2901ae822817f0446177c0be87cb00d63ddc057817f02fa3e147be80ab03e901ae2dc81b1112a01ac6ac408b811624c439987d919ae034e1168321087e104c2c7408b9cce394482e8e6280af02e482281611e9e) (ReplayFast.packedGroup 6 0x1d0c01ac7f101d63d1465a401d802a0044078801d0a56136414b401d8082423c00a8035011a0074014800b0976017432c821b029e022c2cf4041802a00d404680290022002c26d8369097602ec36880ae806b00740148015002203c402d84db01e60e5a00ec0150022002c078852d0a6603ec047805b07ca0a5c00e843701563e148224029802a03c401a84af00520e2c43b4029805200d600a804901e2037c0c2803380f21222014c015002e004402b84a301e6017432c8223128100962a68094803b03c402c80150436167c08583c100f90056005804901e20094014801500b2016c0ce80d709b600cc1cb801d095e1d8c13180db017a050402083f48067136c292838b09750076078801500b6009402c80490052067406b84db072e00cc00e805f05e622f47be83c10cb900ce078801500b601240148059033a035c257826300161f242ab906504b50056014802500160124078803307de01547a7818509b6036c10f80b7006a005404940b7806600a4024818509b60fbc0128396806b00cc02a8f4f07de00a4012800b009203c40b1821f006a004c049c05f05ea026201ac03300aa03dc00e4033838a00cc04c85250a6602e2019c0490052423c0ce80d7038a009400580f1002a004c3b18093006200d4019805f03620fd406c843708fa0bac29183c9016e18ec16c8124816f17c407e80b706e903f61b78a8b07a100a6014801300ae253207bc033028900a601280f1005203dc29585330602220c25c839681ef00a405cc025001603c414b888309b210dc1119045015609ac7be4025817602e401280f30a4612c43dd8289035e02ac10d859f009604a403540f381e203f41c983f300b5009605d817b004a0a243dd84a509620d5419483b9064d02e605d804901ae02e426084af052902e611480490176002c0e0828f05ea03c406b80b90a4a026416a88bd04e2121c02b865d097a06aa075cdcd066a374206cc52109b2220a05fc3ed0af501de29584e1052d018647180608083015442f804080c3375c7a28dc880170124078800b02d212d406c87bb006f037c00882d6801703c401b8423083a002c0a98061021601640088429009203c4037817d0b3d01be288851c80c303c401b8423083a002c0a9805b002201247cd86eb01be1aec03e82d50bf9002e01b84270b0a002c02b80dd00c2055401b8429083a108c213800f009203c40c2848709560174049805b017e0fb403b8f9b05d201ba03bc27109790186051800b8026055401b8429083a108c21380f100c2220c02e84070122002c03b4091926e0fbc847400b8016157c02480f1033a017c17988bd0372230c7be40778b063e3201bd08b07ea099c0788037126e423c0eb83ef01be12ac24f805d10920e5a01bd08b07ea099c078803700ee005c43189cb093600e43ee4077806e422c1fa826701e201dc00581410b3e126c45e83c10a82057a03bc0a3006f418c024908b056e035c24f84ab090e06341fa800f01e2004c0088031006e02f402d805d06f61e8c1c983ed00be0bd41e081a100ae411406e83650f1e1ba40378a3d1f3501be02d837b01060d943c386fd197603fc0a685c50326078c037405f851e01d2024c1bf0122072c02484b500ee1fa2024c1bf0092017c17882fb042609fc0754049812206fc0e5808503b2063c0df81a901e201247cd80df04e212bc079802d01ee04e465d81d1032a15346ec41d18aa237645148ddc827303c410c908b03a210bc131805a81e703c406f84a303b2004407980ab1efa036c130887e81e73e6c14280f101be03cc107804b038a27ac04687c9102601f206dd08b120202aa024c0f103be422c055847f0092058c21b80710722016a024c04901b604e20efc1a90ac1075e0788937037a01c41eb8f7705ea13b20e8d08b0156080423f8456831f02440df818f039702140d5418f890e021409cc7bb04fe06a402f81bf027200640338943031d04e63dd827f0352017c0df817681ef178c0fc816280bf02440df81a901e200340d5838f00bd02460d4809106be074409c80f703961f5c0e0827f01560a14025826b0bc617a442e85412116068484783230af104e604881cb015603c448d87e1027208020e8c091039602ac07885ef0fbe246c3f0813984c2012a048c303039603c404880111ef9024604881bf010a178c09c40918396080c13882010606422c055847f01e2115c7be84bd090e037c0d48011005a02140df835f03960244137815683970d7c078820f0426077c0e887e10096072c0e241d18bda07e40e041cb83ae029c1af81cb0a5614cc241896a8397075c05380f1039607420f1c54d10b5077e0eb80a70426083c07885ef08f21fa43f084870956012c24d81cf038a06f47cd837b031a09c42d041d783ae0fd421381bf010a06a412c41d787ea075c10981a909c2076c84741d787ea0d7c0e881df0426083c078842d01f60174068810d0382037c1428501009602344f581d700f9077e10c8213041e03c407b84370fc214cc02581dd872e071202fc05f03b707140d041d1837e021410c8139997606a409c41cf8236072e0088296838b03c402d81df211d024610080ab04c2422c23f820303523ddc00887130122159451c40f781e217b42f181c103f20a1484580ab08fe10dc290852d09b2138407b8fab00b5070607887bb1f36141425d852b09b2)) (q (ReplayFast.packedGroup 6 0x10404e80c5008a04ec09e88af00aa01bc67d4055802201540b48a79197d027602b801301a62512039c7a919a901560b38c02808300cc008804100aa1c4428c405580ae004c04140418b3200cc1fb80c5008a1544020805514a201ca02ac7a9060d01060a580aa806f02740098055015e027401b80410066152422a8d05014e18043124055806e015401982cf0a922bea057c09d145e00da04ec04100ae183c01bc04100ae00dc65787a9016900de01b8055008200cc0368ce10c02336c4b4833a80db05bc5008454806f01041af803302de416c46a80370201010602080550a9a154402280a7194d0106062803300da012c0208cae80db0274036813104ee170c09d813d115902760068c9a80ab003c04e8055000e03140578cd3017605bc50080b28177003c0578cd3013a015400380c5001e00cc22a80b391aa33ba057c00f0e11015630d803307ee015c02a8208813b003c6768ce70a920eec6694037801602ca019c0370066027400580af0167004c07a40af815e0274059833a806f027405780370167412c052403780ae02d2019c09d02d202bc0f484fd096a003c00580330a8611cc207811f075e038c01b88828067027425a8707015e13f402b800f0b3a265401986710a0e09a422e84750b7e2502019d087132a12d44b0840b083a234c1d883471126037c0548149028e2544007824d002600ca04ec0af00ae0274640816f0d9a004c8228c910172153405940b99e2e109c0e489c1052d02be05780b7801e0fdc0628007041215440874039801e0fdc01c800d1b0102be06280af001a1bec02280a7020d02be64b80c50a9e32ec3d48942814f026405389e10f52326a055c0c5195d029e3d486fa8133407c0524095827e30d2049c00f022d02462df87570ae9023e1f885da811b1b3432e823d005300a40b78559004e1d5c0c59036811714cc32b402980521e543ab85be8113002c0da407da03e127203cc18d01ce413203bc19f1ba500a60b68559005101ce2a7854b19761ea46f7407180fe069a02ec71f00ba3772037c05f0331018600b817280bf015c06e405d80ba02b4182405d9bee152c6b6405b818a358201fc03f1409016618182fb034a1b4202ac0c3077a33b2025c0c5192d012602b8551041101063d48156807303340078d60806b05ac0a240338ab205bc422892d0ae900c6050845480531e542ba401d8a8e02b465d4015810a372a005c049003a24dc04880350052002c055804b037a3e6c4918099002a0bcc01940158016007405581bd01e2012c02480350bfa3e6a005c029006a0074048908f126e012402084db00ba14147cd88e9122a0bd400581bd00660262005c0350092010400e80910052423c26d805d0a0a3e6c48a82f5002a23a4157822504e212bc0058207018a0fd420984350c1a00e400c8011139206042bc80c50aa600c40f34039809200d4005801d0052423c020809109b601742828f9b002a23a4157822507ea12bc21a841304e2081c062802d006315440428060805300d400e908f001614ac291865900820f241c7803900623e6c02a83f5085e00a408d405580623e6c00e80590cb100c601c8035003a196449b8015009223a41578915044a0bd421785d100620fd201cc035003a19640208015009200e416683f511d20abc2178224808300d402487bb055e035a01cc48509061964053800b002a012400e852b006a423c49b87c907920db41668073055e24541c282d90d4a1f8c0e64035803a0244847803509b612e41cb812b003a024401a84b1002a012401c86c7026a06ea01cc01d211e00d425c809103a500d607880df0096007401a8039008201541fa805984ce075a02ac015018a00b421a815680970074048908f126e422c055865909c206f402e810d01320c0c7bb4041806a00540628177007303c406f801d00e224da01ac0f101be007449b807101c100ce0088f7680530bcc17880150016012411280da803b00547ca804901e2007403a82b1051e18fc00e8015018a0124078807505620a3c070802d005204d40ab402981e200740248015018a063403a827105620a3c070803306f606ac2d084871106148401483968067007400a80f100ea0ac40ed4029803a0054062804901e201d4158828f01c209c40c685251106121c25c81ab0b420dec0ed401d803a0adc0088015009203c40148f9b0bfa034401980fb026a1b1c1c2403381e200a406f801100923e6c2fe84a50972002c00e8035002214cc047829700b610dc1f2821d003e01f2014c01101e200a403b807100b500a6086800b002a0314008801d139600640788029039e017407d808f086e016c30689cf017d00a60148033002200742998035802a0124078806f079604d40ee4029821a002c00a8049003a0adc00880f101ae12ec038805b0212098c03783cb085e08740f083f5007212141a8401d802200540788f7d06060bec0d0401581e2005400e80df021600a42cf821b011202aa014c01d0f7603c400a80df0216004402485fd0506048c005908f13d63d3c03b804b0436036a00ec029002a004402b800b009203c4243801d0a4612c42828f9b04e201048478f4f06f605241038017035632ec14b841306ca00d43c54041803a14147cd82710962148c24380150022015c005804901e206340ce828f05e6005c14b8f7d0826081c1118cbb0312) (ReplayFast.packedGroup 6 0x5c0198029006a004c48480a10706065c01f89d3007a302201fcadf20aa2d4c80f88a8807b00a401980350706065c00a800513a600f42ac816f0d9a1b3c82d80591f9a01e41388073011a01d201ed01f01d100d600a80571772005c5ba905517ae407c04d4033800600a400a80390066000c014803900ae00d473781ab1cee02840364035805200fc00b8035002600f201fc00300ae01746f0403580060e0c0cb803f1cfe00d462c403f814200ac4e98c5e807b000c5a7802b16ad00a600180150072015c7068e0b1b962efc1c180291c2e07dc3c286f7002e30dc4b38013165d00a601c8e0b002a2efc1c180571b96034c2ac816f165e016400b8045000a07543d78126802b015c00a807702de005401e803e802b000c02b80151bc205bc3668051028e063410380031c1a002c2e98d40802b00e402b8015035605bc3668051028e063470582070ba6010a00ac0570052378c02f801500421272030c08320aa01f46f2405f8052015c484800b1a5500a600180510d9a066c0b786cf028e005c2ac85ab007241147c3800b001e173c290852300c6009c22d8657011e017c35c8f890052207c35a80c912fa26044ba861d010101460b786cf00420834033803700c201aa026c0150042013201cc1150042330c0168057025e024c04a8091007209d44534039807200f40b7803fa08a014201ccf87007e03a403d800b034e05bc32686cd00fe1b3c1038fcd117e00e2048c19f0122374a04ac0030c85024e0498095002e374a04ac549002e378a049c0171ac2005c048c01d1bc500b601680850026374c009819e805b00441148013005a00340a8408f806e031202ec02b00b901ce062816f137a08d411e864d0442090c366406782f20312030c23700bf031432e8055837205c2024c0091655011600186431f42383201cd039153206cc058403584ee0e1a019cbd117a600ac5ed40298d723e4c2808678804f05bc290823d0d6e197426f81b905c202440e380270bca19e42c48640804f000c2c180c91f1a18a428940258bfe02a419b400f8b560482003c3590189000e0038003011d001e2f786f50196041c06580070007019c06280250026003c3668003001602e40db400f80ce0314012800f202e009c0db803300da033a013c06700be0312012c099001f009c00781050fbe01cc042800f005232ec46b80248053009c00787df006a1ea410b8092801f003c0428003025e031408c400f8072009c01a8003001e011404a804902ce023c00985730d9a01543d78061005101260428003009102560428003012a012600b8048812b00d402280390e7615542de85eb004e000c00781670f5e023c0b7865d0d9a01540ac825303861cfc3a2806b028e064404b8ee11de60b8c81486410cf210e4243882d06ce3872047c0850006012201cc085000600e400980499b9a12dc08140398072000c5784039810a000c01c822b006a0d0400180c50d9a005c0c685491c5a223461e4039810a000c01c87a91b9202940624039800606dc01c8049018900e604280031b9d009e0138085007200d4047809392860112047c085006a00e402287a9004e055a01cc0ef00ae009c0018dcd0206000c02b84b71b99009e01c808b004e0eec0478003002e19f404a408f807200d4062808b004e0eec0b7823d011e1b340c6888d067e21140ae85d9206d023e00183e681171c3c06240618bc21ea401a80030e7e1ba477080ed065e37f41a08b308073018404e4035806a00e40498039001e0314024800308b100d601c800f006a018400183bb1bf6003c3854035807203140b79045004f03140b78559005200d40a1825d004e023c04585da813b0274062408f804e023c2bc409d82de00840148144812704143ef80738b2e031201cc00f00e6027402b80931b2a152401c409d8f52003c03b407380e6015c00780930ec200e2039c00f009901be02b863d1b99019e07780c480b301640a281470d9e1a0c7e682f51fed017e024816f07761b340a38fff0d05015632e853d0d9901263d483bb006d010e0058c888083004c59f403780521b32003c0571281000e01b8003000e017c64f854f0aa201cc67b4007806e000c01980c500da33ec46a81748007012402a865b0066010402a80670eda001c001877d0086119415a85731605010e02a85490a9a0104033876d000e0314019845515f60d043de84390cee34540218d1080ab0154033c0490082028a02ac041018a019c02a857319c1019e062803300d9015627e82f9084e039420c898d10e5012600b809d00ae0124037805519ba153c64d405580aa019c25388030392047204ec04901690156024805500df0c44099829080ab01040b4803300aa32fc5778caf196e181c20c8b8280ab05a4024800700ae01140c18049006609dc2a7860b19ba10645c84049800e1ea40218049195e015c37d8044809305a402180070aa202940224007801e00dc671805519d6001c0218ce8800f003c01b8ce302d201240038041001e2bd402a8ceb0f52334c004803319de09dc410801717ed0126007805519d61ea466983f7009101560078110808300dc020805500de029c0b2406f80de00441148043067501be0378043020d01be3d480110bf200b202ac055194a15442a78cdb0f52343202ac057002632e2020c04100aa015c009800680ab02dc020c599006e))) (q (q (ReplayFast.packedGroup 4 0xfe402b854d1976152400a802d000200240248021008e01ba016c0570a9a32ec010800300ae15246f780311b9900561fc80570a9a32ec2a4871f000619942c085df00ae37bc00a8557002200ec82282231b9a05fc2b480a1165618541a08413035900ae10b87fe80531d14779879f010e07da00ec057003900563798df4802300540068011120a0a1a00ac01100b603140a84011802a015c0268359002100560f48011800600447078e79014200545ea80571bc600e4738801718b600a474080650e9500a600180570022378c01c8e71002a2f5401480f91c1e39e400b8c5b00563a1c1bd8327067e02842a981d500262d44017816100b100a600180111c1e39e4050801517aa015c6f1801718b6004c5a8815b13a500460088623002200a400190328053004400a80290a922f22014c0110052152402b80411ba500a60148383032e028400889d30a92015c6e98017188d00a60088039022500460018039002a00a40198011005a39bc5a68bd1014200140cb803518ae14647398547203e39d201ac0570072005c0d54011800600cc01480570022378401a801718b100d6001803500ae37840098b4f0706065c32189d2802300a4019803500ae0284484803d1a5601841c1819700ae004459380050db613bc37c85fb04e2013c09b8364807b) (ReplayFast.packedGroup 3 0x63400985d315322c240028b9c803303143268207044e002c00a80c1018a05bc11390390366059400c8071034500660b280711a09005600a81ef0e9e1d6c06040158026000c5fc8af917160e8c002812c8013000c050808b1111000600083f90e1e0cea000c00107f2015c657400187f2015c2a68cbb0a9200040d5800900421c7c01d8dcd1e9e000c02b8def0142063401480830032004400a80031bde0b3c1a08df100461ef41f18df48053015c06a80110ff214646f8402180ae3d3c0c6802104e209dc0158dcc8043000c6f7849103121684014809f011234b2004c0570a9a32ec2a48009002b015c39c8b2a8003)) (q (ReplayFast.packedGroup 2 0x16ac0078025004e14840314003802e006c003800301160c2a001c08b00220024062864d0d9a081c0c680190006174c034400380320314366818d0c9a081c0638227000a005400181ef0ba601b43a88c89030e069c64980531929001606286cd031a19341038227004a2a242e9875b1911000e00180c50d9a) (q (ReplayFast.packedGroup 1 0x15c65b80050002000c00e4005800200340254003800602b40624003818a3e1c00b8003003605bc2ac86cd018e197432686cf00aa070c00f80370016) (ReplayFast.packedGroup 0 0x42800312da0002001c0c5025e000600280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29042 : (runProg 6 (evenMask 217) (s29042,get4 s29042 0) p29042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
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
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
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
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h11 h21 h50 h66 h67 h74 h75 h85 h116 h118
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s29042 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1304 u73 73) u81 81),Z6162,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R (R Z2108 u33 33) u57 57),(R (R Z7066 u11 11) u75 75),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2965,(R Z7692 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z357,Z5164,Z357,Z357⟩,⟨Z1499,Z6568,Z1499,Z1499⟩,⟨(R u112 Z2285 112),(R (R Z7294 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3158,(R Z7787 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z738,Z5498,Z738,Z738⟩,⟨(R u96 Z1651 96),(R (R Z6777 u11 11) u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R (R Z7380 u11 11) u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3388⟩,⟨⟨Z1036,Z5746,Z1036,Z1036⟩,⟨Z1933,(R (R Z6918 u11 11) u75 75),Z1933,Z1933⟩,⟨(R u113 Z2724 113),Z7522,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3654⟩⟩,⟨⟨⟨Z152,Z4875,Z152,Z152⟩,⟨Z1351,(R (R Z6266 u11 11) u75 75),Z1351,Z1351⟩,⟨Z2168,Z7091,Z2168,Z2168⟩,⟨Z3009,Z7710,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z426 1),Z5230,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1530 32),Z6640,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,(R (R Z7313 u11 11) u75 75),Z2329,Z2329⟩,⟨Z3233,Z7815,Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5557,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1734 u33 33),Z6805,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2472 112),(R Z7406 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3460⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5831,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1989,Z6943,Z1989,Z1989⟩,⟨Z2807,(R Z7541 u118 118),Z2807,Z2807⟩,Z3706⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5058,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1408,Z6340,Z1408,Z1408⟩,⟨(R Z2212 u11 11),Z7125,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3051,Z7737,Z3051,Z3051⟩⟩,⟨⟨Z618,Z5284,Z618,Z618⟩,⟨(R u32 Z1573 32),Z6710,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,(R (R Z7343 u11 11) u75 75),Z2345,Z2345⟩,⟨Z3262,Z7852,Z3262,Z3262⟩⟩,⟨⟨Z920,Z5624,Z920,Z920⟩,⟨Z1822,Z6840,Z1822,Z1822⟩,⟨(R u113 Z2512 113),Z7454,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3521⟩,⟨⟨(R Z1197 u85 85),Z5871,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2018,Z6985,Z2018,Z2018⟩,⟨Z2835,Z7563,Z2835,Z2835⟩,Z3821⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5097,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1445 96),Z6440,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),Z7145,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,(R Z7760 u118 118),Z3121,Z3121⟩⟩,⟨⟨(R Z668 u69 69),Z5427,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1606 96),Z6741,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R (R Z7361 u11 11) u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3324⟩,⟨⟨Z989,Z5706,Z989,Z989⟩,⟨Z1873,Z6867,Z1873,Z1873⟩,⟨(R u113 Z2615 113),Z7492,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3614⟩,⟨⟨(R u96 Z1242 96),(R Z6084 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z7019,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),Z7598,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1316,(R (R Z6237 u11 11) u75 75),Z1316,Z1316⟩,⟨(R Z2130 u97 97),Z7073,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2984,Z7696,Z2984,Z2984⟩⟩,⟨⟨Z379,Z5184,Z379,Z379⟩,⟨Z1508,Z6588,Z1508,Z1508⟩,⟨Z2305,(R (R Z7299 u11 11) u75 75),Z2305,Z2305⟩,⟨Z3175,Z7791,Z3175,Z3175⟩⟩,⟨⟨(R Z749 u11 11),Z5505,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1655 96),Z6786,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7390 u11 11) u75 75) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3397⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5751,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1951,(R (R Z6923 u11 11) u75 75),Z1951,Z1951⟩,⟨(R u50 Z2747 50),Z7527,(R u50 Z2747 50),(R u50 Z2747 50)⟩,Z3665⟩⟩,⟨⟨⟨Z157,Z4910,Z157,Z157⟩,⟨Z1362,(R (R Z6278 u11 11) u75 75),Z1362,Z1362⟩,⟨(R u74 Z2172 74),Z7097,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3028,Z7715,Z3028,Z3028⟩⟩,⟨⟨(R u74 Z504 74),Z5257,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1534 32),(R Z6676 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R (R Z7318 u11 11) u75 75),Z2333,Z2333⟩,⟨Z3248,(R Z7825 u118 118),Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5565,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6811,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2476 112),Z7410,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3467⟩,⟨⟨(R Z1147 u118 118),Z5849,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1996,Z6951,Z1996,Z1996⟩,⟨Z2815,Z7545,Z2815,Z2815⟩,Z3719⟩⟩,⟨⟨⟨Z263,Z5062,Z263,Z263⟩,⟨(R Z1412 u75 75),Z6368,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2218,Z7129,Z2218,Z2218⟩,⟨Z3075,Z7741,Z3075,Z3075⟩⟩,⟨⟨Z628,Z5303,Z628,Z628⟩,⟨(R u32 Z1578 32),Z6716,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R (R (R Z7348 u11 11) u75 75) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5671,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u116 Z1847 116),Z6845,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z7469 u118 118),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3555⟩,⟨⟨(R u32 Z1209 32),Z5951,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2024,Z6992,Z2024,Z2024⟩,⟨Z2839,Z7578,Z2839,Z2839⟩,Z3826⟩⟩,⟨⟨⟨Z310,Z5127,Z310,Z310⟩,⟨(R u96 Z1452 96),Z6496,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R Z7153 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3133,Z7766,Z3133,Z3133⟩⟩,⟨⟨Z679,Z5453,Z679,Z679⟩,⟨(R u32 Z1628 32),Z6746,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R (R Z7366 u11 11) u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3328⟩,⟨⟨(R Z1015 u52 52),Z5723,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1899,Z6878,Z1899,Z1899⟩,⟨(R u116 Z2663 116),Z7497,(R u116 Z2663 116),(R u116 Z2663 116)⟩,Z3618⟩,⟨⟨Z1254,(R (R Z6106 u11 11) u75 75),Z1254,Z1254⟩,⟨(R u112 Z2064 112),Z7031,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2934 113),(R Z7607 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4757,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1338,(R (R Z6244 u11 11) u75 75),Z1338,Z1338⟩,⟨(R (R Z2135 u73 73) u97 97),Z7079,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2993 u114 114),Z7701,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z391,Z5192,Z391,Z391⟩,⟨Z1515,Z6600,Z1515,Z1515⟩,⟨Z2312,(R (R Z7304 u11 11) u75 75),Z2312,Z2312⟩,⟨Z3184,Z7799,Z3184,Z3184⟩⟩,⟨⟨Z770,Z5529,Z770,Z770⟩,⟨Z1712,Z6796,Z1712,Z1712⟩,⟨(R u112 Z2437 112),(R (R Z7394 u11 11) u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3436⟩,⟨⟨(R u21 Z1100 21),Z5807,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1959,(R (R Z6929 u11 11) u75 75),Z1959,Z1959⟩,⟨(R u50 Z2751 50),Z7531,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3672⟩⟩,⟨⟨⟨(R u67 Z172 67),Z4960,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1388,(R (R Z6286 u11 11) u75 75),Z1388,Z1388⟩,⟨Z2179,Z7103,Z2179,Z2179⟩,⟨Z3035,(R Z7725 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5261,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R Z6686 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2337,(R (R Z7323 u11 11) u75 75),Z2337,Z2337⟩,⟨Z3252,Z7830,Z3252,Z3252⟩⟩,⟨⟨Z895,Z5580,Z895,Z895⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6831,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z7435,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3501⟩,⟨⟨(R u21 Z1161 21),Z5858,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2006,Z6956,Z2006,Z2006⟩,⟨Z2821,Z7550,Z2821,Z2821⟩,Z3758⟩⟩,⟨⟨⟨Z287,Z5066,Z287,Z287⟩,⟨(R u32 Z1420 32),Z6396,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z7134,Z2229,Z2229⟩,⟨(R u116 Z3086 116),Z7746,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z637,Z5312,Z637,Z637⟩,⟨(R u32 Z1582 32),(R Z6726 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),(R (R Z7352 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5686,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1854 116),(R Z6851 u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7479 u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3561⟩,⟨⟨(R u32 Z1218 32),(R Z6012 u118 118),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,Z7001,Z2028,Z2028⟩,⟨(R Z2865 u52 52),Z7587,(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3830⟩⟩,⟨⟨⟨(R u67 Z331 67),Z5140,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1466,Z6528,Z1466,Z1466⟩,⟨(R u48 Z2261 48),(R Z7163 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3150,(R Z7771 u118 118),Z3150,Z3150⟩⟩,⟨⟨(R u74 Z702 74),Z5473,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1643 96),(R (R Z6768 u11 11) u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R (R Z7370 u11 11) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3337⟩,⟨⟨(R u116 Z1022 116),Z5731,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1918 u97 97),Z6890,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2674 116),Z7513,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3633⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z6134,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R (R Z7055 u11 11) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2942,(R Z7623 u118 118),Z2942,Z2942⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4799,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u74 Z1343 74),(R (R Z6258 u11 11) u75 75),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2164,Z7086,Z2164,Z2164⟩,⟨(R Z2998 u114 114),Z7705,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z404,Z5211,Z404,Z404⟩,⟨(R u32 Z1520 32),Z6616,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,(R (R Z7309 u11 11) u75 75),Z2318,Z2318⟩,⟨(R Z3210 u118 118),(R Z7809 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z774,Z5539,Z774,Z774⟩,⟨(R u50 Z1728 50),(R Z6801 u118 118),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R u48 Z2461 48),Z7401,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3447⟩,⟨⟨Z1114,Z5816,Z1114,Z1114⟩,⟨(R Z1974 u118 118),Z6936,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2787,Z7536,Z2787,Z2787⟩,Z3699⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5028,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1399,Z6308,Z1399,Z1399⟩,⟨Z2189,Z7120,Z2189,Z2189⟩,⟨Z3047,Z7731,Z3047,Z3047⟩⟩,⟨⟨(R Z590 u11 11),Z5265,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1557 96),Z6698,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,(R (R Z7328 u11 11) u75 75),Z2341,Z2341⟩,⟨Z3257,(R Z7845 u118 118),Z3257,Z3257⟩⟩,⟨⟨(R u50 Z901 50),Z5586,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u67 Z1800 67),Z6836,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2484 112),Z7446,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3510⟩,⟨⟨Z1192,Z5864,Z1192,Z1192⟩,⟨Z2014,Z6962,Z2014,Z2014⟩,⟨Z2830,(R Z7559 u118 118),Z2830,Z2830⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5070,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z6416,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2238 u75 75),Z7138,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3105,Z7751,Z3105,Z3105⟩⟩,⟨⟨Z647,Z5414,Z647,Z647⟩,⟨(R u96 Z1602 96),Z6734,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7357 u11 11) u75 75) u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3320⟩,⟨⟨(R u67 Z968 67),Z5697,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1859,(R Z6858 u118 118),Z1859,Z1859⟩,⟨(R u116 (R u113 Z2605 113) 116),Z7484,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3579⟩,⟨⟨(R u96 Z1232 96),Z6048,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z7006,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z2885 116),(R Z7592 u118 118),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3855⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5144,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1485,Z6556,Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z7168,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3154,(R Z7777 u118 118),Z3154,Z3154⟩⟩,⟨⟨(R u74 Z714 74),Z5487,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1647 96),(R (R Z6772 u11 11) u75 75),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),(R (R Z7375 u11 11) u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3375⟩,⟨⟨(R u116 Z1028 116),Z5742,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6896 u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7518,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,Z3647⟩,⟨⟨Z1287,(R Z6152 u118 118),Z1287,Z1287⟩,⟨Z2084,(R (R Z7061 u11 11) u75 75),Z2084,Z2084⟩,⟨Z2959,Z7631,Z2959,Z2959⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z3881,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R (R Z1305 u73 73) u81 81),Z6164,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2109 u33 33) u57 57),(R (R Z7067 u11 11) u75 75),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2976,Z7693,Z2976,Z2976⟩⟩,⟨⟨Z372,Z5167,Z372,Z372⟩,⟨Z1502,Z6572,Z1502,Z1502⟩,⟨(R u112 Z2286 112),(R (R Z7296 u11 11) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3163,(R Z7788 u118 118),Z3163,Z3163⟩⟩,⟨⟨Z739,Z5499,Z739,Z739⟩,⟨(R u96 Z1652 96),(R (R Z6778 u11 11) u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R (R Z7381 u11 11) u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3393⟩,⟨⟨(R u21 Z1044 21),Z5747,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1934,(R (R Z6919 u11 11) u75 75),Z1934,Z1934⟩,⟨(R (R Z2731 u85 85) u118 118),Z7523,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3656⟩⟩,⟨⟨⟨Z153,Z4900,Z153,Z153⟩,⟨(R u74 Z1353 74),(R (R Z6268 u11 11) u75 75),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2169 74),Z7092,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3018,Z7711,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z497 74),Z5236,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1531 32),Z6644,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,(R (R (R Z7315 u11 11) u75 75) u118 118),Z2330,Z2330⟩,⟨Z3234,Z7816,Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5562,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,Z6807,Z1749,Z1749⟩,⟨(R u112 Z2473 112),Z7407,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3462⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5833,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1990,Z6948,Z1990,Z1990⟩,⟨(R (R Z2810 u51 51) u53 53),Z7542,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3708⟩⟩,⟨⟨⟨Z247,Z5059,Z247,Z247⟩,⟨(R Z1409 u75 75),Z6348,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨(R Z2214 u11 11),Z7126,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3052,Z7738,Z3052,Z3052⟩⟩,⟨⟨Z619,Z5287,Z619,Z619⟩,⟨(R u32 Z1574 32),Z6712,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,(R (R Z7344 u11 11) u75 75),Z2346,Z2346⟩,Z3264⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5649,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1844 u52 52),Z6841,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2515 113),(R Z7456 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3522⟩,⟨⟨(R Z1198 u85 85),Z5872,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2019,(R Z6987 u118 118),Z2019,Z2019⟩,⟨Z2836,Z7564,Z2836,Z2836⟩,Z3823⟩⟩,⟨⟨⟨Z300,Z5104,Z300,Z300⟩,⟨(R u96 Z1446 96),Z6444,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),(R Z7147 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7761 u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5429,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),(R Z6743 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R (R Z7362 u11 11) u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3325⟩,⟨⟨Z991,Z5707,Z991,Z991⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6875 u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2616 113),Z7493,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3615⟩,⟨⟨(R u96 Z1244 96),Z6088,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z7020,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2928 113),(R Z7600 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1333 u10 10),(R (R Z6238 u11 11) u75 75),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7075,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2985,Z7697,Z2985,Z2985⟩⟩,⟨⟨Z380,Z5185,Z380,Z380⟩,⟨Z1511,Z6592,Z1511,Z1511⟩,⟨Z2308,(R (R Z7300 u11 11) u75 75),Z2308,Z2308⟩,⟨Z3176,Z7794,Z3176,Z3176⟩⟩,⟨⟨Z764,Z5508,Z764,Z764⟩,⟨(R u96 Z1656 96),(R Z6788 u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7391 u11 11) u75 75) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3399⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5785,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1954,(R (R Z6925 u11 11) u75 75),Z1954,Z1954⟩,⟨Z2748,Z7528,Z2748,Z2748⟩,Z3666⟩⟩,⟨⟨⟨Z158,Z4916,Z158,Z158⟩,⟨Z1371,(R (R Z6280 u11 11) u75 75),Z1371,Z1371⟩,⟨Z2176,Z7098,Z2176,Z2176⟩,⟨Z3029,Z7717,Z3029,Z3029⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5258,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1535 32),(R Z6678 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,(R (R Z7319 u11 11) u75 75),Z2334,Z2334⟩,⟨Z3249,(R Z7826 u118 118),Z3249,Z3249⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5574,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z6813 u118 118),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2477 112),Z7414,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3495⟩,⟨⟨Z1148,Z5855,Z1148,Z1148⟩,⟨Z2001,Z6952,Z2001,Z2001⟩,⟨Z2816,(R Z7547 u118 118),Z2816,Z2816⟩,Z3724⟩⟩,⟨⟨⟨Z267,Z5063,Z267,Z267⟩,⟨(R u32 Z1414 32),(R Z6384 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2223,Z7130,Z2223,Z2223⟩,⟨(R Z3077 u52 52),(R Z7743 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z630,Z5304,Z630,Z630⟩,⟨(R u32 Z1579 32),Z6717,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),(R (R Z7349 u11 11) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z936,Z5679,Z936,Z936⟩,⟨Z1848,Z6846,Z1848,Z1848⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7470,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3557⟩,⟨⟨(R u32 Z1210 32),Z5960,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2025,Z6994,Z2025,Z2025⟩,⟨Z2840,Z7579,Z2840,Z2840⟩,Z3827⟩⟩,⟨⟨⟨Z320,Z5133,Z320,Z320⟩,⟨(R u96 Z1456 96),(R Z6516 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2255 48),Z7154,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3139,Z7767,Z3139,Z3139⟩⟩,⟨⟨(R Z694 u10 10),Z5459,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1629 32),(R (R Z6764 u11 11) u75 75),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R (R Z7367 u11 11) u75 75),Z2401,Z2401⟩,Z3331⟩,⟨⟨Z1016,Z5727,Z1016,Z1016⟩,⟨Z1900,Z6883,Z1900,Z1900⟩,⟨(R u116 Z2671 116),Z7498,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3619⟩,⟨⟨Z1255,(R (R Z6108 u11 11) u75 75),Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z7032,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2936 113),Z7608,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4763,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨(R u74 Z1339 74),(R (R Z6250 u11 11) u75 75),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2136,Z7082,Z2136,Z2136⟩,⟨(R Z2994 u114 114),Z7702,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z392,Z5197,Z392,Z392⟩,⟨(R Z1516 u85 85),Z6602,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2313,(R (R Z7305 u11 11) u75 75),Z2313,Z2313⟩,⟨Z3191,Z7800,Z3191,Z3191⟩⟩,⟨⟨(R Z771 u75 75),Z5536,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1723,Z6797,Z1723,Z1723⟩,⟨Z2453,(R (R Z7395 u11 11) u75 75),Z2453,Z2453⟩,Z3437⟩,⟨⟨(R u21 Z1101 21),Z5809,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1963,(R (R Z6930 u11 11) u75 75),Z1963,Z1963⟩,⟨(R u50 Z2752 50),Z7532,(R u50 Z2752 50),(R u50 Z2752 50)⟩,Z3675⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4968,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1390,(R (R Z6288 u11 11) u75 75),Z1390,Z1390⟩,⟨(R u74 Z2180 74),Z7104,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3037,(R Z7726 u118 118),Z3037,Z3037⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5262,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1548 96),(R Z6688 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R (R Z7324 u11 11) u75 75),Z2338,Z2338⟩,⟨Z3254,Z7831,Z3254,Z3254⟩⟩,⟨⟨(R u50 Z896 50),Z5582,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6832,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z7437,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3503⟩,⟨⟨(R u21 Z1164 21),Z5859,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2007,Z6957,Z2007,Z2007⟩,⟨Z2822,Z7551,Z2822,Z2822⟩,Z3759⟩⟩,⟨⟨⟨Z288,Z5067,Z288,Z288⟩,⟨(R u32 Z1425 32),Z6398,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2232,Z7135,Z2232,Z2232⟩,⟨(R u116 Z3087 116),Z7747,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R Z640 u5 5),Z5318,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u96 Z1599 96),Z6728,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),(R (R Z7353 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5692,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1856 116),Z6852,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7481 u118 118),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3564⟩,⟨⟨(R u32 Z1219 32),Z6020,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2029,Z7002,Z2029,Z2029⟩,⟨(R Z2866 u52 52),Z7588,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3831⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5141,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u21 Z1477 21),Z6532,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2269 112),(R Z7164 u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3151,Z7772,Z3151,Z3151⟩⟩,⟨⟨(R u74 Z703 74),Z5476,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1644 96),(R (R Z6769 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7372 u11 11) u75 75) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3339⟩,⟨⟨(R u116 Z1024 116),Z5733,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6891,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7514,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,Z3642⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z6136,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2074 112),(R (R Z7057 u11 11) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,(R Z7624 u118 118),Z2946,Z2946⟩,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4807,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u74 Z1347 74),(R (R Z6260 u11 11) u75 75),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2165,Z7087,Z2165,Z2165⟩,⟨Z2999,(R Z7707 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z405,Z5216,Z405,Z405⟩,⟨(R u32 Z1521 32),Z6620,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,(R (R Z7310 u11 11) u75 75),Z2326,Z2326⟩,⟨Z3211,(R Z7811 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z775 u75 75),Z5540,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u50 Z1729 50),Z6802,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2466 48),Z7402,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3452⟩,⟨⟨Z1133,Z5825,Z1133,Z1133⟩,⟨(R Z1976 u118 118),Z6937,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2795,Z7537,Z2795,Z2795⟩,Z3701⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5053,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1401,Z6316,Z1401,Z1401⟩,⟨Z2191,Z7121,Z2191,Z2191⟩,⟨Z3048,Z7733,Z3048,Z3048⟩⟩,⟨⟨(R Z591 u10 10),Z5266,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1558 96),Z6700,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,(R (R Z7329 u11 11) u75 75),Z2342,Z2342⟩,⟨Z3258,(R Z7846 u118 118),Z3258,Z3258⟩⟩,⟨⟨(R u50 Z902 50),Z5597,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u67 Z1809 67),Z6837,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2485 112),(R Z7448 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3512⟩,⟨⟨Z1194,Z5865,Z1194,Z1194⟩,⟨Z2015,(R Z6966 u118 118),Z2015,Z2015⟩,⟨Z2831,(R Z7560 u118 118),Z2831,Z2831⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5071,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),(R Z6432 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2239 u75 75),(R Z7140 u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3108,Z7752,Z3108,Z3108⟩⟩,⟨⟨Z660,Z5417,Z660,Z660⟩,⟨(R u96 Z1603 96),Z6737,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R (R Z7358 u11 11) u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3321⟩,⟨⟨(R u67 Z970 67),Z5703,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u116 Z1860 116),Z6859,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2612 113),Z7486,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3591⟩,⟨⟨(R u96 Z1236 96),Z6052,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z7008,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2890 u118 118),Z7593,(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z3857⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5145,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u21 Z1486 21),Z6560,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u112 Z2279 112),Z7170,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3155,Z7779,Z3155,Z3155⟩⟩,⟨⟨(R u74 Z715 74),Z5495,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1648 96),(R (R (R Z6774 u11 11) u75 75) u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),(R (R Z7376 u11 11) u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3378⟩,⟨⟨Z1029,Z5743,Z1029,Z1029⟩,⟨Z1924,Z6897,Z1924,Z1924⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7519,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3649⟩,⟨⟨Z1293,Z6154,Z1293,Z1293⟩,⟨Z2096,(R (R (R Z7063 u11 11) u75 75) u118 118),Z2096,Z2096⟩,⟨(R u50 Z2960 50),Z7688,(R u50 Z2960 50),(R u50 Z2960 50)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3883,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1306 u73 73) u81 81),Z6166,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2110,Z7068,Z2110,Z2110⟩,⟨Z2978,Z7694,Z2978,Z2978⟩⟩,⟨⟨Z377,Z5173,Z377,Z377⟩,⟨Z1504,(R Z6584 u118 118),Z1504,Z1504⟩,⟨(R u112 Z2287 112),(R (R Z7297 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3167,(R Z7789 u118 118),Z3167,Z3167⟩⟩,⟨⟨Z740,Z5501,Z740,Z740⟩,⟨(R u96 Z1653 96),Z6779,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7388 u11 11) u75 75) u118 118),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3394⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5748,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1946,(R (R Z6921 u11 11) u75 75),Z1946,Z1946⟩,⟨(R u50 Z2745 50),Z7524,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z3661⟩⟩,⟨⟨⟨Z154,Z4903,Z154,Z154⟩,⟨Z1355,(R (R (R Z6274 u11 11) u75 75) u118 118),Z1355,Z1355⟩,⟨Z2170,Z7093,Z2170,Z2170⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7713 u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z498 74),Z5242,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1532 32),Z6648,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,(R (R Z7316 u11 11) u75 75),Z2331,Z2331⟩,⟨Z3235,(R Z7823 u118 118),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5563,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6808,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2474 112),Z7408,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3463⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5836,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1992,Z6949,Z1992,Z1992⟩,⟨(R Z2812 u51 51),Z7543,(R Z2812 u51 51),(R Z2812 u51 51)⟩,Z3712⟩⟩,⟨⟨⟨Z261,Z5060,Z261,Z261⟩,⟨(R Z1410 u75 75),Z6352,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2215 u11 11),Z7127,(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨Z3055,Z7739,Z3055,Z3055⟩⟩,⟨⟨Z621,Z5293,Z621,Z621⟩,⟨(R u32 Z1575 32),Z6713,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,(R (R Z7345 u11 11) u75 75),Z2347,Z2347⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5658,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1845,(R Z6843 u118 118),Z1845,Z1845⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z7458,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,Z3524⟩,⟨⟨Z1199,Z5883,Z1199,Z1199⟩,⟨Z2020,Z6988,Z2020,Z2020⟩,⟨Z2837,Z7565,Z2837,Z2837⟩,Z3824⟩⟩,⟨⟨⟨Z308,Z5110,Z308,Z308⟩,⟨(R u96 Z1450 96),Z6446,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z7149,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7762 u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5430,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1608 96),Z6744,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R (R Z7363 u11 11) u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3326⟩,⟨⟨Z992,Z5712,Z992,Z992⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6876 u118 118),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2660 116),Z7494,(R u116 Z2660 116),(R u116 Z2660 116)⟩,Z3616⟩,⟨⟨(R u96 Z1245 96),Z6096,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),(R Z7028 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2930 113),Z7601,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1335,(R (R Z6239 u11 11) u75 75),Z1335,Z1335⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7077 u118 118),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2988,Z7698,Z2988,Z2988⟩⟩,⟨⟨Z382,Z5186,Z382,Z382⟩,⟨(R Z1513 u85 85),Z6596,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2310,(R (R (R Z7302 u11 11) u75 75) u118 118),Z2310,Z2310⟩,⟨Z3181,Z7795,Z3181,Z3181⟩⟩,⟨⟨Z765,Z5524,Z765,Z765⟩,⟨(R u96 Z1657 96),Z6793,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R (R Z7392 u11 11) u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3433⟩,⟨⟨Z1095,Z5788,Z1095,Z1095⟩,⟨Z1955,(R (R (R Z6927 u11 11) u75 75) u118 118),Z1955,Z1955⟩,⟨Z2749,Z7529,Z2749,Z2749⟩,Z3668⟩⟩,⟨⟨⟨Z159,Z4926,Z159,Z159⟩,⟨Z1375,(R (R Z6282 u11 11) u75 75),Z1375,Z1375⟩,⟨(R u74 Z2177 74),Z7099,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3031,(R Z7723 u118 118),Z3031,Z3031⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5259,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1544,(R Z6680 u118 118),Z1544,Z1544⟩,⟨Z2335,(R (R Z7321 u11 11) u75 75),Z2335,Z2335⟩,⟨Z3250,Z7827,Z3250,Z3250⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5576,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z6829,Z1765,Z1765⟩,⟨(R u112 Z2478 112),(R Z7418 u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3498⟩,⟨⟨(R u21 Z1151 21),Z5856,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2002,(R Z6954 u118 118),Z2002,Z2002⟩,⟨Z2817,Z7548,Z2817,Z2817⟩,Z3741⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5064,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u32 Z1418 32),Z6388,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2226,(R Z7132 u118 118),Z2226,Z2226⟩,⟨(R Z3078 u52 52),Z7744,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z631,Z5305,Z631,Z631⟩,⟨(R u32 Z1580 32),Z6720,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R (R Z7350 u11 11) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5681,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 Z1850 116),Z6848,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7471,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3559⟩,⟨⟨(R u32 Z1215 32),(R (R Z5966 u11 11) u75 75),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2026,Z6998,Z2026,Z2026⟩,⟨(R Z2862 u52 52),(R Z7583 u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5137,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1457 96),Z6520,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2259 48),Z7155,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3140,Z7768,Z3140,Z3140⟩⟩,⟨⟨Z695,Z5460,Z695,Z695⟩,⟨(R u32 Z1636 32),(R (R Z6765 u11 11) u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),(R (R Z7368 u11 11) u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3333⟩,⟨⟨Z1017,Z5728,Z1017,Z1017⟩,⟨Z1905,Z6886,Z1905,Z1905⟩,⟨(R u116 Z2672 116),Z7500,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3620⟩,⟨⟨Z1266,Z6118,Z1266,Z1266⟩,⟨(R u112 Z2070 112),Z7034,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2937 113),Z7609,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4773,(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u74 Z1341 74),(R (R Z6252 u11 11) u75 75),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2144,Z7084,Z2144,Z2144⟩,⟨(R Z2996 u114 114),Z7703,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z401,Z5203,Z401,Z401⟩,⟨(R Z1517 u85 85),(R Z6612 u118 118),(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2314,(R (R Z7306 u11 11) u75 75),Z2314,Z2314⟩,⟨(R Z3206 u118 118),Z7801,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z772 u75 75),Z5537,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u50 Z1724 50),Z6798,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2457 48),(R (R Z7396 u11 11) u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩,⟨⟨(R u21 Z1102 21),Z5813,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1968,Z6932,Z1968,Z1968⟩,⟨(R u50 Z2753 50),(R Z7534 u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩,Z3680⟩⟩,⟨⟨⟨(R u67 Z174 67),Z5001,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1395,(R (R Z6290 u11 11) u75 75),Z1395,Z1395⟩,⟨(R u74 Z2182 74),Z7118,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3042,Z7728,Z3042,Z3042⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z5263,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u96 Z1549 96),Z6692,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,(R (R Z7325 u11 11) u75 75),Z2339,Z2339⟩,⟨Z3255,(R Z7843 u118 118),Z3255,Z3255⟩⟩,⟨⟨(R u50 Z898 50),Z5584,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1796,(R Z6834 u118 118),Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z7439 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3505⟩,⟨⟨Z1167,Z5860,Z1167,Z1167⟩,⟨Z2009,Z6958,Z2009,Z2009⟩,⟨Z2823,(R Z7557 u118 118),Z2823,Z2823⟩,Z3760⟩⟩,⟨⟨⟨Z289,Z5068,Z289,Z289⟩,⟨(R u32 Z1426 32),Z6400,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2236,Z7136,Z2236,Z2236⟩,⟨(R u116 Z3092 116),(R Z7749 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z643 u5 5),Z5362,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u96 Z1600 96),Z6729,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),(R (R Z7354 u11 11) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3318⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5694,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1857,Z6853,Z1857,Z1857⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7482 u118 118),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3566⟩,⟨⟨(R u32 Z1221 32),Z6026,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),(R Z7004 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2872 116),Z7589,(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3832⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5142,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u21 Z1483 21),Z6540,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2273 112),(R Z7165 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3152,Z7773,Z3152,Z3152⟩⟩,⟨⟨(R u74 Z704 74),Z5480,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1645 96),(R (R Z6770 u11 11) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),(R (R Z7373 u11 11) u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3352⟩,⟨⟨(R u116 Z1025 116),Z5738,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6892,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7515,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,Z3644⟩,⟨⟨Z1281,Z6142,Z1281,Z1281⟩,⟨(R u112 Z2076 112),(R (R Z7058 u11 11) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2957 50),(R Z7625 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z3872⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z4848,(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨(R u74 Z1349 74),(R (R Z6262 u11 11) u75 75),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2166 74),Z7088,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3005,Z7708,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z423 1),Z5217,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1522 32),Z6628,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R (R Z7311 u11 11) u75 75),Z2327,Z2327⟩,⟨Z3222,Z7812,Z3222,Z3222⟩⟩,⟨⟨Z777,Z5541,Z777,Z777⟩,⟨(R u50 Z1731 50),Z6803,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨(R u48 Z2467 48),Z7403,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3454⟩,⟨⟨Z1138,Z5827,Z1138,Z1138⟩,⟨Z1977,Z6939,Z1977,Z1977⟩,⟨Z2796,Z7538,Z2796,Z2796⟩,Z3703⟩⟩,⟨⟨⟨Z186,Z5056,Z186,Z186⟩,⟨Z1404,Z6324,Z1404,Z1404⟩,⟨Z2200,(R Z7123 u118 118),Z2200,Z2200⟩,⟨Z3049,Z7734,Z3049,Z3049⟩⟩,⟨⟨(R u74 Z606 74),Z5267,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1559 96),Z6704,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,(R (R Z7330 u11 11) u75 75),Z2343,Z2343⟩,⟨Z3260,(R Z7847 u118 118),Z3260,Z3260⟩⟩,⟨⟨(R u50 Z903 50),Z5603,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1812 u97 97),Z6838,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2487 112),Z7449,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3514⟩,⟨⟨(R Z1195 u85 85),Z5869,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2016,Z6982,Z2016,Z2016⟩,⟨Z2833,Z7561,Z2833,Z2833⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5072,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1440 96),Z6434,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u75 75),Z7142,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3109,Z7753,Z3109,Z3109⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5422,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1604 96),Z6738,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R (R Z7359 u11 11) u75 75),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3322⟩,⟨⟨(R u67 Z979 67),Z5704,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1866,Z6860,Z1866,Z1866⟩,⟨(R u113 Z2613 113),Z7487,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3602⟩,⟨⟨(R u96 Z1238 96),Z6062,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z7012,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),Z7596,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3858⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5146,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1489,Z6561,Z1489,Z1489⟩,⟨(R u112 Z2280 112),Z7171,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3156,Z7780,Z3156,Z3156⟩⟩,⟨⟨Z721,Z5496,Z721,Z721⟩,⟨(R u96 Z1649 96),(R (R Z6775 u11 11) u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z7378 u11 11) u75 75) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3384⟩,⟨⟨(R u116 Z1030 116),Z5744,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1930,Z6898,Z1930,Z1930⟩,⟨(R u113 Z2718 113),Z7520,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3651⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6156,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7064 u11 11) u75 75),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2962,Z7689,Z2962,Z2962⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R Z6234 u11 11) u75 75),Z1307,Z1307⟩,⟨Z2115,Z7072,Z2115,Z2115⟩,⟨Z2979,Z7695,Z2979,Z2979⟩⟩,⟨⟨Z378,Z5183,Z378,Z378⟩,⟨Z1505,Z6586,Z1505,Z1505⟩,⟨Z2295,(R (R Z7298 u11 11) u75 75),Z2295,Z2295⟩,⟨Z3168,(R Z7790 u118 118),Z3168,Z3168⟩⟩,⟨⟨(R Z747 u11 11),Z5502,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1654 96),Z6785,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z7389 u11 11) u75 75) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3395⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5750,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1950,(R (R Z6922 u11 11) u75 75),Z1950,Z1950⟩,⟨(R u50 Z2746 50),(R Z7526 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3663⟩⟩,⟨⟨⟨Z155,Z4904,Z155,Z155⟩,⟨Z1360,(R (R (R Z6276 u11 11) u75 75) u118 118),Z1360,Z1360⟩,⟨(R u74 Z2171 74),Z7094,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7714,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z501 74),Z5253,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1533 32),Z6652,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R (R Z7317 u11 11) u75 75),Z2332,Z2332⟩,⟨Z3236,(R Z7824 u118 118),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5564,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6809,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2475 112),Z7409,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3465⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5837,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1993,Z6950,Z1993,Z1993⟩,⟨(R (R Z2813 u51 51) u53 53),Z7544,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3716⟩⟩,⟨⟨⟨Z262,Z5061,Z262,Z262⟩,⟨(R Z1411 u75 75),Z6360,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2217,Z7128,Z2217,Z2217⟩,⟨Z3056,Z7740,Z3056,Z3056⟩⟩,⟨⟨Z622,Z5298,Z622,Z622⟩,⟨(R u32 Z1576 32),(R (R Z6715 u11 11) u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),(R (R Z7346 u11 11) u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5661,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1846,Z6844,Z1846,Z1846⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7460,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3525⟩,⟨⟨(R Z1200 u85 85),(R Z5934 u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2021,Z6991,Z2021,Z2021⟩,⟨Z2838,Z7566,Z2838,Z2838⟩,Z3825⟩⟩,⟨⟨⟨Z309,Z5122,Z309,Z309⟩,⟨(R u96 Z1451 96),Z6448,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z7150,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7764,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z671,Z5448,Z671,Z671⟩,⟨Z1624,Z6745,Z1624,Z1624⟩,⟨(R u112 Z2388 112),(R (R (R Z7365 u11 11) u75 75) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3327⟩,⟨⟨(R Z1014 u52 52),Z5721,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6877 u118 118),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2662 116),(R Z7496 u118 118),(R u116 Z2662 116),(R u116 Z2662 116)⟩,Z3617⟩,⟨⟨(R u96 Z1247 96),Z6100,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R Z7029 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2933 113),Z7602,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4751,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u74 Z1336 74),(R (R Z6242 u11 11) u75 75),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7078,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2991,(R Z7700 u118 118),Z2991,Z2991⟩⟩,⟨⟨Z383,Z5189,Z383,Z383⟩,⟨(R Z1514 u85 85),Z6598,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2311,(R (R Z7303 u11 11) u75 75),Z2311,Z2311⟩,⟨Z3182,(R Z7798 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z766,Z5526,Z766,Z766⟩,⟨(R u96 Z1658 96),Z6795,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R Z7393 u11 11) u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3434⟩,⟨⟨(R u21 Z1099 21),Z5801,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1957,(R (R Z6928 u11 11) u75 75),Z1957,Z1957⟩,⟨Z2750,Z7530,Z2750,Z2750⟩,Z3670⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4932,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1383 u11 11),(R (R Z6284 u11 11) u75 75),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u74 Z2178 74),(R Z7102 u118 118),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3032,(R Z7724 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5260,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),(R Z6684 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2336,(R (R Z7322 u11 11) u75 75),Z2336,Z2336⟩,⟨Z3251,Z7828,Z3251,Z3251⟩⟩,⟨⟨Z883,Z5579,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6830,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z7434,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3500⟩,⟨⟨(R u21 Z1160 21),Z5857,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2004,Z6955,Z2004,Z2004⟩,⟨Z2818,Z7549,Z2818,Z2818⟩,Z3756⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5065,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u32 Z1419 32),Z6392,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,Z7133,Z2227,Z2227⟩,⟨(R u116 Z3080 116),Z7745,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z634,Z5306,Z634,Z634⟩,⟨(R u32 Z1581 32),Z6721,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),(R (R Z7351 u11 11) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5684,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u116 Z1852 116),Z6849,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7472,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3560⟩,⟨⟨(R u32 Z1216 32),(R (R Z5968 u11 11) u75 75),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,Z6999,Z2027,Z2027⟩,⟨Z2864,Z7585,Z2864,Z2864⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5139,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1458 96),Z6524,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2260 48),Z7156,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,Z7769,Z3141,Z3141⟩⟩,⟨⟨(R Z697 u10 10),Z5462,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1642 32),(R (R Z6766 u11 11) u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),(R (R Z7369 u11 11) u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3335⟩,⟨⟨(R u116 Z1019 116),Z5730,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1911,Z6887,Z1911,Z1911⟩,⟨(R u116 Z2673 116),Z7512,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3632⟩,⟨⟨(R (R Z1278 u17 17) u57 57),Z6120,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R (R Z7054 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2939 113),(R Z7613 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4779,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1342,(R (R Z6254 u11 11) u75 75),Z1342,Z1342⟩,⟨(R Z2162 u10 10),Z7085,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2997 u114 114),Z7704,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z403,Z5208,Z403,Z403⟩,⟨(R Z1518 u85 85),Z6614,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2315,(R (R Z7307 u11 11) u75 75),Z2315,Z2315⟩,⟨(R Z3208 u118 118),(R Z7808 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z773 u75 75),Z5538,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u50 Z1726 50),Z6799,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2458 48),Z7400,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3446⟩,⟨⟨(R u21 Z1105 21),Z5815,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R Z1971 u118 118),Z6935,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2754,Z7535,Z2754,Z2754⟩,Z3688⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5007,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1397,(R (R Z6292 u11 11) u75 75),Z1397,Z1397⟩,⟨Z2183,Z7119,Z2183,Z2183⟩,⟨Z3046,Z7729,Z3046,Z3046⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z5264,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1556 96),Z6696,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,(R (R (R Z7327 u11 11) u75 75) u118 118),Z2340,Z2340⟩,⟨Z3256,(R Z7844 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R u50 Z899 50),Z5585,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u67 Z1798 67),Z6835,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2483 112),Z7444,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3506⟩,⟨⟨Z1181,Z5862,Z1181,Z1181⟩,⟨Z2010,Z6961,Z2010,Z2010⟩,⟨Z2828,(R Z7558 u118 118),Z2828,Z2828⟩,Z3761⟩⟩,⟨⟨⟨Z293,Z5069,Z293,Z293⟩,⟨(R u32 Z1430 32),Z6412,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u75 75),Z7137,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3101,Z7750,Z3101,Z3101⟩⟩,⟨⟨(R Z644 u5 5),Z5368,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u96 Z1601 96),(R (R Z6732 u11 11) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R (R Z7355 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3319⟩,⟨⟨Z967,Z5696,Z967,Z967⟩,⟨(R u116 Z1858 116),Z6855,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7483,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3572⟩,⟨⟨(R u96 Z1229 96),(R (R Z6038 u11 11) u75 75),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z7005,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z2873 116),Z7590,(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5143,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u21 Z1484 21),(R Z6552 u118 118),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2274 112),Z7167,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3153,Z7775,Z3153,Z3153⟩⟩,⟨⟨Z706,Z5484,Z706,Z706⟩,⟨(R u96 Z1646 96),(R (R Z6771 u11 11) u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R (R Z7374 u11 11) u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3372⟩,⟨⟨Z1027,Z5741,Z1027,Z1027⟩,⟨(R (R Z1922 u69 69) u97 97),Z6894,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7517 u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,Z3645⟩,⟨⟨Z1284,(R Z6150 u118 118),Z1284,Z1284⟩,⟨Z2083,(R (R Z7059 u11 11) u75 75),Z2083,Z2083⟩,⟨Z2958,(R Z7626 u118 118),Z2958,Z2958⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨Z141,Z4854,Z141,Z141⟩,⟨(R u74 Z1350 74),(R (R Z6264 u11 11) u75 75),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2167,(R Z7090 u118 118),Z2167,Z2167⟩,⟨Z3006,Z7709,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z424 1),Z5224,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1523 32),(R Z6636 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,(R (R Z7312 u11 11) u75 75),Z2328,Z2328⟩,⟨Z3228,Z7813,Z3228,Z3228⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5553,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u50 Z1732 50),Z6804,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u48 Z2471 48),Z7404,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3456⟩,⟨⟨(R Z1142 u85 85),Z5830,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1981,(R Z6941 u118 118),Z1981,Z1981⟩,⟨Z2797,Z7539,Z2797,Z2797⟩,Z3704⟩⟩,⟨⟨⟨Z187,Z5057,Z187,Z187⟩,⟨(R Z1407 u75 75),(R Z6332 u118 118),(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2203,Z7124,Z2203,Z2203⟩,⟨Z3050,(R Z7736 u118 118),Z3050,Z3050⟩⟩,⟨⟨(R Z616 u75 75),Z5272,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1560 96),Z6708,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,(R (R Z7331 u11 11) u75 75),Z2344,Z2344⟩,⟨Z3261,(R Z7848 u118 118),Z3261,Z3261⟩⟩,⟨⟨(R Z904 u17 17),Z5607,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1818,Z6839,Z1818,Z1818⟩,⟨(R u113 Z2511 113),Z7452,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3519⟩,⟨⟨(R Z1196 u85 85),Z5870,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2017,Z6983,Z2017,Z2017⟩,⟨Z2834,Z7562,Z2834,Z2834⟩,Z3820⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5077,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1444 96),Z6436,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2241 u75 75),Z7144,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3115,(R Z7759 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5423,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1605 96),Z6739,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R (R Z7360 u11 11) u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3323⟩,⟨⟨(R Z984 u81 81),Z5705,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1871,Z6866,Z1871,Z1871⟩,⟨(R u113 Z2614 113),Z7491,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3613⟩,⟨⟨(R u96 Z1241 96),Z6064,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R Z7017 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),Z7597,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3859⟩⟩,⟨⟨⟨Z354,Z5147,Z354,Z354⟩,⟨Z1498,Z6564,Z1498,Z1498⟩,⟨(R u112 Z2281 112),(R (R Z7293 u11 11) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3157,Z7781,Z3157,Z3157⟩⟩,⟨⟨Z724,Z5497,Z724,Z724⟩,⟨(R u96 Z1650 96),(R (R Z6776 u11 11) u75 75),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R (R Z7379 u11 11) u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3385⟩,⟨⟨(R u116 Z1031 116),Z5745,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1931,Z6899,Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z7521,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3652⟩,⟨⟨(R Z1302 u81 81),Z6158,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z7065 u11 11) u75 75),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u50 Z2963 50),Z7690,(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29042 ok29042)
