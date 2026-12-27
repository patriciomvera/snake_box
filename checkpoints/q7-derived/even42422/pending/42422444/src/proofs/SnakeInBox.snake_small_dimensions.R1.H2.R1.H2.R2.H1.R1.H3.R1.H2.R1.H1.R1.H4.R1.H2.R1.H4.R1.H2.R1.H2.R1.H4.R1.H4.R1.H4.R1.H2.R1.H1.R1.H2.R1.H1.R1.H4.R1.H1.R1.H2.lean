import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s23300 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9297933718055750565916) (lf 90119) (lf 90119)) (node (lf 101717107859607) (lf 17248698450) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 134148204118052) (lf 8120901657) (lf 8120901657)) (lf 9298289549712696230074)) (node (node (lf 114361021759633) (lf 9372080983420424912926) (lf 114361021759633) (lf 114361021759633)) (node (lf 16980091037) (lf 1157560360539963508) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 137455329034356) (lf 6376087631) (lf 6376087631)) (lf 3408145)) (node (node (lf 10478020867438799962124) (lf 9372080998813587701818) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 14027399367) (lf 557068) (lf 14027399367) (lf 14027399367)) (lf 136355549610152) (lf 3162443)) (node (node (lf 129754989985965) (lf 141303619682316) (lf 129754989985965) (lf 129754989985965)) (node (lf 16174948557) (lf 97866601611286) (lf 16174948557) (lf 16174948557)) (lf 1675405039931916340) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 9150422815860589019164) (lf 40133852274697) (lf 40133852274697)) (node (lf 8120639543) (lf 1157536166854606898) (lf 8120639543) (lf 8120639543)) (node (lf 67626341195803) (lf 909818391576526886) (lf 67626341195803) (lf 67626341195803)) (lf 9445872513900345000124)) (node (node (lf 47832447000599) (lf 9297996777246626889772) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 1098956382188716040) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 7748542346939895201862) (lf 778333) (lf 778333)) (lf 3195163)) (node (node (lf 86441664369572614550765582) (lf 9298239994716249522262) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1679437) (lf 1062958370958917644) (lf 1679437) (lf 1679437)) (lf 139104127639725) (lf 3539285)) (node (node (lf 3288702993) (lf 17248206870) (lf 3288702993) (lf 3288702993)) (node (lf 1744981) (lf 9076707893861119770646) (lf 1744981) (lf 1744981)) (lf 9298276040562678857908) (lf 6420223621556246741008))) (node (node (node (lf 42334217805837) (lf 6862963501421172195358) (lf 42334217805837) (lf 42334217805837)) (node (lf 67624059232283) (lf 108862456578118) (lf 67624059232283) (lf 67624059232283)) (node (lf 122610245001371) (lf 13556596804) (lf 122610245001371) (lf 122610245001371)) (lf 1056889)) (node (node (lf 1253401) (lf 8855355985369596788782) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 901128) (lf 1548465) (lf 1548465)) (node (lf 2105565) (lf 9003074068540780544074) (lf 2105565) (lf 2105565)) (lf 3309861)) (node (node (lf 1319065) (lf 88520752545800) (lf 1319065) (lf 1319065)) (node (lf 129757137731789) (lf 9529753614) (lf 129757137731789) (lf 129757137731789)) (lf 7584211023) (lf 3285391)) (node (node (lf 102816619602099) (lf 108862456250404) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 134150754304026) (lf 47834326425623) (lf 47834326425623)) (lf 140204310192311) (lf 6862891440528599253016))) (node (node (node (lf 113811198828687) (lf 8855274911780210950174) (lf 113811198828687) (lf 113811198828687)) (node (lf 1126004372998078618) (lf 1157554860700041298) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 13556891722) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 50031738740763) (lf 9371900852629469298742) (lf 50031738740763) (lf 50031738740763)) (node (lf 47834058006599) (lf 134148204118024) (lf 47834058006599) (lf 47834058006599)) (lf 909383) (lf 3350935)) (node (node (lf 22542605918217) (lf 141303753916424) (lf 22542605918217) (lf 22542605918217)) (node (lf 122609439662223) (lf 909805195021025294) (lf 122609439662223) (lf 122609439662223)) (lf 16846332147) (lf 3506553)) (node (node (lf 16443154611) (lf 1157562554328760358) (lf 16443154611) (lf 16443154611)) (node (lf 122609976533143) (lf 901156) (lf 122609976533143) (lf 122609976533143)) (lf 68727731871803) (lf 6862900449926877265948)))) (node (node (node (node (lf 2617319431) (lf 8043564128240474112028) (lf 2617319431) (lf 2617319431)) (node (lf 135801968418983) (lf 1319022) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384921) (lf 111061815083046) (lf 14564384921) (lf 14564384921)) (lf 68727329366109)) (node (node (lf 1482905) (lf 6862972516317008347180) (lf 1482905) (lf 1482905)) (node (lf 8523341883) (lf 78066265194504) (lf 8523341883) (lf 8523341883)) (node (lf 8523604055) (lf 108859033698372) (lf 8523604055) (lf 8523604055)) (lf 3522833)) (node (node (lf 14832345243) (lf 9298140910026889052236) (lf 14832345243) (lf 14832345243)) (node (lf 50032947060747) (lf 15838576652) (lf 50032947060747) (lf 50032947060747)) (lf 137454793089226) (lf 3342667)) (node (node (lf 61026049777679) (lf 9529729038) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 115458787917846) (lf 1728595) (lf 1728595)) (lf 139104933028069) (lf 5829873768000938803216))) (node (node (node (lf 9740205152083120300038) (lf 8043699236229295472668) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8120639513) (lf 115459526115396) (lf 8120639513) (lf 8120639513)) (node (lf 67626072629275) (lf 1125991174495911974) (lf 67626072629275) (lf 67626072629275)) (lf 69827243729007)) (node (node (lf 10256632915856673923078) (lf 8855355984270085161004) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 516145) (lf 82470754238472) (lf 516145) (lf 516145)) (node (lf 729169) (lf 9224281872839343685702) (lf 729169) (lf 729169)) (lf 3375389)) (node (node (lf 122606218076303) (lf 9372026973210245202010) (lf 122606218076303) (lf 122606218076303)) (node (lf 42336231399437) (lf 1062964968028782604) (lf 42336231399437) (lf 42336231399437)) (lf 139104396091597) (lf 3490139)) (node (node (lf 11879702673) (lf 1098966829831716886) (lf 11879702673) (lf 11879702673)) (node (lf 12544308438262711230546) (lf 10335059994) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 69827109511223) (lf 7600833256674315042832))) (node (node (node (lf 1171471) (lf 6862972508620426952734) (lf 1171471) (lf 1171471)) (node (lf 103916399648923) (lf 1157560357452955718) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407790235) (lf 16375513156) (lf 138003407790235) (lf 138003407790235)) (lf 2105593)) (node (node (lf 10330573028833030774792) (lf 9298239972726016966702) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 111055641018376) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 1126010965705211978) (lf 1777825) (lf 1777825)) (lf 3391789)) (node (node (lf 1315079681447624741) (lf 270344) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 43435743043599) (lf 9002758783581515202574) (lf 43435743043599) (lf 43435743043599)) (lf 62129856700463) (lf 3457393)) (node (node (lf 102266796671155) (lf 141303619682340) (lf 102266796671155) (lf 102266796671155)) (node (lf 103367511432038939215052822) (lf 9224263834251578359834) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1144050661371592886) (lf 8043492068447412797464))) (node (node (node (lf 113261375897743) (lf 8043681222930297585694) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107771) (lf 1157560358258262098) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 129756465823826) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 10404369013426366930954) (lf 8043681238323460374586) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 47834057990151) (lf 945833992576417804) (lf 47834057990151) (lf 47834057990151)) (lf 581671) (lf 3506497)) (node (node (lf 12416524455) (lf 91270269943820) (lf 12416524455) (lf 12416524455)) (node (lf 5436465225) (lf 1125977980356034574) (lf 5436465225) (lf 5436465225)) (lf 16577880275) (lf 3244411)) (node (node (lf 1499191) (lf 557089) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 909824986230177828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1702429936633724986) (lf 7822131141761518780444)))) (node (node (node (node (lf 4764852231) (lf 9371765730346996776988) (lf 4764852231) (lf 4764852231)) (node (lf 135801968320663) (lf 16509747233) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564270233) (lf 134151559610406) (lf 14564270233) (lf 14564270233)) (lf 114852675792889672658288700)) (node (node (lf 1745053) (lf 9371765739143089799212) (lf 1745053) (lf 1745053)) (node (lf 8523341855) (lf 747675606019325960) (lf 8523341855) (lf 8523341855)) (node (lf 14967070927) (lf 1098989367538040900) (lf 14967070927) (lf 14967070927)) (lf 3293463)) (node (node (lf 17044242358287) (lf 9298276018015710412876) (lf 17044242358287) (lf 17044242358287)) (node (lf 120410416455883) (lf 16778215436) (lf 120410416455883) (lf 120410416455883)) (lf 62129722466349) (lf 3162451)) (node (node (lf 104465417232550) (lf 945844441963970574) (lf 104465417232550) (lf 104465417232550)) (node (lf 185823505580115) (lf 135249997512726) (lf 185823505580115) (lf 185823505580115)) (lf 139104664461525) (lf 7600761199080276983824))) (node (node (node (lf 5033271307) (lf 8855419025868775440412) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 141303753916484) (lf 16711622839) (lf 16711622839)) (node (lf 104576584816600607743361050) (lf 111062620389426) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 115457138711701987074490430)) (node (node (lf 118208171548823) (lf 8855419034664868462636) (lf 118208171548823) (lf 118208171548823)) (node (lf 1056825) (lf 11140382728) (lf 1056825) (lf 1056825)) (node (lf 106390194915959185433296928) (lf 9003074066341757288518) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490077)) (node (node (lf 8191210140627843072142) (lf 9372081028500401651824) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100344827939109294114947084) (lf 134148204118028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573) (lf 3440993)) (node (node (lf 11879653521) (lf 10335035418) (lf 11879653521) (lf 11879653521)) (node (lf 16443416787) (lf 91269800181786) (lf 16443416787) (lf 16443416787)) (lf 140204444672243) (lf 8043618164838932889616))) (node (node (node (lf 43433863553039) (lf 6863008537417445982238) (lf 43433863553039) (lf 43433863553039)) (node (lf 138001528610995) (lf 1157554860163170378) (lf 138001528610995) (lf 138001528610995)) (node (lf 9224371956933029609626) (lf 115462009143366) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227907)) (node (node (lf 17044376608779) (lf 8043618184630142189620) (lf 17044376608779) (lf 17044376608779)) (node (lf 9445588753034933305504) (lf 137447141310472) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925349) (lf 1108000964973805650) (lf 1925349) (lf 1925349)) (lf 3277107)) (node (node (lf 1368103) (lf 17247535112) (lf 1368103) (lf 1368103)) (node (lf 61029271330831) (lf 108861181181966) (lf 61029271330831) (lf 61029271330831)) (lf 1974385) (lf 3178869)) (node (node (lf 1482805) (lf 17248337958) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 891803990382395428) (lf 119311441649815) (lf 119311441649815)) (lf 113643749955258445950812216) (lf 8043618169236979400728))) (node (node (node (lf 44531361898505) (lf 8043735266125826129950) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107757) (lf 1157559260491448428) (lf 8389107757) (lf 8389107757)) (node (lf 14832853149) (lf 15838593132) (lf 14832853149) (lf 14832853149)) (lf 3178765)) (node (node (lf 102265185861787) (lf 8855364999165921312826) (lf 102265185861787) (lf 102265185861787)) (node (lf 117661570236615) (lf 10066509836) (lf 117661570236615) (lf 117661570236615)) (lf 16712081609) (lf 3195205)) (node (node (lf 33538124849165) (lf 97867339808780) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965257) (lf 8707809036785230168078) (lf 7583965257) (lf 7583965257)) (lf 16309182643) (lf 3375485)) (node (node (lf 65424633258023) (lf 13288874054) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 1098987168514752548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067163867) (lf 9150296715071022415900)))) (node (node (node (node (lf 13745036271623) (lf 7822257242551085383708) (lf 13745036271623) (lf 13745036271623)) (node (lf 9076653869361651826838) (lf 16778535034) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978075) (lf 891803993067012134) (lf 67626206978075) (lf 67626206978075)) (lf 139105067245789)) (node (node (lf 1237015) (lf 7896044227642150830124) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 909805195020582920) (lf 17114325179) (lf 17114325179)) (node (lf 17114587351) (lf 1108000964973576260) (lf 17114587351) (lf 17114587351)) (lf 3424537)) (node (node (lf 52228882915343) (lf 9372081009808703979598) (lf 52228882915343) (lf 52228882915343)) (node (lf 119860593524939) (lf 111055641018380) (lf 119860593524939) (lf 119860593524939)) (lf 1639378441399271468) (lf 3293523)) (node (node (lf 104465350049934) (lf 1107974028549603342) (lf 104465350049934) (lf 104465350049934)) (node (lf 119861130461395) (lf 7453376400973216923670) (lf 119861130461395) (lf 119861130461395)) (lf 9298276040563618513076) (lf 6862900443329807499280))) (node (node (node (lf 42334217674763) (lf 9372026939125384740892) (lf 42334217674763) (lf 42334217674763)) (node (lf 16711622825) (lf 909835985037639750) (lf 16711622825) (lf 16711622825)) (node (lf 121510733373595) (lf 134152364916786) (lf 121510733373595) (lf 121510733373595)) (lf 1153061708849987774)) (node (node (lf 117658348617879) (lf 9372026947921477763116) (lf 117658348617879) (lf 117658348617879)) (node (lf 1564849) (lf 13288128520) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 9076897071433748742214) (lf 2105567) (lf 2105567)) (lf 3178789)) (node (node (lf 270361) (lf 137449759055994) (lf 270361) (lf 270361)) (node (lf 120960239378634) (lf 82472901722126) (lf 120960239378634) (lf 120960239378634)) (lf 9298240007368015970476) (lf 3539297)) (node (node (lf 1378133375436881971) (lf 1157559254988521498) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 48934106587207) (lf 111061009776666) (lf 48934106587207) (lf 48934106587207)) (lf 140204444672183) (lf 9372026932528314974224))) (node (node (node (lf 81605370723237347941498886) (lf 7600896314765679738910) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1126004373065261234) (lf 1107996567665557578) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6241869901) (lf 135253218738246) (lf 6241869901) (lf 6241869901)) (lf 3326211)) (node (node (lf 50029725442059) (lf 9372080995515052818484) (lf 50029725442059) (lf 50029725442059)) (node (lf 178125984563269) (lf 111058056986632) (lf 178125984563269) (lf 178125984563269)) (node (lf 1941733) (lf 1126034055449444462) (lf 1941733) (lf 1941733)) (lf 3359031)) (node (node (lf 11678318759) (lf 10805428232) (lf 11678318759) (lf 11678318759)) (node (lf 114912858267791) (lf 9530359822) (lf 114912858267791) (lf 114912858267791)) (lf 16175177905) (lf 3252619)) (node (node (lf 11363716799950966136882) (lf 945847192018108454) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164807) (lf 13288128548) (lf 135804116164807) (lf 135804116164807)) (lf 9445854497302812229816) (lf 6346391615862070296604))) (node (node (node (lf 82209907429036952849055752) (lf 9298140884738121613342) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685107357) (lf 141303619682414) (lf 12685107357) (lf 12685107357)) (node (lf 16980353229) (lf 16375513198) (lf 16980353229) (lf 16980353229)) (lf 3162383)) (node (node (lf 119859250970779) (lf 9298140900131284402234) (lf 119859250970779) (lf 119859250970779)) (node (lf 1646665) (lf 11140382732) (lf 1646665) (lf 1646665)) (lf 136355549839560) (lf 3342661)) (node (node (lf 129754989985965) (lf 111061479538700) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027448521) (lf 693636813369327638) (lf 14027448521) (lf 14027448521)) (lf 68727597867061) (lf 3473789)) (node (node (lf 93696104730989123407855654) (lf 13557309514) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901717) (lf 111058056986660) (lf 8120901717) (lf 8120901717)) (lf 9372081034555501134042) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 17314168838) (lf 6862972507520915324956) (lf 17314168838) (lf 17314168838)) (node (lf 135802102669479) (lf 15839010924) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 97867675353126) (lf 14564384981) (lf 14564384981)) (lf 9372076526007534436538)) (node (node (lf 1286297) (lf 8043618178033072422952) (lf 1286297) (lf 1286297)) (node (lf 4228341815) (lf 1157562559563251828) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 137455463252086) (lf 8523604059) (lf 8523604059)) (lf 3440913)) (node (node (lf 10478164998020239958042) (lf 9372026963314640552008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14564270279) (lf 13288128524) (lf 14564270279) (lf 14564270279)) (lf 16846266603) (lf 3244363)) (node (node (lf 1433647) (lf 141303753916428) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 10066886678) (lf 14027432081) (lf 14027432081)) (lf 1675407238955171892) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 9297996768450533867548) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 1157562555134066738) (lf 3825639449) (lf 3825639449)) (node (lf 67626072694859) (lf 9076707902657212792870) (lf 67626072694859) (lf 67626072694859)) (lf 9445872513899808129212)) (node (node (lf 30238650327047) (lf 9371783753541599313964) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325167) (lf 747680004065902600) (lf 17114325167) (lf 17114325167)) (node (lf 778329) (lf 909835983762571334) (lf 778329) (lf 778329)) (lf 3244315)) (node (node (lf 87421577519247) (lf 9372026971011221946454) (lf 87421577519247) (lf 87421577519247)) (node (lf 44535388921925) (lf 1098987168514752524) (lf 44535388921925) (lf 44535388921925)) (lf 130307900154029) (lf 3359063)) (node (node (lf 3288670225) (lf 1157533965952270358) (lf 3288670225) (lf 3288670225)) (node (lf 48933972369477) (lf 1098960780236013590) (lf 48933972369477) (lf 48933972369477)) (lf 2023543) (lf 8043537100045640073232))) (node (node (node (lf 9887797112474236461066) (lf 7527046288075924013086) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 67624193450035) (lf 1157559257941311558) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003407855819) (lf 14093533252) (lf 138003407855819) (lf 138003407855819)) (lf 1056881)) (node (node (lf 10330428900450345598984) (lf 9371864819434403758126) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548449) (lf 16375513096) (lf 1548449) (lf 1548449)) (node (lf 1810593) (lf 9224434997425697816650) (lf 1810593) (lf 1810593)) (lf 3326245)) (node (node (lf 1319057) (lf 141297310679048) (lf 1319057) (lf 1319057)) (node (lf 1695823) (lf 91268994875406) (lf 1695823) (lf 1695823)) (lf 7584210991) (lf 3375473)) (node (node (lf 133602945179827) (lf 141300800765988) (lf 133602945179827) (lf 133602945179827)) (node (lf 65426781003799) (lf 135250265948186) (lf 65426781003799) (lf 65426781003799)) (lf 1144050661371822294) (lf 7526974227183351070744))) (node (node (node (lf 95668115996815) (lf 9150422816960100646942) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124085) (lf 115459526344786) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 134153975529546) (lf 6241820701) (lf 6241820701)) (lf 3514795)) (node (node (lf 50031738707979) (lf 9372026953419035902006) (lf 50031738707979) (lf 50031738707979)) (node (lf 5302198343) (lf 9529573388) (lf 5302198343) (lf 5302198343)) (lf 909351) (lf 3408193)) (node (node (lf 31338833158153) (lf 137449758998536) (lf 31338833158153) (lf 31338833158153)) (node (lf 999913480378728646) (lf 945833992576860174) (lf 999913480378728646) (lf 999913480378728646)) (lf 16443662547) (lf 3539321)) (node (node (lf 16443187381) (lf 11945787425) (lf 16443187381) (lf 16443187381)) (node (lf 135804653068439) (lf 16375513124) (lf 135804653068439) (lf 135804653068439)) (lf 69827243499579) (lf 7379409283991684235292)))) (node (node (node (node (lf 4764803079) (lf 8043591149838238384156) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418967) (lf 2105454) (lf 135801968418967) (lf 135801968418967)) (node (lf 14564368585) (lf 115459861659686) (lf 14564368585) (lf 14564368585)) (lf 68727329366077)) (node (node (lf 1745049) (lf 7527055302971760164908) (lf 1745049) (lf 1745049)) (node (lf 4228309023) (lf 98312) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1107994367903711300) (lf 6376054815) (lf 6376054815)) (lf 3162391)) (node (node (lf 14832607389) (lf 9150666036628746534988) (lf 14832607389) (lf 14832607389)) (node (lf 1486230763086635018) (lf 901132) (lf 1486230763086635018) (lf 1486230763086635018)) (lf 1941613) (lf 3457357)) (node (node (lf 97318524477583) (lf 10805690382) (lf 97318524477583) (lf 97318524477583)) (node (lf 50033618231379) (lf 129752439291926) (lf 50033618231379) (lf 50033618231379)) (lf 139104933028053) (lf 6198808649475800924176))) (node (node (node (lf 9740205152083657228297) (lf 8043708243428550230044) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 12416639157) (lf 141301337702468) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608357357961290) (lf 9224471006431507546150) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 69826975227999)) (node (node (lf 10256777031044749778950) (lf 9150503889449974857772) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 499769) (lf 1098960780235292680) (lf 499769) (lf 499769)) (node (lf 1056857) (lf 945864780781600838) (lf 1056857) (lf 1056857)) (lf 3391773)) (node (node (lf 8191075032088930599054) (lf 9372081016405773746266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 59928551710733) (lf 115456103563276) (lf 59928551710733) (lf 59928551710733)) (lf 139104396091565) (lf 3318163)) (node (node (lf 16174686383) (lf 1157560354231730198) (lf 16174686383) (lf 16174686383)) (node (lf 12544308438262711230532) (lf 909811792090529818) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8121147479) (lf 7527055287578597376016))) (node (node (node (lf 17043571204103) (lf 8043564129339985739806) (lf 17043571204103) (lf 17043571204103)) (node (lf 138001394393267) (lf 1157562556476244038) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 16509747268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105585)) (node (node (lf 14563877015) (lf 9372026949020989390894) (lf 14563877015) (lf 14563877015)) (node (lf 1450145) (lf 115454224400392) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 9076897073632771997770) (lf 2105553) (lf 2105553)) (lf 3162419)) (node (node (lf 160531650773029) (lf 1318920) (lf 160531650773029) (lf 160531650773029)) (node (lf 52232104534031) (lf 9224119712466432475150) (lf 52232104534031) (lf 52232104534031)) (lf 8523735119) (lf 3482023)) (node (node (lf 133053122248883) (lf 141304022384676) (lf 133053122248883) (lf 133053122248883)) (node (lf 119311441748167) (lf 1107970178648227866) (lf 119311441748167) (lf 119311441748167)) (lf 1144050111280234678) (lf 6862963498122637312024))) (node (node (node (lf 9346855575561) (lf 7600977379558972555294) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074909) (lf 1126015366369067090) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 14093762642) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 10404369013426501148682) (lf 8043699252721969889338) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 5839052807) (lf 1062927584632881164) (lf 5839052807) (lf 5839052807)) (lf 16711983305) (lf 3522881)) (node (node (lf 101166882300070) (lf 270348) (lf 101166882300070) (lf 101166882300070)) (node (lf 5436465169) (lf 7748524301755060109326) (lf 5436465169) (lf 5436465169)) (lf 16577880243) (lf 3277179)) (node (node (lf 31339772796951) (lf 1318980) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571222) (lf 111055641018404) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 140204713140467) (lf 7895918118056491204636)))) (node (node (node (node (lf 2617434119) (lf 7379535384781250838556) (lf 2617434119) (lf 2617434119)) (node (lf 7010591510958326464662) (lf 16510099574) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711884953) (lf 135251071254566) (lf 16711884953) (lf 16711884953)) (lf 114852675792889672121417788)) (node (node (lf 14295670941) (lf 7379535393577343860780) (lf 14295670941) (lf 14295670941)) (node (lf 12819325111) (lf 9529573384) (lf 12819325111) (lf 12819325111)) (node (lf 17114587355) (lf 1107996566926999620) (lf 17114587355) (lf 17114587355)) (lf 3326231)) (node (node (lf 34636696870935) (lf 9372081008709192351820) (lf 34636696870935) (lf 34636696870935)) (node (lf 129206509478091) (lf 97863917256716) (lf 129206509478091) (lf 129206509478091)) (lf 68726792233005) (lf 3195219)) (node (node (lf 96768768655502) (lf 88520216395790) (lf 96768768655502) (lf 96768768655502)) (node (lf 185823505596499) (lf 137449020801046) (lf 185823505596499) (lf 185823505596499)) (lf 139104664461493) (lf 8043483056850111528976))) (node (node (node (lf 1812062219) (lf 9150566931048665137180) (lf 1812062219) (lf 1812062219)) (node (lf 12416622761) (lf 137449758998596) (lf 12416622761) (lf 12416622761)) (node (lf 121510733439179) (lf 115460666966066) (lf 121510733439179) (lf 121510733439179)) (lf 1153061709118619870)) (node (node (lf 118209782161559) (lf 9298140892434703007788) (lf 118209782161559) (lf 118209782161559)) (node (lf 1056817) (lf 1098969576328445960) (lf 1056817) (lf 1056817)) (node (lf 1827037) (lf 9224434995226674561094) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 1318945) (lf 9372081032898448162936) (lf 1318945) (lf 1318945)) (node (lf 130306155323595) (lf 135247849963532) (lf 130306155323595) (lf 130306155323595)) (lf 139104127393965) (lf 3473761)) (node (node (lf 16174686377) (lf 10805788698) (lf 16174686377) (lf 16174686377)) (node (lf 16443482325) (lf 97866870046746) (lf 16443482325) (lf 16443482325)) (lf 136905775538391) (lf 9371783738148436525072))) (node (node (node (lf 43433863667727) (lf 8043600158137004769310) (lf 43433863667727) (lf 43433863667727)) (node (lf 138001528610971) (lf 141300801060938) (lf 138001528610971) (lf 138001528610971)) (node (lf 9224362949183415074970) (lf 129755660517446) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3260675)) (node (node (lf 32437673631771) (lf 9298113875234985246772) (lf 32437673631771) (lf 32437673631771)) (node (lf 46734412161093) (lf 108859033698312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 1099008059236008044) (lf 1990885) (lf 1990885)) (lf 3309875)) (node (node (lf 25841275035655) (lf 108862456250376) (lf 25841275035655) (lf 25841275035655)) (node (lf 100948774286038799349235726) (lf 111060204470286) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 111225898279995991998988336) (lf 3277173)) (node (node (lf 31339638579237) (lf 141298384797734) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415255) (lf 1098969576328445988) (lf 135804250415255) (lf 135804250415255)) (lf 13872528070710259286072) (lf 9372026936926361485336))) (node (node (node (lf 44531361882121) (lf 8043744273325080887326) (lf 44531361882121) (lf 44531361882121)) (node (lf 8389107741) (lf 1157560360003092588) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 134156257230956) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 119857371906203) (lf 8043735281518988918842) (lf 119857371906203) (lf 119857371906203)) (node (lf 13826064583) (lf 10334978060) (lf 13826064583) (lf 13826064583)) (lf 16712081577) (lf 3227973)) (node (node (lf 59926403915789) (lf 10805084172) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 1062927584767868942) (lf 5436416017) (lf 5436416017)) (lf 9224480056519836713138) (lf 3391869)) (node (node (lf 65424633258007) (lf 13288611910) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401673) (lf 1107994367903711268) (lf 5973401673) (lf 5973401673)) (lf 139105067163835) (lf 9297870667660967264284)))) (node (node (node (node (lf 22541129293831) (lf 7896044218846057807900) (lf 22541129293831) (lf 22541129293831)) (node (lf 3825655861) (lf 16778272890) (lf 3825655861) (lf 3825655861)) (node (lf 52232909905995) (lf 9002902911963730853926) (lf 52232909905995) (lf 52232909905995)) (lf 139105067245757)) (node (node (lf 17044108140551) (lf 8043618180232095678508) (lf 17044108140551) (lf 17044108140551)) (node (lf 12819292335) (lf 945833992576417800) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 134148204118084) (lf 14967038111) (lf 14967038111)) (lf 3473689)) (node (node (lf 52231030431771) (lf 9298239993616737894484) (lf 52231030431771) (lf 52231030431771)) (node (lf 128656686547147) (lf 115454224400396) (lf 128656686547147) (lf 128656686547147)) (lf 132507057873101) (lf 3342675)) (node (node (lf 3288719377) (lf 1157516373765963798) (lf 3288719377) (lf 3288719377)) (node (lf 133055269994707) (lf 891795196973989910) (lf 133055269994707) (lf 133055269994707)) (lf 9298276040563618382004) (lf 7526983229984559317008))) (node (node (node (lf 24740957921293) (lf 9372080982320913285148) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 1157536168196784198) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 135251876560946) (lf 122610245066955) (lf 122610245066955)) (lf 2105473)) (node (node (lf 117659959230615) (lf 9298276000423524368428) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564833) (lf 13556596744) (lf 1564833) (lf 1564833)) (node (lf 1826977) (lf 9224471024023693590598) (lf 1826977) (lf 1826977)) (lf 3195173)) (node (node (lf 270353) (lf 10804625416) (lf 270353) (lf 270353)) (node (lf 129756332400842) (lf 675618013994729486) (lf 129756332400842) (lf 129756332400842)) (lf 9298226494919463764140) (lf 3244397)) (node (node (lf 168228903354419) (lf 294945) (lf 168228903354419) (lf 168228903354419)) (node (lf 48934106587159) (lf 115459056353306) (lf 48934106587159) (lf 48934106587159)) (lf 136905775308983) (lf 9372062961325334003728))) (node (node (node (lf 81605370723245044590043142) (lf 7822257243650597011486) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9224227824150620029082) (lf 1157560357721391178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389369947) (lf 137452242026566) (lf 8389369947) (lf 8389369947)) (lf 3350935)) (node (node (lf 50031738724379) (lf 8043618185729653817398) (lf 50031738724379) (lf 50031738724379)) (node (lf 178126521434181) (lf 1107996566926999560) (lf 178126521434181) (lf 178126521434181)) (node (lf 2007269) (lf 1126035154961088622) (lf 2007269) (lf 2007269)) (lf 3408183)) (node (node (lf 12215189671) (lf 134151224066056) (lf 12215189671) (lf 12215189671)) (node (lf 122609439695047) (lf 134149948997646) (lf 122609439695047) (lf 122609439695047)) (lf 16174948529) (lf 3408249)) (node (node (lf 12416622771) (lf 91270270533670) (lf 12416622771) (lf 12416622771)) (node (lf 118211661586583) (lf 13556596772) (lf 118211661586583) (lf 118211661586583)) (lf 2056315) (lf 6420178592157042720796))) (node (node (node (lf 114359947894926) (lf 9371927861033094037534) (lf 114359947894926) (lf 114359947894926)) (node (lf 16980091067) (lf 135250735710318) (lf 16980091067) (lf 16980091067)) (node (lf 14832738461) (lf 16509747310) (lf 14832738461) (lf 14832738461)) (lf 3211535)) (node (node (lf 1286173) (lf 9371927876426256826426) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 91266847391756) (lf 40136939708425) (lf 40136939708425)) (lf 136355549839528) (lf 3342663)) (node (node (lf 15839133869) (lf 115459526115340) (lf 15839133869) (lf 15839133869)) (node (lf 16174948559) (lf 9076491721079005593622) (lf 16174948559) (lf 16174948559)) (lf 66528305913909) (lf 3506557)) (node (node (lf 93696104730989123407757334) (lf 17248632906) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 1098989367538040868) (lf 5973385241) (lf 5973385241)) (lf 9372081034555501134010) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 1006706695) (lf 7527055294175667142684) (lf 1006706695) (lf 1006706695)) (node (lf 105015642841255) (lf 17248911468) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384969) (lf 11140628518) (lf 14564384969) (lf 14564384969)) (lf 2072701)) (node (node (lf 12147990681) (lf 9372026945722454507560) (lf 12147990681) (lf 12147990681)) (node (lf 4228341807) (lf 1126035157578367094) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 945853783786160178) (lf 6376087583) (lf 6376087583)) (lf 3457297)) (node (node (lf 10478164998020239958028) (lf 9372081006510169096264) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 118761216090310) (lf 13556596748) (lf 118761216090310) (lf 118761216090310)) (lf 15906726091) (lf 3260747)) (node (node (lf 61026184060943) (lf 747686058359308302) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399313) (lf 108861718052886) (lf 14027399313) (lf 14027399313)) (lf 139104664576213) (lf 3539327))) (node (node (node (lf 9740061028098951421958) (lf 9371783744745506291740) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8120639541) (lf 108862456250436) (lf 8120639541) (lf 8120639541)) (node (lf 50033349713947) (lf 9224281855247157641254) (lf 50033349713947) (lf 50033349713947)) (lf 9445872510601273245884)) (node (node (lf 47832447049751) (lf 7822338316140471222316) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 10066509832) (lf 516157) (lf 516157)) (node (lf 761945) (lf 9002920943954426413126) (lf 761945) (lf 761945)) (lf 3277083)) (node (node (lf 122606218076311) (lf 9372081014206750490710) (lf 122606218076311) (lf 122606218076311)) (node (lf 51132458688581) (lf 945866977925742604) (lf 51132458688581) (lf 51132458688581)) (lf 139104396091621) (lf 3359067)) (node (node (lf 7583703057) (lf 1157540563022135318) (lf 7583703057) (lf 7583703057)) (node (lf 51132995625029) (lf 1107967979624972310) (lf 51132995625029) (lf 51132995625029)) (lf 8523817079) (lf 6420241635954756255760))) (node (node (node (lf 9887797121270329483274) (lf 8043555122140730982430) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 67624193450011) (lf 1107994367903711265) (lf 67624193450011) (lf 67624193450011)) (node (lf 120410684874907) (lf 15838576708) (lf 120410684874907) (lf 120410684874907)) (lf 2105599)) (node (node (lf 10330573028833030774806) (lf 8855364992568851546158) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 2105533) (lf 16509747208) (lf 2105533) (lf 2105533)) (node (lf 1777873) (lf 1098989367538335818) (lf 1777873) (lf 1777873)) (lf 3424553)) (node (node (lf 29140078370853) (lf 10804822024) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028331806735) (lf 7748380186566983991310) (lf 61028331806735) (lf 61028331806735)) (lf 69826572574799) (lf 3408241)) (node (node (lf 133603213615283) (lf 17247879204) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426780905495) (lf 7453376403172240179226) (lf 65426780905495) (lf 65426780905495)) (lf 1144050661371822262) (lf 8043483061248158040088))) (node (node (node (lf 113260302041231) (lf 9297996769550045495326) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094124077) (lf 141301337931858) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 135253487173706) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 10404368998033204142090) (lf 9372062982216054931510) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 5839069255) (lf 78069889089548) (lf 5839069255) (lf 5839069255)) (lf 974919) (lf 3440961)) (node (node (lf 10920724719606218145800) (lf 88521021014028) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 999913480378728590) (lf 1062927584633323534) (lf 999913480378728590) (lf 999913480378728590)) (lf 16443662515) (lf 3187075)) (node (node (lf 16443220149) (lf 11946696754) (lf 16443220149) (lf 16443220149)) (node (lf 135804116066455) (lf 16509747236) (lf 135804116066455) (lf 135804116066455)) (lf 13946306041455445753914) (lf 7526983236581629083676)))) (node (node (node (node (lf 1543626759) (lf 6863008536317934354460) (lf 1543626759) (lf 1543626759)) (node (lf 105015642742935) (lf 16375513121) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 129753513033766) (lf 16711885013) (lf 16711885013)) (lf 114852675792889672658419804)) (node (node (lf 14295670937) (lf 6862999537914772619308) (lf 14295670937) (lf 14295670937)) (node (lf 8523341879) (lf 134148203315208) (lf 8523341879) (lf 8523341879)) (node (lf 8523603999) (lf 945866977925742660) (lf 8523603999) (lf 8523603999)) (lf 3211543)) (node (node (lf 990895282853224602) (lf 9298239989218691383372) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1486237360156401674) (lf 16375513100) (lf 1486237360156401674) (lf 1486237360156401674)) (lf 68727060930637) (lf 3490125)) (node (node (lf 105015105872015) (lf 17248141326) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 10067230742) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 139104933028021) (lf 6420169578360718196752))) (node (node (node (lf 1006739467) (lf 8043735265026314502172) (lf 1006739467) (lf 1006739467)) (node (lf 12416639145) (lf 141303082745924) (lf 12416639145) (lf 12416639145)) (node (lf 104575551798932480008470554) (lf 11945934898) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 115457138711704186634616894)) (node (node (lf 10256777044239291965446) (lf 9298077842039919706156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 499761) (lf 1107967979624251400) (lf 499761) (lf 499761)) (node (lf 729121) (lf 9076743949046417866822) (lf 729121) (lf 729121)) (lf 3440925)) (node (node (lf 8191210140627843104918) (lf 9298276037806919712880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535388872717) (lf 129749754937356) (lf 44535388872717) (lf 44535388872717)) (lf 132507057627309) (lf 3375457)) (node (node (lf 11879686313) (lf 1125988427595989014) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 945840589646364698) (lf 134705007206611) (lf 134705007206611)) (lf 66528440148023) (lf 9371729694952907980816))) (node (node (node (lf 25840603766799) (lf 6862999530218191224862) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001394393243) (lf 945866983227408458) (lf 138001394393243) (lf 138001394393243)) (node (lf 8191345281055680184474) (lf 16778215492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162371)) (node (node (lf 972878685320454294) (lf 9372080992216517935150) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105521) (lf 7382532104) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 9224471026222716846154) (lf 1712289) (lf 1712289)) (lf 3195187)) (node (node (lf 160532187643941) (lf 1056776) (lf 160532187643941) (lf 160532187643941)) (node (lf 61028197556239) (lf 97866064740366) (lf 61028197556239) (lf 61028197556239)) (lf 8523735087) (lf 3506545)) (node (node (lf 133053390684339) (lf 11140382753) (lf 133053390684339) (lf 133053390684339)) (node (lf 135804250415315) (lf 1125984577426145306) (lf 135804250415315) (lf 135804250415315)) (lf 2039929) (lf 7527046284777389129752))) (node (node (node (lf 44531361898509) (lf 8043699237328807100446) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107765) (lf 1157562557281550418) (lf 8389107765) (lf 8389107765)) (node (lf 14832853197) (lf 134154512400466) (lf 14832853197) (lf 14832853197)) (lf 3227913)) (node (node (lf 102815008792731) (lf 8855355991966666555450) (lf 102815008792731) (lf 102815008792731)) (node (lf 12027664488512367419398) (lf 78072707661836) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 16711983273) (lf 3547567)) (node (node (lf 1417261) (lf 1318924) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 7748542316153569624078) (lf 5436448841) (lf 5436448841)) (lf 16846315731) (lf 3309947)) (node (node (lf 34638307680279) (lf 2105412) (lf 34638307680279) (lf 34638307680279)) (node (lf 9076770979996205891734) (lf 909835981346619428) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 140204713140459) (lf 8043492070646436053020)))) (node (node (node (node (lf 4764917767) (lf 7527109337371195686940) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925158) (lf 17248993398) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 137450094542886) (lf 1794139) (lf 1794139)) (lf 114852675792886373586534460)) (node (node (lf 1745077) (lf 7527109346167288709164) (lf 1745077) (lf 1745077)) (node (lf 12819325103) (lf 78069889089544) (lf 12819325103) (lf 12819325103)) (node (lf 14967070879) (lf 1062964968028782660) (lf 14967070879) (lf 14967070879)) (lf 3375385)) (node (node (lf 52228882915351) (lf 9298239990318203011150) (lf 52228882915351) (lf 52228882915351)) (node (lf 129207314784459) (lf 1107983372787269644) (lf 129207314784459) (lf 129207314784459)) (lf 1639378441600868428) (lf 3227987)) (node (node (lf 104465417232526) (lf 141296774529038) (lf 104465417232526) (lf 104465417232526)) (node (lf 120410953392339) (lf 82470754615318) (lf 120410953392339) (lf 120410953392339)) (lf 139104664330421) (lf 6198817656675055681552))) (node (node (node (lf 5033287691) (lf 9298140883638609985564) (lf 5033287691) (lf 5033287691)) (node (lf 16711622837) (lf 141304022384708) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139091) (lf 129754318340146) (lf 138003542139091) (lf 138003542139091)) (lf 9445881521099733975230)) (node (node (lf 118209782210711) (lf 9371927868729675431980) (lf 118209782210711) (lf 118209782210711)) (node (lf 96718788214909369626001440) (lf 11945787400) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 1098987168515080262) (lf 1827033) (lf 1827033)) (lf 3408159)) (node (node (lf 270367) (lf 10805583884) (lf 270367) (lf 270367)) (node (lf 130306960629963) (lf 1108019656671526924) (lf 130306960629963) (lf 130306960629963)) (lf 9298240007368016167116) (lf 3490145)) (node (node (lf 1466419) (lf 17248239642) (lf 1466419) (lf 1466419)) (node (lf 1098999269854716114) (lf 10335322138) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 136905775538359) (lf 8043681215233716191248))) (node (node (node (lf 81604190059559036492267526) (lf 7379535385880762466334) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 138001260109979) (lf 1157559258209747018) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 13288456262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293443)) (node (node (lf 50029859676187) (lf 9298239976024551850036) (lf 50029859676187) (lf 50029859676187)) (node (lf 1459212463857270853) (lf 1098987168514752520) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1990891) (lf 1108015258624966764) (lf 1990891) (lf 1990891)) (lf 3326259)) (node (node (lf 100617059377319) (lf 115459526115336) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912858300615) (lf 115458251046926) (lf 114912858300615) (lf 114912858300615)) (lf 13577380161132323012656) (lf 3309941)) (node (node (lf 33538661834789) (lf 891803996489564198) (lf 33538661834789) (lf 33538661834789)) (node (lf 122609976631495) (lf 11945787428) (lf 122609976631495) (lf 122609976631495)) (lf 13872528070710125068344) (lf 9372080980121890029592))) (node (node (node (lf 82209907429036952849072140) (lf 8855419026968287068190) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107381) (lf 1126029660020228204) (lf 12685107381) (lf 12685107381)) (node (lf 16980353237) (lf 135255768875116) (lf 16980353237) (lf 16980353237)) (lf 3293453)) (node (node (lf 981886983952629915) (lf 8855419042361449857082) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 14362935495) (lf 294924) (lf 14362935495) (lf 14362935495)) (lf 16174882985) (lf 3260741)) (node (node (lf 11068532865974057410572) (lf 17247535116) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7583965201) (lf 1098956382189502478) (lf 7583965201) (lf 7583965201)) (lf 2007157) (lf 3416479)) (node (node (lf 65424633159703) (lf 17248600134) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 1126008766681628708) (lf 8120901719) (lf 8120901719)) (lf 140204578791611) (lf 9371657643955939688476)))) (node (node (node (node (lf 40134925950983) (lf 8043618171436002656284) (lf 40134925950983) (lf 40134925950983)) (node (lf 3825655849) (lf 17249026170) (lf 3825655849) (lf 3825655849)) (node (lf 52232909905947) (lf 9076689888258703278118) (lf 52232909905947) (lf 52232909905947)) (lf 139104664527069)) (node (node (lf 30238650343447) (lf 8855274919476792344620) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 1062927584632881160) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 137447141654596) (lf 17114587343) (lf 17114587343)) (lf 3490073)) (node (node (lf 86441664234464075638292494) (lf 9372026969911710318676) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 128657491853515) (lf 909835981346619404) (lf 128657491853515) (lf 128657491853515)) (lf 132507057873069) (lf 3391829)) (node (node (lf 7583703087) (lf 10066599958) (lf 7583703087) (lf 7583703087)) (node (lf 133055538430163) (lf 9076689879462610255894) (lf 133055538430163) (lf 133055538430163)) (lf 9150688575524852891828) (lf 8043492064049366286352))) (node (node (node (lf 42333143965709) (lf 6862945487022662680606) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 945864784204152902) (lf 1531963) (lf 1531963)) (node (lf 138003676356819) (lf 137450899849266) (lf 138003676356819) (lf 138003676356819)) (lf 1056895)) (node (node (lf 963870386419859607) (lf 9372080991117006307372) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105535) (lf 14093533192) (lf 2105535) (lf 2105535)) (node (lf 1810649) (lf 945866979804856394) (lf 1810649) (lf 1810649)) (lf 3227941)) (node (node (lf 1319071) (lf 17247076360) (lf 1319071) (lf 1319071)) (node (lf 1062970472298815690) (lf 9076473702282449567758) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 9298240007367613317292) (lf 3309933)) (node (node (lf 168229171789875) (lf 1318948) (lf 168229171789875) (lf 168229171789875)) (node (lf 52232641470487) (lf 129752707727386) (lf 52232641470487) (lf 52232641470487)) (lf 140204310421719) (lf 9372080975723843518480))) (node (node (node (lf 81605370723245044522893318) (lf 7896044219945569435678) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1126004373065261210) (lf 1126010968322555978) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6241869853) (lf 115462277578826) (lf 6241869853) (lf 6241869853)) (lf 3416479)) (node (node (lf 32437673615371) (lf 7896125297933001785398) (lf 32437673615371) (lf 32437673615371)) (node (lf 178126521466949) (lf 1099008059235991560) (lf 178126521466949) (lf 178126521466949)) (node (lf 16443613413) (lf 9224480056511715786868) (lf 16443613413) (lf 16443613413)) (lf 3506487)) (node (node (lf 12215238823) (lf 141303619682312) (lf 12215238823) (lf 12215238823)) (node (lf 113813078204559) (lf 135249460641806) (lf 113813078204559) (lf 113813078204559)) (lf 1153054011597390000) (lf 3424633)) (node (node (lf 12685058227) (lf 1157559255793827878) (lf 12685058227) (lf 12685058227)) (node (lf 135804116164759) (lf 14093533220) (lf 135804116164759) (lf 135804116164759)) (lf 69827377979483) (lf 6641539521041959993372))) (node (node (node (lf 936845490254913678) (lf 9298239963929923944478) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685058221) (lf 141303753916526) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 16778215534) (lf 16980353181) (lf 16980353181)) (lf 3244303)) (node (node (lf 33537051025421) (lf 9298239979323086733370) (lf 33537051025421) (lf 33537051025421)) (node (lf 12101460473106039095304) (lf 1107976775717404684) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 131956697792680) (lf 3457353)) (node (node (lf 129754989985965) (lf 141301337702412) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027448465) (lf 10066624534) (lf 14027448465) (lf 14027448465)) (lf 68727329169461) (lf 3539325)) (node (node (lf 101717107957927) (lf 14093533217) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 1126010965704917028) (lf 8120901705) (lf 8120901705)) (lf 9372081034555501002938) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 1543577607) (lf 7600842270470639566876) (lf 1543577607) (lf 1543577607)) (node (lf 100617327796375) (lf 901153) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 108862791794726) (lf 16711885015) (lf 16711885015)) (lf 68727732084845)) (node (node (lf 14295474329) (lf 9372080988917983051816) (lf 14295474329) (lf 14295474329)) (node (lf 4228341791) (lf 1157562559697469558) (lf 4228341791) (lf 4228341791)) (node (lf 6376054863) (lf 909835981346619460) (lf 6376054863) (lf 6376054863)) (lf 3490065)) (node (node (lf 12684861595) (lf 8855419052257054507084) (lf 12684861595) (lf 12684861595)) (node (lf 1663051) (lf 14093533196) (lf 1663051) (lf 1663051)) (lf 16846250187) (lf 3293515)) (node (node (lf 34637770711055) (lf 1157516373229092878) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948497) (lf 111060741341206) (lf 16174948497) (lf 16174948497)) (lf 139104664576181) (lf 7526956208386795044880))) (node (node (node (lf 9740205143287027277830) (lf 8043681221830785957916) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3825541145) (lf 141300800766020) (lf 3825541145) (lf 3825541145)) (node (lf 67626072694811) (lf 1107976775717994534) (lf 67626072694811) (lf 67626072694811)) (lf 2089087)) (node (node (lf 47832446984199) (lf 8043699245025388494892) (lf 47832446984199) (lf 47832446984199)) (node (lf 516153) (lf 82467935666184) (lf 516153) (lf 516153)) (node (lf 761937) (lf 9076707920249398837318) (lf 761937) (lf 761937)) (lf 3326235)) (node (node (lf 105014032031887) (lf 9298239996915272777818) (lf 105014032031887) (lf 105014032031887)) (node (lf 59928551710789) (lf 111058056986636) (lf 59928551710789) (lf 59928551710789)) (lf 132507057823917) (lf 3391835)) (node (node (lf 11879702697) (lf 1062938032812687382) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158341) (lf 9076897045045469675542) (lf 64327135158341) (lf 64327135158341)) (lf 69827109511255) (lf 6862963493724590800912))) (node (node (node (lf 9887797121271134789642) (lf 9371720695450234617886) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 67623924949019) (lf 1107994370789785670) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855771) (lf 901188) (lf 138003407855771) (lf 138003407855771)) (lf 2105597)) (node (node (lf 84628054252200188107210760) (lf 8855419035764380090414) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515681) (lf 16778215432) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 1107996566927294538) (lf 2105561) (lf 2105561)) (lf 3506473)) (node (node (lf 1315079681447624741) (lf 91270269943816) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 61028197556295) (lf 8707610878401625505806) (lf 61028197556295) (lf 61028197556295)) (lf 69826572574767) (lf 3441009)) (node (node (lf 133603213631667) (lf 134151224066084) (lf 133603213631667) (lf 133603213631667)) (node (lf 103366625961301253300994070) (lf 7748524308352129875994) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1117028513516011702) (lf 6862900447727854010392))) (node (node (node (lf 113261375783055) (lf 9371783745845017919518) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094124061) (lf 1108000967859552338) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 137452510462026) (lf 6241755165) (lf 6241755165)) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 9372080996614564446262) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4899528711) (lf 909805195020582924) (lf 4899528711) (lf 4899528711)) (lf 974887) (lf 3473729)) (node (node (lf 11879653543) (lf 141297579147276) (lf 11879653543) (lf 11879653543)) (node (lf 999913480378695822) (lf 1107963581578117134) (lf 999913480378695822) (lf 999913480378695822)) (lf 16846348531) (lf 3219847)) (node (node (lf 1098981675520925874) (lf 17248436274) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061571270) (lf 16778215460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1702428837122097210) (lf 7600770212876601507868)))) (node (node (node (node (lf 2617368583) (lf 8043600157037493141532) (lf 2617368583) (lf 2617368583)) (node (lf 135802505322663) (lf 17248977012) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 11140972582) (lf 16711885001) (lf 16711885001)) (lf 114852675792889672658419772)) (node (node (lf 1482909) (lf 7527082324569524437036) (lf 1482909) (lf 1482909)) (node (lf 4228243487) (lf 675618010907656200) (lf 4228243487) (lf 4228243487)) (node (lf 14967070935) (lf 111058056986692) (lf 14967070935) (lf 14967070935)) (lf 3277079)) (node (node (lf 1302559) (lf 9372026965513663807564) (lf 1302559) (lf 1302559)) (node (lf 1486237360290619402) (lf 16509747212) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 68727060930605) (lf 3457359)) (node (node (lf 855780697969049742) (lf 801729253887852558) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 185823237144659) (lf 134150485868566) (lf 185823237144659) (lf 185823237144659)) (lf 136905641074869) (lf 6862891436130552741904))) (node (node (node (lf 1812045835) (lf 8043744272225569259548) (lf 1812045835) (lf 1812045835)) (node (lf 12416639129) (lf 17247879236) (lf 12416639129) (lf 12416639129)) (node (lf 104576584825608357357895706) (lf 108863597101106) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 115457138711704186097745982)) (node (node (lf 100615985504407) (lf 9371864818334892130348) (lf 100615985504407) (lf 100615985504407)) (node (lf 466993) (lf 294920) (lf 466993) (lf 466993)) (node (lf 1056849) (lf 9224317901636362715206) (lf 1056849) (lf 1056849)) (lf 3473693)) (node (node (lf 8191210140627843104910) (lf 9372063014101892137072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 59928551661581) (lf 1108015258624950284) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590605) (lf 3408225)) (node (node (lf 16174686381) (lf 1157516374034399258) (lf 16174686381) (lf 16174686381)) (node (lf 14832804051) (lf 1125984577425539098) (lf 14832804051) (lf 14832804051)) (lf 69826975031351) (lf 9371765723749927010320))) (node (node (node (lf 43432789811215) (lf 8043591150937750011934) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015911276699) (lf 1157540566511796298) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029675162) (lf 111063962566726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195139)) (node (node (lf 1269787) (lf 9371765743541136310324) (lf 1269787) (lf 1269787)) (node (lf 2105505) (lf 135247849619464) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 9224480033421971603530) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3227955)) (node (node (lf 160532187676709) (lf 97867339808776) (lf 160532187676709) (lf 160532187676709)) (node (lf 61028197523471) (lf 9530015758) (lf 61028197523471) (lf 61028197523471)) (lf 7449731119) (lf 3539313)) (node (node (lf 133053390700723) (lf 11141390374) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804250415303) (lf 11140382756) (lf 135804250415303) (lf 135804250415303)) (lf 66528440393785) (lf 9371765728147973521432))) (node (node (node (lf 26939175854089) (lf 8043708244528061857822) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094009373) (lf 141303082762348) (lf 4094009373) (lf 4094009373)) (node (lf 16980353243) (lf 135254024044626) (lf 16980353243) (lf 16980353243)) (lf 3260681)) (node (node (lf 120407194837147) (lf 8043708259921224646714) (lf 120407194837147) (lf 120407194837147)) (node (lf 118211393167559) (lf 1098956382188716044) (lf 118211393167559) (lf 118211393167559)) (lf 15369576617) (lf 3178821)) (node (node (lf 26941055082509) (lf 2105356) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448785) (lf 9076707889463073259534) (lf 5436448785) (lf 5436448785)) (lf 16846315699) (lf 3342715)) (node (node (lf 30239992635415) (lf 13288128545) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 108859033698340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 139105067229371) (lf 8855148809891132719132)))) (node (node (node (node (lf 4765048839) (lf 7600896313666168111132) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 16778215457) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278171) (lf 801732000519438374) (lf 51133398278171) (lf 51133398278171)) (lf 139105067245805)) (node (node (lf 116560313417880) (lf 7822257251347178405932) (lf 116560313417880) (lf 116560313417880)) (node (lf 12819325087) (lf 891790796242665480) (lf 12819325087) (lf 12819325087)) (node (lf 14967038159) (lf 1098993765584617540) (lf 14967038159) (lf 14967038159)) (lf 3408153)) (node (node (lf 34636696870927) (lf 9372026966613175435342) (lf 34636696870927) (lf 34636696870927)) (node (lf 1053962173398221003) (lf 108856349327372) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1639371844329504812) (lf 3277139)) (node (node (lf 855780697969049742) (lf 1157559254183215118) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133605361377491) (lf 1107967979624628246) (lf 133605361377491) (lf 133605361377491)) (lf 9298276040563618513108) (lf 6346391609265000529936))) (node (node (node (lf 5033385995) (lf 9371927859933582409756) (lf 5033385995) (lf 5033385995)) (node (lf 12416524441) (lf 909835981346619425) (lf 12416524441) (lf 12416524441)) (node (lf 121510733439131) (lf 11946278962) (lf 121510733439131) (lf 121510733439131)) (lf 1153061709118423230)) (node (node (lf 100066162573463) (lf 9150666019036560490540) (lf 100066162573463) (lf 100066162573463)) (node (lf 1564861) (lf 557064) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1107994367904038982) (lf 1827025) (lf 1827025)) (lf 3490079)) (node (node (lf 270365) (lf 134151224172660) (lf 270365) (lf 270365)) (node (lf 1062970472298815690) (lf 6124994650483552600078) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 9298240007368016167084) (lf 3514795)) (node (node (lf 32439284441139) (lf 1157522971104264218) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 108861986488346) (lf 1761367) (lf 1761367)) (lf 140204444672215) (lf 7600977371862391160848))) (node (node (node (lf 81605370651179753903570950) (lf 7527109338470707314718) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 855787295844221082) (lf 1107996566926999585) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869909) (lf 134153707094086) (lf 6241869909) (lf 6241869909)) (lf 3318163)) (node (node (lf 32437539397643) (lf 9372026952319524274228) (lf 32437539397643) (lf 32437539397643)) (node (lf 1459212463857270853) (lf 1107994367903711240) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16242262244) (lf 1108019656671527022) (lf 16242262244) (lf 16242262244)) (lf 3391797)) (node (node (lf 100067236446375) (lf 141301337702408) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858300559) (lf 129751902421006) (lf 114912858300559) (lf 114912858300559)) (lf 13577380161132188794928) (lf 3342709)) (node (node (lf 64324987412517) (lf 1157536166049300518) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804653068499) (lf 557092) (lf 135804653068499) (lf 135804653068499)) (lf 16712130805) (lf 6198817663272125448220))) (node (node (node (lf 82209907429036952849072136) (lf 9150566932148176764958) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685107373) (lf 1157562559026380908) (lf 12685107373) (lf 12685107373)) (node (lf 14832803997) (lf 137454792163436) (lf 14832803997) (lf 14832803997)) (lf 3326221)) (node (node (lf 119859250954395) (lf 9150566947541339553850) (lf 119859250954395) (lf 119859250954395)) (node (lf 14362984647) (lf 111055640756236) (lf 14362984647) (lf 14362984647)) (lf 16711753897) (lf 3293509)) (node (node (lf 12617908397) (lf 108862456250380) (lf 12617908397) (lf 12617908397)) (node (lf 14027448525) (lf 84672461881366) (lf 14027448525) (lf 14027448525)) (lf 68727597867093) (lf 3441021)) (node (node (lf 93694038668630720082395158) (lf 13556596769) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401625) (lf 945866977925742628) (lf 5973401625) (lf 5973401625)) (lf 140204578660539) (lf 6862945485923151052828)))) (node (node (node (node (lf 22541666230281) (lf 8855274910680699322396) (lf 22541666230281) (lf 22541666230281)) (node (lf 3825655833) (lf 891810593559330866) (lf 3825655833) (lf 3825655833)) (node (lf 52232909840411) (lf 9224263840848648126502) (lf 52232909840411) (lf 52232909840411)) (lf 9445872513900345131196)) (node (node (lf 47830836387863) (lf 9150422824656682041388) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 78072707661832) (lf 17114325175) (lf 17114325175)) (node (lf 14966972575) (lf 1126035154961088580) (lf 14966972575) (lf 14966972575)) (lf 3522841)) (node (node (lf 86441664369572614550798358) (lf 9372081013107238862932) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 128657491869899) (lf 945864778902454284) (lf 128657491869899) (lf 128657491869899)) (lf 139104127639757) (lf 3424597)) (node (node (lf 3288703017) (lf 10805755926) (lf 3288703017) (lf 3288703017)) (node (lf 133055538446547) (lf 909809595483504662) (lf 133055538446547) (lf 133055538446547)) (lf 9298262528114529304756) (lf 6346436645261274316816))) (node (node (node (lf 42334217707533) (lf 8043537107742221467678) (lf 42334217707533) (lf 42334217707533)) (node (lf 33539064487963) (lf 1157540566243360838) (lf 33539064487963) (lf 33539064487963)) (node (lf 122610245066907) (lf 13288128580) (lf 122610245066907) (lf 122610245066907)) (lf 1056893)) (node (node (lf 117659959279767) (lf 8855274920576303972398) (lf 117659959279767) (lf 117659959279767)) (node (lf 1548473) (lf 15838576648) (lf 1548473) (lf 1548473)) (node (lf 1810641) (lf 9224317903835385970762) (lf 1810641) (lf 1810641)) (lf 3260709)) (node (node (lf 1319069) (lf 88520215609352) (lf 1319069) (lf 1319069)) (node (lf 129757137707210) (lf 84671925010446) (lf 129757137707210) (lf 129757137707210)) (lf 8523751535) (lf 3342701)) (node (node (lf 168229171806259) (lf 2105380) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426781003847) (lf 10335666202) (lf 65426781003847) (lf 65426781003847)) (lf 135805995245751) (lf 5829873772398985314328))) (node (node (node (lf 113811198713999) (lf 8043618172535514284062) (lf 113811198713999) (lf 113811198713999)) (node (lf 1126003273486450842) (lf 1157562556744679498) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6241820749) (lf 129755928952906) (lf 6241820749) (lf 6241820749)) (lf 3449251)) (node (node (lf 50029859659787) (lf 9371864823832450269238) (lf 50029859659787) (lf 50029859659787)) (node (lf 1630279) (lf 1108015258624950280) (lf 1630279) (lf 1630279)) (lf 974959) (lf 3522871)) (node (node (lf 1384489) (lf 135250735710216) (lf 1384489) (lf 1384489)) (node (lf 122609439694991) (lf 137448483930126) (lf 122609439694991) (lf 122609439694991)) (lf 16577896691) (lf 3449251)) (node (node (lf 134702859460787) (lf 1107976778603741222) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804653068487) (lf 15838576676) (lf 135804653068487) (lf 135804653068487)) (lf 69827377979451) (lf 6715326497336932417564))) (node (node (node (lf 936845490254913678) (lf 9372026940224896368670) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 16980091061) (lf 137449758998638) (lf 16980091061) (lf 16980091061)) (node (lf 6376087639) (lf 135256305746036) (lf 6376087639) (lf 6376087639)) (lf 3375377)) (node (node (lf 51129237069837) (lf 9372026955618059157562) (lf 51129237069837) (lf 51129237069837)) (node (lf 12101460473106039078920) (lf 11945787404) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 136354744303784) (lf 3490121)) (node (node (lf 15839232173) (lf 141303082745868) (lf 15839232173) (lf 15839232173)) (node (lf 14027432137) (lf 909809593067274262) (lf 14027432137) (lf 14027432137)) (lf 1675407239156768852) (lf 3359103)) (node (node (lf 135802102669491) (lf 14094180434) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973286937) (lf 1126015363751493668) (lf 5973286937) (lf 5973286937)) (lf 9372081034554964132026) (lf 8043555121041219354652))))))
set_option maxRecDepth 524288 in
private def p23300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100411480c480db0b3416482c5057a34e4322864b09960b3c1668d910c8a1924325892f011a248c1fa872f0d6a191c4988469026e18ec03e82a704420214057887f091612c4090807100da24f203ec75b0c8a192c6d688d70c9224bc046892307ea02cc39786e30d6a191c498827308d204dc31d82c5057a0ad436f85d10b5a0214057887f09160a1c25888ff0382095c067807d023a01c449e40b3855e1914324864b125e18ec36f85d4811b19143258dad11ae1d6c324892f0c7602cc04282210dbe0234254891c9b5b1a5c322864b0c9224bc6d687d31b5e0fe4045891c9b5f19143258649125e089432389310af21d6c31d85d480fb1cbc35a86470c8a192c4988469026e1924497863b09960b3c16685ad010a02bc43f848b09620474024806d00fa1ee26d6c225026e1004062475d8c921914104875c9b2704e46c94dab8ebe1a626d4c6e50569369e32e875b0ba936964578539121e28126b2cd650569368e09c80c900f2368634c875f0d05367e48e809311ad367649180a101091b7e32386450c9624c4324892f0aee15e448e808d11ad19963b181fb0cca1b7a6cdc50b06811a7639b869c9b3302cc6944d9784e60412467c579119d365625886858d321d7c39846618cc21a12359c7810d65364e06487490209363626d85989aeb0e3c68081ba9ae719243228d729023136c4084d7387ca170a0a3c4db0c96192427d84f905f2051c6c6490f8c96191c322890f1ae624c2472c599012a165a408c6490c8e23920a3c15f0c9619243238539102214d40b681d109aa165c1d089ed137e051c6ba82da9b1f13542cb4d8d915e28146c78d8c9b2302043dc4d8f8c8e191428685110e8f1d1c45e4d8d8c96191c32289310e8e243a518ca31064e296a6c1c6490c8e191449985ad124935ce28888bc921f192c322850d0a2622e2472c56503c21662471c2dd11c335d40a646898cca1a22457c2cd0c8a238432389130c96243c1628181115e143c50248e18c8e192c3d7853891bf0b64448cd750295204632586490c8e13742cc84d50a691d2635587750d2d14f633087488a7314f426885388f5f0b342d0c2c502ed166e2d084d30b351d762b585c4810b191404288df09960b3c16680810eba1eba042c0850f9f132c26083408ebb191432588e30c8e239c2868085059a0b144bf803f02fa22423a3c2cd058a0602254c3f90ba9021626c850b0c8a1924472864b11c6191c473863b098e13046b98085094a12a41fc840111c21f3c1da8575010e204413986150ee619746c187450f5e06942ab40859ae6191c322864911ca239c26384c1010a15d42bb83b511c1021628586450c92239432588e30c8e239c31d84cb059e0b34042881108d209cc6c48615055e1dcc32e87450aae0dd404087ae810b192c28586450c922394471863b010a17543ae865f0e8e360c3d78d8b834a0dd42ab48cf84da1852042c229044a1f3c04288ce9b1309cc23485d50c2a361e3ad8d858eea1dca6c1c4cb059e0b340404d8187521c743ad4d7f9af20b726bec6490c9613ea6bdc2d51af31be432d814e9aeb1b0437bc72b0ded35ce32586471ae614dc322864911ca239c1648d7509ae15c469a88cf1aef15e45074d758ac6135a34fc6650d3d35ce28284d10c96191c26584c1059a0b140bb83390a7935c62b78255039d35be26981ce9adb00d41854d6b87261c5e00187170e82194a6b4c25501e1359e09180f28cd31d94334480187b60bda138c27104d2099440042718ff609c44114d659a961b926b1c37f060935266a481049abb12c46ae87309abf12c46af862c9ac312c43188d5f8efe1cb26aec65f0eba174a6adc13f04f20a4c168497392e625d41684d59897212ec1684d5788e60ce26aac6e30569354e0b382189aa3159c2e14d4f8cca1ce26a6c1550425352e32f875c9a9312c435587750e5d1b263ba86c88e3b1dd438e47358cc61cd4258470d8e6e1c323bfc7810efd1a86350868d8ece1a325ffcbff084a2ff26a3c7750dad35161c88d4381d61c54351c7590d4535061238c2c9a7f140c29d4d3d84a208142b781ce9a7706b413e81769a73050469484c705a134de2b384d69a6b09f40f34d338a0634c626c84d69a5f11e431249d1939e27441684d2d8626135a381c3930e061a32695c56f09ad34a60a080cc9a4f0c34692c6c30e29348e395876c9a3b09cc68e4d218eb219f268fc3d9073d18c631e86309a3b18fc23482b5020a1b8c68dc7750d55346615a87490e961b9a68bc7150ed31d643b44d158ad6135a465c7810e451c661c886578e32160c32b87548d1f1d0434748c38c96191c32288cd119614344614d13859a0af40c84cf799ee0c3a328c6510005195600186570ca9344608880eb00ba1a8433dc7670cf5343e1ed80be8e071d9c38946c38eb21c0a32dc65b0d853436377871099cb000c672814e9a1706f468083909a131cac38c4d07807e25fa682c7410e2d340e1c981bf1a031c6439586d295032a041d38a3099ff1b2c35cc7650d7133f60eb81bc8ce31d943384cfb8c92191c1d885968da31d043684cf9861a33de001870319eb1d643284cf399da0b62678c72b0e0d33be193830c99db1c04377c7650ddd33ae324864507b2170a674c14d19cf000c672c6b90eca1932671c4e31415338626a8cdf87b60e7a493c5110a26249a0dcc23d0371) (q (ReplayFast.packedGroup 6 0x8a42a484cb059a0b3c03f87bd02760b7c25c82bd0712166c04c83db1002031449280b90d2a04bc3c08723078e11fc495844506c9166e322864709960b34167854907fa01fc3de84b905920af40988881009a013c466891905de24942cd809f07ea250c473801f0432055444345cf8c8a191c46c84cb059a0b3c03f87bd01de1924499891f0af62574035898087fb197c32485490c8e191417a806d120a0dc449983fd05be0bf437e874b0d3603bc16784c709720b2415e86630262220409a865d07b2257406689610faa173c06446638a920bd41ed865c8cbf191c32289050a9203bc16784cb098e130416682c900fe1ef403580210faa033417a83db076a247c4ba8981074e25f22cdc5690b3519764a880ef12ba191c32284c70982255c1da83a7123d16fe2b48cea8a930b3415e86450c8e132c167807f0f7a12e41b381950c8e191448c806d119a152432386451232233402889948b5b1cdc34345a1834a0dd403a459b8c9219142e145778ac633ea2b9c55f0863136c26b414788d2365c218861481df1ebc077814689530f6c05c40858c96191c04288ae81df132c26083390682141407743f58c8e19146c183f5124910c63bd842d8e6e1ac21fcc55f09ad0fd605089aa8753159426b408d811a20dc41280e10fe90236046886701aa23ea1b5c56503c20732196c56319bd04364da8a1d048e279a077c64b0c8e137429b40b39a32155a046c0db01a621ea039c2471a0501b6046806d00e62602036c6450c9601b441c86490c8e023c048859a80e701cc322864b09960b3416780810f72023426082c500da20e408684c712ba01ac4cb80b30fa60084481833906820c14282835d063e03bc03240b38c8a192c036808310710236322864b00da20e432389310c9224bc2bb85791b3d01ce322864b09960b3416780810f721684457864b0c8e191445c8539121e341a036c6470c8a192c4988649125e132c16782cd05920b1415e806d0132020469c87b90fa601cc457803d127a007c4428147130215e446b8d3b010b14e4487897e80e71914324864b125e132c0398647126202142bb8d5712390216265807309820cf428586450c92192c49782cd057a0b14164806d013234e43e982290802191c498863b1b1101ce325864500e6033c046891d0166192449782cd057a0b14164806d013234e43e982290802021449484450892191c498827308d204dc31d84c70972040c355865d0eb617542e985750af2168c46b857307d6070c6ce408d8c8a1924325892f059a0af416282c900da026469c87d30452100432389310c7615dc6d3808c816719143258073010a24a422286490c8e131c26083b5012a3632042c07300da026432386450c9624c413980fb0c9224bc31d84c709720b3c16682c9058a0af420a80b309461204242847f122e21fc491813106ba0fa41f785690b4603dc04281b51a721f4c11485d30b8a1d6c0e0865d11ae1b5c2bc81d8810b192c32280b308fe248c0368099098e12e42408917057a0b3c242887f02620d741f483890c8e24c42348073019e0c1c04286670e4a10c42ed841501f603dc1628258810b191c322864b126209cc2348137010904760bb8536816701cc06783070c8e1914325893104e611a409b84cb0982040c35486b10cce198c392877b085a0e2408e83410165047632386450c9624c413984690c9224bc31d84c70982142c30a85750aee0ed448e40858d52040a039c06d0132192c32284b9059e0af4096887f010a24a406a848512ce04743e986450c92192c49782290802191c498827308d204dc31d84cb059e0b3408186ab0cba1a5c39780c9096201cc6c8411d8c8a192c15e84b900da0264167812d10fe0354323893104e611a409b863b0996130419640858c8e1914325893104e611a409b863b0996130408e80850fa60cb636f810313721ac40a386630ef6366c30a4085823a191432582bd097201b404c82cf025a21fc32389310c9224bc26384c1013e0274491808506d60cb448e8395089e0fac28385bf0bf50cb6114840104e611a409b86490c8e18ec16482bd074215dc4dc81030b360784355832d042d0dae03686450c960af425c8099059e04b443f809d013e19244978401023a1054323893104e611a409b823d06d624742bb89b90206166c0f086ad136e197c681871f07510476322864b057a12e40368099059e04b443f82c5022a034c47f83f5123a04742ed825c87eb1914325836b01161f4a1b5c6450c960af425c806d01320b3c096887f0c8e24c4324892f0c76131c26084010452027c491839507d6113c2d185db06d615d41da436b84e611a43088d870ba10cb632e85a30eb6174208ec6470c8a192c498827308d204dc324892f0c76132c16782cd0aee0fe430887730eee1dec32e865f0cc61cbc38f86b109620eac6cb832d115e0c4448b836b1b2102ce16282cd02ee192c3238da480fb0b1415e850704b901b632386450c9624c4234806d0cba18ec324892f0ee601f428588cf11ae09cc30a8577012a247203ec06d0cba1aac03e8a050c8a192c16282cd030222e40b989be811b191432584cb059a0b3c04087b90ee61aac323893104e611a409b8649125e18ec26085770c2a142c6cb803d068222ba03ec6450c96191c498827308d201c609b810480db191432581370c9224bc34b806d0fa6) (ReplayFast.packedGroup 6 0x10f61ed880105ea0de421e4995800e19424c6c32705b910f617a8925060610f24c1c0070fa7194448c86c30fa526060df897d8da2194a4bac6010bf60a7c2a449678c0617e413d862492c30554280495d88ae0b724abc27f0c49254611885d892870c04179493d83e606fa499c415073a24c61d0889191220b72497c3af073924ae16c87d38fa60c2a46cc4e711b110f621a843d099d24a63008625056e18e2492c56d073d248e0b48158923f1bbc16c491d871e1c5438886c30dde0c2c3e982d49233224416c491782d208040ad491383a206ea487c37b0ab924261878d25072124160b381589207001459d49018ac210c247fc1f3117117fe38b838e83eb07d400980ac808b0b6402286770df117f62ff84d50bf9239e0b0814a91b3139426f8c1891af1a3405648cf8d6e0ad211cc4fd09f208e420385d8919b10541c948bf847a03c245ecced061522e60eb81ba91231bbc0014887800a1952129c6550da606ea126c24d04a60b42442c5eb09ad1cc62c087310d95220619382d890ff01ac022483b83c21d9241cc1e902b920de18783b7104b0d0c17b47f5884a0bcc17a8343076e0c3c69287508fab001c32a47d385f20d0c17947bd800a01ac328867300891ede0eb81bb19fe053a3d5c20702b91e062b78207039d1dd637987330a311d9e1d3838e8a2b18142a885148ecb15bc12a81cc8eb30e3c68682dc8ea70cac1854751884a0e4a3a5c53d0e5d1d0609b8d488afb0dcc2be4101827204020a3c137028d1cee31f8d888e6f04dc68e458587f61612167c139059d0f1e31f83c68e57190446746ff845a35322eac6410ba9174e32085d2820704dc081462d8c7a18b2317c63d0c5d174632085d08c1f18fc3074079827601e203ac13b00e9155e3218556819304e406440c582720312061c1390185031e09c80c68c2318fc30846158c7e1852306c63f0c19184e31f86128aa7190c2a946e18e6e1bfa35bc7370d6d196637086588dab1b8436a46a78dc21a9a349c6e10d2519de37086768d231cac34846758e5619d2387c74b0e1d1c2e3a5870a8e4f1dd439347398e821d4a352c7410d491cce3ac873a8ce71d64339466b8ece19aa398c7650ea112c639c84b08e5f1ccc258472d8e6212c2374c72f09611b9e39684b0856b1ba415a464d8dce0ad2001c64d0005196632c80028c9f193c001442b8c7e120c2ee845b0855047e09a811e80ef04ec03b4121826a048237ec5070df9152632285488a6b191c29a414584da05122d0c13b0b411dce3218d8a8ed7102c6b1475f86fe355a3adc6471a5d1d1e1198d348103050c040407b828601ea03fc14300fd04c609e8130825b04f4096455d8c961572312c6470c4918e632286388bb319242ec412b827a04aa097c13d025d18de32286368c6b191431a46338c8a18ca311c6470c45188632386208c3f191c30f46e582ca0ad437286c58ebe1b12375c2b50962353c37546ed856a1bb43754729824601920ccc12301f1064e0c982b903310176019805c8e4b055427d47078bd2348c38346538ca6000a057c6470c8a02ba391c06d0c96191c47885df12291c7e36f80f280b301ac02c46fd8c8e191422485670bf11b8e32586490996131c16682c902d60c1428046df810602da36cc6470c8a110c2fc46d78e821daa35ac08b01711ac622485f88d57181c042469b8c96191c03685dd122910ae215862d0e521cdc3c14699806e1a16214830e878b0f1434c8a48878b0f143424699947e0f0c4d143c5877e0f144d24687840e02fa342ca69078226aa33ec5e91a2e0e4a333c123017d198e45f85df1191197e09180688cbb178c2f080848c77226c2ef88b28b9f1eac3db80530f35166e48489070a1e229a02ec111001a01740018cf50cf9161609b8227019115f601081a10076368a2aac5850b22135a2a4c4930c7114d6140862287fb0dfc23684ce87eb190c2aa42358c8e08d42c685d8878f09cc30942cf87ee027c0624105827600f4233810483ef04dc137803b0209051631f84610afa185208ec56307620e72080c229080212c434280c4815f159c2fd40858c8e191416784cb059a0b1404087bd01de0214057817c810b19143238913117a00fc04240af8c8a191c077891309960b3416780810f7a04ec057804900da192c31d850b09b2362c29a874d0a0a1cdc34385a113da0ca44fd40ef89960b34323864b09820b1419c83410a0a136408e40ed91220b6a057c0af131903360bb83390a7102be32386450c920b3c26584c7059a0b2403f87bd01da033407780b1015e239c2e48d8312c201ac4c140ef859e191432384cb059a01fc3de82bd1102013446681970c8e191444083fd0a92132c16682cf00fe1ef4027891905de0b2426380ed019a02fc02688cd01de0b14103815503ce221c6be88d909b2022c322864701de1924499891f0af627240a2874681db191432384cb059a0b3c03f87bd01de131c26084b905920b1415e87d5078e19741da801f0b9e221c0f3816b0eba03b409883eb11020fd402688e702aa2332076c2c9059a191432387d509960b3c03f87bd078e197400f888702d6054407782c50982131c1da85cf03ce06d4035864912661004114813b09720af404c8207018a239c05b86950d3204bc3c0875f019e1b6435681f7054a0a0c080890101da20ea1e3c6470c8a192449987d50802))) (q (ReplayFast.packedGroup 6 0x166a0b6cd4f1112033432584cb098212e42ed8337085605b445088af0c5229cc2df844b113e2982450c88d111105b621584cb0982033419b859b0c5205b244fc4230a7e241a2cdc6a1115d05b626584c1019a353c19b85db09720b34162859b02f2365c325864702da229c459850d1161166e21584cb098203346a783370c9622243238423113e16fc450859a913f10ac26584c1019a0cdc32586471462166e45785dd0a7e24320b6c16d0c96191c493859a8857132c26080cd1a9e0cdc077864b0c9213e417c84fb02be176c44484b90856227c5178327138a299446f8389084605b4225859a913f28bc324842b0996130406683371112191c19388af113e132c26080cd066e22242158327115e192432580ef09f613e417c815f138a237c28785a5121522860668a61064e28aa44fc5a51221225e0f781ba911322245298897019a294432384c709820b2416289c3144e227c26f8a5b0b7e1d742b3855f149e0ed45108a5f14aa079c30381d7074e234a44fc4cb0982033419b80ef0c96192427c84fb14a6225c528864509be360c52d85c50b86055417788c30a96231244ec64b0c8e01b446485dd118d225e44b89d6913323e40698834912f138c5294895819a28d453b489381aa210a2cdc64b0c8e166a446c2cd05920b1415e888d065625cc193888d819a28b4194897e908f081c05b40ef81de211c4fd48899476294a423ca0b033a27b419382c5059a03340bc84cb01de130419b8371108d21f6457864b1b0614fc4604847915e192c29f88a88dc710941c846d9806e0c3a358c3a705b51aae36881ba8af7168c3b38a648857033453740ef941610ac0778a00885710ac0ce84db0af6181c507457b8982136c26380ef076a10ac269864b0c92191c32280850c5213842718d830a7e152c464891b122a2a042e185c50af6290c35582ef12c115ee32386490c9624b416482c50af60e9c46a89d30eba079a039c42700e5145e39985168d57136c4ee46a180da1434042442b8c8a191c26984d1085617e450e442b9b16105407784d30c9219142e185c5076e07a42158a6d0d42288c1c9871b0daa06ec4e584db03ae2a0a350c75d13c110ae324864509a617140f485c3076e105407784d10c8e131c25c82bd0bf6338c215823d0d560fa409680af0eba344c4d7899b0d42261c1ae80688d430444006803301d61a8405646ab89a6134405786490c8a082c2e2442b89a6134432386450d6106760668a04821b18a433e40ef819a281426880cd099613046a68a0b01de14fc26886d901de043415e82c504ba033432282cd010a143c0bc88a2821b134436c86aa81df211c37184d10db20b1415e80ef04ba043418886ab019a192c32382cd058a23f4476851302f22272086c0ef00da0a4408684d10db22224036410d89a60e741cf84d10db20af4162825d033a0e2418384c709720fbc2d1842b021a02540e6442b80da192c32388fd085623d2423c84701de26d2423c19d019a191425c82cd058a0af4067812d10fa01b4042850f02f2211a43ec4d10db20af416280cf04ba067425c812d1416192c323888d0a7e21f443085df09c2292a446c4d10db222262df86fc81df134407787ce90cf00cc0068d108f9f111418e47cb90ba214405087c68f4f177443346ab859a0b2416282bd021a1aac2df875d14f91aae0668a0509b6287437e86ab141d06760ce86e389a2033426584c106820c6a0cec19d09a235bc06686e3072a1f3c18e46e3858a0af426886d904b2134c066864b0c92191c16682c9073a1114188810d09b6079c0bc8371112e223444e889f112a22842bd850d14e10dc6066896e833b134c1cf8649062211141cd84d10db2033432584cb098e12e416682c5057a025435a808b012204bc68c8181010202ec1ae86e3060a081c12e896f021a22343fd88990f96227444f88950f4e224c444822507e606741b8803d0042368a6b7c3db09a21b6406684cb09820b1415e86e3040e35bc12e8d4d888a0d0418e4a7d9a9a27d2532ca7d0b7e29923fac0370fe936762d1862c92df28144df817312dd28d652f83271469358e26e84d68dfb358c50540af858a0af405786fd04ad1b662b686d89af335e416c453786ba0652066c4d9019a141429b84d69b3700cc32a48c58a7e23126cbca150b7e112a331c64b0c8e198a6c8cd850dd1363627189d09b17137c50a4d898a7e23226c3c4230725360e2a6854300d9278627189e08a6f0b1426986470c96135429b82cd02ed21fe016887e9afb0be427c47bd805a1ef26b1ca1d0c5228526abc4cb09820ce26a7ca0b09c227d26a6c4e913a128ee2708a3a819b192c32384cb09820b3416280cc9a9306941ba8d3b8e9a155a69cc46b08a1346668c8061063534d60308d189a5f05a40ad4d238356157268ec193032a069c0ad4d19854204ba683c56d088e0e7267fc06900ca33ee0d480809073060c41c4cf58456085a093c127031a01a233bc6770e1133b63088d851aa9244e0f4891299d70c9c16e830d074210541ce4c1983d2056a534c447124929260968068947f00143e949e783e206ea48ec3e701710b5616a86f30d860c2c1a1891d05ed06be0d7855c939302dc20483e69373352c2ea49b78c16116c37541f5878607d24d5c37b05e52696361830c85ab0b5417c82f5123b0edc48e49a3871e265e17c83b705e9) (q (ReplayFast.packedGroup 6 0x89c114888311ee13cc47a837509ee0fd4474874d07fe1cd24dac13d027e023426182c30bb6188c4d78707099a0b2c2ae853f11e9233e04e821f119e04824d7c13d027e178c2ef80ee8e0f04f409f85dd00fb01f44324685806e091c21486850c521c1a4d0c8950199266e17982f705f20edc44649878492073205ac0b5093604b24bfc0330cb125ce00b8658924300d4490496f85ea0de417b49618abe358a496c5670a06180a493c8a9084e350a1bbc31d06ee0c7a492c5030ac2185c3004921800a0d3467b491b8e120c3a48ac50712cd133e1bb856d057a15b449284cf073923b61c88d170bcd22ee47688ba92230644031490d82e6052a476c8ed1217138450448ed91da23744f8410d87860432483c3b7017123b6476896c91fb23f452384e713a923f627484e513bd079e0f3809691db00b44c548b585f222d2472c4cd0986135c26c834091c3050c09e806491bb050c09e88d586ba0192469c4e909c2276a464c4e313a9231e0b088de918b26cc017896c8cc7284c2b882090cc512a609e81410951230e4fc8037136523062eb8598915f22bc4b448bb92da22de01889f88d5328f42708a628207040c08f86b30d5122d60af84fe859336ac6d442a5854a0a9c1648070916709cc30848b18aca072a2fac5f50c6d22be2748976915b0b1c165816a915708cc115815a9153109c1c9417f815e092410b417b82f60b040bf45a780220d242d38650808b0ca402248a7834a0dd41fa43f1845210040638da100ed0fb61f884b507d9228e19183250e59228611485d0913f109c1c8489d82ba056c0e581cf052a069c11981df015d2256205840305e9224e1ea82f6911f12cc25f8364911b0e3c444cd0d05b521f61ae831a908f141c69b4811841a05723d7c3c1071d0e061c08d228ebb08bc0ad47498c3e1894259846f0c72180a392c46f0c451c8e14f86368e3f0e9c2bd46fd8bfa180c2b0862484bf0bcc17b848f04bd1a861c180808d37108c484433f9b22184219dc33f097e0cea33cc49d0c6d198e1ec85ca8cbb19a433c464b893a18e2324c237016d17de21185f68c8f110c492425f880a097a322c34d061d17de18785a99a4a0e4a2d3c6c31ad9166e09e8141108d15ee16e85799a1a0e4229bc5710735144624d812a899f100c263c497019913062fb81ce8973110c18e44ad8ade073221ec56f039510ae4a885b51a650afe2dd895084fb09f413b82bf056e073410b43fd894a12ac25685df051233b21e2c3dd0ad20e6a1b8c6c902e90c5627784d685a3240431242cd87ca0bda164c74901890b16221856d07390af62368473073909860b4820302b501b6036843c849b01b4126425f80da0ff20b6c06d1ab5033603684ce815f01b4168408584be0adc130406d82da01b428382cd05920b1415e8a0b09c6137c4e88a150eba02ba036ca0b00da02142af8d8a810b283c18a8085143a03343038a04862b0334502806d0dfa15ac50582c5057a09642af8a1d02da0b3421583150c0e13846c1854b14860dc429b8722862b0c540b6806d0dfa15ac50582c5057a096450e864b0c8e0b341b8819509c2152c48a835d13e90c566c18a0a81df226443c407d81aa208a036c0cd140a282c07784d7143a0c5403e86070bba01b428786a101de192c3248647141e165c2cc84f90742074417c89ed1af626fa03ec0850c96191c16682bd1b0601f40c88d8880fb360c50e8085062a10540b6864b0c8e131c25c82cd057a0f1403e84c10af22274490819507de0d742a5869a8983021450e83150cba192c32382c5057a1d7412c851080fb360c50e83150cba10542bc8a1d02da192c32382cd058a0af444e88fd032a01f412c8123040e1c7a1e2cd83143a0c5432e841502da192c32382cd058a0af41db8579113a23f40ca807d04b20f141038666878b0edc1cf86450c92170c26082f7078915e629f80848983191432483b70b8628740b682cd057a22740ca835d073e0f1218ac0ef02da135c0668645059a0b1426086fd00da02142cd81790a1e0c52260c4c1059a0b2416282bd0eba3632260ca1d01de192c3248645059a0b2416282bd04b2130430380850dfa17142718d830a7e274439286628a2314fc47e4315862a22d2260c5a9141d0dc6331806c833b238416d416d913e355c06682cd058a06044508371033a1924455859b112605b46a785671ae626820b6c19d019a192c3248647059a0b140b684c10af224b4288817d117515e60ce84c102da03343258649059a0b14286851302f222da265c48d0522357a260c4cb0982033419b816d033a166c3258649121610ae29f8a0a82db2224446816d08561d74408856b059a0af40c884cb0982033419b857910fa28ba2bcc0ef0c9619242bc8d7d05b115e632286490b860edc6a786f51a0a21f42bd8a788aef0e9c3ac442b912610aa0b6c42b013205b406684cb098e130425c82c9057a15dc2bc83370b52157c2b083eb042e2a1c44a85a68b5303bc324864711c915e6444888d141e130426580cd066e033432382c9058a1ebc0f3896f115a15e444745a78b4e16a446e45778592222406686470996130416682c5066e15dc0f38181111a25bc4568d77111d15de07785769127169450a4845905221b406988ea8ffb224c3fe48418fb2211406d8840913f05b450e45bf8ef610b4081442b89961304066819d066e) (ReplayFast.packedGroup 6 0x18942ba86230dfa141c3e082290802050c09f878f103e0dd409984cd098617543b0873508b20cdc40a4181828604fc06b80d50f1e276c40f8375034a04f40d7808d0c7a060424287c10c6204cc03e85fd08b629d414589c30452100437587350c161d842ea428b828604fc3c789630042007c40984f70fed06be09f80d701aa133416581af0aba207a0d7c18101ae035425d813f057618e431b85a30516270c154845b104617b40d742a981ae1f040a1813f01aa1e3c1ba8485026618ea145c4bb057618e40a1813f01aa1e3c1ba81a50c8612143e0813d02660b0c2618141050a16dc40680bd1036027410f89a707ee175c31289a9136e01f20d7c13f0586130c22d8457104620642aa86248303050c09f80d701aa1e3c3e0813d05520a4408b8113051e0a2c0468803101a276c142881f13860dd41f8801f0e421fda06bc0d7099a0b2c0c0855d11e906060a080d70fa206bc47b840104520b4409f881d02861ec409e885f02660b0c26182cb067e226431186250996046c1378180899704f442f813f05221824046411b82360dd40d286eb056a03fc2d6869d0b420444062411b834a046a19fc1a5080208a4139833f0237046c08a82b50d3a031219fc27308d20dd40d2840104521bac0898100835f0b4406b81410fa204fc40e81430f6204f442f863109920b1c09982c3098618ac0d78227043e088c44188db11a213cc14288f5011a0dd4246833f0c4a176427b88990b4623a423483ff09950cfe0a087d1027e207409e885f026615d42c7858d11e6226423183fb067d0b4606b813d10be18c409f82c3098618f431f8939011a22642f682d0835f035c4ef862b035e05043e8813f103a050c3d8813d10be18c409982c309860b2c15a8d550d3a21dc6c288e913ba220c00f858511e6212c312889909e211a41e388f50a1e06060c0889a93bb035c4ef862b035e27724efc13d10be04fc148828b011a0a1446d462b827e035c40e813d10be0b0c261826b04e62344315889893bb05043e881430f6204cc15a887709ee23a243bc69d07fe20d2425c5750b1622642348610835f050c3d881a3034a220c27988f481af18c40a1813d026604fc3e481af01a6099c3ce80d7094612ac25283fb07ee0ffc200887110e621a443b87830b6e023416b88330dda068c0d2883f09ea21d2419c13d044e13dc41f42d789920b1c09e87850efa18b42d185d90aea162c16b45b789760aec2db86388f0704f409f82830512214c0bcc2850119035e09e81af01a6050c3ce87c901ae20fc00f81a3044e276c43a83751b4604f409f82c3059600ec0bc42c9844e0b2206bc13d035e034c0a1879d0f9218c4099813f0586130c41980d7054e087c114822310a621dc42784f310ea0dd4142808d0b72168c2dd8873091218b43c18735136a18ae2c686248b7304f409f80d3050a02340a1879d06ea099c2648133046a25444da88790bfa15d454286110ef21dec29e87350c56229a142c4bb057616e431c40d7835e034c09e80d7050a0a0c42588530e43055416582bb032113be304862481af06bc0698143027a1e7426682cb01ae069427742d78c2221e206bc1af01a604f416b884f0f92050c3ce81331066099c6d48dab056a20d443484f510ea10b437687210efa035c16184c313ba18942ba859510e2118c1d542d7826606bc069883304ce36a46d587c905ae03221d5c0c9020a0eac00c891893bb06bc0698631027a04fc16182cb136a21e41e3850f02f305e4420483580420322419c13d0c86190443a84f310ed0b5e09e81af01a6133416582d70c8613be2ae887485af06bc09e80d30f92050c3ce801901ae196437c802110d207441338631099204cc09f84cd09860ad42168105108a20cc43882d714660cdc277850709ae24042b683b4906704fc0a083a1012d06be09f82c3098605040d788350c4a20cc4e5c58d0b16025a164c01f03460b240644833827e06bc41a87c9106608a420089ca93a7169431649cb827e20cc32084c3058618942ba813d0fda0a1c0a187930266133416585d50aba1d8c41881a50dda09940bc87fe8c1312ec15d85ed0ae618e20d7c13d027e1fb414381430f261f242668269139620cc11484010c1206bc30285fd080208a431f84bb02660aec37687630ba6168c31c4609827e04f431884bb057629d44e98635011a04f409f87ed091a18fc0a187930266276c41881a506ea1bb437587630c1217524edc4cd059615724e9c63f027e050c3c98133099a168c2e987630dda06be0d081a50ffe06bc41849cb8c0a1f244e585fd13a5275e2c7882c93a718c409f81430f26258c010801f104e13dc3fc49cb89760aec31c813d027e1fb43e481410b7216dc40780bd013a267a318c4bb0576176c31b8630938b050c09e8799034a21824e1c13d027e218c06a882080fb04f409f807c8f8304f409f81410f8203543e349bf9066034c43b49b581a611a443c47c9827a04fc0a087c901a61f1231dc641045210046ae463189860b0c2ed8623028604f409f84cd011a26bc38387b1136a18c40d081a50c7606bc47a4631827e207426182c30bb6188c47c846904e604f442f848d052205043e881430f6218f409989bf0dda1e1431889c311ea169447b84f111d20dcc1ff86ea938704cc376874f0286229c3d849bf827a217c24681410fa2050c3d8863d0266)))) (q (q (ReplayFast.packedGroup 6 0x23a41138877056901c606881430f6205043e8813d10be036406b814901de18fc23480fd055e068c0d2888311ea13cc296850d11d610041b7803d00e21d0435681151b56031207ec14901de11a40a187b1027a217c06b850b0976133413588f50a5a23ac1b7803d0b0e198438580750662012402780fc8b0f050c3d880d7029203bc13588f50a5a23ac06886af020909ae234863f01a2050c3d881410fa204f442f80d901ae142c099813f067e0dd428689df0ee61d343a7853d0b5a1bb42c4821f110613bc27b828511d202341ff848d0e5d052606881430f62035c295853311ea23ac01e846702921abc038414982861ec41ba81a501ae142c25d84cd0cc21c2c29e85a10662154c024834d01fb0c1c1b288ee81a3036409e885f01a2050c3d881410fa2035c16184c3055a09bc07e826b04e6226c46888f90a56148447a8587003e00840a4888311d215d43a386210ade0c522c3c1430f620dd406b850b00f216b469d41499136035c29088d102861ec40a087d1003e008400c888311d219543608149062a161c4e346098c2a0dbc6c840b3834a0dd405945bd827e050c3c9881d01b2035c0d081a50ffe14ac2a245a98a521c1a2cac3750e961dca2a3c0d90b2a035c49285750a1604f409f8141067a02344e5813d027e1f84148848502861e3c3e0807d0e0e116c30687710ef21dfc29e862d0b461dcc40f84f30a8e1fda2cac0d7124a15d406c850b028604f409f814101b603843c487bf067a02342f18483051216443f982690c1e1dc43bc877f0a7a18b42d187730fde13cc2a387d68b23050409f89ca83b304f409f80d901ae249419e808d0fda0a1c3e48575026609044d782470b1a202c1118d551a8e07622a2c13d027e20c40698874804704f409f80d909760aec31a808d0f92050c27984f10b22151400f80230f69164609e813f0ff2034c41f45858bae16122c4c01f044e01e407e86ec8b0b050c3d881410fa213cc4418547803e15164b1895f0c522562286c0d90a1a23da077c0d9027a04fc077450f851218b2286c13d027e26fa277c0d9027a04fc46d885101aa2032265c1d70cae0e3a240c13d028202e220fc0d70a061804301841d8a0614bc44243fd801a33da1fac5691a3d0cf625d82bb0c6d0cde26d85d709f10b4626d85d709f50aa62d4830c830318dc0bec17d0bc2177c43d417d8f4e217a06cc13d027e03d44d940d7827a04fc07a89b3030204fc06b80d901c2050c09e80db0f12276c3f78375034a190c0a087bf0c62132416382c3099a130c0be86250fe6116c13482a9011a17f41448a7514fe14342a287e50fce0b441fb83ff08021fac3f187f10bb213ac2d98d2d066d0b4609e8141027e1efc26481330dce1bac3bf821f045218b43ef87f10b462542154c13f01ae0364070813d01b6130c16186250fe609a422d818102861e244ed87ef06ea190c31884bb0266133415d86390c6e0a2c2b386010dd2141c6c286130a1a0cf43f2428b827e04f40a087bf07ee10043f585b70fe105f60c0813f01ae03640708143027a036c3c489db0fde0dd40d2864302821efc31881330aea05f43f9845b04d218443bd873507f60fdc20087e90fd61fc42c785b70fba023411183fc82fb15d40c0813f01ae03640708143027a036c3c489db0fde0dd432181410f7e04cc0be858d0b2a1fc43f482290802115c4dc872c82fb130c1618623030204fc06b80d901c2050c09e80db0f12276c3f781a50c8605043df86310266133416582bb0fba098c111828b011a1bf41448507056a1bb42d687850c5e151c3ed81950092168419e817d0fca00fc420428b827e04f426182c30c4615840a1878906ea05043df84bb02660aec31c85ed0b46135c2aa85890fd21fc422b863a8303035c06c80e1027e04f406d814109760b0c26182bb08fe120c20f841d09021fac04687e70c7218dc2de828b0a0e135c30086250b22164c04b40d9828604f426682cb03021e6406c83750aba218206cc4cd0596157406b87c101b2270c2008133027a04fc0c087e108ba0b44154808d09061cd43a681430f32218429f88a68553035c3e080d9138604f409f81810fc2117425d813305760aa431c85a30c750eae34f80c88553035c06c89c3027a04fc0c087e108ba1f0423f841f083a120442e8859080204f425d82c309860aec31c86370b4616f414585070c02135c31285750b2222846c0885a851712ec266836307b2293206cc2d1027a060406b813f05520a2c06c847f090621742db808c85a304f40c08631027e0b0c261863d0c7e24e404684ef10c90a2e09e8181027e035c3e083f707fe217442a85b7011a0a2c27889c5027a218415481430f320b2c15d84f7107a007c11380790d0616b4362874d02ca0fd40a8854703222122145c13d02861e6409f87e1099a130c01e828a855304f40a18799035f0dd41b9886109e2215206cc0d7027a04fc0c087e108ba050c3cc87c102661cd437484b10ef6346c38e869f01b2218427984f1107a2154113883481b3035c09e813f03021f8406c845d0f8218c416184cd098606bc2ba862500fa0f1c286828b8682215a0d7c13d02861e6409f87e10586130c45988650c4a162c2c6885b109a088c13588350755060606b813f0586130c0a081810c4a06bc4e589c2835f04fc06b80d513b6121409e81af011a18f426182c30302) (q (ReplayFast.packedGroup 6 0x8c40e80d901ae04f4321863d1272151404685030bd6149426b4105828204fc01187c5043e088c407880b050a034207fc0c5027e008c40e80d9027a1fb406e828702861e4c07780ff0942119403a8105011a17f408d818100ee19fc0a4877f1b3906060a0813f0f8a050c3c98021003205d648c8a32829301d409f8023103a03bc134863f027a1fb414381410f8a035c28584c9058e04cc34085ad1b0a0ad430782290aea1764286411b827a04fc01181178fda050c3c982cb0576012402681951011041609f813d01b203bc07f8465108a008c25d82bb020a20ac32586370ace107a082c13f004603bc07f8461105a04f406c8465108a128440e82690c7e03143f6828702821f140a187930266013c467880f050a1434114864d0cc21c3c03b8021104e1d7c3b5830705be0d4a07fc0ef01fe01d62ed84bb057604f409f80d901de008c03a881c81ff04fc011881d04d218fc062813d0fda0a1c0a087c501b2035c28584c9058e04cc30987710ef61df43bf86ed043e08a4111880f0a1a202c142808d091a18b439a85a307f6275c2ec40c5827e008c40e813d0fda0a1c0a087c502861e4c06c80d70a1604cc25784a706de0dd442285450a5a14a40778271018a184c3be86ed044e08a43fc80d389e61432062c0d9097604f409f82bb0bb601d62ef80718c6e0232011c0d901ae142c09e80710f92034c06280ff00460a9c12287830a1a100403a80ef136a0f1c3bb8dab0192036403880d3027a050c3ce87c9018a03fc01182a701ae142c1228075136a03bc1e3877b10ee21a43bc853d003e20fc27a87730a8901d606c80710f92034c06280ff00461e0c2868401027a04fc0a1879d04ce035c28584bb02661334082854506ea045c420853310da00f4233811b0e9a16b4386873500ea0cc41a58049060e0d94437411b828604f43ce83750aad045e1ba803b02ea1b243a28556820b04f40a1879d0a5221b401e896c81ff050c09e80d900e2034c3ce80d70c8618fc2a288790a5221b401e8934818b050c09e80d900e2034c3ce80d7097604fc15d81a1034a21042a2851d0a56031431b863901fb159c30040c5828604f406c807101a61e740d2854501ae04fc0d088410a5a21b429589b501de099c285817d078e1dec2168104804704f406c807101a6099c3e48133027e0b0c2618023094612941fb83fb08020ffc43988710a1a21a42db8833011a1bb416b85db135e162c3104023827a036403880d30f92035c285813f018a087c114822310a614344278285011a034407789b50bfa26bc1e3877b0ee21dfc07e848910e616ec01185b90a8903f60a1813d01b201c4069879d02661cd41ba862d0a8a168c01140d181ae132416184c3046a16344968620818b050c09e80d900e2034c3ce82670f92035c2858133027e19346aa82b50e1614f443b80c50592034407e86eb136a119c42285290166151207ec0d900e2034c09e883f10d2035c28580fd0aa613d42a240fd8942012409e80d900e2034c0a1879d01ae142c25d813f099a0aec1a8886f06ca0d9c183850505de21cc244808d0c6e18e42b38601083a21b401e833081a304cc03882671aaa0314376877d0c9a19840a1813d01b2034c3ce80d70a1612ec09f82bb01fe01d4250803b007a2104422853301de184c2ed8180818b050c09e80d900e2034c3ce826701ae142c09f836f06ea21142a2852d108200ec1b8407181b2035c0a1813d026604fc0a0885f0fa21ec40688071018a03f428686410802045c492833d011a0a4408d814911e903fe32686eb0cc203fc03a411782821f4407e850d0802190406280d102861ec409e885f01b2035c099813f0586130c0fb88f5067e06941ba811b11f20a4408b81130c4202341f885030bd6007c0108883062a23a20fbc13d10be036406b84bb027e0aec0fb8291011a0a9631b863904d7159c69941f782821f4407e850d0802031403880d102861ec406b813302931904285873b0baa23e43b1852b0dda068444d40fd818a01c406881430f6205043e880d901ae142c09989df01fa24dc05988f509e6220c00f895a81fb03644ef80c500e203440a187b102821f4409e885f01ae142c099813f124a0cf4046863d01fa23d40d2811b0dda12941fd877d11e618542c588f881fb04f409f80d901ae249419e85850119031603880d102861ec40a087d1027a217c06c80d70a1604cc09f82b1043e08a411184ef0a1a2344142808d091a03142c6858f01de23cc23483fb0c2a051c3bd803b007a1cd444d884506ea14b447a40c582821f44114850d043e13bc1138883055e035c26482c3098613cc21588f50c4209ac077407182821f4406b84c90586130c2ba80fd11f21884038821f045213bc215850c80e3050c3d880711136068406881410fa2036409980c50956129420081f70a1a10b44ef82b4818b035c16184c30aea03f447c86210a06050c3d88071113600ec0d081410fa213242be88e9018a129c2318da311e6007c44183b50ada0c52062c1430f6205043e88071113615f4474803b0342034409e885f01b204cc0fb8d930d5a10b400f8dab1106031427b81130a1a190415a40fd82861ec4038889b007606840a087d1027a217c06c846901fa143420082290e6e044c15240fd82861ec4038889b034209ac47a863f01a205043e880d90266277c27984f11106) (ReplayFast.packedGroup 6 0x1d406a848500961f04200864101ae04cc08080710fee03fc258869f028604fc3c787c1045210040648021018d03fe01180d900ea035409f80710fee050c3c78373018f13d4409407181ae036401180d50202050c09f878f090a012c3e082290802190425d813d02660aec07f836f102a14a403e80c70bb6177403840c781aa04fc0a1878f02661f04242810101fe0dbc40a852900fa14b4138801f0346142c062861302261ddc6d580c6820304fc22d845900fa14a440a40ff803e068c069c10509621a2403b40c5828604fc3c7850b0266129c1b788150a5a14a4138807d0dda1df430940758096036401187c10452100406b8143027a04fc3cc87e108ba01d441e801f01a603141b7837510ae2184077c52d108209bc01d8d9281a704f403a883d02861e64025802301b2035c25d82bb01a60dbc1ba885710c218e431b851b0a5203f2069c7c1027a050c3cc801f027e1f8422e82290802190428581330586130c1d5877d096210841e3807d0c4217ac6994075804604f409f87e108ba050c3cc804b01b21f0411484010c82035c285813300ea023424180c300f22152062c0d9004604f409f808d018a120c3f0845d00961f04200864101ae142c26484bb058e04cc16184c30576050439a877b078e01f43108503125a180c2b7856d0202026410b83eb0f95031616184c30bb618843834079827a050c3cc813309ea01e2061c02106e602f61d584b080eb01d406b40798b2a218203ac4bb05760a92025c02301b2035c2858143027a04cc09f81410096035422e80db0f321f1c431807509ee13cc42a81af10c20ffc32187730e9a21dc39a821f090605e427740758046036402580d5027a036c43181410f8e050c3cc80d7027e20f400f8075124a0cf42c8808d0e0e258a03ac0d90046012c06d8141027a03543e381430f32007c0d1886301ae142c26482c7027e17640d7807500f200ec01e884110ae14cc29188e500fa16c42da85b30ace05f43e580bd135901d609e81430f3206bc0a087c7003e068c11386830b5a36ac3a6855710c213c407788548097008c06c80d70a16050c09f80d3018a012c03a87c10f1e030c07f837506e6207c278881281ff050c09f878f0fee007c0d180ff00ed030e0a1813f0f1e1fdc00f8227027a1f8428580490222013c40b8117103e1dcc3a6869d0185045e25d84cd09e20d9c4a0811587ca0bd207fc143027e1e3c3fb801f0346089c34185ad1b561d342ab881f09e2204c077c3ff019101d601180c50b4603640a1813d027e050407087890f7e03bc3eb82270346007c03a87ef09e21f8c4ac83ff06e603fc3638165022a01dc3418dab019104560a8813d027e0b2c15d80490312065c3ed40ff827e050c09e878906e605043df83ff097613342d686e100ee0bf402482df069e0d9c3f34075827a050409f80d9004603843df81430f12007c06b850b0ee61d0c3a6877f00ea0a2c04685e30a1d01d634e82270191012e06c802301a6035c285807509ee03fc0a1813d026604fc3e0878f0fc2207c40980df090a190c0d283750ee60ffc010874d0b5a1b8439a807705fe116422b804b112103fe01180d901ae142c0a1813d026604fc0a080e301c21e243df87ef0fc6190c0d283750ee60ffc010874d0a7a16b4370807705fa0bfc00886590df203bc397845912b903be01180d9027a04fc241847f011a16dc3f540d3827a04fc4e180e10fe1031601184c9058e151c2ec4075827e01d4279882080eb008c06c813d027e038427987f0804703640a1813f004620743c980c5034606943fc854501a6035c01180c501b204fc40e81430f2606942a280ff0b7a03bc0d087ff0a5a20a4232836f0a4e14740d187f90336202415782b3027a1fb40a087c50a1604cc15d840100ea031c04c809d022a203c39a86ff0ef61cac08d880a80eb008c06285bd01de04fc0a1879303421ffc06b80d9103a06942a2852d10521194156850b0d2e361403a8612820b044408c8d95018d03fe09f81430f26068c3fc81410f8a008427a8826818b04f409f8023022e0312068c2cb05760652062c0ff027e008c40e80d9027a1fb414381410f8a04cc16184c3018a176c12086210aea0cf4046863d03b214342008229137236a2062c13f0046207406c813d0fda03740a087c502861e4c062801f0032195436080d104ca052c4de40d1828204fc01187c501fe050c3c980c5003e1fe4010882709ee14341148641103a04f43f6828701ae04cc15a8da90d6e352c0688503020a17ac18a410581ae140c09f8023103a04f43f6828702821f1406c82c702660aec046892d0c0612342b78121119e026410b880e81a3050409f80230f8a1fe441384f70a1a08a420082c3098618842ba85d4818b03fc062813f0046207409e87ed050e050c3c980d709920b1c09980770b5a03440a4850d0bb2041411a8925101624e413182b4829304fc0a180230f26031403b85ad01fe207409e87ed050e05043e280d7058e04cc15d864104520fc415a8099013a0994131880f0ffe202c10b85210a62046e0e184d681a304fc0a180230f26031403b867f0efe16b440e813d0fda0a1c0a087c501b2168c068850d07e2027404f8115101e20bc31685c10119034607f813f0046207409e87ed050e035c099810502360ad413282630ffe202c290853101a216c426b411b827e))) (q (ReplayFast.packedGroup 6 0x136c5f8454789b630422a2c10b012d14f626d8c568a6b171c299c29f0cf114c6197852a8a5b0c0c1e782f48a5705cc3de40d190fa0d740684529806e10946774229806e08a2293c3270a1d115e01b834908ae246a292c2970259148e1e085768a43136c61c451f89b6331228ec4db19210ba617487508a37136c639451789b2136c660451389b62f8a287c037084a349c286c3a70dc513c633a86c085cf0e9c17344ef89b6318a276c49f0259132e1978173008d131e1d387ae85d700bc32c42e785d60b9c44644b9865e00bc48c44b18222116a257c1d7044d12ae0178654894f30340b98af8894b136c63c44a3805a1952250c02d1231015e33d805689070ed404b447d88920c7a233c605057d11960088d9a88c71384623446191ae1b3222dc247124d115e008897e88ab080c0ae4453812e07440a6442d89c231e2215c4e117c107de1d381f688431c4c681868d083f0374056441d8422056a20ccbef09c62f4220bc6d50edd100600a83c102f90ffe17d83a7042f085c16d43f7874e031e2128037018d0fc625984bf06c50f4628b86f2878f138464d43ab854204b21bac0150e2e1eba1b9c74912e90dc64d286f286df12cc25e83e886a702bc6ac84c907d10d2e2488d38867f00dc59f433d8dee33c449543318dee342418ac9a305b50c261ed82f485ff0c9c3e942fd89c62dca172c31f0636123c236844e85af2d241d38b44859313845ac42bf829e146439986bc856b34041c742b3904a1b62158c5490bf50abe17d8918855b0e9c5ad42a789a6056c0ae816709da065415185c4854b0d6c44941a9852606a2145c4d3079622541cd4289863e0ddc2634285840219240ad41a9852a057203fc1a900fd09c61e5830305e909a60f4815684cf053435586be84cb0a8c31b4263832a056212fc6270b89091632d86d5043d090621287f507220be444441cd931a0c9c37c81cd11c508d60eb821e839b1b540e64229884a0c32113c6c104471b4c10fc1cd0299085e37a8d050f5d07de0eb838f0996076638886b90dde053c28982dc839b057c60c81ba835f08240e541a589d6171a0d1c71b0df20e3c17282da8337066c5a441a1802605e20cdc4e316e9065e2e187230b8d062618183d105e906062718b5882ff11ac239831c82fb05e438d875082f300dc32c4175884a1b620b2c5ab0b0105260eb89e6828f110c04684cf063d04ce23580cc82371ae43658cfc8233109401b8cf8822f0c241c8411383ae225a082c3b703d217342e3410183ae2d6a07fc6d3082a1bdc18e832105b903f60df85e903d2189c2e540ef8bc2160a06cc44f0031035e0eb80d3848e109c68540c9882a0322068c25f063d0326190831c818f1c5c1c8404580620112062c29302fd030e01a85a6817b09cc0a340b588d222ca059c571073d023628384b880fb0a7405a4079880e0afa03bc571039d01d62b881cc80e311f429a404b88aa12cc229402384220572010c56b0416072a00fc27b0bde188200cc4bb027a04fc15d80d701b2007c04680190c6e18e428180fc803304f409f80d9003e0234011801901c2036c06b81430f120cf428185eb083a135c3f28531108200fc4b6401f80960364011801901b604f40a0813f01c21efc114840102861e2432080d70a1604cc2f184830512007c3f9845b04d2184c3bd877d0e6a1bb41b7837503421f943f7852d1081007e00c82890046012c06c80db027a050409f80e10f7e08a40a187890c82035c2858133003e11643f285290a661fbc42082650165007e06b80d90046006406d80e1003e0a2424185e3009604f40a0813f0f7e100432081330dce1dfc4e9401f827e050c09e878906de0dd43f285290fdd006602586410046036406b8143027a04cc09f87c1080208a403889250032035422e8799067a023424180c3004604f409f80d901ae01c4492801901aa0cf4046848302861e6422e857500961f0420086410266007c1b787350ec201f200fc02301b2006406a813d027e035c0388925067a023424181430f32117402587c104521004320850b10ae007c077813d02861e64099886106ea02f200fc13d10aa050c3cc84010c82007c03c883c8033035c038892501b2008c3e08143027a04fc3c787e101be01d4010801900ee116420c817480ef008c06c813d027e1f840a1878f0f82035c0388925067a023414884850aea012c11484010c8204cc03b80c50ec21d8c39a86ed06de0dd440a881f0a5a14a413840c5880201f62d288a080ef04fc0a1878f01b2008c3e080750042204c00f87f7034a13d440f4075827a04fc06c80d700e2249419e808d00461f8424281430f1e15d402587c104521004320850b026601d403b881f018a0ab40d087fb0a5a14ac40a860900f9031609f81330f82050c3c7813d0fc2121403b881f0522034c1b780c50b52205203bc1a506ea034a03ac0d901ae01c449280230832105c08e8a6a80e3050c09f802301b201d406a878f01be1f0406b82c30986031c22d8459082e01f440a86210a3e01c400f80c90fed01c606b80d9004601d406a813f02861e3c038881f0a1601dc024804d01a2200a064c13f02861e3c01080191026246418a856d145101de0a1813f0f1e0dd40d280770b5a3522063c143027e008c06c807501aa1e3c038881f090a012c3e084010c82035c28581330b2901c609f802301b2) (q (ReplayFast.packedGroup 6 0x32042af83f90b3a1e4c282827f05de189c31142e5877a033c1c4862d0a7e157c2ce879303a209fc172867d0066003404c86530da21ab233ec4e316950b961ae88dd0cfe16b4179852d05ca0c042828627019914fe2718c2a8427039c1d383a1084e091c1098c63082f157c2ce879303a218140de84170bcd084e1d3853f076e084c33f870b048e109c5ad80330b1a2b0a109c2130a7e0edc12384270cfa162c5a8467d87421f2c2ae855f0bae0fe42ce87930b86141413f86370966188a2aec3a718ad14fe1098247084e0e9c06781b5072601cc33e87150e3607a429f87690daa179c0de854b0a9a18140e888670fd202145ad8c5706ba0bcc47884f502b5084e12384e3084e0e8404c81b50aba0edc3a0855f0bae16742e385c30456084a3a0c3a70712306c33f8ab305ae00cc2c6455d848e109c1d3839300e61c5438d81ef0ed21b542f381bd0c0a07443f48c10877b138c61240e78aba039c0528c6681cf0294053c3b718b60bdc2c2835d0afa2d7a052c3bd0776109c123889f01a623b438a87110e3618fc13686a30dde1b540df80a7014a0bac073462d89c6307a073c0e708d20b7416d836d0e8115762ae87ef09aa319c1c787150ed2109c12380730bd218b431d47ef8ae6319c31dc0d317b6075c631455d81320e243f784d50a0a1fcc0cb82f91119065e2eb83370c7613fc0d982f30aba12dc26283e9032d1fce28287f30bc22f9c21388ed17be181c5f147f38a0a0e3c38d888d0afa0be43f987f705e60d745af47f7997607dc65947f381ae2d6c62b87f186ba0bca3f7c5730fdb0e3c38a87690fda17845f384270bd22f642a5854d10ce03445a047ed871e1c6c3ac857d06421fb45af887d18b51fb606b8c5710fa2d6a3f5c24701451fa62af88c08fc7185c69f47e1877e22323efc4e518c91f6e65384df19451d1e2b087468b4f141c2d3447d8a0e11f2230c4e118c1108626f8ca681bf00541e081f30ed6108407180df08c224f2210c015078210841c947d18a0a30d23e5c20f031a05723e4cc530a0a313a3e2c135027202a23e0cbf309be2fba132c4d502ba17142e3849904c916de2db871a8f7f13fc0d9855c8af315e44c647bd89c231f23dac4e1186d1ec628285728f5f13a43d3c4e1181d1e76603879989c631523c9c55f0bae165a2efc6d10dae177c0de478f996a138c60d45df8bbe179a3c2c8d9183a138c2738cb68f0714142ae477f973a137c5cd477d98b21dee26f8c548ef3109c65445538026154c32a47779626137c58a46fd874e1bf23b9c4990c651c8628287208e17157c385477189be2e423b7c0350ca91a463408c6e8aa70f0c3488d090aa50ad61e183a7056a23fa3b5c3c303e6194c6b5868f0da202b4070893c8ec7137c63c476189be31c23a7c00d006a1c5a3a6cbe509be2f823a5c5611a651d261d385b70b091d1e30b859e8e8b139c3a245118a2204ac1ad82f68e8b138c66a474389ce302239dc9cf09c6282239bc4e315811cce2fe8c0a8e5f0ca43e9472d8daa16122dcc0130b71163600389950ca635ac35186d10b191cae212870e867f00d419f46fd8dfa266a391c3a70b091c861aa835b019a0cd421c831c8e3b0ca416a471788461c3e32c8d6b0e1220da386c3a706290f2646583c881af0e9c06b470b8bae14ca383c4e3177d036615d84c30586096c06c46ff8846248237ec423068624222e8cd650ba11bb661b86e389be30ea370c4e719951b3624c8636853f182414f8c208d93091c49e800d006625f2363c6bd0d8b138c35fc4e718f51af660786af89be304a356c1bd0376091c5c981ef18291aae27384e319a117ae37c87090bd51a7e2718cbc8d3b182c60446979786137c5df42ef85de15ca344c4e3186d1a0e0e88ce88d03137c635467f86ba0bda2a9c55303e919e6019800d022218d631a86528ceb319c2b08c628cc3137c63e465789be3182326c4e318f1192e0e882448c9318142f34643884e091c2c5c033001a04442c586528c4f1c94313453589aa175c6a885ed0b310bbe26a863b0bae0bbc29a85c288cf0744233463b8bae0cdc27f81b3121d18d634780ac8c63137c5f2462f884e19f429f854b11e118b62eb862b83d2097a313c4790631189625f84b706fe113c18c46158062260a308c3c31ad5183e1e182b5127918362af859d8bae1672305c4e318c118262738c648c07157c2eb85c28bfb138c63545fb801e1f4a2f7c3010ab917ae19380371255028e07580a3037d0a7e26f8c2284270a7c10945338b8e170c29982f68bc70a6431c45df8c0a177a2f0c24717cd177e0e8859e8bbb003c17f42a3854619e20f3c14109860b0c09f82c709920ed40f345d589c62f822e0c1ef04a516f62718c708b7307bc4c045b78cb61b5411a45b589b2314a28dc4d90a3516ce01b8c628b6322f416c459589b216521acc36106b203322d6c3df06c20bda2d5c0a70375045e37b8d09022e0b721b8c37105b90ace21282b28b53109401b865905671c6c3848751076e0aca2d3c4490639169607d80968b430504161813f058e079a2cac4db196116460178ae68b1f0cbc016889084530c9c114458d81d602940df458b8d4a03aa114c2290fea1c0417c891e8b13001c559458782223512064c0c905b9034646e80d08b0b1c6c37c8314819303241c8457d801a25fa2abc24718b5154e06f83928a93) (ReplayFast.packedGroup 6 0x544274879c81930e9c064419f86f218920a3c507028d02f631f80bc832f136c3f4417d89b61e4a082c50718c1038e2b481ae81bf136c29a40d7882a03e2053c4e315d9028620a858a80e701cc06f840101423194050807301be029c0cd80d7005e2c3a06bc0df002a0f046b5842709c2336a053c0a100e6037c052cc7f07fe2b12050c0730142100423040a180e60f0405084db09b202941ff8abf03ee2aba052cac3002a0bec63984b91619028603982df01320e2442380a10abe15cc282819705f2085c1d087930b3a09fc31184bd097e0c12050c0a117c60ffc55740a1885a0ffc06b84e9002a0f041d384c706ea1c6c5f381d7142e286c349865b0daa05340a780a1037a067c0f581ed047e1b92050c41f037d01ce05080a701c60f0c052807301c2001c0be865681c3137c5604073871202641e181f300e619e40cd80e116bd029607183c3014a029c05080990712041407081d9000e1dac0be8213805e2c120eccac30e922aba082c3c303e619e454980070ed600bc57140e3814e02840718ac5000e16a463240ff880e0faa071c0e3014202640538389033603845ae86431905038e05380a101c615f42c283a718fd038e05080e301fe001c56240ff98fe0fdc63240e381420264053838916ba0386068867f06ba1414179830106060fac259848f06820c6206ec0071571029e0538ab9000e1dac0178b02814f028462c40a581c2028405280a701ba137c60740dd8786004c2a9876b0da624f406e80e30e05029e60984db002603fc6328105006e05e41d080a70b721c240e882470a52320c3a38c7481ff03fc641819b8a0e240207fc1ef084e091c039858b076e19fc5ae40e799ce239a070c0a501c20e9c07380a1048203fc3a18105184503fe1d3850701fe0f0c0f9860f071e1d6433c871306421a3443e80dd1685041600980c718c903fe5f28c13074e1cb408940dd802607d406e876a81c3039c05080ff18fe04142d980e10ed504161e181f30cf2141c0688b5a8203004c2d440ff814232e42738c1a81cf028407f80e7074e17843078be481ff028407380d7056a320a073c0a118fe0f0c0f98073190102963c280a181ce02942b380a101fe04046998abe8203175c26d8037000e1f540be80c70da60edc1d085c71226167207fc4db084a0c9c294857902321c141d086d11a0a16743a881d10b55039e05280a101ce03fc00385a881ff159c69980ff0a4e2afa07fc22915b9039e0508ab9000e157406340e180261622052c0a1014a03841598179000e2b1a070c425006e091c15986a70daa028c0bc40a5814203fc21280370202152407380a5074203845fa40a5814a2fd2080c425006e0e9c28680c70e2a1c6c35186d50fd62fd207fc0a1084a00dc07f80e702020e8462d80e189b60382080c4db014a316a07fc0d718b5039e65d82470b1a2b52070c247082d029e00985c08143028405380e117b6039c3a484ef01ce1d24130852d0ace135c63185d701fe0e843c985ed0be2186c30c85f30b86171400c83df041e0334057855b06020cda07fc5851576001c1758b0481cf039c26d8c63074e1cb407f40e78ace039c2c283a1074e318c2ce81d1181207bc0dd86cb0d7205340b08aba81cf1b540738c6301ff044c60440e78afa1b54349852d181227e45a9801303de19640df81bb01ba0744056859d076e0ecc1ac82f681c302840538c4e81b70e9c0eb8581071e04140dd40d389c6328a053c507014e211c26d80d301a20a9c0f480db01c203fa06dc50701a2036c2c283a70a0e034407340db8daa15f408081ba81a7029c42380d301b503861d3851281931c6c37c80c881b7136c06d83a701c103fe2c2857d1681038628380d101c1039e28d8b5b161a14c456140d3814e211c26d850701a2034c1d38c1109c61292070c5850afa2d0c00982eb15c5036e5e984e31801034e2c286d50afa034c0898b4281a7304400982eb1619029e2838901108e136413280a70a7a2f6404c80d30b6a2d44006858f1605034e0eb85070ace1f2c06980db01ce16d206dc23d0a0e033c20a80e101b60c7c18e860106be11e43ad812d12ae0a043ee40e783ae0e440ec871881a7075c68580ff19f9029e3c78c070026106408986d309562c0a052c5d70abe091c213889f01a61c5438d81d10ed21b543f481bf0c0a07a412f85e48143028463e80a101ce136426d80a5195233345fe8cc303ee0edc05340a589b2136c26880a51902029c1d383b70fd9029e26982f509d614ca052ccbb17ea0e9c05387f68143039c05080a50a3e035c5fc40a589b6134462a80d1014a084c5ac40a5874e31e2050c0e709b6028431d83a709dd0286123842709b2136c26880cf013206d40cd82d701a214b413085111a52021405282ad0066044422d80eb0f8e1a8c05086cf037d0b5e26880a504cb0e9c29e40a5814a1fb20cdc4e304ca034412384e3084e0e240cd874105ae0edc01984b08337091c213821311da066c3038b4684cb2f4406b8c1a81cf039c63e80e705ca091c21382ef048e227c38d86d5037e07a45f0826501ae31e2132c5d704ca0fe2172c247084e0b94177c3a1074e105c63c42e5848e227c38d86d5037e07bc6074213848e109c019858681cf039c1d083a704260b941778a5d199a157c2eb83f90b3a1e4c130826504fe083c057816702b206ac16842ef98b6))))) (q (q (q (ReplayFast.packedGroup 6 0xf201dc04d0076169c4d9403f809a00ec2d389b3009a00ec046803f13222374354403f8076040c16582bb00e600fc46e898f032a264c271898502ba08240c7403f8076040c039804d0a0e0c74046804f099212ec1f4803f07860f045238a1f148223242b382ef0412130201fc03b009a141c18e841512da00bc08189f1002a35aa01dc96d021a26cc45b81030a6a00f4137803b0136013401f89311a0d00fe0818535007a09bc01d809b116e1954369809d009a04fc0a0803f11220e8404b81d103c211340dc89e4807f04f409f8d6903cd00f601f803c807704fc0a087c3028605043e6803b0f0d00fe0a1813d027e00fc3f2803b0f3500fe0a1813d027e010401f8788821b04344b682eb0e1200bc026813d027e14d4163825713f2280c4de832902e61ff418642c7821a25b4017804d058e26f40a0813f012e074467285a102e615bc6998a02858f04344b682eb0df20e8416e826f865227e212bc4dd0fc504360818007129501d60818007001a24fa026c96d00ea013424140a18852162a026c07504de12ec26682cb057614d40508637021a262c0ca804c821b282425d8143027a133416582bb11c20d8c031819109be198a050c4bb027a04fc261844b01e501d603a826f027a04fc050818701e6105450c89ff0206013c25d82c705860b2c15d863714120434509873b04120bbc1a988dd1a3a0572050c257136601d408182c3057609744c580a10031063e26f8998807b050c09e813f10861f6401e879680eb09bc11e83a900ea074400c88bb097604f409f82c309860b2c078845103c218840bb89bd020625b44a5800719ca05cc5018505031d0ea600c84bb027a04fc26180f1089d016602c865084df0b0c15d8259027a04fc07882c3057609644f28483003210540818a191366091c2c5898b04af237448589f0838f004432a41bb827a04fc29e80f2830f04f409f8186831f136429d4187888a03ca081c04f133d03562b385c680a700c43a940298a9200a2028c34d02e9013e0dd805312e2013c2cd8053115d013e028813d027e013c07988c30b36014c0a084a901720edc4bc896912ca25ec49d8425001235aa029c04f0032050c09e82c305960aec02980d504ae166c48840d5827a04fc0794053931614d40278099058e050c09e813f05860b2c15d8053031e05ac4e8894b137a058403587a30f161e543d0879f08ba09bc06a8485030e040a029c1bb0b362792026c36500990146027801905760b0c09e813f090203cc12e8507063a050405b81c700a612ec26186390bf2135c29781eb1229013e0a1813d05960aec240859b122212042cd804f027a0ea425488fc809f04f40a089070902166c0278051001e002449f40518902166c027848100a615542738a66809f22ec20a89d9130a147c6b5404d828604f409f804f0b9e0134445803b10090136026805110d514f622284490a7912060dd89e4842b0c8448c41bb890206ec254813d0282085405b8211148e137c5204215837606d4163813d0576050410a80b8890312040dd4215816e0f7410a448189020f7427084e514f5156e0b08ce88a7f25f467e41bb83760b7c29f813d028202dc10888d30375155620a88bb1ad514fe26484bb027a050448e43058a0625820ddc55d0a7e06d409e813f02820c1405b80b90ab607a41db81bb07420e3c38d86d5037e08f4078844d01b2141c2b0855512e906ee0da813d027e0b0c15d8141012e07440dd86d31a120e4c20a801901e6095a182c4c9097604f409f814113820c1404b848103a202dc1f3895303d20844133816113a90c162ae85750a7e132425d813d099a05041d08a25090202dc4bb83b707ce0c142dd875904220cbc456859509fd15760da81e68a7f28f42ad8a6709be298a29ec0d9027a04fc16182bb04b203c206cc4bb01b1113625d813d027e130c00c80f10899014e09e81410a7d013e0a1813d0a7a013c2ae80410f2e014c3d2455d828604f409f878d00a61e22027c13d027e00fc027803d0fb114f62ae803d0a7915760a1813f0f5201043c8455b827a05041f280b88aa713944af45498cd6193a29fc20b016d14f609e813f100e01343f3448389760b0c26182bb04ba114400c40e78012039a0e2c4c9027e130c0a08565038a15c4241453585860b2c0bb451f800a003c4a342af80160aba289c6650ba514462b581ca89df12c40ae82a1015d13b6194837089d7105408e44c7841212c60ad81a702b912b628189748957062c0ac44a58c3e1c941328622835f15ac0d744a38362020214ec40308ea0332095c29d017604aa23cc1c119e9092e12584ac88b7116c5e287791941116e22d8caf08522f1a22dc42508462f22217c6e90e4e10ba0d6c1ad02ed039621280e4883f0bd44f74419801e128a20bc9ef07ef138450343ad89d227ba049c1c1077a024c07b4265875a0992117c22f07ed10262b2889c83ff07fc0ed81ca87ef10246cc43ed87da2ebc5d6842317550fb65ff8429084e2fda1b3c9a106cd0ef62b8839c84bf05fc12f43a987ba082c05f42ef8ad608242e542e58e0602b216bc3ed07d6101417942b580c613b403342ad8ae2072a153c56b039d09962b1839c84bf100c144424188d6100c24780cc847f00c4194830c845708ac118859884530e9c4464217860226ac27c41f78f4e301a02ccd2100b107ae26d83a883b3) (q (ReplayFast.packedGroup 6 0x2c42101c18b04060ff2178c211017d09ce01882f0809f12dc02740b584e602d202dc03700b504861488120889b0dfc040434b89b60d2a20fc29308f1102e26d860c84df15a41b840a3881609ba015c02b13f9000600080a282d7175c2af84db0b2e09fc306414182d60502209c4e1177d0dbe2e585c506de05ac24d8407015d0a860b988e6816f0a8414d80b6881f1efc27c440982e62d5a090c48d02410fde0b98c70870b10141c280ae87d313a461743c983ae31e21d6c3cf015d064616081908757138412f4369890e0da205ac0b508d216fa1b4c3f305c20da41e486e6866f12642f1429988da123c05740e382fa145419b407781c6082403b424f841615ac03a829909ad092621b83af0731055e1038123050a02dc1248089049e02740ab818b0362018a044c08903910926083824901e107fe32c86fb0e1207fc0d1420f884a2482101c20f040602721cfc6f71a121c321bcc569073d0c36194871e855b002c32a4201888a1f3c18c84d506b60d541ce839f0262100c23b80ae80cb01941d5806683f305cc195887e8367122431e8d6083131cd437586dd03aa07e20b5c4b7098a0fa209dc00f152504e62eb84d1066e13fc0d9816a826f0ab403bc0a900ed04d6552800d152502a613a81a9096202a207fc1dd049503860708ac481cb0c9c679830c815322ac04e405f86f20e14032405b826e04d4072402b93d22524054899d027204dc09d813501fe0eb44e683f713de0bd417b82f90686016c015866d0d86017c4c4867f13ee05d44d8812303d6020c3c4824d0fad017e09a805712d5016e1a18949027204ec09a815f02b60564100820d0306017c0c4840913120014013865d00b5102609b813b026a01840c5810d0f12042c04e43ad875a2524054899d137604e4004813b02c2009433586bb11ce193c37884e71422045417c82d9007225aa1bec6590e4507d637c870c81ff02a44ce83f701fe27ba02fc37d00bd03fe1f28a1109be281a054c9bb0152252206ac1e1116102a609c813b026a001c20486bb01fe27bc06a89cd02c200940a6866f03a21a3c05481f503d207bc508851113c503fe0038139027604d41e082fb0156009c334868a81ab001c20487130de202641c48139027604d43868a0d01aa02ac3458669004a009c0af82f902b60bcc17a84db092e13fc2dd80fe81ab001c09c813b076e0f0c17a8a1105f2035401381e90cde1a3c3e24409800e04e409d81350cd61a3401380ab05f20bec1db841e87fb1f2c258809c87df063440843b589c22b021d4c4e518dd0e6e01a864480af00b4002806b00ae193a1c5c10f076e02fa0ffc2ed07160c3a0d7c56b03fe06bc10484c7039e095c0ae437187b20d9e1cf836387360bdc4b7849108d62254057429989aa0bdc2e5849d053217d21acc40f0bb10d4e27f85ef09f50d2e2eb855f0c1a11d42cc43398ec231d2188c4e118e10bc619485b082af062c0ab407f8ad20e741cd8433079a02ba02fc05f00fd070e1a683291ad907060e081c312e90bbe283856109ad0bae360814c857f0cbc0b982be826303cc09880f6859710541b842c7865e05cc6bc42a989a61114154839e858710dc49742bb85762e841ed8ca685770f641ee8b98856f0ec468342a989a61344222814707390a1e16782870916027c08fc6950d66047a153c2b705820652151c49106c90a761a6803507f90a5e0f8825285171014057415582aa13f2144c4d11b1d04c614b813084df11cc1bf80ae8477104c11d85d884bf2f6462981731605096e2b483d7073d095e13a82950139006610380188473134411c424d86fa128a09fc37707b60d741ad839902fe04fa097c11d18fd04ae095812e848330d40eb8c72842b2bcc0b98bbc8127111c6b880930ec9022e10883dd078a022c05d41eb824602e20f3c0f304f209620ddc80119be0f6c0368189092206ec4b78437015d02ce24a849b0165071610883e501ab0bdc17a815d02b613dc06a82a30b9106ee1cd834b073d06e61d08d74831f141c0684187839e072c0d482750139026e2698cdf07b6026a00cc019081105de00c829c828f006412f414380320a220a0c019048104fe00c8366827b0064277413380321c82086c01906b1040e00c8146818b006406240d98032133a036c01900d9033600c824c815f0064066409d803202ba04dc01905ee12444b7839b051604ca046c423055101d610582a6809f04a467f404189e221fa01ec5031a6d00ee211830c803304f409f803d003201040c38d690752013c01d81c511c9013e01e803b099a130c026c5050681010601e81bb003300f401d82c305760104026850500ea2394027856d0ae2096c00c8311072e0bc2027c03d009a141402789010135013e03a804d09b2010401e85050992130c1da808d009e132425d83eb05e901d601e803b0082237446289eb06420be403a8918813707ac06c405d80ba20e433c404d807613342618340808300ec26684c3068227c401e88c50a0a01042b9804d13d501062648103002a27ac462803b0caa1b4c190804f097622441d0809b07de010417d895f12b6251447f8523129e14dc4aa409b80760c8401e88c5020600544f5889107421364282808d9a2a1682026c04105f6154a020c103002a27ac10a803a807f15b4699403d8986133419c803b93d6040c16182cb12da00fc01d811102ee) (ReplayFast.packedGroup 6 0x245444315874e1d2c57742a1801e1d2c32986591a0a1c2428680511661064e2718b2682770b3405f8295062a13dc09d819316e205cc0738a9a832704ec20c86c118d20a8455e413b865204ea0a9c00f02a2064c19e835902f6222c3608153029504ee09d81188a2b002454944f7865202fc27b85150a2e002454d4517852a1f4a28ac0bf052a0ca42fd44f7884a1c7c27b811900121d2c55044f7801e046218ac0bf0d3e02fc18a800f00122a62267c32f11bd0c5616680bf052a1954360831505422aea18acc5f0ca6341400186ef062a0e9c3a586e10ace142c281851709ad11d632c8514859b0b3405f82950cb21c2423a84cf163e08fc65044cf852a194c32c87091a0a133c58e850d0a522c8c3a58b20899f0a5432c8709047e313a23ac0bf052a19643848475163e2dac65081c3195511d62128c4e852b00dc019859083eb138c59540d998d6138462840bf83ea036405f404182e6010415040d9889211f42d380d90bf902fe05f870683eb175427481f5052a11f41ae8798852b02fc0fa850701a20a520fac4e908da11d43cc835303ea2a4c0b0850712020bac5ad41f58a0e00b448081f488eb02fc383808f0d11110e26c8d3687eb30d42958ab48293312c0a48c4886a7138c58540bf89d202fa19ac4e7189507d609d86590192193205fc46d017e1e640c783170276194c68286590a0e07d4480864c8277002409d4317805e00cc571430b83ae0cc208dc11b029d0b360078b50817f138c63585071202110c2b6803f0c8e0b1462a831707ea0cd423a8601061617e2011c02304220b3405f849f1a690b8e1df8d6a8513137c5bc41b9800e1c3a06fcbb50826037a0d5c32705c5037e5db8bb903560d4c2678697175206bc06f41ab86a6133c34b81ab17522edc0d784f7037213744b0852d0e16175c1db83df042e0d9405782f30c3a0be414483a1111906e60d78bb30f9616b431b84dd12c2157c296870b0bae0edc10b85c5015e07a41a5861d03a206e414445158e1208fa0d5cba9099e1a5c1a98bb90a2a06aa19fc09d0c3607940cb41ab835e2edc06fc1c516ee13dc06f833f167e00343e983271779037e3e5826109b6175c0d5821702be059c207809d05f205ac1d080de8a2b09ac34b451383162412288c005006a1c3a111c1d7044513fe21183c3000e35aa27cc3270a5513de5d98749178113c62b78d32899f133c5dd44ef866614ca267c697082609bc5db40a98ade081c0548780886b10d449744cd8ac610c2264c1f3001a094a20ec035000a11ca086c0af060204321a9c70717610cc6004855a849f075c1d38d0a834b058417541158ad6082c1f28115034a093a0d1c3a703450b9e0f0836b0be6065a136c32705ce0e841368d7f0c0a07440cb423389b634dc1d8811d0be205f20c3c03508e5043608682f480eb061c6954021883a008c010807502ce08ca06fc55f0862175c446819d076e074406f85328357056416885d709b606ac1a942eb874e075c19882ea898f0e8420542ab85f60aaa1b1c2fb05b50cb62b183630659043608682f284cf0f6c1b18cde83df05840f782668397056469182d0815302a40e544b59aa60272259c3db0731124e24985ca893b171436685c68517123c14541e783ce03e2086c3cb0219125e24e863283ab19040eb81d50ba10de65df84e1176d0a562748bb68147028c179412b825602e20a3c569073a051c1bc40bf87ca02fa03fc56900fe10ec1ce4191852a064412e4483848e06f21abc3570905080622287cf06323384100447b8ae20d9a0d8c1b10d410f166178557176d0eb626a831e870b11a405782bd06310c5e25984b7096a125c18b420186ba0802032c065070a0bca19bc47b02610cd64b3833712510cce1ef83ac853301940408cfb057229220a1c14302671414099831a8287141419a83330532050a185c3d9066d0b2e1e283dd07420b2c1bc42e38e121be418582e305b108c64b7823105e9130e19782d889832b1c5f38b1116be14c463b44bb801a001c54944a989ce2d9a1e8c32f07a1128e0e78275039512860b98b0687a30f4416c44998ce6125607d804288d310ec2344467866a0ccc0574409989a35045da4317815e0d042478316880f05840a6435995c610245a04231860602ba03cc07904620d6417a42e78816119c0be423b864e14620d1c2e70cb2068a05dc5d90476101c05d448d97d22eac5fb807316fd02ce05985248913122427384e31665122657e84df15f5121e26f8b0e85a700341d383c30bfd07760ee83af0a890aae1d387e085070744133426d931a0c9c3ba408f84aa1d94224808f01ed08862c082830442144a112c2d30646228c3748d4b1b0a09b42e982ab044a184c2c1426d8b0215fc136861285a718fc320857e83ff07fc16981a2890b081c0c344738ca2196436186f919d511460b98b0a887b11440e540b1893602c4096404d88e61d7c026831e846708cc12b42b585720ad20c3c4b109a6061c45581ca8497092c21e81fd01390c761bb831d066a02ba241c35f015d0ad60d882b48903120c00984808907120c59b8009151d120e007800d090508de11b875c844700141114483800a2a8a240c00d000e2a42111c0030caa1ae41114479993a137c64f447789be312a236c4e3188d11a621980ae81c70be4071445d865e1282228c0a9039d113e5798aff048e))) (q (ReplayFast.packedGroup 6 0x26c61b8b8d048e028204dc29d0ee1021e137827109a6158c0868217022a0f5421f82f7093e0e6404880f2803f09bc3a6826f029209bc183813707b6026c13382f705ea25bc19684d50686223c1b282a305f204942598d0f01720e8410680870ebe03d400f8259054e09dc0ac853b02be05e40ce80ed04e609042438450826f00d413781370ac605ec26f8c3b158a088c63f417b986e2b041118c7882ef31f40b0c4df190504de01a826f02f204dc3b8800d09be034c5874137806a2b0400280d31615044e2b883710d7a044c137874c82270c1c08980df026e09bc0a4413788f60edc09b81e90cf205da0a9cb9509be2e5a089c26f022605265ae84df16b1044e0bb8137040a07f423d83d504e209bc1838571037600d4006811305e605241b2837b099a0434280815f096a1a0c4c3411382ee04dc102847b07aa09c413783070ae206ec18080af00a20af40a9810d02c2003401a826f0ae2044c0bcc477188d05de13783070ae206ec0ba414985e60d941bd8149047105d63b88b8c82c3058427a855904c5058626c853909f609f40d6415388de05dc1de4149840a07f426d84fd096a077c4c34117955a001459e4115815e10dc049410d8bb22544697410592062a9a049c1090261014621b82648027075c62b400f8026003c028809309d2341c5348403052a031c15b8a691572315c0eb84e703de31641ee8b848127003c028801314d2024c6838403052a0fa4063c3d5021902fe01880d280a3004c05f80c70e6e014400480cf1882176c5808031008e195462286d30291014605f805103b2002408d8352802f005c448405198ba0bf40b085db05d6014433a8104818f11b42fe80c7022a13a40098009022e30bc57f811b80621cba08bc16100121d940e881e1080e1b046748031022e0e9c5864115802602fc61884f10eca025462f833b02f62c140f08173065e318c1d388a4818f031c0098ab509e21d9455f8a8b03a20784193817315860e9c6bf40c7817e2aea060c1d10ec9005e1d380c0802713a43cc80170ada0d9c1ec80bf01be031c19a856d06ce0f64009803f001215b401b84730e89004e2b6836707b200fc01b84430026139c20640178f32031c00b8c43002e02fc06f8abd0012045428184d91a6e1aaa08ac0370cb217ac634411381a611cc58440d38cb21c241948933047d031e05f801701a605442718cbd0ada0dc414f401789d2031c00b80bf01be044c01b84e315820c2c63c4113884a00dc3cc874b0fea0acc17c865900122adc0728abe818f13a4063410183ae046a063c017017e07d40a980d300a3318c0d28aba802f02fc06f81130c16005c5c0801302f21c6c3848c2d0a5201443a58c34802f182c01b8017018e1e644b9870902ea10045c640c782022e0a00bc425006e04540638017030225cc17183a1074e06ac0c98401171d064e0f0874b081631d208ac15109e204540c981a11716149c5c741938e3617ac2868c72818f109401b8b85002605e4308871b0e12316428680c7060a315a08ac56f01aa0dac26d843104a217cc173822b0431044e05f80df03261a2408984e90f32045419a411389d205440e18113084a315c38f83291605070e0a880d504161b1a0c9cc3105fa04543044181802e25cc67b871b0df20e3417082da822704543634041806a00b458c400f8226003c02040a796a22d540368b388083060402085150326075c053419395c600c42ed835316b6011c3a58b56814f064c01880a683270cc45494113801e02fc5a940b58dee342416e82db071e02d41c84105820a10c206bc10f01ad02d623f845907e60db4217400f86a600b40078181017e010406f85db0226011c05a40c198ae1d2c62940b58302106436980c102923112023c0030ce2196439f832b02e61464672804703ae02d20a4c50309b21d2c69b8148818302fc02080df0302044c016800f000619c433486590e120ca40e1889107422b040b0806b0ab6009402181d101821692089c4190da600b40078c410226064c62e411394d20adc631811303ae0f7414b8c64832700b4007819305fb13a462741938cb21be438d8192830306043444225864a08920c0c4350302010427880bf01be1d940e88035001e16f4271845119c905d61a38174808313a402080bf062a115c2b6803f00122d4c01b8b4f08e60bf222bc315008202fc54b8a99006e054454c856d007e06ec54a8a9d090211ca221c56d03762a9221ac4e3017e3182206cadf08e62b3a18ac041017e182c01f800f0066138c2b6846d08e631c2166cab708e62afa150c40d0b85044e5c3811318c50a562b6843483eb138c647404189d201020f8c42508ad064e0a9870d18c5054e480810589c60412063cc530a5230fa028cc390a1a30b2020c0bf018e054c0288b1b191a2d8c64a832b00822b2a028c29500a22c6458b8ae5001e1caa028c05116ca05cc0738a9480a3003c32c8709188201446234119865604620a9c0c7017e0a54281815316c6003c3a58c9709e232140eb825303e2110c64c4153818e054c28184d91a6e12a20a9c0c7017e0a5400781530e5631020a9c00f0cb21c246438051191104ee17c88de818f0b3405f82950276031c0a98ae9164a17745944153817e0cec14a819315ce2bac19381530231064e00786590e122c1429480511659031e0fa80bf03260a541508315018e) (q (ReplayFast.packedGroup 6 0x3e40b680f2845f12dc1af8cfe81af0f0c31a80d70c2108b617b804f05ad086e0d78630822706bc068867f06ba1354179843d080a081c03e83eb02262354247844d063108660d780d10cfe0d7426a82f3087a1014103804f07d508365be80230c61082e0868bf68167082c0598bd68417037c123802300a223ec3148be48373108c0dc4059800a0162102c12303de017c21c828a8383070432f4201888a051a0fac5d709aa1b4c3b681bf0c5617a202cc02d00b107ce247844b097a0f9a0f7c1230332359c13c825905261b7a0f6c18304d1077e09189c90ccd07760f4838a83b700c457a41c38422199a0e0ccfb0e5106ee282835708ce0c6a0d6ca9f001a2aa2082ca95001a04120d5c1a904b1069e01a8222834b06840a8810d034a069c0bd8488834f139c271800f19b5069619a81a18d7a006e00d8179021a064e0c9819d98fa05ec5854193821a137c0bbc12f190605dc58741898846144200dc01b02f106065868b5b0652064200dc10d0e92038400d84df025e060419e82d50d821b4c39e83a1043e074400f8b0f09b61d2c2b083390b3e05cc302823a83030ca419381808037062400f8b0b0e9600c41fb83390fa60cf4360801b1219064601a8a3e83130ca41938b310e962cb208fc10701e101c6624874b18890116002876e803b01c42cf401b803a006c022410d8002047c0a88001021a302c55e8001031200c4583418980022c1c194800118d61f4c0038b8909be0714637418799e2089a0c0cb350e962cba0bdc03102ef108c1948111132e02320a0cc7912c231c209fc7310379047e2fe8001181504360008c42807f157c01f40b380e62df200fcc7909be31fa000c00107b6007c33f813f016600041ed847b021a007c17b836104620bd417c826f075e12cc20a81110eed043600083db060e007c17b83610462092406f8037021a0bd417c834308f60ebc25984150db20444382844f0d4a1b44075811f037d02ce059826f189502ce26f8c46800309bc00040a180622be204dc031160100060a080a10002007c2b88367013612fc0008571003e0b0c1d7892f08e205dc25181cf0166064412e8063057202020bbc22f00fa025c0ed821905720a6c04080628283000400f857106ce026c138843d014e08140ee81148143000400f85710141045621e81fd022a12ac04e41138316044c0ac406587060d02028c773092e0bda000c6c700022e340288001188e3184560800700ca028e0188b0a80cb1f4c1948b0a80a309c4032801e80031dc4371800100a2028c26f8be518ca2b1463f8007095e1954097c031161d0146028801e8147007c06884d5014504ae28280d08003000400f827101be01961ae80d1010e0a9426a838480030194000877080cb033c00f835d01a219fc26a83cb07aa019425f83848003043426f8c831896319461d8429048e00041a182f305f22c3c088c32919e608fa086c56d003e028614a80a0817300b457940a7846e34a2048c02d044501562828d30803f015400f857108f609c41ea8087015e11a4497408786aa250a00fc087003e02441378cc6810f021c02a80770281021e00f874280ab015461b8055030d017619b80ae80ab01545ac805517c20154043805d014e2e3202ec01f00ba2e7a043c05504de1afc02a80b9010e040c006826f19b6309c0868bcb0146158c66b84af0caa00b4599410d801a00cc12386530da233f40bb408780aa02e404c810d0d92303c0438bbe821b02e4081809900aa30a40868087179904360f980330cf213241db81d706ce158c66c40b980aa007c630405580aa05ea055c1d70c0e0afa02ac055030101761ed805c80ab138c055805504de1dc4053c3db04ce25bc184880109aa0d6c0868445014e11a2055c05504de007c16f84df17420aec02ec26712de200402e83650966127c35a405584de1abc02a80910156137c04c826f01722f0c043c08701470aa4100844506ce135c1ce83d50626028a05cc00d0066091c32a86d319fa04ba055c26f02c10246137801f025501be26f8cce80bb0e5c17b896f0545015604c826f003e15b40818367076e0f5402a80df1a0e111c048813080ab0034019811112fe017433c864f0df20d0c1a8834503d207cc0f6867b0d1a0bcc0ad815d1926296452b80ab05f2057c0c182db05b233a456d805508be0fec03780b8830f09bc371418184de18c20bdc26f09be2d720bbc2470b1624f420a811d19ad04be123858b082a04ba0a0c01f026d04fe137813798c204ae26f8c64824b137c5b7411f83d2043c687401f84de1b1400f40fd89be2e32076c1fd040a03b404e827f0381029e208812a807f10a434c82470e0a1b4436b80fc803f00fc00f406d83f22bfa01fc11f007e01b416f8b8b0ada0e240538b83083a2a9208fc03f023e15b45ef84bb1682061c5eb411f823e00fc0928031006a2b8a092c4bb0ada194423982cd0ce62d3c0fc8b00823f00fc1378338822b08b425a404d86fe0132089c1a70569043609f880081eb141418e40ed9a7a092a063c3950281027e245809f023e0b3a05cc21b0311000601b86d919ee1c1435286d1000101462b1805101430d9c04dc3cb018d007e089801f04de1b1a00fc307003e037c04d83db05ea0be417b81c512de0d0c18382a309660e840bb86990e021bbc16d8c2d18961a14623409b84de052413781770852) (ReplayFast.packedGroup 6 0x29c0ac815d012e057c0f48282809f0a14066404d83a20d2a01fc25918b100e626f84e518a9004e01c803f00260192025c1af0d2101260868cbe802700fc01c801302560d7433f82f305f2067c289808111aa01f40ad8bdd02be2c1c6348c430942133a01fc0d90073013401f8049007206bc0c981af026d00e60268039002600fc024804b01be0294042804f084e017c2d185ad0f96008c31b80630fea0acc37e817b05f21a9c22780e500b603ac07488fb052202f447685e707460e943b68cf11a120cf434c88a90646152c0d94063986201cc5c3405f826e069402f404f82a2037c61e80731726008c0d0806e807300fc0248013019600e2024c03f009a004c068812b06ba044c33f82f3076e0be40cf83030a2602043c188d500ce01f424d818d02b60a6405780b102be05a4011809d0216012402780631152223438883a10d72114a031caf3042a133c5de404f987a1d2444683a1012e07941334049810a2f545f38be117521784317403f818e004c027804d0092116c06f8c5b014a00ac6278c2f18aa27cc58184ed061a01cc26f811100c60e9462b8c5906d20edc01f404984de013c00987bd01be092c05284e1186e0124630404f818e0134009826f016602341bc842700d20f146178b03049e315c3d88c53065e013c2bd406980d21ed40178427048e093c2708ac118f20ab40fa8572809f0e84134404d809e0132065c21b17c1031e0d780b384961df2026c01317ae01340598c4d185a037c052842718822adc38781a5000e008c5c140b386ba19fc17983b70812067c289808111aa019c087849b031a04b40e28479176a249c0178b00814b00dc10940498b4601a412384270092054413184010d821b4c3b681bd037e17a42f381d303d20a340ad81fb02be1b7436d890d0d6e361409081451a8902363de8c5a8073012c1f680df010a2f545f380b317c1004e00981af0d22004c0d7803904320234052817718c9029632b84df033902360ab81af08f2054c55b8c41000e026c38b4039802606bc01c8239035e0ea2034c4e11615018e1948031011901362318c3e807301340098157035e013c01c818b00d21df411b84e5014900e60278157035e05640ae806302be07a408780390ef9031656984df15ad00e601c80ad89ca1384599403982ea0f0400a80ad0c6a1a2c35c86ef029600e416c82fb01c102561188c8880d30dac06280d4809f06bc0bc404d802606bc21587c08027004c027804d00cb043462e404d809e0344095835d0cfe08b4102804c809f0364009c01300ca013c6168c3d1862017e0bd8afe809f004c032805f009e16b403480c70e92040406580951619032e2d6817b18c6025613480950766112a04ac26104d20254065410196222e4c6338ac706521852063c06917ce2abc57a8b7d17b60ca4018899508462692034cc4d16022e0c55b8c41006206e2027c065009e004a032c05f00260344095835d0cfe08b4026c4d105e60f3c053804d08720c04199404d824e0c6402681ab0702144c1308065012e095c07b405f8026071410286ed009f05443a681a1026d004e0098c37002613846174013802601a402f8415009e04a43e5863718aa10ac3e584150a260984063809d020e04bc5c683c107261c6c36a8245036e0402097cb8d078206c4681810f117d04a6091828504220bc41fe83b7020e0e4c078871b047a09d413d86d5032e04042158bee820333f463c4069802601a462a40cb8f96144c0cb809d04f60a0407b406980be004c3e5816d0a26098404e810701ee09d413d8197188e2e3456083ff18f1017e009824918a9004e03480cb00be09bc009804f089612f4084846b014e025c0e887cb009e18dc20a80c709c209140948c56802701a4137801304c2080c08380f7047a09d413d819709c230fc62b81d7074e33f40808245027e1b2c12f86f90b9a1ae426c86b1116a0532009c7cb0a2605640af815d03d2115404e810701ee08f413a827b037e065c36586b909c2004a027c491009d032e02f826f00d2032c3e584410c6e105406384e118ae075c12281298e360e441d38c3e818f09a40638602819701a43e5805f04de079c0948637019607a43e5851304c2027408380f7047a09d413d8197037e1b2c35c84e1025e141418f806102b2057c009c013029904be12f810118ad032e0ae836f00c20eb2034c4e1047501960848107068202741bf816909f9018e0348063049a056202fc05f0246144c48b83ef013a041c07880f3047a019417883e3089612fc1f881c080cb10540f9866703d206fc68186d319e201940658c3f047e2c0a065c3bf068e04bc187406589c2108202fc26f03de105421c8123045e144c48b83ef013a041c078823d00be077c333815b076e0f4c0af839303761c4435c83ab0295017e09181e91a060edc0f580cb03760d5c057806500d21ca402f838709a20552137c42b17b109a63e5851304c205ac04e426799ba137c66c406f80de3322132c4df186d086610c8112845b0d74116820586ba0bcc102867e84c700dc6788d090caa0ba434c425989c231ea128c4e11719092e270824989ca31ea0b6c12302da066211bc4e1046d09062708c6a8477137c62c40c583fa031211cccad09be32aa11bc4e5174908c626f8c8a80cb1ca4032831a836300541e082e48357019c0d8815882db03cc13c81aa81f3)))) (q (q (ReplayFast.packedGroup 6 0x33c002802d000619a4035805900ae060c087815902ba248c0af816703d203e401281bf082a0a1c6b54043977e021412388a90f6616bc0df402b810e01843a4806300f6019c01581c50a5a029c0218b0d15e21c2c039833307be2bcc21c8092808714b40e280050e9200b403588870cb2194436086d30b0a19cc10f83a103a2025c20580fb171e132c021807318e60c840998bc08057000401584df000a021c0288b0f005a01ac44386590ca61b04369871b0b0a1a9410f83a300da2f0c03783430a9e152c2a082f305ee1eb43dc83030286348a037c1d300d6016402b8183051e15340c2854302b207543dc84f30f7501b60398247084e06fc4548b9100d3077407540678e92021c5458ac309b6137c56281c50bae1ec409a840f157e0be422e40638e92320426087b102c101865808ab7010e00b4111888718921b4c36084df043e312c02fc1d10e160d2c1994029805a00a202ec105038a2b3a014c06b0051016e0af81ec807f000401f40479592088c648403f821a2db201eca950e922a8200bc017185e005c6168b4d007e30c401a8ab5000a00f43a582ff186900f655a8c3117aa30b40008c3318720e9c0238c3509b200f43764047931a1bcc339806c807f00fc61c852105dd00fe6168b4d000230cc0438ab5000a00e45d9844908fa169c1ad826518760714296805c807300cc1be4017802e2f645a0800117ba2f5c01c8bdb006a2abc00286590e361be43868be30e960bfc5ef403997ae2f645a08be1155e001401c8ba9089211f42d3834306422bd402b802d00d6043c328849901e500e60008bdd019e01cc10640178072005c01f8b0716022b8c5458749161a1d2c584804703362c12023c327032100fe58180178072005c01f8b4f156e00b400282230ca23124038867303f2066c620403f807e011c02d819b15862d6c02f806b005a02640398995178219cc224847d0b4e0d6c19084950261017e5c781c5003d016e0238b55157a31b43a5853118d1011e3a48b5501222af201fc5db00ca1d2401f80730976016c3a5805f16a62d5c018804680bf00b400186590caa1ae42c286d30742087c0e8806100be2aea030c40b0349016e6318181158500fe01f874b00b607140d28abb16a6017e2988c5e80b72e1c59c8aa509f22e2a01fcc63171e07140d24017807230fc5a88c51005a2ae400b8c4f0336088c62b4017805a00143288673065207e400b403980022c0c01c856d000230fc62782c50a0e0e841d88c5703ae135c12286f905ba0cbc2da403980b600e401f856d000230fc5a8832900020b2c069800d1709016e0008b02807f000401a8b50802b1ed4005801b007e040c2b4805f01be016c00a8061006e138458580d3188d0186005803f0206118202fc00b007e111c02f801a80b7022c128403f8036002c01f84e1011615a46238b8d002a02fc585403f88c210ac00d800b0f9600fc188801b09c211445608c4716160bec19783d1058e237c2a881d702be0b4463c403f8ad214140a38433087606ec31b84c5079a0a8403f403980021df2011c7df0fb5006e0058001007e004e00080388017004c005826b0035002e0058013031e008c032404f821a3232011c023009e006c009800b035e016c61a874900ce31ca02dcc450047013c005801b0046004c0d7805b00c20c9c0318b81156a185457f4063809e002c00d802300261d240338ac3161a18545c74061835e063c618874900ce318a02dc00b0026006c0d7804f0046176c02d8c2d156e2e0c0038b0101360464023405b8016004c0c78c40809f2f7c005801b0046013c5eb8327155e2df400381db0fa5008e01183e50385013e0058013031e006c0d78beb15ee0cbc0e28067091a2fec02f84150e3d006e005874d00b6006c376804f0025016e009800b031e04da027c56f015234f407f81148017002c0098d3d0ade144c21e81fd01fe0272005c00b18a20904005c00b185e1ed4005c0130016013c06f806100b6018c5ec8c3f0e9601a462b40638016016c627404f80c2142c02d800b0026176c0378bd900c6168c0158c3f0e96315c0eb83a7048a1c6c37c8757009e0e443b382dd170a106c1dd822480c7004c02d8061001601bc5ec850b0bb6018c04a807d09be32d40eb83a7048a1c6c3ab81650ecd01f65228cb903ae0e9c122871b0df21d5c3b383910d620b7420d83f3044901be06785db17da28e451b87db0ace321c3a58ca503ae0e9c12280b50e361d5c36980da80c3016c005801300c2019c6278bd918a6315c0eb8c3f074e073202fc7cb0a26098404e80cd00bd019e3e5851304c20cfa030c77d00b7002c009842b00b6018403380df0e9613846238c7900d316dc286406780b6004c12587cb0a260984066809d00ce1d2c21684e1188e2e341ff8ac080cf048c08f40638c2e1584281851300c605740ad818d02d20334158892480c7185c26e85610456033425640618016118202dc00b08c213846388ac1188e0c9c05182ae809f084409182f109620edc4668123009e0662005c05b0016314202fc10701ed016e1378013001630bc2838c3f00be066c62b400b80b6002c009405f83ae0914064400b80161384272805e801713846238ac118e22c2c00582fb0971016e3da826f00261384272805b00bf09ac63d405b86f2141c224847d0b4e0ddc1a084bd02fe04240798d6700c2) (q (ReplayFast.packedGroup 6 0x72019c3c3001a00cc6b582d3084e19e40f4843d0aca3202013c02b000e023c0138049009e01340548b7a809f02a45ce404d8152066c08b8039174d0126047804901520a22024c04901521dfa024c507120202a426f8ba3007200140d6404781522e42013c08f004e0034283808f008e31645e18039120231fa023c50705a6240400f4045805a2c3a020cc5b18b2313c5c28ab9006a13fa01ec00d01ad00ae0bc8029835e001a00bcab9189e314c62a834d007a2c0a003c007002e10aa008c0350692004432c81ff0185009e18b80b8802f001c3da802b002e001c0148027002200d41a484eb19ed00fe2eb85630b2e05ac2524029800e009c1208011006a19443618659069213846b681ff188d009e0038461002e001c270824b15821ec45858c710a62311a00bc02b00a2001c0088027002e118400340278ede12ba00bc017000e009c164842d005200442228103007e010426a8505073a13841d08c710b1e2c2a020c7cf04020c84157802d015900fe0eb801105be05445638417151625340168ce519d2094c0e3816f02e208743698cfd04861b92014c0290859009e003802702a22d545498b5b007e2d3a013c007004e00a40208151048200fe17d81d7007e0e9c1ff82ab04521be437a83b90daa1ce467e82211171010655e8a8b005a068a014cab703ae011c1a78c46804f001c00b8041019e01141e3804d0a0a012417d8011005a01ac01480030cb20abc0b186690df60c84013831b0686015c02c82ed051e027a022c50b009e004454684e1005a0112023c011008e2c02028c42d000d01362708cd2809313845984047805a0164129805b19d1011600186b915c2075c0a781731515005e00b87b5000d01062708ae0802f005c015c2c9000d005e003801701be0104022801112fe1c242318047009200ac0268ac6809300444bf804708ca1b4c37c82df1576319c1b18483074207442058022808f1be423084e115820bec440874b18e10116003801701be118427081f118d501060038017008a037a00bc041000e00444bf86f9002e0ed4023836307420b14024804d8ac600444bf86f906c60e8427080330ca631f4123811d082a136c2ef4049876a00444bf86f906c60e8416282fb08ca1b4c36082351902091c0df81e902b6057c0148b0c808f118c0034017800e005c209403f874e0d8a00bc007008e090400880330ca61a9423286d312fe1c6c01f80510a0a13741fc80170e9613940248c82802f005c0e8804d00e608da028c0110066194c35284650da625fc38d80510092014c0cd84c080bb31d42988b0e80a7066c62640518066005c0e8804d00e60abc5c5832f15e101360198b8309ca0dd42638c4a807f004401986530d4a1194369897f0e360144285804d0092088c272851b007d01460198223009f31246398531161901360198223189201cc5c74047957a001c23286d30d8200444bf871b0066194c3528ab700e62a940248ac7046a066c561404589c20f2400b40418826001a01fcc81108e31fa015c3490d31005e2328226800f001c5ec80170002001c015820b155e2d0401f818917f100fe37f8bda80572f845a08aaf000a2bd4318800117ba00b432c871b17ae1be43868be30e7e1ec42c28bdf07420cbc071845c804b020c0784017800e005c5f34007800e30bc0038b51000e009400b802b189e316c01f8c55008a1d5400280351242137c20a8c59023a15a462b839d03ae14fc1d080ee807f001c55c403d80a619dc0fc4025800e314401280070056313c01e86ff18a900f6211803515a6031401e834d03a2075c34d84c715a900f65698187073500ae0038b03000e00b41838ab9187e14c43e4822318ae15cc3be4025800e005c62d4007800e2d340038001004a00ac55a8c31031230ca015c007000230cc0038aff185a2ad4002802d186e196426f871b0df230ec3868c390ae61ec43e8832f07e9009600380171879001e00b802500562d6401f800716be2d4c0bd8ae2800f00fc5b4800709b600f42eb870b16c2085c1db83331b0e0d2c325871a807b06940924007807a2d840d28423038a2cec0038ae500621c3a015cb5900022d3c0438b550e922d6c26d8ae309be2d743d885d703962d5c1ac840f02be0cbc09d4025802e00940158041008e0014630810d034a00d40d388870cb21b043698585043e0e840e8840b03123362024c247084e22a403481be808f2b1c56c810d034a00d421181c5026a1c3a020c02b004a005c020804700921bfc0864049802e0094015800100ca1d2463184df09b6319438585730bae142410b8333076618740be4047800a0004024874918ce069401a80450cb21b043698585043e0e84021c1d108163202020cac7157604340d28035069a108c3a481c50bee0a741db870b155500ae0128001002e013c0158acd193a0624647402b804a000402780170056313437f84df192601042968223110e011c28e86c10da61c2c2eb83df042e087c02680ae80572b2456881a5006a108c2d1805d0e1d00a60028028804b000400b802518d6000455e8b070002021c01684df18de07145c487d504461b043698c6d00be087a012c087002e00ac6238749158231f463c8005161601ec016806b110e196436086d30e361be42c2821f074207440e9840b00a231ec021802506860bcc17b82f90606050c2618c70804b) (ReplayFast.packedGroup 5 0x7a4008849d0c6e172c1e6802118a6175c61f80ab18ad0066000801918ae1ec401240198002075c3db825304be006400d40398f5e00d60008017180d00ce5c684e100022e12015c001180d004612d83d7092500160088c05071200ac0028c0d0066304401a8b430a622ac201ac32f06ba19fc17983b705f21d6416383a103a2102c3634033800a303419783890056129c1d3857705ba0edc379867f0ce62ac443f8b42800b04ac5a1802d006630441be8005156100ce3d886c680232f3c60280111812000460580331806069438e83a1074e30442af84310bae05f4205860503a2078c15f8c0d0e96187409c830109dd00ce6048329002200046058033182a108c009803b0e3e0e843828c110a8e1b5c2b2836b03c2167c11e86488067000460584f1181a129c0198c1104da1b1a019c3a70a1e35fc0608bb0805f00c423a402b80162f3a014c00f0ba9009e5ec800f18b500961d884db046600fa011c32f118d00860dd843301e9007e1d3801d80621c7200dcb03005e2eda00cc5050401004e2118012802f00040ec401580020192009c03109d900460508c08800f0054003400d8036001a005c00b000f00a43a68003800e000c03b824b001a001c001800100ee3162006c013000700a40018c6f0d02000e00381af029200ac00180110052000c16f801d0045000e00b801d0056001c0018007035e31940238b911906006421180210e3e0ca4587400380062ae462c8c4f18aa15ac10486ff041e073c62d825501bd000e00681af18ca00d43a786530006320c3e98d050dde0c9c3868c750e9631fa00bc017003a00ac003877b0b4603f410384850032245c3d580bb02b60a9c68e821702be04f40d4868703920f840e88365029a0bcc36082f90dee1ac400f4017803a005c00680990b46010432b80350e2e198200bc02b003a001c278856f0786168c01284d1002e10f40f4867901be1d940f083c30b4601e410b840f05f222341d38762804b01d469e856f03d203b433c82c101be09543b2897506e6164c26b401d803a012c0034021971e008463f401d800e06bc1258007035e052400e803318b10076003802b004e00740198007004a00e42b2843d040e2e42012c00717221eac10384b1054e06545e18917027a06a401280b68073001c63f8039073e1b0408b87ab040e056c0af814d03a207240d48d1c8067001c0158027003a137c0038b8d0f56081c68e81a9011202da00ec01d18b2011400680030ca61bbc682870d158a31fc2b2805500b90076019801d005a137c585401d8786003404c82d30c2217fc20a83a109be31e42b2843d03d218d40878bbf007a03cc20f805509b6))) (q (q (ReplayFast.packedGroup 3 0x4a007c007001a11b43268353074e004c274801d004d001e003800d800200340058c0a801b00042fe40038002000c39980030d3a000c06f8037000e00346238be109d2003c62a8c7d0dfa31e406a81e106d60a4c12e827b032e1b1a006c4e3000f000c002cc0f09c2301c0028af88007002c000c0170006303c27080008007000400180770495000600b802b0002000c03b877c8007001c01a8007000200340458003185d001e274800709c2305c3d381b5000d000e0da8039000e00045ec8001187e000401c8003006600342b48b03189e037405f4003800200e401980dd00022c0c001810318b600343e585690032) (ReplayFast.packedGroup 2 0x14271800d001e000c630400f800a00340038015001e1a240148011157605ec56340118012004408d8bda8023138c630800900520694018801d003e00bc19883a10846010a007c353000b00040028c0a801b11b4602400783b207da001c00f000e0034001883b09c631f40f084e302a21b1c585840b0742)) (q (ReplayFast.packedGroup 1 0x34003800509c6000c3638ac1001e2d640168008801f2f843f8812b05f231c41fb80228013000400484e317c231ac073817307ee14141be81408007) (ReplayFast.packedGroup 0 0x2002c00284e31616))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23300 : (runProg 6 (evenMask 217) (s23300,get4 s23300 0) p23300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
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
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h73 h74 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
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
  have good : Claims4 f s23300 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5100,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1394,(R (R Z6468 u21 21) u85 85),Z1394,Z1394⟩,⟨(R u48 Z2261 48),(R (R Z7561 u82 82) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3156⟩,⟨⟨(R (R Z405 u68 68) u70 70),Z5312,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1561 96),Z6704,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3393⟩,⟨⟨(R Z692 u10 10),Z5752,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u116 Z1850 116),(R (R (R (R Z6972 u21 21) u70 70) u85 85) u98 98),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 (R Z2679 u115 115) 116),Z3661⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z6092 u70 70),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2070 112),(R (R Z7332 u21 21) u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R (R Z2970 u50 50) u57 57),Z3881⟩⟩,⟨⟨⟨Z159,Z5145,Z159,Z159⟩,⟨(R u32 Z1420 32),Z6504,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2311,(R Z7608 u119 119),Z2311,Z2311⟩,Z3207⟩,⟨⟨Z522,Z5462,Z522,Z522⟩,⟨(R u96 Z1606 96),(R Z6745 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),Z7769,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3443⟩,⟨⟨Z749,Z5858,Z749,Z749⟩,⟨Z1924,(R Z7004 u70 70),Z1924,Z1924⟩,Z2769,Z3715⟩,⟨⟨(R u32 Z1215 32),(R (R Z6248 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2136,Z7375,Z2136,Z2136⟩,Z2998,Z4785⟩⟩,⟨⟨⟨Z267,Z5211,Z267,Z267⟩,⟨Z1476,(R Z6586 u119 119),Z1476,Z1476⟩,⟨Z2336,(R (R (R Z7644 u21 21) u85 85) u98 98),Z2336,Z2336⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z565,Z5555,Z565,Z565⟩,⟨(R u96 Z1649 96),(R (R (R (R Z6825 u21 21) u68 68) u85 85) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2479 112),Z7809,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5966 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R (R Z7083 u21 21) u82 82) u85 85),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,(R u51 Z2793 51),Z3823⟩,⟨⟨Z1281,(R Z6366 u82 82),Z1281,Z1281⟩,⟨Z2204,(R (R Z7431 u21 21) u85 85),Z2204,Z2204⟩,Z3044,Z4910⟩⟩,⟨⟨⟨Z346,Z5264,Z346,Z346⟩,⟨(R Z1518 u85 85),Z6636,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R u48 Z2360 48),(R (R (R Z7663 u21 21) u85 85) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3335⟩,⟨⟨Z634,Z5692,Z634,Z634⟩,⟨Z1770,(R (R Z6878 u68 68) u119 119),Z1770,Z1770⟩,(R u51 (R u49 Z2587 49) 51),Z3613⟩,⟨⟨Z992,(R Z6024 u68 68),Z992,Z992⟩,⟨Z2021,(R Z7129 u98 98),Z2021,Z2021⟩,(R u113 Z2924 113),Z3863⟩,⟨⟨(R u74 Z1343 74),Z6448,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2233,(R (R (R (R Z7508 u21 21) u82 82) u85 85) u119 119),Z2233,Z2233⟩,Z3115,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5110,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,(R (R (R Z6478 u21 21) u85 85) u119 119),Z1401,Z1401⟩,⟨(R u112 Z2275 112),(R (R Z7570 u21 21) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3175⟩,⟨⟨(R u74 (R u66 Z499 66) 74),Z5420,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R u32 Z1576 32),(R (R Z6713 u68 68) u70 70),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2407 48),(R (R Z7737 u98 98) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3399⟩,⟨⟨(R u74 Z704 74),Z5809,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1880,(R (R (R Z6977 u21 21) u70 70) u85 85),Z1880,Z1880⟩,(R (R Z2731 u85 85) u119 119),Z3670⟩,⟨⟨Z1167,(R (R Z6121 u21 21) u85 85),Z1167,Z1167⟩,⟨Z2083,(R (R Z7336 u21 21) u85 85),Z2083,Z2083⟩,Z2983,Z4751⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5160,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R u32 Z1432 32),(R Z6542 u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2315,(R Z7629 u119 119),Z2315,Z2315⟩,Z3222⟩,⟨⟨(R Z533 u9 9),Z5477,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1629 32),(R (R Z6775 u68 68) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2465 48),Z7775,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3451⟩,⟨⟨Z765,Z5865,Z765,Z765⟩,⟨Z1931,(R Z7017 u70 70),Z1931,Z1931⟩,Z2774,Z3739⟩,⟨⟨(R u96 Z1235 96),Z6282,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2159 u10 10),(R (R (R Z7399 u21 21) u82 82) u85 85),(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3006,Z4805⟩⟩,⟨⟨⟨Z300,Z5224,Z300,Z300⟩,⟨Z1498,Z6596,Z1498,Z1498⟩,⟨Z2341,(R (R (R Z7649 u21 21) u85 85) u98 98),Z2341,Z2341⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R Z591 u10 10),Z5582,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1654 96),(R (R Z6840 u68 68) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),(R Z7814 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3528⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R (R Z5981 u21 21) u68 68) u85 85),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1990,Z7104,Z1990,Z1990⟩,Z2797,Z3829⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6392 u82 82),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2214,Z7460,Z2214,Z2214⟩,(R Z3050 u115 115),Z4932⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5272,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),Z6648,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R (R Z7668 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3351⟩,⟨⟨(R Z643 u9 9),Z5712,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1783,(R Z6894 u70 70),Z1783,Z1783⟩,(R u51 (R u49 Z2591 49) 51),Z3618⟩,⟨⟨(R u116 Z1024 116),(R Z6050 u70 70),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u48 Z2035 48),(R Z7136 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u113 Z2933 113),Z3869⟩,⟨⟨Z1360,(R (R (R Z6453 u21 21) u85 85) u98 98),Z1360,Z1360⟩,⟨Z2237,(R Z7514 u82 82),Z2237,Z2237⟩,(R (R Z3131 u53 53) u57 57),Z5066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5137,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1406,(R (R Z6485 u21 21) u85 85),Z1406,Z1406⟩,⟨(R u112 Z2286 112),(R (R Z7575 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3181⟩,⟨⟨(R u74 (R u66 Z503 66) 74),Z5453,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R u32 Z1582 32),(R Z6735 u68 68),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2429 112),(R Z7745 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3428⟩,⟨⟨Z735,Z5814,Z735,Z735⟩,⟨Z1899,(R (R (R Z6981 u21 21) u70 70) u85 85),Z1899,Z1899⟩,Z2750,Z3697⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z6142,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7341 u21 21) u85 85),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z2989,Z4760⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5183,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1446 96),(R Z6564 u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2320,(R (R Z7635 u21 21) u85 85),Z2320,Z2320⟩,Z3236⟩,⟨⟨Z545,Z5499,Z545,Z545⟩,⟨(R u32 Z1638 32),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2471 48),Z7788,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3456⟩,⟨⟨Z775,Z5871,Z775,Z775⟩,⟨Z1948,(R (R Z7031 u70 70) u119 119),Z1948,Z1948⟩,Z2778,Z3760⟩,⟨⟨(R u96 Z1244 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2172 74),(R (R Z7411 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3026,Z4854⟩⟩,⟨⟨⟨Z310,Z5247,Z310,Z310⟩,⟨Z1505,Z6612,Z1505,Z1505⟩,⟨Z2345,(R (R Z7653 u21 21) u85 85),Z2345,Z2345⟩,Z3321⟩,⟨⟨Z620,Z5603,Z620,Z620⟩,⟨(R u96 Z1658 96),(R (R Z6847 u68 68) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2507 113),(R Z7828 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3559⟩,⟨⟨Z936,(R (R Z5992 u68 68) u98 98),Z936,Z936⟩,⟨Z1997,(R (R Z7109 u21 21) u85 85),Z1997,Z1997⟩,Z2840,Z3842⟩,⟨⟨Z1307,(R (R Z6404 u21 21) u85 85),Z1307,Z1307⟩,⟨Z2224,(R Z7492 u82 82),Z2224,Z2224⟩,Z3075,Z5007⟩⟩,⟨⟨⟨Z360,Z5293,Z360,Z360⟩,⟨(R u32 Z1534 32),Z6680,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7678 u21 21) u85 85) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3372⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5728,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R (R Z6920 u21 21) u70 70) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u116 Z2671 116),Z3633⟩,⟨⟨Z1112,(R Z6058 u70 70),Z1112,Z1112⟩,⟨(R u48 Z2047 48),Z7153,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u113 Z2939 113),Z3873⟩,⟨⟨Z1375,(R (R Z6458 u21 21) u85 85),Z1375,Z1375⟩,⟨Z2241,(R Z7536 u82 82),Z2241,Z2241⟩,Z3139,Z5070⟩⟩⟩,⟨⟨⟨⟨Z146,Z5141,Z146,Z146⟩,⟨Z1411,(R (R Z6490 u21 21) u85 85),Z1411,Z1411⟩,⟨Z2305,(R Z7601 u119 119),Z2305,Z2305⟩,Z3190⟩,⟨⟨Z512,Z5458,Z512,Z512⟩,⟨(R u96 Z1602 96),(R Z6740 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2433 112),(R Z7752 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3434⟩,⟨⟨Z739,Z5837,Z739,Z739⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6993 u70 70) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R (R Z2759 u50 50) u53 53),Z3704⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6162,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7362,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z2994,Z4773⟩⟩,⟨⟨⟨Z257,Z5189,Z257,Z257⟩,⟨(R u96 Z1457 96),Z6571,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2330,(R (R Z7640 u21 21) u85 85),Z2330,Z2330⟩,(R Z3262 u119 119)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5505,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1645 96),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),Z7794,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5951,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z7056 u21 21) u85 85),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,Z2784,Z3764⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6340,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2191,(R (R Z7426 u21 21) u85 85),Z2191,Z2191⟩,Z3032,Z4900⟩⟩,⟨⟨⟨Z323,Z5260,Z323,Z323⟩,⟨(R Z1514 u85 85),Z6623,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u48 Z2350 48),(R (R Z7658 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3327⟩,⟨⟨Z627,Z5652,Z627,Z627⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6859 u68 68) u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7850 u119 119),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3572⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6014 u68 68) u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2010,(R (R (R Z7114 u21 21) u85 85) u119 119),Z2010,Z2010⟩,(R u116 Z2879 116),Z3854⟩,⟨⟨(R Z1330 u10 10),Z6422,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2229,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2229,Z2229⟩,Z3101,Z5058⟩⟩,⟨⟨⟨Z379,Z5305,Z379,Z379⟩,⟨(R u96 Z1548 96),(R Z6692 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2388 112),(R (R (R Z7682 u21 21) u85 85) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3382⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5745,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1818,(R (R (R Z6959 u21 21) u70 70) u85 85),Z1818,Z1818⟩,(R u116 (R Z2675 u115 115) 116),Z3641⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R Z6070 u70 70),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u112 Z2061 112),(R Z7303 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2959,Z3877⟩,⟨⟨Z1382,(R (R Z6462 u21 21) u85 85),Z1382,Z1382⟩,⟨(R u48 Z2254 48),(R (R Z7542 u82 82) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3152,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5104,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1395,(R (R Z6474 u21 21) u85 85),Z1395,Z1395⟩,⟨(R u112 Z2269 112),(R (R Z7567 u21 21) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3157⟩,⟨⟨(R u74 (R u66 Z496 66) 74),Z5368,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1573 32),Z6708,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3394⟩,⟨⟨(R Z694 u10 10),Z5785,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u116 Z1852 116),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u113 Z2712 113),Z3665⟩,⟨⟨Z1148,(R Z6096 u70 70),Z1148,Z1148⟩,⟨(R u112 Z2071 112),(R (R (R Z7333 u21 21) u85 85) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R Z2971 u50 50) u57 57),Z3885⟩⟩,⟨⟨⟨Z161,Z5146,Z161,Z161⟩,⟨(R u32 Z1425 32),Z6532,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2312,Z7610,Z2312,Z2312⟩,Z3208⟩,⟨⟨Z529,Z5463,Z529,Z529⟩,⟨(R u96 Z1607 96),(R Z6766 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2457 48),(R Z7772 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3445⟩,⟨⟨Z761,Z5859,Z761,Z761⟩,⟨Z1925,(R Z7006 u70 70),Z1925,Z1925⟩,Z2770,Z3716⟩,⟨⟨(R u32 Z1218 32),Z6260,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2138,(R Z7392 u119 119),Z2138,Z2138⟩,Z2999,Z4794⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5213,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1479,Z6592,Z1479,Z1479⟩,⟨Z2338,(R (R (R Z7645 u21 21) u85 85) u98 98),Z2338,Z2338⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z586 u10 10),Z5558,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1650 96),(R (R (R Z6826 u21 21) u68 68) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2480 112),Z7811,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5968 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1977,(R (R Z7095 u21 21) u85 85),Z1977,Z1977⟩,(R u51 Z2794 51),Z3826⟩,⟨⟨Z1284,(R Z6372 u82 82),Z1284,Z1284⟩,⟨Z2205,(R (R Z7432 u21 21) u85 85),Z2205,Z2205⟩,(R Z3046 u115 115),Z4912⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5265,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),(R Z6638 u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R (R Z7664 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3337⟩,⟨⟨Z638,Z5704,Z638,Z638⟩,⟨(R u51 Z1771 51),(R (R (R Z6889 u21 21) u70 70) u85 85),(R u51 Z1771 51),(R u51 Z1771 51)⟩,(R u51 (R u49 Z2588 49) 51),Z3615⟩,⟨⟨Z1003,(R Z6026 u68 68),Z1003,Z1003⟩,⟨(R Z2024 u119 119),(R Z7130 u98 98),(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R u113 Z2927 113),Z3864⟩,⟨⟨(R u74 Z1349 74),(R (R Z6449 u21 21) u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2234,(R (R (R Z7509 u21 21) u82 82) u85 85),Z2234,Z2234⟩,Z3121,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5122,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1402,(R (R (R Z6480 u21 21) u85 85) u119 119),Z1402,Z1402⟩,⟨(R u112 Z2279 112),(R (R Z7571 u21 21) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3176⟩,⟨⟨(R u74 (R u66 Z500 66) 74),Z5422,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R u32 Z1578 32),(R (R (R (R Z6719 u21 21) u68 68) u70 70) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z7739 u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3422⟩,⟨⟨(R u74 Z716 74),Z5811,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R (R Z6978 u21 21) u70 70) u85 85) u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,Z2734,Z3675⟩,⟨⟨Z1180,(R (R Z6122 u21 21) u85 85),Z1180,Z1180⟩,⟨Z2084,(R (R Z7338 u21 21) u85 85),Z2084,Z2084⟩,Z2984,Z4752⟩⟩,⟨⟨⟨(R Z167 u2 2),Z5167,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R u96 Z1440 96),(R Z6544 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2316,Z7631,Z2316,Z2316⟩,Z3228⟩,⟨⟨(R Z534 u9 9),Z5478,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1632 32),(R Z6776 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2466 48),(R Z7778 u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3452⟩,⟨⟨Z772,Z5868,Z772,Z772⟩,⟨Z1934,(R (R Z7018 u70 70) u119 119),Z1934,Z1934⟩,Z2775,Z3756⟩,⟨⟨(R u96 Z1236 96),Z6288,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2162 u10 10),(R Z7403 u82 82),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u51 Z3007 51),Z4817⟩⟩,⟨⟨⟨Z305,Z5230,Z305,Z305⟩,⟨Z1499,Z6600,Z1499,Z1499⟩,⟨Z2342,(R (R (R Z7650 u21 21) u85 85) u98 98),Z2342,Z2342⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u74 Z595 74),Z5583,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1655 96),(R (R Z6841 u68 68) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z7815,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3553⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z5982 u21 21) u68 68) u85 85),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1992,Z7106,Z1992,Z1992⟩,(R u51 Z2804 51),Z3830⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z6400 u82 82),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2217,(R Z7484 u119 119),Z2217,Z2217⟩,(R Z3051 u115 115),Z4955⟩⟩,⟨⟨⟨Z354,Z5277,Z354,Z354⟩,⟨(R u32 Z1531 32),Z6650,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2375 112),(R (R (R Z7669 u21 21) u85 85) u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3352⟩,⟨⟨(R Z644 u9 9),Z5720,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u51 Z1785 51),(R Z6896 u70 70),(R u51 Z1785 51),(R u51 Z1785 51)⟩,(R u116 Z2668 116),Z3619⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R (R (R Z6053 u21 21) u70 70) u85 85),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u48 Z2039 48),Z7138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u113 Z2934 113),Z3870⟩,⟨⟨Z1363,(R (R (R Z6454 u21 21) u85 85) u98 98),Z1363,Z1363⟩,⟨Z2238,(R (R Z7523 u82 82) u98 98),Z2238,Z2238⟩,Z3132,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5138,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1407,(R (R Z6486 u21 21) u85 85),Z1407,Z1407⟩,⟨(R u112 Z2287 112),(R (R Z7576 u21 21) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3182⟩,⟨⟨(R u74 Z504 74),Z5454,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1599 96),(R (R (R Z6736 u21 21) u68 68) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2430 112),(R Z7746 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3430⟩,⟨⟨Z736,Z5816,Z736,Z736⟩,⟨Z1900,(R (R Z6988 u70 70) u119 119),Z1900,Z1900⟩,Z2754,Z3699⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z6154 u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7342 u21 21) u85 85),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z2990,Z4763⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5184,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1450 96),(R Z6566 u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2326,(R (R Z7636 u21 21) u85 85),Z2326,Z2326⟩,(R Z3258 u119 119)⟩,⟨⟨Z548,Z5501,Z548,Z548⟩,⟨(R u32 Z1640 32),(R Z6815 u68 68),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2472 112),Z7790,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3460⟩,⟨⟨Z777,Z5872,Z777,Z777⟩,⟨Z1953,(R (R Z7032 u70 70) u119 119),Z1953,Z1953⟩,Z2780,Z3761⟩,⟨⟨(R u96 Z1245 96),(R (R Z6302 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2181 74),(R (R Z7423 u21 21) u85 85),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3028,Z4858⟩⟩,⟨⟨⟨Z320,Z5253,Z320,Z320⟩,⟨Z1508,(R Z6616 u119 119),Z1508,Z1508⟩,⟨Z2346,(R (R Z7655 u21 21) u85 85),Z2346,Z2346⟩,Z3323⟩,⟨⟨Z621,Z5636,Z621,Z621⟩,⟨Z1723,(R (R Z6852 u68 68) u119 119),Z1723,Z1723⟩,⟨(R u113 Z2508 113),(R Z7843 u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3560⟩,⟨⟨Z942,(R Z5994 u68 68),Z942,Z942⟩,⟨Z1999,(R (R Z7110 u21 21) u85 85),Z1999,Z1999⟩,Z2864,Z3847⟩,⟨⟨Z1309,(R Z6412 u98 98),Z1309,Z1309⟩,⟨Z2225,(R Z7498 u82 82),Z2225,Z2225⟩,(R Z3077 u52 52),Z5053⟩⟩,⟨⟨⟨Z366,Z5298,Z366,Z366⟩,⟨(R u32 Z1535 32),Z6684,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2385 112),(R (R Z7679 u21 21) u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3375⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5733,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z6934 u21 21) u70 70) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u116 Z2672 116),Z3635⟩,⟨⟨Z1114,(R (R Z6062 u70 70) u98 98),Z1114,Z1114⟩,⟨(R u48 Z2048 48),(R Z7163 u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z2942,Z3874⟩,⟨⟨Z1376,(R (R Z6459 u21 21) u85 85),Z1376,Z1376⟩,⟨(R u48 Z2247 48),(R Z7537 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3140,Z5071⟩⟩⟩,⟨⟨⟨⟨Z147,Z5142,Z147,Z147⟩,⟨(R u32 Z1414 32),(R (R Z6491 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2306,Z7602,Z2306,Z2306⟩,Z3191⟩,⟨⟨Z517,Z5459,Z517,Z517⟩,⟨(R u96 Z1603 96),(R Z6741 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2434 112),(R (R Z7763 u98 98) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3436⟩,⟨⟨Z740,Z5848,Z740,Z740⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6994 u70 70) u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2763,Z3706⟩,⟨⟨(R u32 Z1209 32),Z6244,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7366 u119 119),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,Z2995,Z4775⟩⟩,⟨⟨⟨Z261,Z5192,Z261,Z261⟩,⟨(R u96 Z1458 96),Z6572,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2332,(R (R Z7641 u21 21) u85 85),Z2332,Z2332⟩,Z3264⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5506,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1646 96),(R (R (R Z6821 u21 21) u68 68) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2476 112),Z7795,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3489⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z5954 u68 68) u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z7058 u98 98),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,Z2785,Z3813⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z6353 u21 21) u82 82) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2193,(R (R Z7427 u21 21) u85 85),Z2193,Z2193⟩,Z3035,Z4902⟩⟩,⟨⟨⟨Z325,Z5261,Z325,Z325⟩,⟨Z1515,Z6624,Z1515,Z1515⟩,⟨(R u48 Z2351 48),(R (R Z7659 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3328⟩,⟨⟨Z628,Z5658,Z628,Z628⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6861 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z7851 u119 119),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3574⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6018 u68 68),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z2014,(R (R Z7115 u21 21) u85 85),Z2014,Z2014⟩,(R u116 Z2885 116),Z3859⟩,⟨⟨(R u74 Z1336 74),(R Z6434 u119 119),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2230,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2230,Z2230⟩,Z3105,Z5059⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5306,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u96 Z1549 96),(R Z6694 u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3384⟩,⟨⟨Z671,Z5746,Z671,Z671⟩,⟨Z1822,(R (R Z6967 u70 70) u119 119),Z1822,Z1822⟩,(R u116 (R Z2676 u115 115) 116),Z3651⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R Z6074 u70 70),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2064 112),Z7305,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2962,Z3878⟩,⟨⟨Z1385,(R (R Z6464 u21 21) u85 85),Z1385,Z1385⟩,⟨(R u48 Z2255 48),(R Z7543 u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3153,Z5091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5106,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1397,(R (R Z6476 u21 21) u85 85),Z1397,Z1397⟩,⟨(R u112 Z2273 112),(R (R (R Z7568 u21 21) u85 85) u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3158⟩,⟨⟨(R u74 Z497 74),Z5414,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1574 32),Z6710,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R Z7690 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395⟩,⟨⟨(R Z697 u10 10),Z5788,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1866 u68 68) u98 98),(R (R (R Z6974 u21 21) u70 70) u85 85),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,(R u113 Z2713 113),Z3666⟩,⟨⟨Z1158,Z6118,Z1158,Z1158⟩,⟨(R u112 Z2074 112),(R (R Z7334 u21 21) u85 85),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2978,Z3886⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5147,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u32 Z1426 32),(R Z6534 u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2313,Z7611,Z2313,Z2313⟩,Z3210⟩,⟨⟨Z531,Z5474,Z531,Z531⟩,⟨(R u32 Z1627 32),(R (R (R Z6767 u21 21) u68 68) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2461 48),Z7773,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3446⟩,⟨⟨Z763,Z5862,Z763,Z763⟩,⟨Z1929,(R Z7009 u70 70),Z1929,Z1929⟩,Z2771,Z3733⟩,⟨⟨(R u32 Z1221 32),Z6268,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2141,(R Z7393 u119 119),Z2141,Z2141⟩,(R u51 Z3004 51),Z4799⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5217,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1482,Z6593,Z1482,Z1482⟩,⟨Z2339,(R (R (R Z7647 u21 21) u85 85) u98 98),Z2339,Z2339⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z588 u10 10),Z5562,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1651 96),(R (R (R Z6827 u21 21) u68 68) u85 85),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2481 112),(R Z7812 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3510⟩,⟨⟨Z894,(R (R Z5974 u68 68) u82 82),Z894,Z894⟩,⟨Z1987,Z7100,Z1987,Z1987⟩,Z2795,Z3827⟩,⟨⟨Z1287,(R (R Z6388 u82 82) u119 119),Z1287,Z1287⟩,⟨Z2209,Z7453,Z2209,Z2209⟩,(R Z3047 u115 115),Z4916⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5266,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1521 32),(R Z6640 u119 119),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R (R Z7665 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3339⟩,⟨⟨(R Z640 u9 9),Z5706,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u51 Z1773 51),(R (R Z6891 u70 70) u98 98),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R u51 (R u49 Z2589 49) 51),Z3616⟩,⟨⟨(R Z1014 u52 52),(R Z6042 u70 70),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z2027 u119 119),(R Z7132 u98 98),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u113 Z2928 113),Z3866⟩,⟨⟨(R u74 Z1352 74),(R (R Z6450 u21 21) u85 85),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2235,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2235,Z2235⟩,(R Z3128 u57 57),Z5064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5127,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1403,(R (R Z6481 u21 21) u85 85),Z1403,Z1403⟩,⟨(R u112 Z2280 112),(R (R Z7573 u21 21) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3179⟩,⟨⟨(R u74 Z501 74),Z5432,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1579 32),(R (R Z6728 u68 68) u70 70),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2411 48),(R Z7741 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3424⟩,⟨⟨(R Z721 u70 70),Z5812,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z6979 u21 21) u70 70) u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,Z2748,Z3677⟩,⟨⟨Z1191,(R (R Z6124 u21 21) u85 85),Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R (R Z7339 u21 21) u85 85) u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z2985,Z4754⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5173,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1444 96),(R Z6552 u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2317,(R (R (R Z7633 u21 21) u85 85) u98 98),Z2317,Z2317⟩,Z3234⟩,⟨⟨(R Z538 u9 9),Z5479,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1633 32),(R Z6777 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2467 48),Z7780,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3454⟩,⟨⟨Z773,Z5869,Z773,Z773⟩,⟨Z1937,(R (R Z7027 u70 70) u119 119),Z1937,Z1937⟩,Z2776,Z3758⟩,⟨⟨(R u96 Z1238 96),Z6290,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,(R Z7404 u82 82),Z2168,Z2168⟩,Z3009,Z4825⟩⟩,⟨⟨⟨Z308,Z5236,Z308,Z308⟩,⟨Z1502,Z6602,Z1502,Z1502⟩,⟨Z2343,(R (R (R Z7651 u21 21) u85 85) u98 98),Z2343,Z2343⟩,Z3317⟩,⟨⟨(R Z616 u68 68),Z5586,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1656 96),(R (R (R Z6844 u68 68) u98 98) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),Z7816,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3555⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z5983 u21 21) u68 68) u85 85),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1993,(R (R Z7107 u21 21) u85 85),Z1993,Z1993⟩,(R u51 Z2805 51),Z3831⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R Z6401 u21 21) u85 85),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2218,(R Z7485 u119 119),Z2218,Z2218⟩,Z3052,Z4957⟩⟩,⟨⟨⟨Z357,Z5280,Z357,Z357⟩,⟨(R u32 Z1532 32),Z6652,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2376 112),(R (R Z7670 u21 21) u85 85),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3353⟩,⟨⟨Z647,Z5721,Z647,Z647⟩,⟨(R Z1787 u33 33),(R (R Z6897 u70 70) u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R u116 Z2669 116),Z3620⟩,⟨⟨Z1095,(R (R (R Z6054 u21 21) u70 70) u85 85),Z1095,Z1095⟩,⟨(R u48 Z2041 48),Z7145,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u113 Z2936 113),Z3871⟩,⟨⟨Z1372,(R (R (R Z6456 u21 21) u85 85) u98 98),Z1372,Z1372⟩,⟨Z2239,(R Z7531 u82 82),Z2239,Z2239⟩,Z3133,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5139,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1408,(R (R Z6488 u21 21) u85 85),Z1408,Z1408⟩,⟨Z2295,(R (R Z7577 u21 21) u85 85),Z2295,Z2295⟩,Z3184⟩,⟨⟨(R u74 (R u66 Z505 66) 74),Z5455,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R u96 Z1600 96),(R (R Z6738 u68 68) u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2431 112),(R Z7749 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3432⟩,⟨⟨Z737,Z5833,Z737,Z737⟩,⟨Z1905,(R Z6990 u70 70),Z1905,Z1905⟩,(R (R Z2755 u50 50) u53 53),Z3701⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6156 u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2110,(R (R Z7358 u98 98) u119 119),Z2110,Z2110⟩,Z2991,Z4768⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5185,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1452 96),(R Z6568 u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2327,(R (R Z7638 u21 21) u85 85),Z2327,Z2327⟩,Z3260⟩,⟨⟨Z557,Z5502,Z557,Z557⟩,⟨(R u32 Z1642 32),(R (R (R Z6818 u21 21) u68 68) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),(R Z7791 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3462⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5879 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1958,(R Z7034 u70 70),Z1958,Z1958⟩,Z2781,Z3762⟩,⟨⟨Z1254,(R (R Z6304 u21 21) u85 85),Z1254,Z1254⟩,⟨(R Z2183 u98 98),(R (R (R Z7424 u21 21) u85 85) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3029,Z4863⟩⟩,⟨⟨⟨Z321,Z5258,Z321,Z321⟩,⟨Z1511,Z6620,Z1511,Z1511⟩,⟨Z2347,(R (R (R Z7656 u21 21) u85 85) u119 119),Z2347,Z2347⟩,Z3325⟩,⟨⟨Z622,Z5648,Z622,Z622⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6853 u68 68),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2515 113),(R Z7844 u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3561⟩,⟨⟨Z967,(R Z6002 u68 68),Z967,Z967⟩,⟨Z2004,(R (R Z7111 u21 21) u85 85),Z2004,Z2004⟩,(R Z2865 u52 52),Z3848⟩,⟨⟨Z1312,Z6414,Z1312,Z1312⟩,⟨Z2226,(R (R (R Z7501 u21 21) u82 82) u85 85),Z2226,Z2226⟩,(R Z3078 u52 52),Z5056⟩⟩,⟨⟨⟨Z377,Z5303,Z377,Z377⟩,⟨(R u96 Z1546 96),Z6686,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2386 112),(R (R Z7680 u21 21) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3378⟩,⟨⟨(R Z667 u73 73),Z5743,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u116 Z2673 116),Z3637⟩,⟨⟨(R Z1119 u21 21),(R (R Z6064 u70 70) u98 98),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2050 48),(R Z7167 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2946,Z3875⟩,⟨⟨Z1380,(R (R Z6460 u21 21) u85 85),Z1380,Z1380⟩,⟨(R u48 Z2248 48),(R Z7538 u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3146,Z5072⟩⟩⟩,⟨⟨⟨⟨Z151,Z5143,Z151,Z151⟩,⟨(R u32 Z1418 32),(R (R Z6492 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2308,Z7603,Z2308,Z2308⟩,Z3201⟩,⟨⟨Z518,Z5460,Z518,Z518⟩,⟨(R u96 Z1604 96),(R Z6743 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2435 112),(R (R Z7765 u98 98) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3437⟩,⟨⟨Z746,Z5849,Z746,Z746⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7001 u70 70),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2764,Z3708⟩,⟨⟨(R u32 Z1210 32),(R (R Z6245 u21 21) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2134 u73 73) u97 97),Z7368,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,Z2996,Z4779⟩⟩,⟨⟨⟨Z262,Z5197,Z262,Z262⟩,⟨Z1466,Z6574,Z1466,Z1466⟩,⟨Z2333,(R (R Z7642 u21 21) u85 85),Z2333,Z2333⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z563 u67 67),Z5508,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1647 96),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2477 112),(R Z7799 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z5956 u68 68) u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1974 u70 70),Z7066,(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2786,Z3816⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6354 u21 21) u82 82) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2202,(R (R Z7429 u21 21) u85 85),Z2202,Z2202⟩,Z3037,Z4903⟩⟩,⟨⟨⟨Z326,Z5262,Z326,Z326⟩,⟨(R Z1516 u85 85),Z6626,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2352 48),(R (R Z7660 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3331⟩,⟨⟨Z632,Z5674,Z632,Z632⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6875 u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2553 113),Z7852,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3578⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6020 u68 68),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z2016,(R (R Z7116 u21 21) u85 85),Z2016,Z2016⟩,(R Z2890 u119 119),Z3860⟩,⟨⟨(R u74 Z1339 74),Z6440,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2231,(R (R (R Z7505 u21 21) u82 82) u85 85),Z2231,Z2231⟩,Z3108,Z5060⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5308,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1556 96),(R Z6696 u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z7684 u21 21) u85 85) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3385⟩,⟨⟨Z679,Z5748,Z679,Z679⟩,⟨(R Z1843 u52 52),(R Z6969 u70 70),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u116 (R Z2677 u115 115) 116),Z3656⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R Z6076 u70 70),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u112 Z2065 112),(R (R (R Z7308 u21 21) u82 82) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2965,Z3879⟩,⟨⟨Z1388,(R (R Z6465 u21 21) u85 85),Z1388,Z1388⟩,⟨(R u48 Z2259 48),(R Z7545 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3154,Z5093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5107,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1400,(R (R (R Z6477 u21 21) u85 85) u119 119),Z1400,Z1400⟩,⟨(R u112 Z2274 112),(R (R Z7569 u21 21) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3163⟩,⟨⟨(R u74 Z498 74),Z5417,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1575 32),Z6712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2406 48),(R Z7733 u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3397⟩,⟨⟨(R u74 Z703 74),Z5807,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1871,(R (R (R Z6975 u21 21) u70 70) u85 85),Z1871,Z1871⟩,(R u113 Z2724 113),Z3668⟩,⟨⟨Z1165,Z6120,Z1165,Z1165⟩,⟨(R u112 Z2076 112),(R (R Z7335 u21 21) u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2979,Z4742⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5152,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u32 Z1430 32),(R Z6540 u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2314,(R Z7628 u119 119),Z2314,Z2314⟩,Z3211⟩,⟨⟨Z532,Z5476,Z532,Z532⟩,⟨(R u32 Z1628 32),(R (R Z6769 u68 68) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2462 48),Z7774,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3449⟩,⟨⟨Z764,Z5864,Z764,Z764⟩,⟨Z1930,(R (R Z7012 u70 70) u119 119),Z1930,Z1930⟩,Z2773,Z3735⟩,⟨⟨(R u96 Z1232 96),Z6274,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2144,Z7395,Z2144,Z2144⟩,Z3005,Z4802⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5221,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1485,Z6594,Z1485,Z1485⟩,⟨Z2340,(R (R (R (R Z7648 u21 21) u85 85) u98 98) u119 119),Z2340,Z2340⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z590,Z5577,Z590,Z590⟩,⟨(R u96 Z1653 96),(R (R (R Z6828 u21 21) u68 68) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R Z7813 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3514⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z5978 u68 68),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1989,Z7102,Z1989,Z1989⟩,Z2796,Z3828⟩,⟨⟨Z1293,(R Z6390 u82 82),Z1293,Z1293⟩,⟨Z2211,Z7454,Z2211,Z2211⟩,(R Z3049 u115 115),Z4926⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5267,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z6646,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R (R Z7666 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3341⟩,⟨⟨(R Z641 u9 9),Z5707,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u51 Z1775 51),(R Z6893 u70 70),(R u51 Z1775 51),(R u51 Z1775 51)⟩,(R u51 (R u49 Z2590 49) 51),Z3617⟩,⟨⟨(R u116 Z1022 116),(R Z6044 u70 70),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z2028 u119 119),(R Z7135 u98 98),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u113 Z2930 113),Z3868⟩,⟨⟨(R Z1355 u82 82),(R (R Z6452 u21 21) u85 85),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2236,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2236,Z2236⟩,(R (R Z3130 u53 53) u57 57),Z5065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5133,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1404,(R (R Z6484 u21 21) u85 85),Z1404,Z1404⟩,⟨(R u112 Z2285 112),(R (R (R Z7574 u21 21) u85 85) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3180⟩,⟨⟨(R u74 (R u66 Z502 66) 74),Z5434,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u32 Z1580 32),(R Z6732 u68 68),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2428 112),(R (R Z7744 u98 98) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3427⟩,⟨⟨Z724,Z5813,Z724,Z724⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R (R Z6980 u21 21) u70 70) u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,Z2749,Z3684⟩,⟨⟨(R Z1195 u85 85),Z6126,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7340 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z2988,Z4757⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5178,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1445 96),(R (R Z6556 u98 98) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2319,(R (R Z7634 u21 21) u85 85),Z2319,Z2319⟩,Z3235⟩,⟨⟨Z544,Z5480,Z544,Z544⟩,⟨(R u32 Z1636 32),(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2468 48),Z7781,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3455⟩,⟨⟨Z774,Z5870,Z774,Z774⟩,⟨Z1943,(R Z7029 u70 70),Z1943,Z1943⟩,Z2777,Z3759⟩,⟨⟨(R u96 Z1242 96),Z6300,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2169 74),(R Z7410 u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3018,Z4848⟩⟩,⟨⟨⟨Z309,Z5242,Z309,Z309⟩,⟨Z1504,Z6604,Z1504,Z1504⟩,⟨Z2344,(R (R Z7652 u21 21) u85 85),Z2344,Z2344⟩,Z3319⟩,⟨⟨Z618,Z5597,Z618,Z618⟩,⟨(R u96 Z1657 96),(R (R Z6846 u68 68) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),Z7817,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3557⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5986 u68 68),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1996,(R (R (R Z7108 u21 21) u85 85) u98 98),Z1996,Z1996⟩,(R u51 Z2806 51),Z3832⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z6402 u21 21) u85 85),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2223,(R (R (R Z7489 u21 21) u82 82) u85 85),Z2223,Z2223⟩,Z3056,Z5001⟩⟩,⟨⟨⟨Z359,Z5287,Z359,Z359⟩,⟨(R u32 Z1533 32),(R Z6676 u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2377 112),(R (R Z7671 u21 21) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3355⟩,⟨⟨Z648,Z5727,Z648,Z648⟩,⟨Z1796,(R Z6898 u70 70),Z1796,Z1796⟩,(R u116 Z2670 116),Z3632⟩,⟨⟨Z1107,(R (R (R Z6056 u21 21) u70 70) u85 85),Z1107,Z1107⟩,⟨(R u48 Z2045 48),Z7150,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u113 Z2937 113),Z3872⟩,⟨⟨Z1374,(R (R Z6457 u21 21) u85 85),Z1374,Z1374⟩,⟨Z2240,(R (R Z7535 u82 82) u119 119),Z2240,Z2240⟩,Z3138,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1409,(R (R Z6489 u21 21) u85 85),Z1409,Z1409⟩,⟨Z2302,(R Z7584 u119 119),Z2302,Z2302⟩,Z3189⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5457,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1601 96),(R Z6739 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2432 112),(R Z7751 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3433⟩,⟨⟨Z738,Z5834,Z738,Z738⟩,⟨(R Z1918 u97 97),(R (R Z6992 u70 70) u98 98),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R (R Z2757 u50 50) u53 53),Z3703⟩,⟨⟨(R Z1199 u119 119),Z6160,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2121,(R Z7360 u98 98),Z2121,Z2121⟩,Z2993,Z4769⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5186,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1456 96),Z6569,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2328,(R (R (R Z7639 u21 21) u85 85) u119 119),Z2328,Z2328⟩,(R Z3261 u119 119)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5503,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1643 96),(R (R (R (R Z6819 u21 21) u68 68) u85 85) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),(R Z7792 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5943,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1971 u98 98),Z7055,(R Z1971 u98 98),(R Z1971 u98 98)⟩,Z2782,Z3763⟩,⟨⟨Z1255,Z6308,Z1255,Z1255⟩,⟨Z2189,(R (R Z7425 u21 21) u85 85),Z2189,Z2189⟩,Z3031,Z4868⟩⟩,⟨⟨⟨Z322,Z5259,Z322,Z322⟩,⟨(R Z1513 u85 85),Z6621,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨(R u48 Z2349 48),(R (R Z7657 u21 21) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3326⟩,⟨⟨Z626,Z5649,Z626,Z626⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6854 u68 68),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7849 u119 119),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3564⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6004 u68 68),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2007,(R (R Z7113 u21 21) u85 85),Z2007,Z2007⟩,(R Z2866 u52 52),Z3849⟩,⟨⟨Z1316,Z6420,Z1316,Z1316⟩,⟨Z2227,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z2227,Z2227⟩,(R u116 Z3080 116),Z5057⟩⟩,⟨⟨⟨Z378,Z5304,Z378,Z378⟩,⟨(R u96 Z1547 96),Z6688,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2387 112),(R (R Z7681 u21 21) u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3380⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5744,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6951 u70 70) u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u116 Z2674 116),Z3639⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R Z6066 u70 70),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2058 112),(R (R Z7295 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2958,Z3876⟩,⟨⟨Z1381,(R (R Z6461 u21 21) u85 85),Z1381,Z1381⟩,⟨(R u48 Z2249 48),(R Z7539 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3147,Z5077⟩⟩⟩,⟨⟨⟨⟨Z158,Z5144,Z158,Z158⟩,⟨(R u32 Z1419 32),Z6498,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2310,Z7604,Z2310,Z2310⟩,Z3206⟩,⟨⟨Z519,Z5461,Z519,Z519⟩,⟨(R u96 Z1605 96),(R (R Z6744 u68 68) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2436 112),(R Z7768 u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3439⟩,⟨⟨Z747,Z5852,Z747,Z747⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7002 u70 70),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2768,Z3710⟩,⟨⟨(R u32 Z1212 32),(R (R Z6246 u21 21) u85 85),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z7373 u119 119),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,Z2997,Z4784⟩⟩,⟨⟨⟨Z263,Z5203,Z263,Z263⟩,⟨Z1472,Z6576,Z1472,Z1472⟩,⟨Z2334,(R (R (R Z7643 u21 21) u85 85) u98 98),Z2334,Z2334⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5538,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1648 96),(R (R (R Z6824 u21 21) u68 68) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2478 112),Z7802,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5958 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z7070 u21 21) u85 85),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,(R u51 Z2792 51),Z3817⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z6356 u21 21) u82 82) u85 85),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2203,(R (R (R Z7430 u21 21) u85 85) u119 119),Z2203,Z2203⟩,Z3041,Z4904⟩⟩,⟨⟨⟨Z336,Z5263,Z336,Z336⟩,⟨(R Z1517 u85 85),Z6628,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R u48 Z2359 48),(R (R Z7662 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3333⟩,⟨⟨Z633,Z5679,Z633,Z633⟩,⟨Z1765,(R Z6876 u68 68),Z1765,Z1765⟩,(R u51 (R u49 Z2586 49) 51),Z3579⟩,⟨⟨Z989,(R Z6022 u68 68),Z989,Z989⟩,⟨Z2018,(R (R Z7117 u21 21) u85 85),Z2018,Z2018⟩,(R u113 Z2921 113),Z3861⟩,⟨⟨Z1340,Z6442,Z1340,Z1340⟩,⟨Z2232,(R (R (R Z7507 u21 21) u82 82) u85 85),Z2232,Z2232⟩,Z3109,Z5061⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5309,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1558 96),(R Z6698 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2402 48),(R (R Z7685 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3392⟩,⟨⟨Z680,Z5749,Z680,Z680⟩,⟨(R Z1844 u52 52),(R (R (R Z6971 u21 21) u70 70) u85 85),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u116 (R Z2678 u115 115) 116),Z3658⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R Z6084 u70 70),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u112 Z2067 112),(R Z7312 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R (R Z2967 u50 50) u57 57),Z3880⟩,⟨⟨Z1390,(R (R Z6466 u21 21) u85 85),Z1390,Z1390⟩,⟨(R u48 Z2260 48),(R Z7551 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3155,Z5097⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23300 ok23300)
