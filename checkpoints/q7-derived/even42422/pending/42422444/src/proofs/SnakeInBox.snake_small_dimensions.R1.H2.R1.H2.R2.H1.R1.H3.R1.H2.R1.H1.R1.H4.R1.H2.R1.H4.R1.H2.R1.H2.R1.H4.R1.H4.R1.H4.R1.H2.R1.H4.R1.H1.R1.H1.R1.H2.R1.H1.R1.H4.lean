import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36920 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3342663) (lf 909835983628353606) (lf 2113540)) (node (lf 11342766217) (lf 9371864818334892130348) (lf 11342766217) (lf 11342766217)) (node (lf 990906280989769868) (lf 141301337702450) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68726792233005) (lf 7305658328797149446158) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879653521) (lf 9372080996614564446262) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895442) (lf 7305541231908302716936) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1135043461982617780) (lf 91266713174036) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10182981046451145187332) (lf 8043618169236979400728) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685107355) (lf 1157516372826439688) (lf 12685107355) (lf 12685107355)) (node (lf 67626341195803) (lf 891787500258377736) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727329366077) (lf 1125984577425653786) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186381) (lf 9372080982320913285148) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445588753034933305504) (lf 141303216979988) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 909804095509250060) (lf 17114587295) (lf 17114587295)) (node (lf 3178773) (lf 9076870031144286797860) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 9224444002425929318470) (lf 11208351879)) (node (lf 102266259734666) (lf 7896134300734210031662) (lf 102266259734666) (lf 102266259734666)) (node (lf 122609439695047) (lf 1098987171535028294) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203773485263) (lf 7453376396575170412558) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1216014783430656015) (lf 8043483056850111528976) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 93091568025198314593222676) (lf 9372081006510169096264) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 747672307484491784) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310192311) (lf 1071965570347876372) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003801768070) (lf 7895918118056491204636) (lf 819742003801768070) (lf 819742003801768070)) (node (lf 12685107357) (lf 88520081686540) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 9076897037348888281096) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889951) (lf 1071941381092376602) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 122608365592731) (lf 8043591150937750011934) (lf 122608365592731) (lf 122608365592731)) (node (lf 963883583378350214) (lf 141297579819034) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1810593) (lf 8781559983183671934988) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 9002902911963730853926) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110510650499207) (lf 3244399) (lf 9224471026222716846154) (lf 110510650499207)) (node (lf 846773498580074636) (lf 8043618184630142189620) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965263) (lf 1157560357721391178) (lf 7583965263) (lf 7583965263)) (node (lf 16175194289) (lf 1098956382189486094) (lf 16175194289) (lf 16175194289))) (node (node (lf 7600842271574581174406) (lf 9371765723749927010320) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802102669479) (lf 8855419053356566134862) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 9002704737087451774984) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130777) (lf 134148204101652) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738724379) (lf 6862999529118679597084) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 738678859104550926) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 945832893064839180) (lf 6241820701) (lf 6241820701)) (node (lf 2105585) (lf 9076545771971115532324) (lf 2105585) (lf 2105585))) (node (node (lf 3557105701) (lf 8043681222930297585694) (lf 3557105701) (lf 3557105701)) (node (lf 14564270217) (lf 945846092506480676) (lf 14564270217) (lf 14564270217)) (node (lf 1892551) (lf 9224479999337111142412) (lf 1892551) (lf 1892551)) (node (lf 3424553) (lf 9003083055948826001446) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13624270987) (lf 3342711) (lf 1126035154961088620) (lf 13624270987)) (node (lf 131404458745999) (lf 8043708257722201391158) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 137449758998636) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 1098962979258581012) (lf 8389566549) (lf 8389566549))) (node (node (lf 6493974569610265067656) (lf 6641530511643681980440) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639157) (lf 9372026973210245202010) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 7748380183268449107976) (lf 14564384969) (lf 14564384969)) (node (lf 140204578857147) (lf 9076536759274302636058) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 6862900449933387776138) (lf 8855274910680699322396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96718788214909369626001440) (lf 1125988427059118094) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604059) (lf 7453223273088327909388) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 9224263839749136498724) (lf 3514795) (lf 3514795))) (node (node (lf 96218610196615) (lf 9372026940224896368670) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053962173398221003) (lf 1157536166049300518) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 136355549855912) (lf 693632415188598798) (lf 136355549855912) (lf 136355549855912)) (node (lf 3522871) (lf 1126010965704917042) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 9799024774) (lf 3162443) (lf 9224281872839343685702) (lf 9799024774)) (node (lf 12416524453) (lf 9298276000423524368428) (lf 12416524453) (lf 12416524453)) (node (lf 44535523106831) (lf 141303216980018) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856700463) (lf 8781397854696597929998) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 774704907479523466) (lf 3359103) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1378133375436881971) (lf 9298086856935755857978) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 51132995624981) (lf 9076428662987640897544) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440148023) (lf 1125991174495322132) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282175635) (lf 9372026936926361485336) (lf 12282175635) (lf 12282175635)) (node (lf 16845856923) (lf 909815644542287880) (lf 16845856923) (lf 16845856923)) (node (lf 67626072629275) (lf 7748542312855034740744) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245789) (lf 8781541976481743814682) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282853224588) (lf 8043555122140730982430) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1736904) (lf 738678859909857306) (lf 1736904) (lf 1736904)) (node (lf 761945) (lf 1098955282677383180) (lf 761945) (lf 761945)) (node (lf 3326229) (lf 9224480012531250675748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 945866979670638666) (lf 13356032135)) (node (lf 128655344124042) (lf 9371873826633658515502) (lf 128655344124042) (lf 128655344124042)) (node (lf 122609439694991) (lf 1126008769299300422) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407143362735) (lf 9076689875064563744782) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 113809185431687) (lf 7600770206279531741200) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098981675520925860) (lf 8855419052257054507084) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12618104422856315822150) (lf 945830694041583624) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372063017957968232630) (lf 945866977925742612) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 963870386419859590) (lf 9297870667660967264284) (lf 963870386419859590) (lf 963870386419859590)) (node (lf 16980091061) (lf 909804099200434188) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 6124958620587021942796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106302) (lf 9003083049351756234778) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8191210140627843104910) (lf 9150404802561591132190) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1646665) (lf 1157559254988521498) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 8781596011980690964492) (lf 2105553) (lf 2105553)) (node (lf 3490079) (lf 8781559997477323096102) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261243017) (lf 3342703) (lf 1108000964973789266) (lf 110512261243017)) (node (lf 11879702695) (lf 9150512901047276126260) (lf 11879702695) (lf 11879702695)) (node (lf 5436448785) (lf 1071972168693039186) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 9076870019049658892302) (lf 16443662547) (lf 16443662547))) (node (node (lf 26939175854093) (lf 7600977371862391160848) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454263) (lf 9298239990318203011150) (lf 16577454263) (lf 16577454263)) (node (lf 9076798002144061571270) (lf 738665109035188232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 1108016358136594452) (lf 2056315) (lf 2056315))) (node (node (lf 1270064576834273307) (lf 8855247889082935050268) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325087) (lf 891801246435426318) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1107962482066096140) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 945846087204618276) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 8855364983772758523934) (lf 99517413531813) (lf 99517413531813)) (node (lf 50033081294923) (lf 1157555957124677668) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 891790796242714638) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 9224480013630762303526) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 9371873831031705026614) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 1157559260625666158) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 13724936103172250435636) (lf 891802890870751252) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 7674638256168252833928) (lf 6641539518842936737816) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622761) (lf 9372081028500401651824) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 9076545756577952743432) (lf 16711885013) (lf 16711885013)) (node (lf 138004481663163) (lf 7748380193164053757978) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8043618171440365453450) (lf 8043681221830785957916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564833) (lf 91270269943828) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 9002749775282748817420) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 9002920925262728740900) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981128999046) (lf 7379517376979811090472) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1053962173398212746) (lf 141298385125414) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16846282987) (lf 9224065669270903930894) (lf 16846282987) (lf 16846282987)) (node (lf 3350935) (lf 1126015363751493682) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1409392645) (lf 3293515) (lf 9076743949046417866822) (lf 1409392645)) (node (lf 11745468555) (lf 7896026214343152943150) (lf 11745468555) (lf 11745468555)) (node (lf 61028197556239) (lf 141304022384690) (lf 61028197556239) (lf 61028197556239)) (node (lf 13503584177088541343790) (lf 891790796242960398) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 918828892453732493) (lf 3506559) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 168229171806259) (lf 9298122885732774887482) (lf 168229171806259) (lf 168229171806259)) (node (lf 14564368595) (lf 639585917232857096) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672243) (lf 7248166932) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14429659271) (lf 6420178592157042720796) (lf 14429659271) (lf 14429659271)) (node (lf 8389107771) (lf 1098966828892192776) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 9076707886164538376200) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 7748542322750639390746) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431771) (lf 8043564129339985739806) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 141297579343898) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 7748524300655548481548) (lf 1827037) (lf 1827037)) (node (lf 3490073) (lf 91266713272358) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 9224317903835385970762) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 9371927869829187059758) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 131405532684431) (lf 141300801044554) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 9002920913168100835342) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113811198697611) (lf 7527055287578597376016) (lf 113811198697611) (lf 113811198697611)) (node (lf 1098981675520925860) (lf 9298276018015710412876) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14564384967) (lf 1125974681820758024) (lf 14564384967) (lf 14564384967)) (node (lf 2039929) (lf 1107996566926999572) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028833030774792) (lf 8043537106642709839900) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 4228341815) (lf 1157555955514064908) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 639588120148426764) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105473) (lf 9224480007033692536858) (lf 2105473) (lf 2105473))) (node (node (lf 270361) (lf 7600896314765679738910) (lf 270361) (lf 270361)) (node (lf 14564270279) (lf 1157562553523453978) (lf 14564270279) (lf 14564270279)) (node (lf 1990887) (lf 1071933684510982156) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 945847188461338662) (lf 3162407) (lf 3162407)))) (node (node (node (lf 900812294652502150) (lf 3482023) (lf 9224444009022999085138) (lf 900812294652502150)) (node (lf 11745419407) (lf 9298239976024551850036) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 1108000967859552338) (lf 14027448525) (lf 14027448525)) (node (lf 1126035163149394130) (lf 9224480000436622770190) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 44531361882121) (lf 8043708236831480463376) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655833) (lf 9372081009808703979598) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 738665112927502344) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 6125057707475405668378) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 102814874558603) (lf 9150404801462079504412) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325175) (lf 1157540562485264398) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 7305604284502109274124) (lf 14832804045) (lf 14832804045)) (node (lf 3285391) (lf 1107975676205875236) (lf 3285391) (lf 3285391))) (node (node (lf 12081004709) (lf 8043735266125826129950) (lf 12081004709) (lf 12081004709)) (node (lf 181425459003467) (lf 1157560355171254308) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175128777) (lf 1071934784021889038) (lf 16175128777) (lf 16175128777)) (node (lf 3195187) (lf 1071965570347876402) (lf 3195187) (lf 3195187)))) (node (node (node (lf 42334217805837) (lf 3187075) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703057) (lf 9371909859828724056118) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 1157560360539963508) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 1071946878649925652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29139004497941) (lf 9297870665461944008728) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622825) (lf 137449759055994) (lf 16711622825) (lf 16711622825)) (node (lf 16711884953) (lf 945830694041829384) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034554964132026) (lf 9076545766473557393434) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025429) (lf 9371864809538799108124) (lf 33537051025429) (lf 33537051025429)) (node (lf 1548449) (lf 108862456250388) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 7305658327697637818380) (lf 14967070927) (lf 14967070927)) (node (lf 3326221) (lf 8781596025174830497828) (lf 3326221) (lf 3326221))) (node (node (lf 22542605918217) (lf 9372026945722454507560) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458444) (lf 1157560355305472038) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056427) (lf 7453223274187839537166) (lf 2056427) (lf 2056427)) (node (lf 3473729) (lf 137447141638194) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1122439) (lf 3490125) (lf 1107994367904022598) (lf 1122439)) (node (lf 12550791307) (lf 9297996778346138517550) (lf 12550791307) (lf 12550791307)) (node (lf 114912858300615) (lf 1157540566243360838) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735783) (lf 1071934784022134798) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863553039) (lf 5829873768000938803216) (lf 43433863553039) (lf 43433863553039)) (node (lf 29140480991253) (lf 9298140900131284402234) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443449557) (lf 8781289765007005958152) (lf 16443449557) (lf 16443449557)) (node (lf 140204310421719) (lf 137447141163028) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14429905043) (lf 7379409283991684235292) (lf 14429905043) (lf 14429905043)) (node (lf 8389107757) (lf 1157503178955145228) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 1098953083654602760) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634747966) (lf 945840591391571994) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10551960982613844549646) (lf 9371729702649489375262) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 118211393167559) (lf 1157536165243994138) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826977) (lf 9076689873965052117004) (lf 1826977) (lf 1826977)) (node (lf 3277083) (lf 7453376409769309945894) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740061028098951421956) (lf 3490145) (lf 1126010965705195594) (lf 9740061028098951421956)) (node (lf 11611185293) (lf 9372062977818008420398) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125297806) (lf 1098989367538040865) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 9002956941965119864846) (lf 1974385) (lf 1974385))) (node (node (lf 6420178585566483398790) (lf 9371729694952907980816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633258023) (lf 8855401038958056620110) (lf 65424633258023) (lf 65424633258023)) (node (lf 14967038163) (lf 7305604282303086018568) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955258445950812216) (lf 1098993765584617492) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972878685320454280) (lf 6862972507520915324956) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228309039) (lf 88520215658510) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 747674506507747340) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 7748380198661611896868) (lf 1056881) (lf 1056881))) (node (node (lf 1319065) (lf 8855274911780210950174) (lf 1319065) (lf 1319065)) (node (lf 14564270279) (lf 891802894830452772) (lf 14564270279) (lf 14564270279)) (node (lf 892965) (lf 9003083041655174840332) (lf 892965) (lf 892965)) (node (lf 3309863) (lf 1071947978162143270) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1155211) (lf 3211639) (lf 1108016358136594540) (lf 1155211)) (node (lf 16040452239) (lf 9297996782744185028662) (lf 16040452239) (lf 16040452239)) (node (lf 14027432137) (lf 141303216980076) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 891797393312530452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 82209907429036952849072136) (lf 9372026932528314974224) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639541) (lf 9371927891819419615318) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 9224110701968642834440) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936633724986) (lf 7748371185964799000602) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 102815008776331) (lf 7600896313666168111132) (lf 102815008776331) (lf 102815008776331)) (node (lf 516153) (lf 1098966829294845966) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 9076491715581447454732) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 891802893421166628) (lf 3350935) (lf 3350935))) (node (node (lf 161631296618535) (lf 9298140884738121613342) (lf 161631296618535) (lf 161631296618535)) (node (lf 129207314784459) (lf 141298384650278) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712081577) (lf 6125012664882062114830) (lf 16712081577) (lf 16712081577)) (node (lf 3326259) (lf 111057922768946) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9887797121271134789636) (lf 3309947) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174686383) (lf 9150666024534118629430) (lf 16174686383) (lf 16174686383)) (node (lf 133605361377491) (lf 5239505895649074839560) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863572) (lf 91262820859924) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46731190509573) (lf 8043591147639215128600) (lf 46731190509573) (lf 46731190509573)) (node (lf 67624193450035) (lf 88519813005320) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978075) (lf 1107960283043086344) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732084845) (lf 945840589646479386) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 9150566931048665137180) (lf 33537050976269) (lf 33537050976269)) (node (lf 2105529) (lf 7248027668) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 8781397853597086302220) (lf 17114587351) (lf 17114587351)) (node (lf 3440913) (lf 1071946878650515492) (lf 3440913) (lf 3440913))) (node (node (lf 92919941079177) (lf 9371765739143089799212) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738507) (lf 141300532297778) (lf 14832738507) (lf 14832738507)) (node (lf 68727060930637) (lf 9002749776382260445198) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211591) (lf 1108019656671526962) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 1138823) (lf 3424585) (lf 8781560015069509140550) (lf 1138823)) (node (lf 97318121808009) (lf 8043708252224643252268) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 10805411890) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7453232281387094294542) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 3473789) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686377) (lf 8043681238323460374586) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113170) (lf 7748263089678137262088) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 2023543) (lf 1071947978161569812) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645284720644) (lf 8043699234030272217112) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16845873339) (lf 88519813251080) (lf 16845873339) (lf 16845873339)) (node (lf 67626072694859) (lf 8781541966586139164680) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 7453376403172240179226) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 6862945487022662680606) (lf 121506572230797) (lf 121506572230797)) (node (lf 14295867593) (lf 134151224066068) (lf 14295867593) (lf 14295867593)) (node (lf 778333) (lf 945832893065084940) (lf 778333) (lf 778333)) (node (lf 3227925) (lf 9224443983734231646244) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 9076897071433748742214) (lf 13355835527)) (node (lf 128655344124076) (lf 8043708253324154880046) (lf 128655344124076) (lf 128655344124076)) (node (lf 131405532717255) (lf 1157559257941311558) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485231) (lf 7748524301755060109326) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1216014783430770703) (lf 6641539514444890226704) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 8043708269816829296716) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 74770146295816) (lf 52232641470535) (lf 52232641470535)) (node (lf 135805189939383) (lf 1098987168514752532) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963857191877623942) (lf 8043492070646436053020) (lf 963857191877623942) (lf 963857191877623942)) (node (lf 16980091067) (lf 141296639819788) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 9224479997138087886856) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204310388927) (lf 1098962979259252762) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819095695) (lf 8855247890182446678046) (lf 12819095695) (lf 12819095695)) (node (lf 1035941177416278150) (lf 1071945232335880218) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1777873) (lf 9002920912068589207564) (lf 1777873) (lf 1777873)) (node (lf 3359007) (lf 9224263840848648126502) (lf 3359007) (lf 3359007)))) (node (node (node (lf 92919001391241) (lf 3260783) (lf 9224480033421971603530) (lf 92919001391241)) (node (lf 1433647) (lf 7822338320538517733428) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 1157562556744679498) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731607728) (lf 1107963581578444814) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7600842271574514024582) (lf 7527109330774125920272) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16577405111) (lf 9150566958536455831630) (lf 16577405111) (lf 16577405111)) (node (lf 14967038151) (lf 9076491713382424199176) (lf 14967038151) (lf 14967038151)) (node (lf 16712130745) (lf 135247849947156) (lf 16712130745) (lf 16712130745))) (node (node (lf 50031738740763) (lf 7379508363183486566428) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 1157516373229092878) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 76973061865484) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 9224119724561060380708) (lf 3162371) (lf 3162371))) (node (node (lf 2751766533) (lf 7600977379558972555294) (lf 2751766533) (lf 2751766533)) (node (lf 1646729) (lf 945846090358997028) (lf 1646729) (lf 1646729)) (node (lf 1892519) (lf 738668406630416398) (lf 1892519) (lf 1892519)) (node (lf 3457321) (lf 9224443984833743274022) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1269899) (lf 3375481) (lf 9076897093423981297774) (lf 1269899)) (node (lf 8781505959783715618958) (lf 8855364996966898057270) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 141304022384748) (lf 16174948497) (lf 16174948497)) (node (lf 8389566517) (lf 1125984577425457172) (lf 8389566517) (lf 8389566517))) (node (node (lf 7674566190327676371080) (lf 6862891440528599253016) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639145) (lf 9372081016405773746266) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 747672312182259720) (lf 16711885015) (lf 16711885015)) (node (lf 140204578791643) (lf 9224110711864247484442) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 8043492070650799079562) (lf 9150422815860589019164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564861) (lf 1157562552718147598) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 7748371178268217606156) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 7748542328248197529636) (lf 3547567) (lf 3547567))) (node (node (lf 100617059360903) (lf 9298275992726942973982) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982156300426) (lf 945847192018108454) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131956832010408) (lf 8781343811501069385742) (lf 131956832010408) (lf 131956832010408)) (node (lf 3359035) (lf 115455969345586) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 872488965) (lf 3195211) (lf 945864780647383110) (lf 872488965)) (node (lf 11342749833) (lf 9372080991117006307372) (lf 11342749833) (lf 11342749833)) (node (lf 61028197556295) (lf 141303619682354) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 9002758783581515202574) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 918820095555379338) (lf 3383707) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1378133375436881971) (lf 9371873833230728282170) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327135158293) (lf 639585915219591176) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 108856349179924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14429659283) (lf 9372080980121890029592) (lf 14429659283) (lf 14429659283)) (node (lf 1126004373065261210) (lf 945844441561317384) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357895706) (lf 909801898767892488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345000124) (lf 9002902905366661087258) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1302559) (lf 6641611579735509680158) (lf 1302559) (lf 1302559)) (node (lf 1736908) (lf 747686059164614682) (lf 1736908) (lf 1736908)) (node (lf 1056857) (lf 1107962482066341900) (lf 1056857) (lf 1056857)) (node (lf 3408153) (lf 891803990382493734) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3424599) (lf 8781596046065551425610) (lf 1122313)) (node (lf 1417261) (lf 9150548926545760272430) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 1157562556476244038) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 9224263827654508593166) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 96217938927759) (lf 8043492064049366286352) (lf 96217938927759) (lf 96217938927759)) (node (lf 134153036562613) (lf 9298140910026889052236) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311441748167) (lf 74774038609928) (lf 119311441748167) (lf 119311441748167)) (node (lf 9150697582724241866934) (lf 111057922768916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 963870386419810438) (lf 9371657643955939688476) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 12684992669) (lf 945844441829752844) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 639588116256112652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099733975230) (lf 9076870025646728658970) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1318945) (lf 9297978755151535980574) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1107974029354909722) (lf 48933166964745) (lf 48933166964745)) (node (lf 1712289) (lf 9002956940865608237068) (lf 1712289) (lf 1712289)) (node (lf 3522847) (lf 9002920926362240368678) (lf 3522847) (lf 3522847)))) (node (node (node (lf 756688309946753158) (lf 3408241) (lf 1126015363751706706) (lf 756688309946753158)) (node (lf 11879702671) (lf 9298086853637220974644) (lf 11879702671) (lf 11879702671)) (node (lf 7583965257) (lf 1157555960211685458) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 9224443971639603740686) (lf 16846348531) (lf 16846348531))) (node (node (lf 44531361898509) (lf 8043699229632225706000) (lf 44531361898509) (lf 44531361898509)) (node (lf 16577388711) (lf 9372026966613175435342) (lf 16577388711) (lf 16577388711)) (node (lf 5973401685) (lf 7305649318299359805448) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979483) (lf 1108019656671526932) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1270064576834289691) (lf 9371756723147742019612) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 17114325179) (lf 1157533965415399438) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 6051225687487578062860) (lf 14832853197) (lf 14832853197)) (node (lf 3227907) (lf 90167201644580) (lf 3227907) (lf 3227907))) (node (node (lf 98967590600869) (lf 9150512888952648220702) (lf 98967590600869) (lf 98967590600869)) (node (lf 1486237360290627659) (lf 1098968479837356068) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577781959) (lf 909805195020632078) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 909835981346619442) (lf 3457325) (lf 3457325)))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 9371900852629469298742) (lf 7583703085) (lf 7583703085)) (node (lf 185823237144659) (lf 1157560360137310318) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641320661) (lf 909817289648668692) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 6862900447727854010392) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 9372081032898448162936) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 9224119709167897591816) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501134042) (lf 747682207786909722) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8043618172539877081226) (lf 7600977378459460927516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105535) (lf 141298384551956) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 9076536751577721241612) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 9076707901557701165092) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652230) (lf 9371765736944066543656) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 1157555957258895398) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 6125057700878335901710) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 130849266565170) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 2483134469) (lf 3342667) (lf 9224317901636362715206) (lf 2483134469)) (node (lf 12550774923) (lf 9150404811357684154414) (lf 12550774923) (lf 12550774923)) (node (lf 61029271330887) (lf 909835987185123398) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648386740299874350) (lf 909805195020877838) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9371909862027747311674) (lf 1482805) (lf 1482805)) (node (lf 14832804051) (lf 7305550239107557474312) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 130849266090004) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14429905049) (lf 6641539521041959993372) (lf 14429905049) (lf 14429905049)) (node (lf 4094074909) (lf 1157559253780561928) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 945830695786921992) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243729007) (lf 909811794372542490) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10551960966121102983182) (lf 8855220868584682405918) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 179225630408775) (lf 891801247240732698) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827033) (lf 891789699281633292) (lf 1827033) (lf 1827033)) (node (lf 3522841) (lf 1098969576328544294) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852274697) (lf 3408225) (lf 1071967769371443274) (lf 40133852274697)) (node (lf 11879686309) (lf 9298239972726016966702) (lf 11879686309) (lf 11879686309)) (node (lf 8781650092566125297862) (lf 1071967769371164705) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762365821102) (lf 9076707889463073259534) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 113810124955783) (lf 7600842263873569800208) (lf 113810124955783) (lf 113810124955783)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 16577667287) (lf 6051225685288554807304) (lf 16577667287) (lf 16577667287)) (node (lf 66528440393817) (lf 1126010965704917012) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 84628054252200188107194376) (lf 8043555121041219354652) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341807) (lf 1098966829160628236) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 9002650696090946486284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056895) (lf 747687701452734500) (lf 1056895) (lf 1056895))) (node (node (lf 270353) (lf 7822257243650597011486) (lf 270353) (lf 270353)) (node (lf 1646791) (lf 1157516374705487908) (lf 1646791) (lf 1646791)) (node (lf 1990891) (lf 1098955282677858316) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8781596026274342125606) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812294652559497) (lf 3506545) (lf 9076897078030818508882) (lf 900812294652559497)) (node (lf 16040452263) (lf 9372026952319524274228) (lf 16040452263) (lf 16040452263)) (node (lf 14027448521) (lf 1157560358258262098) (lf 14027448521) (lf 14027448521)) (node (lf 2007157) (lf 738675003700232212) (lf 2007157) (lf 2007157))) (node (node (lf 82208726765350394861289480) (lf 8855364976076177129488) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 8120639543) (lf 9372026969911710318676) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 8781388844198808289288) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936701104218) (lf 738675004639838234) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 120407060603019) (lf 9371765730346996776988) (lf 120407060603019) (lf 120407060603019)) (node (lf 12819226783) (lf 88520216379406) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 7748326142271943819276) (lf 16980353237) (lf 16980353237)) (node (lf 3293443) (lf 1125990074983792676) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 8043744273325080887326) (lf 1368103) (lf 1368103)) (node (lf 181425459019851) (lf 1125990077601628196) (lf 181425459019851) (lf 181425459019851)) (node (lf 16711999689) (lf 1098956382188765198) (lf 16711999689) (lf 16711999689)) (node (lf 3227955) (lf 1098987168514752562) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9887652997286160605188) (lf 3219847) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11879702701) (lf 9150566945342316298294) (lf 11879702701) (lf 11879702701)) (node (lf 133605092925651) (lf 1157562559563251828) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 1098968476816801812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46731190542357) (lf 6641584554839210524696) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622809) (lf 1157502079175065608) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 74774038855688) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 9224119719063502241818) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069845) (lf 8043708243428550230044) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 141300532297748) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 7453232280287582666764) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 9002956954059747770404) (lf 3211535) (lf 3211535))) (node (node (lf 10920724719606218145800) (lf 9372080988917983051816) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12249124504285802504204) (lf 1125991177113255974) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1925323) (lf 7748371179367729233934) (lf 1925323) (lf 1925323)) (node (lf 3506497) (lf 1099009158747635762) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 11208302727) (lf 3195219) (lf 1126008766681940038) (lf 11208302727)) (node (lf 15772115119) (lf 9371783754641110941742) (lf 15772115119) (lf 15772115119)) (node (lf 131405666967755) (lf 141300532609094) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 1098956382189010958) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43433863667727) (lf 6641530507245635469328) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412517) (lf 9371927876426256826426) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443482325) (lf 9076437670186895654920) (lf 16443482325) (lf 16443482325)) (node (lf 140204310421687) (lf 909835981346619412) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429708423) (lf 7526983236581629083676) (lf 14429708423) (lf 14429708423)) (node (lf 8389107741) (lf 141296639574028) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 1107960283043561480) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457138711704186634616894) (lf 8781596019677272358938) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10671579279) (lf 6862999530218191224862) (lf 10671579279) (lf 10671579279)) (node (lf 127007486189767) (lf 945844442769276954) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810649) (lf 9224263826554996965388) (lf 1810649) (lf 1810649)) (node (lf 3293467) (lf 7748524314949199642662) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205143287027277828) (lf 3514795) (lf 9003083075740035301450) (lf 9740205143287027277828)) (node (lf 12684992653) (lf 9372080992216517935150) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092566125265038) (lf 1098989370558283850) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 9076743918260092289038) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7600770206283894702214) (lf 7822230214356251344912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512784544570728498) (lf 9150548944137946316878) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804116164807) (lf 7453178234893030866952) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259286072) (lf 1108000964973576212) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1269787) (lf 7600842270470639566876) (lf 1269787) (lf 1269787)) (node (lf 4228309023) (lf 141296773791758) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 76969169551372) (lf 6241869853) (lf 6241869853)) (node (lf 2105599) (lf 747687705345048612) (lf 2105599) (lf 2105599))) (node (node (lf 1319057) (lf 9150422816960100646942) (lf 1319057) (lf 1319057)) (node (lf 13490512009) (lf 1157533966891794468) (lf 13490512009) (lf 13490512009)) (node (lf 958501) (lf 9076870017950147264524) (lf 958501) (lf 958501)) (node (lf 3326247) (lf 1098969576329019430) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624254603) (lf 3252619) (lf 1126030756914511980) (lf 13624254603)) (node (lf 105015105872015) (lf 9371846809433940754486) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948557) (lf 134151224066156) (lf 16174948557) (lf 16174948557)) (node (lf 8121131093) (lf 909811792090447892) (lf 8121131093) (lf 8121131093))) (node (node (lf 82209907429036952849055752) (lf 9298275985030361579536) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825541145) (lf 9150666042126304673878) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 747672308289945608) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140467) (lf 738675008532152346) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 120407194820747) (lf 7822257242551085383708) (lf 120407194820747) (lf 120407194820747)) (node (lf 516145) (lf 1157559254183215118) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 6125057699778824273932) (lf 16980353181) (lf 16980353181)) (node (lf 3416479) (lf 8781541981979301953572) (lf 3416479) (lf 3416479))) (node (node (lf 161631833489447) (lf 9371927861033094037534) (lf 161631833489447) (lf 161631833489447)) (node (lf 129207314800843) (lf 891803996489564198) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174882985) (lf 693632411296284686) (lf 16174882985) (lf 16174882985)) (node (lf 3391797) (lf 1071967769371164722) (lf 3391797) (lf 3391797)))) (node (node (node (lf 112709673787531) (lf 3342715) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686313) (lf 9372026953419035902006) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954121427) (lf 6051162634893771505672) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1135043461982863540) (lf 891803990382395412) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46732801187861) (lf 7379517368183718068248) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450011) (lf 141296371138568) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905995) (lf 1125974681821003784) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732084829) (lf 84669643505690) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237020685) (lf 9298140883638609985564) (lf 51129237020685) (lf 51129237020685)) (node (lf 1450145) (lf 10805411860) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 9002758782482003574796) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 1107975676206350372) (lf 3457297) (lf 3457297))) (node (node (lf 11342766245) (lf 8043618180232095678508) (lf 11342766245) (lf 11342766245)) (node (lf 13758980237) (lf 111061479538738) (lf 13758980237) (lf 13758980237)) (node (lf 68727060930605) (lf 9076536752677232869390) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227975) (lf 1126034055449444402) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 1204359) (lf 3457353) (lf 9002920943954426413126) (lf 1204359)) (node (lf 11879653541) (lf 9298140892434703007788) (lf 11879653541) (lf 11879653541)) (node (lf 44535523139655) (lf 17247862834) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574799) (lf 7748380186566983991310) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 8043699252721969889338) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 630578721870413832) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1098969576328445972) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10182981059645553156100) (lf 9298077831044803428376) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12819325083) (lf 891801246032773128) (lf 12819325083) (lf 12819325083)) (node (lf 50033349713947) (lf 9002902895471056437256) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 7748524308352129875994) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990895282853224602) (lf 8043537107742221467678) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 14228750536) (lf 141303619682324) (lf 14228750536) (lf 14228750536)) (node (lf 778329) (lf 76973062111244) (lf 778329) (lf 778329)) (node (lf 3277077) (lf 9076897052742051069988) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1368199) (lf 3391829) (lf 9224471024023693590598) (lf 1368199)) (node (lf 128654538801290) (lf 9150512897748741242926) (lf 128654538801290) (lf 128654538801290)) (node (lf 113813078204559) (lf 1107994370789785670) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 891790798793261070) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96216999387275) (lf 6862900443329807499280) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460773) (lf 8855365009061525962828) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426781003847) (lf 891787497707831304) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363734) (lf 1107994367903711252) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870386419859602) (lf 8855148809891132719132) (lf 963870386419859602) (lf 963870386419859602)) (node (lf 12685058221) (lf 1157533965281181708) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 639588114242846732) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204310257855) (lf 1107970178648211482) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966579343) (lf 8043600158137004769310) (lf 14966579343) (lf 14966579343)) (node (lf 1035945575462789254) (lf 1157555956453589018) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2105561) (lf 9076707888363561631756) (lf 2105561) (lf 2105561)) (node (lf 3408159) (lf 7748542329347709157414) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187435657) (lf 3285391) (lf 1071972167417954386) (lf 110511187435657)) (node (lf 61026049777679) (lf 9371864822732938641460) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 141301337915474) (lf 5436448841) (lf 5436448841)) (node (lf 16577896691) (lf 1125977980356362254) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 7600896307069098344464) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9298140911126400680014) (lf 12819292327) (lf 12819292327)) (node (lf 16577716439) (lf 9224065665972369047560) (lf 16577716439) (lf 16577716439)) (node (lf 16712114393) (lf 137447141638164) (lf 16712114393) (lf 16712114393))) (node (node (lf 1270046982769180699) (lf 7822230220953321111580) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325111) (lf 88520215904270) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 1071933684510261260) (lf 6241755165) (lf 6241755165)) (node (lf 3187075) (lf 891802890870865956) (lf 3187075) (lf 3187075))) (node (node (lf 3557072901) (lf 9371864810638310735902) (lf 3557072901) (lf 3557072901)) (node (lf 14027399305) (lf 1157540563961659428) (lf 14027399305) (lf 14027399305)) (node (lf 16577847527) (lf 747675606019375118) (lf 16577847527) (lf 16577847527)) (node (lf 3506473) (lf 9076897053841562697766) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13624369291) (lf 3408249) (lf 9224471046013926146158) (lf 13624369291)) (node (lf 3288719377) (lf 9150512902146787754038) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 1099009158747635745) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 747687700647411732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850316) (lf 7526974227183351070744) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639129) (lf 9298276037806919712880) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 8781397851398063046664) (lf 14564384921) (lf 14564384921)) (node (lf 140204578660539) (lf 7305658335394219212826) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 8043618172539944263826) (lf 9297996768450533867548) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1564857) (lf 88521021014036) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 738667311950757900) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 909817291930681380) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981531660455) (lf 9372080983420424912926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1053955576194228362) (lf 1157540564095877158) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 136354878521512) (lf 9002704740385986658318) (lf 136354878521512) (lf 136354878521512)) (node (lf 3506491) (lf 1071972167417741362) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1409359877) (lf 3244363) (lf 8781596043866528170054) (lf 1409359877)) (node (lf 6789194545579406164104) (lf 7600869301964008489006) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 43435743043599) (lf 135250735710258) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253582) (lf 9076545759876487626766) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 918828891648401546) (lf 3441023) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 168228903354419) (lf 8043735281518988918842) (lf 168228903354419) (lf 168228903354419)) (node (lf 102762974726248130400632852) (lf 6051171642093026263048) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684412239320891446) (lf 111055640870932) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12282224793) (lf 6198817663272125448220) (lf 12282224793) (lf 12282224793)) (node (lf 4094124085) (lf 141296371859464) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 8781559980984648679432) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 9076689881661633511450) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 34636696870927) (lf 6862972508620426952734) (lf 34636696870927) (lf 34636696870927)) (node (lf 1630279) (lf 1157516374034399258) (lf 1630279) (lf 1630279)) (node (lf 729121) (lf 1125976880844259340) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 909818389160411174) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13745036271621) (lf 3391835) (lf 9002956974950468698186) (lf 13745036271621)) (node (lf 59926403915789) (lf 9371909855430677545006) (lf 59926403915789) (lf 59926403915789)) (node (lf 131406606491847) (lf 945866983227408458) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762366017742) (lf 7748542316153569624078) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113811198713999) (lf 9150296708473952649232) (lf 113811198713999) (lf 113811198713999)) (node (lf 134152768102564) (lf 9371927886321861476428) (lf 134152768102564) (lf 134152768102564)) (node (lf 14564384979) (lf 1098953083653881864) (lf 14564384979) (lf 14564384979)) (node (lf 9372063017957162926262) (lf 1071967769371164692) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1253401) (lf 6641584557038233780252) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 1157540562351046668) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 7305550241306580729868) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099197104318) (lf 9076897047244492931098) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270367) (lf 7379535385880762466334) (lf 270367) (lf 270367)) (node (lf 1477229061658451976) (lf 1157560354500165658) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 9445732885817342951584) (lf 9076743917160580661260) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 9076707902657212792870) (lf 3178789) (lf 3178789)))) (node (node (node (lf 900803498022609030) (lf 3441009) (lf 9003083080138081812562) (lf 900803498022609030)) (node (lf 16040468655) (lf 9371873829932193398836) (lf 16040468655) (lf 16040468655)) (node (lf 5436416017) (lf 1098993768604794962) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 9076897040647423164430) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854089) (lf 9298077826646756917264) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974287311014) (lf 9298276019115222040654) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 5973401673) (lf 7453223270889304653832) (lf 5973401673) (lf 5973401673)) (node (lf 69827377979451) (lf 1126034055449444372) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102814874558611) (lf 6863008536317934354460) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 1157536164438687758) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 6125012663782550487052) (lf 16980353243) (lf 16980353243)) (node (lf 3252619) (lf 1071946878650040356) (lf 3252619) (lf 3252619))) (node (node (lf 11544101029) (lf 9298086841542593069086) (lf 11544101029) (lf 11544101029)) (node (lf 1486237360290627659) (lf 1157559255659610148) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577781927) (lf 945833992576466958) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 945864778902454322) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288670225) (lf 8855401025763917086774) (lf 3288670225) (lf 3288670225)) (node (lf 185823505580115) (lf 1157562559160598638) (lf 185823505580115) (lf 185823505580115)) (node (lf 136905641320629) (lf 945846087204503572) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1728659) (lf 8043492068447412797464) (lf 1728659) (lf 1728659)) (node (lf 16711622837) (lf 88520216551438) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 891787497708077064) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501134010) (lf 8781397861293667696666) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1286173) (lf 8043699236229295472668) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 10804936724) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 9224110704167666089996) (lf 8523603999) (lf 8523603999)) (node (lf 3195149) (lf 9224281854147646013476) (lf 3195149) (lf 3195149))) (node (node (lf 1384489) (lf 8043618178033072422952) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 1098969579348983846) (lf 44535388921869) (lf 44535388921869)) (node (lf 1958123) (lf 738668407570071566) (lf 1958123) (lf 1958123)) (node (lf 3408193) (lf 134148204101682) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 2483200005) (lf 3391821) (lf 1071965570348187718) (lf 2483200005)) (node (lf 15772115117) (lf 9371765740242601426990) (lf 15772115117) (lf 15772115117)) (node (lf 52232104501263) (lf 1157536168196784198) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735787) (lf 945833992576712718) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25840603766799) (lf 5756068777307456864272) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638579237) (lf 8855419042361449857082) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206611) (lf 7453124191697502322696) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 134148203626516) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12282224787) (lf 6715326497336932417564) (lf 12282224787) (lf 12282224787)) (node (lf 8389107765) (lf 1125988426656464904) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 9002956938666584981512) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243663423) (lf 9002920919765170602010) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10551960982613844549658) (lf 9150368773764572102686) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 179226167279687) (lf 1157533966220705818) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827025) (lf 8781541968785162420236) (lf 1827025) (lf 1827025)) (node (lf 3162395) (lf 1107976775717503014) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40134926016521) (lf 3440993) (lf 1098989367538319434) (lf 40134926016521)) (node (lf 11879686285) (lf 9372026949020989390894) (lf 11879686285) (lf 11879686285)) (node (lf 8191291231262545068174) (lf 1071967772794011722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762097385646) (lf 9224281842053018107918) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198697607) (lf 8043564121643404345360) (lf 113811198697607) (lf 113811198697607)) (node (lf 31339772796967) (lf 9372081008709192351820) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976631495) (lf 6125012661583527231496) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440393785) (lf 115455969345556) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416393353) (lf 6641611578635998052380) (lf 12416393353) (lf 12416393353)) (node (lf 4228341791) (lf 1157559254048997388) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 9076437672385918910476) (lf 6241869909) (lf 6241869909)) (node (lf 1056893) (lf 7305658340891777351716) (lf 1056893) (lf 1056893))) (node (node (lf 1319071) (lf 7896044219945569435678) (lf 1319071) (lf 1319071)) (node (lf 13490512009) (lf 90170758414372) (lf 13490512009) (lf 13490512009)) (node (lf 16242262246) (lf 1107962482066817036) (lf 16242262246) (lf 16242262246)) (node (lf 3227943) (lf 9002956955159259398182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597722763) (lf 3539313) (lf 9224471030620763357266) (lf 9597722763)) (node (lf 12819226767) (lf 9372080995515052818484) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 1126015366369067090) (lf 16174948559) (lf 16174948559)) (node (lf 8389599349) (lf 747682203089190932) (lf 8389599349) (lf 8389599349))) (node (node (lf 82209907356971112272592904) (lf 9150512881256066826256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825639465) (lf 9372081013107238862932) (lf 3825639465) (lf 3825639465)) (node (lf 8120901717) (lf 9002749773083725561864) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936701104186) (lf 7305649328194964455450) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 120409073885339) (lf 7379535384781250838556) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 141296774512654) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 693631315676971020) (lf 14832803997) (lf 14832803997)) (node (lf 3318163) (lf 7453376408669798318116) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 8855419026968287068190) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 1157562554194542628) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503794345) (lf 1107963581577723918) (lf 15503794345) (lf 15503794345)) (node (lf 3277107) (lf 1126008766681628722) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9887797112474236461060) (lf 3244411) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879702697) (lf 9298140897932261146678) (lf 11879702697) (lf 11879702697)) (node (lf 133605361361107) (lf 1126035157578367094) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028021) (lf 1107975676205760532) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46732801155093) (lf 7527055291976643887128) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 725157614459142152) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 1071931485487251464) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372076526007534436538) (lf 891797393312727066) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 33537051025421) (lf 8043744272225569259548) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 111061479538708) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 7748380185467472363532) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 9076743930354720194596) (lf 3244303) (lf 3244303))) (node (node (lf 10920724719606218129416) (lf 8855220876281263800364) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027432139) (lf 1157562554328760358) (lf 14027432139) (lf 14027432139)) (node (lf 8389533805) (lf 738668411462385678) (lf 8389533805) (lf 8389533805)) (node (lf 3522881) (lf 1108016358136594482) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 13355786375) (lf 3227987) (lf 9003083073541012045894) (lf 13355786375)) (node (lf 15772016779) (lf 7600977388355065577518) (lf 15772016779) (lf 15772016779)) (node (lf 114912858300559) (lf 1071965573770756166) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 1107963581577969678) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1215997190170869775) (lf 6862891436130552741904) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 64324987412501) (lf 9372026955618059157562) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269854716114) (lf 693629111150739464) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 135805995245751) (lf 945864778902454292) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14429905055) (lf 7600770212876601507868) (lf 14429905055) (lf 14429905055)) (node (lf 12685107381) (lf 725164211797442572) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 1125974681821478920) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186097745982) (lf 9002956948562189631514) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12819095707) (lf 7600869293167915466782) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986823) (lf 1157540563290570778) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810641) (lf 7748542315054057996300) (lf 1810641) (lf 1810641)) (node (lf 3326235) (lf 891803992932794406) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205152083120300036) (lf 3539297) (lf 9076870052035007725642) (lf 9740205152083120300036)) (node (lf 97318390243469) (lf 7822239241346715402292) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092016033906830) (lf 1157559258209747018) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188794928) (lf 9224317870850037137422) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7600842263877932630150) (lf 9371756716550672252944) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544570728486) (lf 9298122896727891165262) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14430134471) (lf 7748326140072920563720) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710125068344) (lf 1126015363751493652) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 32437673631771) (lf 8043564128240474112028) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341879) (lf 725164211931660302) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 891789696731086860) (lf 6241820749) (lf 6241820749)) (node (lf 2105597) (lf 8781397866791225835556) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 9297996769550045495326) (lf 1351717) (lf 1351717)) (node (lf 1712329) (lf 909817295487451172) (lf 1712329) (lf 1712329)) (node (lf 1958119) (lf 9076897039547911536652) (lf 1958119) (lf 1958119)) (node (lf 3375401) (lf 1107976775717978150) (lf 3375401) (lf 3375401)))) (node (node (node (lf 10403045515) (lf 3277175) (lf 1108019656671527020) (lf 10403045515)) (node (lf 131404458746023) (lf 9371864823832450269238) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 141303619682412) (lf 14027432081) (lf 14027432081)) (node (lf 8121131061) (lf 945840589646282772) (lf 8121131061) (lf 8121131061))) (node (node (lf 79724190736521) (lf 9372080975723843518480) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639529) (lf 9372026971011221946454) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 7305658325498614562824) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140459) (lf 8781388854094412939290) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 120409073901723) (lf 7896044218846057807900) (lf 120409073901723) (lf 120409073901723)) (node (lf 499761) (lf 1107974028549603342) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 738667308058443788) (lf 6376087639) (lf 6376087639)) (node (lf 3449251) (lf 9002902910864219226148) (lf 3449251) (lf 3449251))) (node (node (lf 161631833538599) (lf 9150666011339979096094) (lf 161631833538599) (lf 161631833538599)) (node (lf 120410416439435) (lf 1157533967026012198) (lf 120410416439435) (lf 120410416439435)) (node (lf 16711753897) (lf 7305604285601620901902) (lf 16711753897) (lf 16711753897)) (node (lf 3424565) (lf 1098989367538040882) (lf 3424565) (lf 3424565)))) (node (node (node (lf 112710479093899) (lf 3375485) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879686289) (lf 9298276005921082507318) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739747986) (lf 6124949611188743929864) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1117027414004367540) (lf 909818389160312852) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46732801122309) (lf 9371765728147973521432) (lf 46732801122309) (lf 46732801122309)) (node (lf 67623924949019) (lf 725164211529007112) (lf 67623924949019) (lf 67623924949019)) (node (lf 52232909905947) (lf 7453376393276635529224) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019293) (lf 1098962979258777626) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 85837127663781805736280076) (lf 9371927859933582409756) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105521) (lf 8657928212) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 9224119711366920847372) (lf 17114587343) (lf 17114587343)) (node (lf 3490065) (lf 1125990074984267812) (lf 3490065) (lf 3490065))) (node (node (lf 11879653543) (lf 7600977387255553949740) (lf 11879653543) (lf 11879653543)) (node (lf 14027432077) (lf 141300800766002) (lf 14027432077) (lf 14027432077)) (node (lf 62129722466349) (lf 9224110705267177717774) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260743) (lf 1126035154961088562) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 1204363) (lf 3539273) (lf 9076707920249398837318) (lf 1204363)) (node (lf 101716168319113) (lf 9372026947921477763116) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806795) (lf 130852689133618) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574767) (lf 747675610717143054) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552966797) (lf 3539325) (lf 112711552966797) (lf 112711552966797)) (node (lf 32439284441139) (lf 8043708259921224646714) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972369429) (lf 9002641686692668473352) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827109511223) (lf 1107976775717404692) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671562899) (lf 9371864807339775852568) (lf 10671562899) (lf 10671562899)) (node (lf 16845889723) (lf 1157533965012746248) (lf 16845889723) (lf 16845889723)) (node (lf 67626072694811) (lf 9076689871766028861448) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792886373586534460) (lf 891797395863027738) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8117414157133615939724) (lf 6862963501421172195358) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1671368) (lf 135250735710228) (lf 1671368) (lf 1671368)) (node (lf 778321) (lf 1071933684510507020) (lf 778321) (lf 778321)) (node (lf 3293461) (lf 9224471005331995918372) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3490133) (lf 9224480031222948347974) (lf 1630343)) (node (lf 128655344107658) (lf 9298086850338686091310) (lf 128655344107658) (lf 128655344107658)) (node (lf 131406606491851) (lf 1157560357452955718) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773452463) (lf 9002902898769591320590) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387271) (lf 7526983229984559317008) (lf 96216999387271) (lf 96216999387271)) (node (lf 103366442524836) (lf 9298086866831360507980) (lf 103366442524836) (lf 103366442524836)) (node (lf 12618104422856315822162) (lf 909801896485748744) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 9372063017957968363702) (lf 1126008766681628692) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870386017157254) (lf 9150296715071022415900) (lf 963870386017157254) (lf 963870386017157254)) (node (lf 12685058205) (lf 909804095509110796) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 6051171644292049518604) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099734106334) (lf 1125984577426128922) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966841503) (lf 8855256897381701435422) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575865442438) (lf 1098966830100152346) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1777825) (lf 945832894810177548) (lf 1777825) (lf 1777825)) (node (lf 3440927) (lf 909818391442309158) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261177481) (lf 3309935) (lf 1098993765584830546) (lf 110512261177481)) (node (lf 61027123585039) (lf 8043708256622689763380) (lf 61027123585039) (lf 61027123585039)) (node (lf 7583965261) (lf 1071972167417741345) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 9003083042754686468110) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 8043618164838932889616) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 9371927887421373104206) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650887) (lf 6125057697579801018376) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812229816) (lf 1099009158747635732) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1270064574955225115) (lf 8043591149838238384156) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325103) (lf 141296774037518) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 1098955282677137420) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 909817289648783396) (lf 3195139) (lf 3195139))) (node (node (lf 10773132750418941878276) (lf 8043708244528061857822) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1663051) (lf 141298250907684) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 78068681179150) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 9224471006431507546150) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1663115) (lf 3424633) (lf 9224480056511715786868) (lf 1663115)) (node (lf 7583703087) (lf 9298086854736732602422) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 1099009159620100206) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852433461) (lf 90163309215764) (lf 7852433461) (lf 7852433461))) (node (node (lf 7674638256168252850312) (lf 8043483061248158040088) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711622839) (lf 9372063014101892137072) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 9002758780282980319240) (lf 14564368585) (lf 14564368585)) (node (lf 138005018534075) (lf 7453232287984164061210) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8043618172539944263818) (lf 9371783744745506291740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564849) (lf 90170758299668) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 8781388846397831544844) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 8781559996377811468324) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583082487942) (lf 7822230227550390878248) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1053962173263995018) (lf 91270270517286) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 136355549610152) (lf 9076491716680959082510) (lf 136355549610152) (lf 136355549610152)) (node (lf 3522875) (lf 1098993765584617522) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 2483101701) (lf 3260747) (lf 9002956972751445442630) (lf 2483101701)) (node (lf 12550791341) (lf 7600878309163263246382) (lf 12550791341) (lf 12550791341)) (node (lf 61029271330891) (lf 141303753916466) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648379043718479918) (lf 9224119712466432475150) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 918828892453707914) (lf 3473791) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 168229171789875) (lf 8043744288718243676218) (lf 168229171789875) (lf 168229171789875)) (node (lf 12544308438262711230484) (lf 6124958618387998687240) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1684415537855774774) (lf 115454224252948) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14429708441) (lf 6346391615862070296604) (lf 14429708441) (lf 14429708441)) (node (lf 4094124061) (lf 1157555955245629448) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 9002920909869565952008) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204125884) (lf 9224263834251578359834) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 52228882915343) (lf 7600842271570151194654) (lf 52228882915343) (lf 52228882915343)) (node (lf 47834058006599) (lf 88521021210650) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 7453376395475658784780) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 945847186716246054) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541129293829) (lf 3318163) (lf 9076743951245441122378) (lf 22541129293829)) (node (lf 59927477723149) (lf 8855419035764380090414) (lf 59927477723149) (lf 59927477723149)) (node (lf 122609439662223) (lf 1157540566511796298) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372026984762366017710) (lf 909805197302775822) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911371) (lf 9297870661063897497616) (lf 96217938911371) (lf 96217938911371)) (node (lf 134153036538020) (lf 9372026965513663807564) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804250415303) (lf 1107960283042840584) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 1098989367538040852) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330573028833030774804) (lf 6862945485923151052828) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16980091037) (lf 141296640294924) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 7748272099076415275020) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881518900173848766) (lf 9224470999834437779482) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270365) (lf 7527109338470707314718) (lf 270365) (lf 270365)) (node (lf 14027399367) (lf 1125988427864424474) (lf 14027399367) (lf 14027399367)) (node (lf 1925351) (lf 9224317869750525509644) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 9224281855247157641254) (lf 3309861) (lf 3309861)))) (node (node (node (lf 900812294115631238) (lf 3457393) (lf 9076870056433054236754) (lf 900812294115631238)) (node (lf 12819226791) (lf 9298140896832749518900) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 1157559258746617938) (lf 7583965201) (lf 7583965201)) (node (lf 16846315731) (lf 9224470993237368012814) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175837705) (lf 9371864802941729341456) (lf 26939175837705) (lf 26939175837705)) (node (lf 1515577) (lf 9372062995410194464846) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 7748371176069194350600) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 1126035154961088532) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407060603027) (lf 7527091322972686172188) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 945844441963970574) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 693631311784656908) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 1098968476816916516) (lf 3260675) (lf 3260675))) (node (node (lf 12080971941) (lf 9371873817837565493278) (lf 12080971941) (lf 12080971941)) (node (lf 181424653697099) (lf 1107975679092113444) (lf 181424653697099) (lf 181424653697099)) (node (lf 15503777959) (lf 78072573493262) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 108858899480626) (lf 3162419) (lf 3162419)))) (node (node (node (lf 42334217707533) (lf 3539321) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703081) (lf 9298122883533751631926) (lf 7583703081) (lf 7583703081)) (node (lf 185823505596499) (lf 1108019659557224564) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 90167201529876) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161240211) (lf 8855148807692109463576) (lf 14161240211) (lf 14161240211)) (node (lf 12416524441) (lf 17247862817) (lf 12416524441) (lf 12416524441)) (node (lf 14564270233) (lf 909801896485994504) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501002938) (lf 9002758790178584969242) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 15944730714125) (lf 9298077833243826683932) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548465) (lf 17247387668) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 747674507313201164) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 945846088949710884) (lf 3244301) (lf 3244301))) (node (node (lf 26940786663461) (lf 9371864816135868874792) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 1157559255793827878) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250187) (lf 7305649321597894688782) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 135247849947186) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 9597689991) (lf 3457357) (lf 1098987168515063878) (lf 9597689991)) (node (lf 15772000395) (lf 8043618181331607306286) (lf 15772000395) (lf 15772000395)) (node (lf 61028197523471) (lf 945864784204152902) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 78072573739022) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43432789811215) (lf 7600743184681767469072) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834789) (lf 9150566947541339553850) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443416787) (lf 639585921125171208) (lf 16443416787) (lf 16443416787)) (node (lf 136905775308983) (lf 135247849472020) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14429708435) (lf 6862900449926877265948) (lf 14429708435) (lf 14429708435)) (node (lf 4094009373) (lf 1157562552315494408) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 9076743914961557405704) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826975227999) (lf 9076707896060143026202) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 86441664369572614550798350) (lf 9297942726354516951070) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 179226167328839) (lf 909815645750247450) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105567) (lf 9002902897670079692812) (lf 2105567) (lf 2105567)) (node (lf 3244315) (lf 1125991174495420454) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3473761) (lf 1107996566927278154) (lf 40134926082057)) (node (lf 12684992677) (lf 9298276001523035996206) (lf 12684992677) (lf 12684992677)) (node (lf 8781587041621250719886) (lf 1157555959674814538) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372022478413690945710) (lf 945833994321805326) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113811198828687) (lf 8855220860888101011472) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307680295) (lf 8043744299713359953998) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804653068499) (lf 693629112761401352) (lf 135804653068499) (lf 135804653068499)) (node (lf 13872528070710259515480) (lf 1071972167417741332) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14563877001) (lf 6715398554930970476572) (lf 14563877001) (lf 14563877001)) (node (lf 8523341883) (lf 1157562552583929868) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 738667307118788620) (lf 6241869901) (lf 6241869901)) (node (lf 1056889) (lf 7453232293481722200100) (lf 1056889) (lf 1056889))) (node (node (lf 1319069) (lf 8043618172535514284062) (lf 1319069) (lf 1319069)) (node (lf 14027399367) (lf 891802890870751265) (lf 14027399367) (lf 14027399367)) (node (lf 958573) (lf 1125976880844734476) (lf 958573) (lf 958573)) (node (lf 3260711) (lf 9224317884044176670758) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10403029131) (lf 3342709) (lf 1099009158747635820) (lf 10403029131)) (node (lf 16040583343) (lf 8043618185729653817398) (lf 16040583343) (lf 16040583343)) (node (lf 14027448465) (lf 1157562557281550418) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867093) (lf 84665750994964) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82209907429036952849072140) (lf 9371873810140984098832) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639449) (lf 9298140915524447191126) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 9076536749378697986056) (lf 5973385241) (lf 5973385241)) (node (lf 1702428837122097210) (lf 7453223280784909303834) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 102815008776339) (lf 7527109337371195686940) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325151) (lf 1157555955648282638) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 9002704739286475030540) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 7748524313849688014884) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348211239) (lf 9150566932148176764958) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 113813212455051) (lf 91270270042150) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712081609) (lf 6051225688587089690638) (lf 16712081609) (lf 16712081609)) (node (lf 3309875) (lf 945866977925742642) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9887797121270329483268) (lf 3277179) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702673) (lf 9371927874227233570870) (lf 11879702673) (lf 11879702673)) (node (lf 120410819158163) (lf 1157562559697469558) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641074869) (lf 1125990074983677972) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139004465157) (lf 6715425574329711493144) (lf 29139004465157) (lf 29139004465157)) (node (lf 67624059232283) (lf 1157503178686709768) (lf 67624059232283) (lf 67624059232283)) (node (lf 51133398212635) (lf 1098953083654127624) (lf 51133398212635) (lf 51133398212635)) (node (lf 2072701) (lf 909811792090644506) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 8855419025868775440412) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 115459526115348) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 747674511205515276) (lf 14967038159) (lf 14967038159)) (node (lf 3408145) (lf 9224317882944665042980) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824421) (lf 9297942734051098345516) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 108862456250418) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 8781388847497343172622) (lf 7584194637) (lf 7584194637)) (node (lf 3547567) (lf 1126030756914511922) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1171591) (lf 3277139) (lf 9076870049835984470086) (lf 1171591)) (node (lf 15772115083) (lf 9371864819434403758126) (lf 15772115083) (lf 15772115083)) (node (lf 114912858267791) (lf 1157555959406379078) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507191861423) (lf 1125977980355887118) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1216014782356914191) (lf 7600761199080276983824) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 64324987297813) (lf 9372026963314640552008) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 738665108095533064) (lf 1761367) (lf 1761367)) (node (lf 140204310323415) (lf 108858899480596) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429905031) (lf 7822131141761518780444) (lf 14429905031) (lf 14429905031)) (node (lf 12685107373) (lf 1157516373094875148) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 9076870015751124008968) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578889967) (lf 9076743924857162055706) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 14966579355) (lf 7822230222052832739358) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575865450695) (lf 88521021685786) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105565) (lf 909804097791148044) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 8781541983078813581350) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3211631) (lf 9076897073632771997770) (lf 92918464454791)) (node (lf 103915460010125) (lf 9371765743541136310324) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465229) (lf 1107996569813041226) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 1071934784022609934) (lf 16175194321) (lf 16175194321))) (node (node (lf 7600842271574581174410) (lf 7379517363785671557136) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12416639143) (lf 9371909873022863589454) (lf 12416639143) (lf 12416639143)) (node (lf 16577650899) (lf 693629116653715464) (lf 16577650899) (lf 16577650899)) (node (lf 16712130805) (lf 130849266565140) (lf 16712130805) (lf 16712130805))) (node (node (lf 50029859676187) (lf 6715425576528734748700) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228243487) (lf 1157509776159227918) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 909804095509004300) (lf 8389369941) (lf 8389369941)) (node (lf 2105593) (lf 9002758795676143108132) (lf 2105593) (lf 2105593))) (node (node (lf 29139809902597) (lf 9371783745845017919518) (lf 29139809902597) (lf 29139809902597)) (node (lf 1777865) (lf 945846087204503585) (lf 1777865) (lf 1777865)) (node (lf 2023655) (lf 9224470992137856385036) (lf 2023655) (lf 2023655)) (node (lf 3408169) (lf 1125991174495895590) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1171595) (lf 3309943) (lf 1126034055449444460) (lf 1171595)) (node (lf 131403384938639) (lf 7896134305132256542774) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 141303753916524) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 84669643309076) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697059469) (lf 5829873772398985314328) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639513) (lf 9298239996915272777818) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 7453232278088559411208) (lf 14564384981) (lf 14564384981)) (node (lf 139105067032763) (lf 9002749782979330211866) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 120409073868947) (lf 8043618171436002656284) (lf 120409073868947) (lf 120409073868947)) (node (lf 466993) (lf 1157560353694859278) (lf 466993) (lf 466993)) (node (lf 6376087631) (lf 7305649320498383061004) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 9076689887159191650340) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 9298239963929923944478) (lf 100617059377319) (lf 100617059377319)) (node (lf 129207314768011) (lf 909818394999078950) (lf 129207314768011) (lf 129207314768011)) (node (lf 136355549855944) (lf 7748326143371455447054) (lf 136355549855944) (lf 136355549855944)) (node (lf 3359031) (lf 1107996566926999602) (lf 3359031) (lf 3359031)))) (node (node (node (lf 112711552835723) (lf 3391869) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686381) (lf 9372062982216054931510) (lf 16174686381) (lf 16174686381)) (node (lf 1089988771796639890) (lf 630578717978099720) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1135041812513849524) (lf 945847186716147732) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10182836931263069331460) (lf 7527109335172172431384) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11585104751533025091610) (lf 738678858701897736) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 52232909840411) (lf 7748524298456525225992) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727329366109) (lf 1107970178647736346) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 9372026939125384740892) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105505) (lf 17247862804) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 891789696731332620) (lf 14966972575) (lf 14966972575)) (node (lf 3522833) (lf 9003083054849314373668) (lf 3522833) (lf 3522833))) (node (node (lf 12416524455) (lf 8043699245025388494892) (lf 12416524455) (lf 12416524455)) (node (lf 14832738445) (lf 115459526115378) (lf 14832738445) (lf 14832738445)) (node (lf 8389500973) (lf 747675606824828942) (lf 8389500973) (lf 8389500973)) (node (lf 3293511) (lf 7748542346939895201862) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p36920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc3d987f903b60e4c0f683a90bcd1d4603785e90e821cfc60c8c2705721d4432d87d10e9216f42f087b321851d4639e873b05ea1bb432382291846090c3ea81dd0ea21eda50ac06f0bd2167c2cb8a150a5529e61c987f90e92202c1e94a7380de17a45668a698c8e26a250ac64f135316f42da49518b7a18b242cc4a50e8b0e5c237868d8ff221cc40d428990b62032037c73d0e7617c403786f10dd616c4323864b0c9e41d417a828910421d543eb868d0b6e317c32d8c048d1b302c638865b85720a42144c2890cb6302c15c8c708cb71d1415c909685130bd4144836b03a60de4166909b12a211ac346865b0e891a368628c5c8cb70a443e8874910b2196c346495186e6074c2cf837f142a019c1f383e907f6061c4d4895121022ea24d4c73f0e7629cc3428a7692a31d0439f837d06d6119c534868514f22544303813f142626a405b826294d31cec2d2859f093a29aa50ac7410e7a1cec83490c70d0a29dc53d8a691502182450a820f13f217ec6188505174141a624f85a90b2e10cc21c802316dd0a260e9836b06f20b346048c4b18d231ac15c82910fa21f5c3a4875510b22084144849f094a307c0138b6f87660e92144cc4b18d61d0439f873d0b4a165c346846b0cae29bc2ef83b3099101be2f8806f051216d43238acc96470fec1c5428980de0a24566c74518151e560b7801100f11d162db8c048513167c2cb87450a5617c403784f30b621cf439f867b052619e4242873b0dda0dcc0338b9118020bd41bc8b6f054e0a24121822504722c8c0b78011029204143ca878190e21e02144c5b10e7a1cfc33c848508da207c3a8874f10361d243d9906903b207b40e6406f8e8a13cc2f8873d0e7642142d886ed05ea01bc56690ad189e0a2415c85bf18a5298e0b78148851316c439e873f0cf60a4c14487d10e921ecc3fc85bf2191182e305860714c543260e9837906d60b3486450ad8b621cfc39e90ad08de11b424286790b7e31c425285c1184542b62d8873f0e7a20843aa87d705220a3c15c82930cf616fc6384acd8e7e1cf46258c690cf219ec242829311b501be17a84f3219601bc2df85c118d6307c558c2b9146f12944fb4a098cb2195c46dc28f129e11b2330c82f104101be2cf85970a560bd486584f300de1f5c3aa882108da12143a0873f0e7a1cec32d866115ca2bac3028acd0cbb0f541c5406f86d60bd42cf85970a56074c3a0873f0e7a1cec1be828f2176198c32e8ae515d6181c3028a37159a083c13180ad07aa282446d8ab100de17f459790ad178d4336422881ea197312c2df81d306f20dac1668c5305720a443e887490f661fe4864c7410e7e1cec2e08c1903b607740f685e707520e4c304860b14f542163a28c3d0c8e192c8429074a18f1d0439f873b14fe29e43028a64a13b0ecc2ef5085a13a421462e81d306d60de416690c598e21d0439f873d0b4a165c2ef83b30992308c2528a6d0bea29ba842d09d03a60dac1bc82cd09e61d0439f87d50ea21edc84250c383da076a3eac73f0e7a1f5440f828d218611b284ec2b9213731c484bc5b718bd30f62f885b493ef11bc148894f904220bc3eb4935848a07723a2c5f10c9e1d142da48098e7e1cec25f86a48e8b193c2908935180a2e44279874513ee42f42db8c0a8e8b2ff439f873d16460fbc1e888090e8a1e042db8c0b0cf219ec242829316de25260b78011020924d62f8864f0a421cf439d86ed213a13cc84d8935212e17c432785210e7a1cec376909d03a613cc84d8935129227dc1bc836b0b7e0b342cf85a908020dcc1bf81870b6e2ea461e8b35170a0fbc0b7894ea187197c3328a7ca1831ecc3a487d10521425e15982b9212e193c39f873b097e1aa285fc1dd20de1f42844c28d0fa21d243d981da93ef1cfc39e837906e608e40e889f70555252685e85b70b722f3249ac93518611f3e3e787ad90e21eb249ac2f50e821cec2cf837f06f20dcc84483eb174242fc8568187165e0e2c24b8c5d16fe0aac0b7829d03a225244a5820f0c0e24d2856c59f06fe0dcc02c8239215942fe5e390bd0b76317285ec73f0e7a0de41b99095854e19ea844c73f0e7a0f44406874d0e961f4c844909518ba19ec149828ea12b1cfc39e828f0cba198c558508983a616a42cf837f06fa0dcc1b5818508022dfc02c9089044a022413180dd212a2c32844c23921122f1a85dc29b051d42e614e828e8ed721c43b5509b98b21cfc39e909aa16f21143ea50b587a242ce000880d2163216c3a550af8082039a856c185011d42ae2df8c6a94731a2c51c50a78d122b3a519c055214d27d63a0873d146627d2854c82f1021429e0118008a14b102c851c3d321430e5c84fd0831015427639f873d13ed426e2db89f718d142662db8c6894671d0439e85fd0c0228ca4fbc4970cf127d64fb85f913e9425e2db8c70a0ef41dc6345095801a0002849d07d184528be3a0873b145e28c430283d2a123007c004508f802a08b41f7816f00f1423602a908b802e0022844c0150001421e02a8008a10b076c0f685e0a10721cc3fc50818b6e2e8283fcba5186e1414625507d8b6e306a506c73f0e7a28345128659144d41ee5638607158141e625e8482a0ef16dc62c5075989e16dc6225073872a41c61d485dea0df21cc3d9506d88160e5a835c7410e76094c317506984722dbc59180110001) (ReplayFast.packedGroup 6 0x54c62e8659147e0c641bc8373046218d60de82b087e71cec0a9873f14fe0d7439e8a8106f20dcc1f98659147e0ac43a0873f0392179a1f9c73b0e7e29fc03f88fd05be054c3a08a7b06ba296c26c844b0e7a2a043988c5d0d7a17e44358a5d0ebe20141d6873b00fe23f41ae8a5b005600cc8a588c080ff1cec3a08a7b0e7a2a040a9881718ba17e452e863507e616942cf849d228a03b4004807f1669205e0a9873b0e7e29fc39e8a8106f20dcc32c91468c6b054c39d874114f61cfc53f873d150216941bf837906e627e42fd8c5d0cb228fc15881390a7f082c0e641538e761d0453d873f14fe0d7452d84d908961cf454087310b4a167c1bf837906e6194c2ef85b10cf614fc4fc826b0bf60c6431e884b109a1d6c3ae887f10ce1c1c35e85470a720b7c4a98a7711fa0614891813902a6426a29fc73f0e7a1d041ae85df0b6219ec2f3837906e644521f9c38906bb1cec3a08a7b0a7e2974223873d150217e42a1873f14fe1cc41bc83730c6a01a41f98815102e1d6c3af884b110618f41ae826b04de1c1c4fc89eb0ca6196451f81c9056118d639d853f14ba18d401585a906fe0df40749143118114fe29f8a6b18ba0e0c39d873f0e7a16942cb86790c8a192462f8c450766306c26484a514e129ae39d873f14fe1cf45408657070629aa29fc73b0e8229ec39e8a810bf627e4589863500561cfc53f87310b4a167c1bf837906e60e0c535865709aa14fc35e88650eb62094247813911fa03cc8a851438e761d0453d873d150217e4597806d2286254a8a6c065001118d658991590c692c4e39d873f14fe16941bf837905be456c8a64b0d80fe002231ac73b0e7e29fc53584d50e7a2a0432b874114f62c342fc8a5d0bf627e4398837d06e61af4433875d0ef20f0c8a58b13118209c4340867922ae16c431a8240a2af01a404288c10366455a8adc2dd05be27ac02488fca2b31cec3a08a7b0e7a2a041c18a5d0bf22c361e18b0ca2af113c06d4c2f8a1230ba8aac271089e18f28a9c3150e0d45464a980870311453e440887ea29b04e447e514b8b520dfc1be808501d145263b187928c6b07242f046338c6a16bc3194b358e760dcc2cf837f0312254c59a8b8502de2ea48a08b850e760dcc2cf837f0312254c1bc914511fa03c48a3c2ab147d45162d2837f06f2006409c51438b3e0dfc1b98188a283018c004513f86e60dac037830aa273193c89c513d9856102c636513b80ba05aa438c46f103f000440f88450e9d1ec601e87b10ecf21c43b351398e7a1cec375852500dd0f763dd83dd072944de1d983a2a26b12f41d3513381de017400451318a0611b2897c73b0afa16b20acc34902b206a2896c27b03920832895c737099e15742c751118b2e1cec888415186d6165c0d4414d82a205340045129836e0612893c451070d44262c79109106944962c7871b111220c2891c327036e053c0c251218c8e16d288fc7f9072944560e482a682cf139c24e416582ce001c0b2465d88a615c488d865d2229447603181608cbb197427385aca23715242a5838a87ab0f5421a51198fda0d8288ac453222a16b2882d10506c1445e32286a6a22b0ec421a5113873a0022888c435087617ac31746a98d5216c4356510f80ae0222886c64b0d49442e3b1883ca2131aec883c75d10cd20e6440882490331d8441c858e8f9b150c300823107e61f3441d8818a20b1fac444c88b1111440e1ea852aa2033ddc2828f6c97ab20743cbc85b0f2d2f4e5e98bd507011f762ee86788f4305fc15087a110d21f7287fc64b0b6943f63238c3ca1f7072419282a896d32da45b58380a1f3170c2da50f79f0e16dc7be50f5801a39aa879c5b71ec91dce3b98873101543c61e890ef85122072876c82f10f143ae2db8d84a1d341bc40550e78be616d2872c5ed0b69438e2f690d8a1c3028c3da90df90b61dd286ec5f307d1436e2f783e8a1b317142da474987261fe43a490d790160f3a3f1c88b0fc543562de871f0d5d1d363ba874d0f6a0762869c8810f3d434639c863b219f0d8442788510fe1432e02c808aa193193424150c5903a21d642d8874a1830ecc1cf50bf80b208e40444829911620a2858c05b07f6022a564c7410e7a1cec56886071591287e3a0873d0e7628ec51a85f9143d426e00c8008a12f141c42c50858b520dfc1be808501c9202632688088ea31d441c95081905e1ffa83ac01120d3298c0008a73a1621e5a3aac18b02951d4e00087550ea51d663ac87ba942b1eec1cb83dd8eb22002037c06f0bd21d0439f873d0e76167c2cb83dd0c96171437586ed101218b435286a709e60bd42958403093e0acc2118a15052227dc3e88c190e921fe41cb4a1598021d145fc495190e61dca406d0c103b90f7603785e90e821cec4a88a7300de17a43a0873d0e76100c1ee86f10dd60bd42d886470c9e18bc121820f0faa28546298bad184e31c42118c410a0a0f4c406874d0fa60a3c85d829303a22f4250ac2b9217e196a3eac7410e7e177c2f083a903da0e4c0ec87518ffe20bc3dc43dd880629cc0e9836b06f20b3403787410e7e13cc50a852107ba108c1ea87510faa314c83487490ff20e4c1d490718b7a177a834c81b186311b4566c48507151f562f487410e7e1cf439d82b90faa1d243e8829105ea1bb42d8862f048607743dc87550ffe41c41c947d58e82)) (q (ReplayFast.packedGroup 6 0x1cfc573841314a6196418a80410e62015c0a68009153a053c57085390d9e1c0a428c1b10a8e03c40bf47c390a21f0a209c41306f20dcc4f582a6955f1cfc39d911694d71cfc39e8497120f192433c48c181d61e3602b800886bb21a43c6405580aa01041ae87df822a00223edcbcd170a0a64605435d80fe0154020835d00111dee4bf854701e205fc460812e8ebf1fbc1b0435d8e761cfc3a08ae706ba1a2408b8adc80ab0dfc02a890686bb03ac20981d30e761cfc3a08ae714b6242416f84dd0e7a2ba4398859f06fe0dcc1b5835d030a194c4bf86b90a8e0c6c43188650eca1d6c3ef887f057a1c0c19886c906162a72209c0410e821cec39f8ae700b20024075841313c2045408b807f15ba1aa43448bad17e2303c037913f18ee0bf454e44138e761d0402080590012296c484835d0ca61cfc57382df09ba1cc4209875b0fb5104e39e873b0e822ba41b9804100b20024075859f06fe06144bf831b0a8e296c484835d0ca603b40d880690e62165c3cf887f02fa1c0c09f86c90a5a2b821aec73d0e761d04574873f15ce16942cf837f06f20dcc07680eb055612740c28a5315a60d7432c8b8481a71d0439f85c121390106069801f007f1cfc3a085a906fe0df40738041007e179a069c0190e761d0446c8a5b1212009c0698a9f0066007c20985438e821cfc838441395ee2c1c3a0873b0b52165c21d8b0f082e2b2a069c01f0e82034c01385a90baa000c2cb837d06f229ac209843522220fec0f0808d04720832209c0d30e761d0446c873f15ce296c48484dd036201a439e8ae90e622b2c53f8a350c6602641328b571696035c209840b0ef62d343af83fb106e02042a1858e94ff1d0439d837d06d60784131875d8bda18b2069c73b0e822364002800314b624240d8806913e200c413680190f8e29fc3ae877901b6034c22180931596444c5354a7f80621cec39f874115ce0b7c26e81b10f1a04c253dc1b10266036c538c78d10d21de2413c50915c11d863b0882694d71cec3a085a906fa0dfc07388d90b2e110c2248acb01020fec21a4a5ba28a29743f0c7410e761cf4574873f15ce1cc40838a5b0216042407680eb13c225fc56e807f0d52133c34482d306762eb46298c0f027e04f45048a9d0d7244fc43782bd0ec61f8252ec0590011222e44587de94b7167c1bf837301d60612522c86d147f20ec3c8417f863605fa50fc65922a528064e2883093f31e34434883493df1d7c3bd49c591161e8a4b8c46b1297253c146490780ae0542467c7b7216e0a32300c20b039d17f63a0873d0e7618042fe8ae88fc716cc33c47cb980a317c1bc836b129517f62fe8a0a8f9328ec3048ad08c031d0439d86008f8f1d0439f85e68c0317e43008a068f430dcc1b581df01d6160e185822881031d0439d8aaf0e7a2ad42fa8c0501022f1c39d8583148a0a645bf458386f20dcc153431987860e1a150c7410e7e170c10085e084631cec3a08aaf0e7a2ad41b9837d0102090450085fb178e0de45bf8231180909be3b1877e848f1f8c4314231854e0a6452240818102073411c824681030e1c1238069037a1cec39e8ab50e822abc040802b008e233c0d98271089e036c3bb875b0f9209bc52281c9140217ec18c823084df1cec0408049120e011c467873f15661cf455a86590541020639d873f15661cf455a837906e60204329865905562912040c24700d206f439f873b15661cf455a85a90b4a0dfc1be837913de233c0738055010225c404785470636072452282d90b0603c41374583835e1e82040c5a906fa0dfc0738093048e01a40de873b0e7a2ad43a08aaf0e62167c1b98081140209ac2fd831915de08c43e387cb0eca1d7c3d18883030a1c1c09d85830326066c4e249ef848e167c1bf8373018a27bc0e48091011a015c0c249ef8e7616941bf8379148a09bc150c73b018a091c2cf837f06e60a840788971030a015c11c808c92a71cc43edc8650d790a8639f873b1566137416c873d156a0c540d981bd05421f6c3ad878b025d20162f6906a8f7f16a41bf837d008e03a2123c73b0b3e0dfc1b98247100a06244b842478e761cfc559873d156a19543a0873f0bc216f439d8ab313de0b742f389eb037a1cec39e8ab506e6167c1bf818912e20c6c2a381af0b4a0de44a988cf048e00ac018826f8272241a123c7410e762abc227826f0e7a2ad4398837d06d607d43df87c10eb61d7443f87790fde213438380d906c218ec049824704c6287a4a9c7410e762abc137873f15661cc42d4837f06fa03a4015804503ea241c3e184dd0ebe21ac35e48058e76254c522873d156a1d0455785a906fe0df40e4820b140203a440288ce93d71d0439f85c303f617824a9c73f0e762acc39e8ab50e820de41b582930cb2254c62e867b180a16c432285e118be07ec4a5c94b17d1254e39d873d156a1d042fa8aae92970b3447ec2b900fd23063cf88810f15213e3af884e902f0de41b98653056120160b6822b0bf601ac0488b2e87e71d0439f85e10092177a1aec0f501e6252a0a9c0ab147501fe3a0873f0e7a1cec3988a8114f629fc1ae8a5b089613641f989f904d617ec31e884d0eba200c1d6815300d21cec03f88fd06ba296c2d4837f06fa00ac01980e91181054e39d874114f60d7452d844b0e7e29fc39e8a8107e627e42fd873104d618f4425875b0f92) (q (ReplayFast.packedGroup 6 0x18ea041c271089e035a03ec73d0e761cfc575865300aa451448582df0e62137435e886710d21de40d8804106fe167c1bc83730312260403e88dd04e2113c04183390126008406b80d900d601b4019803114162ad455089f3225a0e0c340433980821cec39e805500fa237413887310e7e2bac329914512160b7c26e86bd10ce21a4426844f0c76180c2d4859706fa0dac01380250876098c3e4426b8c1228ea058c1b10261020e00c805480fb0dfc2d4837d01d2005c072405580aa0f0c02a873d0e7e1d041bc83730bce177c10585b12129015639e873b0e7e2bac1bf83790b4a04e448584dd05be194c39886bd10da20ec3c881b10262020c4338869106a219444088150b52167c1be837314d601f41c18ab504d60624074898111ba0154018806d14aa27cc05880cc84d70104223873d0e761cc41bf859f0b2e0dcc03488c1030a26042a2858f07e20f1c2958ae309f613fc5ce407d8e7a1cec398865306fe0de42d2813912161cfc57583390b3e0dcc56a838b01e626040c2818900fa054e0758008815f1cfc39d85bf0d49020e39e873b0e7e2bac329837f06f2169409c890b05be1cc426e86bd10da20ec3c8886710d21fbc3a0836b1542179c2ef85b10b7e17042e1867b225a282c16687cb0bfa2ad439e873b15020104135873f15d6242c26e82df03621cc41bf85a90b4a165c1be81310066237407480e700f6020c004898101da0c5c26480af02a604a231ec649217913562f984cf8c8a11262df85b4882712f409140cd819a02021ebc3b5070d0ce60d882df09ba04bc52286bc862b19142da4113822625f44b381431255044e08989bf027e2a6a16cc73d0e76191c2f886ec85a717042da4231870619e20bec7630f55056e867863c829f10e4085414d876a013a089c141027a276a085c5c1226d01c61d9838880831d0439d859f06fe0dcc0208071031225fa066c5fd165d02c61be837303920902057c2d306720d82038c071015e1d6c02087410e7616a42cf84010226019c058909b019a042c5698383153d02c639e873b0e822ba4057875b0f3e02c41bc83730fc22424153885114a5044e089873b0e8201041b9837d01620904503859f0b5201c4200837f00d608b446c80e501d217cc033909b044a089c0758251227e2eca089c73b0e8202c4057875b10fe1cf4574831b0a8e1cfc5738731143e1c1c40b8a5280e302c402087410e760df41b980810482281c2fe8071165d044600b810e821b019c00440b181620f0c086410f80be0022086c0b104161f1a058c7410e7602bc3ad80cd15a61e7c08680b10e761d041bf83790b4a04e448480f114a616a41be804101d2236454f87c7021607240358a06821b1cec3a085a906fa0dfc02080e911b21cf45748547035e05fc036823107062a7c39d87410b520df41bf804101d223642d2837902722bec0198908819b1cec3a088250e7a2ba42a3873f15ce195c26a848f0e821cec2d2837f06f203cc066410b8e761d042d4837d06fe010407488d90b4a0de45798033019b04e448440b193d61cec3a085a906fa0dfc02080e911b202bc3ad88150f3e1cf4574831b0a8e06bc2cf859707060204036844902fa2c7c1f8813b00de0f1c59b852f104d02be39e873b0e822ba418d81af00821cfc57385a906fe0df43c58865019a294c057890909ba0b7c098812f005603cc0748ad311b200c401989f1153e02c40de81c9140e01ac1348383010211243e640b18e620de41b980b0815f010439d873f0e8216a41bf837d015e23640748043008a179a057c73b0e7e1d04573810b15ba0334529810f015e0b7408889f0815f1cec3a080cd14a6042c56e87ed035e1cf439d874115d20c6c3988865021e0d844198111015d02c615886530d7902be8a2837f06f2169409c80c50e761cfc3a08ae7099e1cc41b9804f015e00240a682ab0ca61ae2057c73b0e7e1d0457384cf0e7a2ba42a381af00821cc42d48597015e27842b3833f0b1e28d4224844304622b2c05883d7076a10d2057c7410e76165c1bf810d00fe0cc419c8a9d146a02bc0ac411186fe0de42d281390056451439d873f0e822b9c26788330eee1cf45748547035e1cc40248a9f089a163c89580d90ace2b8404989e1020e05440ad8008821f1d0439d837906e609b413489f1222a281a085c73b0e821fb439e8ae9063606bc39f8ae70e62043c08581130222278403f82d306760d8439d87410e7e16941bf83790272053c16c88d90086179a16cc7410e7609a41328a07146a0844004414f8e821cec022804911b209b44f840cd8fda1e943c5873d0e761d04574831b035e010439f8ae70e6216a41bf837d05b20154484814f0b0a133c56e810f0226278403f833b06c2066404980e511b203343a0873b06b603240cc810f13c1033639d87410e7e2b9c0a784d9153e133c56e85850f16015448482d90fda1e9439e8ae9063606bc0208731021e044c4f0807f06760d840cc826d019a27c40248af2829f1cec3a0873f15ce0b6439e8ae90cb2254a0a6c73b0e7e1d04573810b02122b74344807e80ab0b640d784dd01e204ba020c73d0e761d04574873f15ce01a452d89090362137416f841314a61dec39d874100aa27840208a5b121206c42cf837f06e6061409d8057029a0c540048a9d10fa053c19a876515c21e8c2b18194862b1cf439d874115d2) (ReplayFast.packedGroup 6 0x2f82040c73b0b6216bc39e82110dda08643a0863300be019c02c806300de084c3bd85a90b3e10041bf815106fa039404087770efe2cbc59880cd13ea104430388d28eff01641be837f0b52017c072806302a21cec2d885af0e7a0844376821900ce167c109840100de1dec040877707de170c5f447779162232404d88a681031cec2d885af0e7a084437682190e8218cc02f806700b2018c03782130ef616a42cf840106fe05443bb8b2f16620204208878b13e91dde39d85b10b5e1cf410886ed04321d04319805f00ce0164031806f04261dec2d4859f0802165c375852b06fe05441b98187018e1dfc0e6879108221ddc04a8a1d00da24ea3c8cbeb03f22c3a3bfc7410e7618cc1bc83730c7a0aa43bf8c5918ba1044506878b812a1dda3bfc3ef2132020620880808ef716a42cf84010b2e2c645a68b4316aa17242e783ef08722d5c5a5840b010108462de82108ebb30ac631840d07de2a8c4b5813f138518262d4859f0802165c29787410e7a2c645a68b3f16c62d5428483ef0eb90846033859f00c6165c297837f00be05441b98059030e0df42d480e50e760dac21c82111732310c5a68c370c12086413181130b9a1c4c62046098e821cec304877b17c2091445b88b30c0a22e23bdc73b0b9e173460a8c41082e1c4c46b46098e821cec3bd80970132264c30289988423019c2cf80630b2e14bc1bf805f02a201641be85a901ca0dac1088609082210345d28c6d183e14242e782630efb1d94455809b11691d9604b80991321182639d837d06d62d5c59f8b63081614245a585cf0b96098c5af871300821824518421180ce165c02f85a90872167c031852f06fe05441b98059030e0df4072873d0e7608445d28b3116ae31b42848ac512e62b1c46889c70d9a01ac04a8a871406083c511421180ce167c03185970a5e0dfc02f815106e601640c3837d0b5203943b28b6317621df410882130eee1dec462813d113d1df659b85a90b3e100463183ef01011dee3bb8095127604fc51147778e821cec4e789c90c0e263a3b2c0630eca14242818b9d14d62ea43bb80550df22e823bbc73d0da21b2c5648a890432289a3b2c7410e7a1cec5608ac5158e181c3668a2304322a1a3b1c73f0e76015432a8ace8ebb2aac55485fb13fd0e6e1cd8386810302043a0873d154a18144fe85fb154d1d6e2e384348e6306bc07982db026519be33785b48cbf09f4072463b942628e4515432f865e1c321eac45107a917f622c854b0b59151639c863a8a871cf417686750d8d06260db818889f704ac092801905d604e226cc31b0e09112e2c885950801111e270857708a616b221fc01f01710fc60d6843f01360e762c78a0103310b7614d829f1d1505160008a730289099e16f84dd0b1e27e409741e180b60f8a03ec73f0e82178202ac07d00be01f402a909082cf0f740ed405582ce015439e873b0e7e2bac1bc8373170a099c56a865f03c1059e002873d0e760dfc2d2859f06f20dcc16e83c30272242c1338ad501e626040b3818884cf01542d2859f04cd0b7602a85a50b3e0e24133c0ed093904c6128822880fb01f41d98130815f1934057418585ba07d2098c07d0e821cfc2e085de80fb015439e873b06fe16a42d2859f06fa0de41b9813101ce237403e81390312242c4c0818501e207861558a54830b2c6c57d80c7167501f603e873d0e760dfc2cb836b030a0e744f241858e7a1cec0c280690b520df41bf813101ce237439f8aeb008216941bc813912160fc45508447006227cc2ea826716762dcc04a809703c21f545c0880516d5111e098873b0e7a16a41be837f01ce23740c285a500821cfc575806906f204e448583f115421d0457b8b0715f6025404b81e104ce28ec5688b0f0c5217821f8c4dd089e09c40d9803301b60eb43bf87f7100d0e7646081a8830b01f41bf859f06e623040c2416780aa1cf439d837f0b4a167c1bc8373027206144858057001203bc0b382ab15aa03d452a433981de1e32133c0550e7a1cec1bc8373130203cc0788ad514aa0e0c15881c9012104c61e1813083c31cf439d85a90b2e180c20b843b15a104c639d873d0262242c39f87410bce080402188dd20e216a42cb837d06d60782098c73d0e761cfc5758aa109b20104225802b03620b7c09887930fee201c1d6407d803201f20f0c43b04c6099a03ec0270e761cf42d4837d06fe039c46e807d0e821cfc2cb836b0bce150c21d826703c2098a133c73d0e762b440208a3b0c120fc203ec7410e7a1cec2d4859704ce237403e8403073a10d419c80190b7a4444220c24304ce1d0439f837d06f217840f0820d0882111c27d87d51602031c58f44fb960e031c5924447800608e41fd808c88832d2c3ea8b4280fb1cec39e826711ba1d041be836b15a201f401283f104c616f43ae43f18e7a1cec5688741147618cc04c8b5684d720ec3be426786fe16a41be90ae80fb1cf439d804106fa0dac30186091476009413140558e7a1cec39f8aeb00821cc43298055228a242c0d882df09ba1af443388690ef2213403e806904ce00fc46e8271089e18ec06d8603006600c455089f30baa0ce45688a7f04d50ce62d48597073a10ea133c07d00d21cf439d873f15d6194c02a914512160b7c39884dd0d7a219c434884d0ef206c402080930106237405380a914762b4413384410c12)))) (q (q (ReplayFast.packedGroup 6 0x2fe445c8b9480fb43840ee404180fa00fe2e085c30c761f2404980810b5e16a42cb837d06d616f421d8263045200fc4cc89f510fa44fa01fc0810b5e1f24049836b06fa16f413182290b2e16a421d863b0b6216fc4fc80ef10fa0c2446e8041007e0574241811b001101062df87c901260dac1be8263008207b439e873b139e2fc46208c771452289c0ec86cb0d0f1eec1e987e9102500fe1b583790b7e0b3450383970ffe20bc3dc836b06f216fc16687c901260df41318791008207b43a0873f0e7600fc46b88d50d0e182c0ed8bea807f1f240498081007e00224fcc36b06f216fc16680810b5e1f24049837d0b7a098c11485970b5210ec89f8bdd17e227e450390a0939f2fc41228c6a91af273c04a88d691ab272c04a88d4940f1cfc39d8a07214e01fa503c6850d162992020c5c300811d2e3a5800080831f24049837d06d627cc0204a05940a1e8a020c5c10082282c5038041010216bc114863b0f92024c3a0873f0e7a1cec2d48597227244fc2de843b10fa26645148a270b7e179c6138c7718820ea43658a78940f01045038a0b8b7e2fc2503c0410f9209142de90aa8083170402086830f92024c2d4859706f20dac50385bd087627d41668790940f010434180810b5e08a431d87c9012616a42cb837906d60b3489f85bd08761e444cc887d8a460fa23c8ca0f0e7e1cec51486871449010634180810b5e08a43e480930e821cfc2d4859706f20dac2de85c10bce10ec1d482cd10fa2f745f589f515920e4c3fc8873101627e41848bf50e26010403f85f50f2127e62d885af0e7a1cec1b9836b06161bac4fc84f307a62f8243ec68306d60de4166873f0e82179c1d485c10b7a0bd431d87c90b5e44e4122913f11ba302415c887d093e0e543fc88730fa2196a43ec07f0c7603bc2cb85a90f92024c21d873f10fa266452f8a058d0a2992501c11f001127e631d85b10b5e1cf439d85210dd52176422885c90ef211443b463b8b8218ea458c52700dd18ee2e1863a907f22c455f463b8b7e1f24049836b06fa16f413185970b5210ec1bc82cd0b4a132404085af0e7e1cf439d822905ea27e446e8a01118a27f44f88417048a18ec5148a25144e303c41f8c5293f302042d787c901260dac1be85bd04c608a418489f9227e27d2500c09306d60df413185970b5210ec2d284c911ba231420b868893e330ac4f88c7693fb27f45f849f98b6216bc39e873b0dd60c24279913f17ba27e45f849f597ba105c5f5499993ea266460f49ff8272048a4fecbdd094a2f924fcc85917c927d62088417182927ce2de826293e3129462b49e18b2e16a4049843b18da307c61b89c3081a26024e1cc1f094a312a4ccc40d186d1f262e187c8932731ac60f8c09146e312a3e4c5c10f9122d645a8c2f173922d628385031731219e4338b628f171e2c3bf873d00fe1e2c3668a748f9b1d0439e804115be1b3454a47c98b6216bc39e873b116a1bb4184806f168616fc3e4873b0b6216bc39e86ed061201bc5ec8bf117ba1bac27982f50e7e0df41bc837306d6264c2908be5094a11bc410882f0fae2da41478293053a1f324c9c59f0b2e03b4295498f8c0e18143d149818e7a1cec55e8abf0d962ada3a8c75103b91e7e39e873b0f3e1dfc54986cb1521236646c83969083216c420497f8a0a2ada45bc7410e7631ac6208c530816140c45b495392a644f4621497d8a06259e85983d292a731dc62b8bb1188624ee28288589257307c6158c2718361c4c02a85f50081242e38986d891fb14241e948b7a0f6288a3cfc73d0e761e7c54748b58b7e22d42d2859706f20dac16685bd11fa132445b8909803e213241fc6cb107d23161b58379059a1cf46368beb18d6302462582b9094a01fc53786cd0d9627da45bc5a50b2e132446e80810b5e1cec2cf837306d60c2c29682290486231445b890912560ae45fa8be512162e32495c5970b3e14b439d8c1117223004485c713094a141c56c49098b2e167c296837306d60c2c39f873d18ee2fc46078c53175a141c17e8a99107e2a5a45bc0810b5e0dcc1b5830b0452090c1bc82cd116e16c439f873d00fe1c4c5fa8c1103ba1ecc43987d1051a0a4c33d8c730b6e318a47ec081102d23761b58379059a307c6158c2717ba21445fc48d98ff61c4c469c85b1082184a464c7530f7122de63b8bf1181e22dc5d648c598da2fac6358c09174a22e615c88b785fa203245ac5bf11691a263a0873b0d12288245acb630b7a219a459c243101922c652f86871575229e3a0873f15b61a1c536487f8db24314237487d8b62148c24147c9803e1f22433c36b06f20b345ab8b4316be2d1c428c71311f92136075819b025520fe50490ac904f03ac0cd816a904b127c4034817803e20560768008900f0e5c3f6c0010ff221cc3a347e190e6447a3e6c67b17dd1f2e38986128f930204004463b8e7e1cec31d4689957e181c55c463b8c761a24343868514211a2639d873f0c7601fc3448a2c8f8f007c0cd80c28f57202c30987a590e620fa3d1ca1503b91e7e56b86cd15b11e4e24f83968f232fa462f82b918091e2e39e807f14ae1b2c52c477f8da21b3c02a477b8eb62b1c3668ac48eb71cf439d8a8715161b2c544421393f61b345024211802201da066cba50a1231b2040c5a90b2e017c03380810eb610e2040c06700c6084403780810b86) (ReplayFast.packedGroup 6 0x2c5c509815f801e201a0a9c03f0e7e1d043cf873b00820b2c2ef83a913d61ab424f8aaf0b3e165c29485a90102054421d815314261dec1c882f50ff221cc51687d11036057c1f9cbc50b76313a0afc46b051e199c3ed415386e60de41548c09189630dc5ab8c691792140c206829b148d05464f58081007e1d0439f85a90b2e0df41b9836b00be09440108131044a0c2c2ef8151086609041fd908702be0f9a0a8c03f004209440f3805f146202f40ab90870f7d0106040804118da2fd40a88b63082e1e820a8c04117ea21340a9898112fd01063cf884d099e019c04085a90b3e165c1be837906d60fcc21d826307ca0fa41148225210a13cc29682f502ba010487d844102a2105c5ad85b716a9054639f815117ca2d0c5ec8bef141a2b2450488d482a31cfc0a8824515922d6c32a866314911106267808120ed0fce3cf803f06fe16941bc801f088203ac0cd863b07e61a72220c98f0f3e21340a98403099e1cfc39e859f0b2e0dcc1b5852d061628ac121815117ca2f645f784411719263e4268153080602045f58151048625fa0a9c01f00ce167c2cb83e902a614b24bfc01f00ce0dcc1b5822902a60c2a426c081109a25fc6368bf516c6284c3d0497f81020dac1be884d04c6167c2cb85290b5210cc3cf803f0e821cfc39d837906e61aa45158a1305ea0c2c03180eb099e08942ef85e10752426c1068239145a10041c5848507261fe443987d1103625fc356849f08d62f943d08b5092ff0acc148484d8b5202042cb843306e60dac02f884d17ea310c89e8151048608a43e3830a909b1e7c02f808106e60dac354877b0616208607590908d5300fc3a0873f17d630246258c370a061aa424f87b388de206c43987f920e51aa601f87410e7e1cec35286a90c8a0acc2f08c6903da076c3dc87b3105e21cc41087d108da199c146479f810216a42cf85970f3e10ec42681e312a7019c1f4852d004a054a0f1c5970b52020421d85a509922314509895318ee27c44bf883f0d12018c0f1815292a702044628a130b3e165c29485a908760dcc1b5875b061600940318152918b167c2cb85290b4a132463589e116ad21362cb80810f3e169426488c510ce280420b89fd0f4309140a8479f80be1e842d28597099202043a0837906d62314166879f17ea304463b89f1057201fc4c78a6c8f3f0dac1bc82cd010216942cb84c9118a254c02f859f06e6007c426852d061628ac3cf89fd21ba2606121803f08061f524a9c0810b52165c1b9836b0866254c09889810615254e2cf85970a5216a404084330b4a1324428c37906d6231416688510c172fd46088c770572182a428c36b06f20b344a98a37081631044288bfc946f16942cb84c90eb6242489f4a359856306439d859f0b2e305429489990a062b1a518c05f04a20084061413180be04c2516c73d1802302c5fe8c050a061be45624a2b8ef62896033822894430fa40ae80c293f31b9c2da49c38be228723efc5a90102165c219803f00be094401088270fbe20124bfc5a90b2e10cc621913d0b2e167c29585a50992310c62b89f112fe2ec24c9c08118d617c439e873b1386312c4c98b5713321d1427989f920fd264e2d480810b2e10cc01f805f04a2209c4c08229056641fc17a8992943f16a40408597086600fc2d2837906d62fac5f88be117ea102c2f882cd107e132450ec64f0b6920fe503873f0e7620fa408c6d921da2042509c99908162d32508c4790b69281620b87448f4300fc1288021104e079c3d080089303018c12887c692a7167c2cb86c90a52169426489fd17c2102c4c0474f8e9e000245ac0250255209e128802103d5182e03f8c6d0e821cfc2d485970866310c305913d14091f3603789528d3b048434e81228eff0bd44fb477b8b3e165c36485290b520204219875b1332102c5fe8b4d00be209c2cf85970d9214a439d88b517321f3417e860515351d6e3ad877f0e7a1cec3bd4a0f905e20441e54a0b98120ae4635480580be030a316c0c70141020601f88050bda020431684cf101127d600c88c08c5b17b439d803f0e8218b4201862f048602040a888b9899e424a3c5d0830fa1020601f85ed100a1e2c45c803f100a1e2c5ee873b0e8217b4040862d08061cf45f289fd072e1fe443987d1103611bc23584f3090a27d44fcc3090de127d65ec803f0e7e1cf45fa877f051e0a4c34086510b6922e601f85b50c9220265f485b717dd1e2e04085a90e7600fc3a085ed0c5a165c3178259086a090c201880506f20dac166877502a2309c6158bf9057207743dc87b3105e21cc41087d11012148c3c582f51019202615c807f0e7e1cf460c865b0efe1b34237868514f91dd639e873b061222c437840818e7600fc3a085ed0c5a165c31782430806201439f873d0b3e0dcc1b580811012133c3ba8bd9171a2f945f7863b0c960c2c5fa852d08811dd639f873d0b3e165c037913f0a5a05446158bf9172a308c60c844185fa141c54b8a091531054601f87d481030dfc01f873b0e8217b4317825902a216a43168597086a019c1218403100a1cfc2d2837906d60b340408b4317ba177c1d483930ff6216c3ba80a10882002407684c902520fce1f98138888300fc00c8440810300fc39d87410bda18bc121862d08061f5403780808f93141c23647bb8566127c3d1463b807e16d2040cc271856)) (q (ReplayFast.packedGroup 6 0x20c9c1ad032506560d68194832f06b40cb40d9836603620ccc1ad03310f562b883d4865f1cf4197465f8376197a041c1b301051a1639c91548c87009c89a4159836a056231ec2e9225918ee17490fa81d306ec07440e38376038a070c1bb01c1039e0dd80e681cb06ec072460b8e82190a09cc1b90271182639e870e8b531cec39745a58e7e1b1a0d4c1b50351167e39d872c8b2f1cec39544418e761ca221ec73b0e4d10de39e870c87e71cf4385437f80ce43721bec1f306c21fbc1bcc8690f810dce1b0858f22161fd21b5c5b920510b663f5836085430d843fb87f4842f066c05d41e38b8e10c401183a6830f03ac0cd913a819b0f4423680af87d62b32040c05d0f8d01be1e990ef08dd015625285030e89010621e8595086d00fe01f8041097e02ba01fc041007e270c020808100de307c6158c270e2601545358c230df2306a037c5970b5202040f1843b00de01041bf859f06e603342d985f301da0094150836b023a11040318059043e085c2978609030e10044cc875b05b10dae2cf85970906450429742a180de009402080ed007e03340f5821d0011033603780cd00ce01042cb85a90102078c21d83e506fa27ac1b9836b10fa0c2c0a98226819b01bc2cb85a90102078c21d80cd14260a8424f8041007e1d0439f837306d6177c2da83f3075211e4239806307220e2c18587f907d61d6c43990d718850a86012804101da0dfc2d2859706f20dac15083f300c606a44ff40cd8b2e16a4040843b16ae266404089eb179230dc60480410b3e165c1bc83730c7a0fcc1548c6900c60a6c29780cd148d160e0128814888301bc1f9c025001203b402041e380de010403fc05f00422052037c08111ba010404085a90b2e0df41b9836b00fe019c2f9806f0876098c43e858282a3019c40b406f80fe019c037411f848608a203fc041010200fc3a0873f0e7a16a42cb837d06f20dac219807f0b66177c2f083a903da0b340a883f309e6047c13188671332078c1c987ff105e1ee4220883f0f221c4c23882450ec619e45f7444197e2273c0ec43f3810205441bc803f0e7e1d0403f85e10b52165c219804106fa0dcc08f886713321d6c10f821501da426c1068a6b0556074216ccc4317621d7459b407f8b5202042cb8433008200fc1be836b023e098c433899902a201fc50880810b52165c219836b06f2047c166886713320b620f1cc6b186e281c851407f86d60de4166873d0e7601fc0f182d9093e0e5c3fc887310160fcc62089cf145228bc3658a2687e700fc3c88713048a1d8c5f786490b690b6601f883f17e2273c3ea41e394162faa03fc73d00fe299c3658a6082a30dac1bc82cd0c15047e02f806f902e010602085f100de192c31d406f808201bc2f8803f20fa4484611406f823e01042f880670b2e16a404081e308760fa4037803f02a227e42f8803f0e821cfc11481df0bc105460f1859706d60dfc08f80410be2019c2d4808108760fa429381a900de1694264803f004a054410081e883c7047c03380410be201bc01f8251026208944fc89eb06fa0dcc1f3815387f6090208fc06f13d616942cb84c9008217c4040803f0e821cfc2d4859f08661f7c08f8a1303c614ac031830905b208a42f081df107e054a0f1c08100de01042f887df023e284c2d48597086627ac2d284c9007e1d0439f873d0e760dfc1b586f10dd60c2432381a90bc20a84012815103be1a241f984a502a731c42dd8bd082a30dfc2d28379027204a208fc06f13260102037c5a50b2e132402085f1010216a41bc836b059a047c60f8bf9184e2f7415c806f00fe1dd4219883f218e181434288a6823f01042f8836b06f20b342d28597099202042d4811f00ce054421d83e911622fac5f88b43082e20fa0a8c04106d60de416685a50b2e132401f87410e7e242403789fd17ca054427987b282a317c439e873b0dd6191c404411f808217c41b58379059a16942cb84c90d9202041be8a1f0f9a018c18482291212098a020c0810e821cf42d4859706f20dcc0208c1f1856047c5fc815113d62eec0a981e3087617cc2678c230552306c14d86f900aa29443028a4a83c701040a98b4b1832047c5fc8c2b0102307c3a0873f0e7a16a42cf8597086630542948503133228d43ad8ac115862b1417a86071412288c611821b099d054e0a8811f007e0b2c41341518082047c0a885f31171054608f804117ba30ac60c8081183e16a42cf859706fa0dac2198c150a52140c0a88b4b04c626641228a2282a330ac5fc803f0e7e1cec00f88b90b661a94353849f023a046415989f702a644ec17e8b94823f0104040892a808300fc3a0873f0e7601042d985f30bbe17841d481ed02a21a94353849f02320acc08f82cb02a6078c0b38bf483c702043bd86a882a7087c004415182a201042f981e30102054402085f3118a284c2d285970992167c29485a9086600fc1be836b04c61a244fe89f10faa22dc12284a516a10546020803f0e7e16cc39d805f02a21a9435381191405054602f85a90102165c02085f3086600fc39f87410bc2177c0a882510042209c51880bd0f7e045484341518b4a165c264859f008217cc29485a9010210cc4284041810216a42cf85970082054421d89530f3e01040a889eb010200fc39f873b06fa0de41b9836b0596009435681e9093e08040a98c6d17a6) (q (ReplayFast.packedGroup 6 0x6d45c0c251017124b62e5892c96ff16e45da4b7384a61724114800303d52dbe26f8b6b8aee0e025b4c5c50e3e1a923b6c077007a1c343b64b638a420f9a579c32b2251038e07480e304ee2bca547c5e914d116362c4858b0b1a1b3419b8a8e96bf03b425f864d08fd2d6e2f98229044a0c7c13e824089e30cb421b42f389e20bcc09c4b57850a03a230bc6170c15174630584370ba217a44f3d1210c1124b601384c7074d23ce47989e701e624b2338c671065216d42f4843682530efc2f24125824a00140944b558c9643625a8c059044a0d1c1134b4d8a9615442404a79811e022c13e80e6945707fc16081e8807f00fc53c4a27807e28aa426c03f1099230601f88c08cbb00fc513450f807e143a2fec03f0bf9111e01f84468b5b00fc32e4381807e16b2157c03f07010ab6157836d05592d2e2528390968f1a2c3094b43804a002259fc4f308060fa259dc4f306fd2cde122880c966b2bec4ec4b31827e259250dca290521286650c8a1b0d96285a55dcabb0a892cbe2018392965b0fec18c4b25884a0fa258fc56d068644923e6c2b3093e1f3258dc64b18792c66444871c9313127c2374987921e26240a08986962f11c42954a4f8536293a589c0dd00992c3e2f88309044d1d262058748960f0ea41c9421780ba085a069c5f1158100fe069803e9603131c1664afb953204f44bd4af780b20232579c05f04492bbe282846c95d700940f34ae98e2621fa573c01722652b7e00d800895bb019429183e695b71b2c4df4ad980ce089a56bc05b07f60f9256ac3a915a12b4e380837295a310343a44acf80520e92566c23903992b2e15c87a2829b00740a64a5f83da297a564c24503b12b1e00e83a4958b453c3564ac180c60c241144abf9192076a55ec00b0ea52aee427888e9573006c0f34ab78c5616a21afc1b30e161b1c4f7835d01b20d7c0994ab58a9214ba559c061001109e613c860a955f00a40f54aa986a606a2024c04905de04e2553c7ed07252a961d485e29547030c05d8aa184ee03a254fc40b079d1e2e3c5828c953b04b40284a9b801a201a549c57d08652a4639f8812951f1c0c8a79118951700440b78a8980f22a06387874a94ff17a44d44a7d8a4a03bc4ff4a79864a09cc1c04a758b8e0e8a539cb2d16560e02537cb9d17360e02536c2b9051929ae2db8ba694cf116c532c27f0c15297e14981ce948b170c5224a5b8242296627284c894ab0b8c0e74a53894a0e52528c5510801292622a83a2948b07ec0f34a3ba20a1c7251cc209146f0a8c0e74a3588ba197a516d0b30fda28b2517c3eb140528b6205906d140e0f4a515c4bd0c860e9422983a513fe0ee42874a29a16e1d3a513c64f090211fc255850e94431bd437583230c11287e17385a48f3f10343cf4a1387a20fac1c54a1188f624ae24f892a8f3f1e7c1c94a0d8286028a505c4970711282624b8070940f13cc24f89fe85e30bc42d2450f8a1e14642d64a0387660e1a500c497071527fe327848293fb07fc0f349f98b8607fc15f81e893e300343a749eb88160f3c405908320d9278622d860a939f1154305499987520e124c9c3d3131f43bc2364981801a33524bfc5b71bf1254e344882308d61214344880112570e541d4838891bb1c4434748d58bd24482462c5b71eb923060b181b7030616b245cc5a50bcd22de245846a8fb714143ed48b1903e11aa453c02910f922061e1838890b70ed41c446f1875e0e8a377c6f10b661bba410c40b094a216c410487d8b822dba439c00f0ea51d5e3ab836090d313cc1e9486789e6061a432c5050eea206c40e908305120e543ce83d08fc3100c3f0485b87d620223f2c7570fc921462db8f3e909b0e241c384df0aa216b2422c5e30bbe0bc4271c4e30b4920fe2dc8f34907b0a6c146483b88d620de1d48835890a0e22419c0110ea520c627983d0905f198485480cd8a0a0332416c1ed03d120ae2068821a1420f3a404c38707160ea42428803872a1a36346846a8fff1d4c3eb828c8ff31a243fbc813079d1fd600686888fe7066c21f47f188ba039a3f7c865229e1c0a3f5c3ff07151fa600687528fcf031c03b47e18e2218da3efc3d3093e100c1d347db87a643bc3ba47d98a0a43c43ba47d5865a18223e6c48b053a25c23e3c24303d51f06063800b0e961c3c03b47bf845607423d9c5e90b8e44821f8c33f07e11ea640c88908ed30bd43b447a180ba20823cfc3cf0f3b0ea43cdc3eb070d1e6600687918fc206b23c4c3b5003a01323c3c3ef079d1e16148877b8e8e204a3bac50508dd1dc601388c08edf10341cb47698d1e11bc38884f30de91d8e0328a2084cf06c4133475d80ca21f2398c4d70e61136639a84d882ff06bc0bf46bd8e6e1af235dc7370d751ade39b86b68e371ccc38d471d8e661c7238cc7330e3103560d980d48d731cdc35c40db8366036a06bc1b301ad04ce0d88132825f06c409747038e6a1c0a383c7350e0d1c1639a87048eb71fdc3f3475790761ea2344c7e90d111d1e3f487d88e871fa43ce47418fd21e2239fc7e90ee11cf6417879a8e7720bc3c3472f90d220aa396c86910051cae440882c8e5321143cc4727908a1e12387c85b0edd1c3643987688b1f20f42c7470b906e163a363c8350b1d1ab6419858e8d5320c42c743618fe60d8234ec7f106c100063a180008d131d5c00041ad8e8e) (ReplayFast.packedGroup 6 0x6ec0db88a114e2110c4bb861b12e51a762d083710d9210dc0da81b706fa25ec37d86fd18b619562f684ce86fb04f42a389d886bf06d40db81b911da04f447342bd8e6e0b7c26e91088427180c0dd81b5035606dc0dc89b7118e2a644af8901152e1cd42a382df09ba1aec435886d109e29c454a861b150e15ac221881881ab16841b886c9086e06ec0da81ab036e16ac0dc81130e662cd48a389b7118e2a644af89010ada151c15e837d04d209c4136826504262a544f68a1914ca17642ed861f152e2a0c54384dd0066113404b870b06be27bc0b780d486fb06dc4af85a106e21b2421b8a990a8e0c6c0da89b70ada0d0c0dc89010376231c39981ab06fa0a84437869d152a195454b85d71506113426d83728cab16841b886c9086e2a640dc890109ba195435e469d83560a8442a81bb14e2231a1bec1b5136e15b40dc89010376231c39981ab05b60b7c4f68a970bb22a5422785dd0a8a2a0c42984db10310af62d083710d9210dc0da81b702262cd48a385ab06f6180c3058a950c0e0af450c40d981b227bc34e42bd8b420dc43648437166a451c2d5837b0c06182c54a81bb118e09c43038713036a26dc0db895f15320c6c2b683430372240439981ab06d21d5c13181d306fa27b40ef8a5705a20b6444582bc86fb09c401882db06f91d5e30181bb118e16ac1bd860b152a09c40db895f063606e448081b5136e06ac04982510eae17d45f3880d18051d5e168875703312cd60da81b70da21b3459a5147836a06dc3658b31966226f28a2c5990b56017c0338438a19706ec0db837106f6432c1205143972e2c741f78b9ea27f0fec56b83e718e616b41c348b7894a22da408c2fd0a1223f43898810a27b2cfc236513b86aa189c13185cd0b5144e613982408a9f153c89451378a9e2bca89ac25103cd18c62f68630a25b165c54785a897cb17cc5f24087810e3012895c27d01d1126624c849b070144962f6825904511dce20882450ee5448e1d28453074d447e1f3845107d1445e2a58400a22b1d3c39390b722230414885c141051d2b1e1da8ac6a20b10444b350fb8b02165a878c0ef0eba148c876c5b30905438612a824b055d0f8e1fd83e2944317bc5104ba5868a07445d281ce96df0ec41c44b4d88a2193c5a6864f13fe2dbc24050dd89220e2286cc5eb07d1435e28190c588da431436b47e58be60d8c1838c43185d065e19a82ff0fca065a867c5c10766178a416c2b3105a071a580c377036a0da40dc802702422c0409150c785ea0a3a85ec5c904a618c2859c121024a009c26450af803e02ea856c1b50372009407582cb024142ae1d481ed0bc942868508c16a14f06ec0da8023084a02ea850c5231725426614c828e882706d40dc80ed0825425635f867aa127171432685b4a10b06d40db800902c6006457e507f86ba1d7a4f4c31b0e0523ee35f85e4917f06ec0dc89e911f600c445f470d8e1a06b283ec2e503d12c5e17482e103d103062a4856f162d02fe05f8003018141ee02e819b030e03ac336c1610a9e06221ddc3bb003a0e8a176c5e105da19b41555077881a201a538c271089e1512058c2df09ba02c453880d8a0e7025419f81988d730b7c35c5071803204aa835c3fb070d31de27384df074908fe2a7852c847b08f411f82ae98e7018421283e498e3173487f4c6d8bd610ac1f24c6b804a0b140f54c698ae210ea631c45b04f1317e0f4834d05c200fa62ec0590472089a627cc4f18b3316420884171f9531667ed840d1fa1315e22b80e8841f08cc1074c53844e08a411b8233049e0aba627ce191c22102c7094c4b83f60bb40e7420f846e170c0fd820f03ca0d140e782e1055d2d4611c8b5085cf0b9c1574c098b7e2c6a5a8c225044e2d4460443238aae0c8a622c5730dca165a621c5f306aa0d2c5124c4189da13a41c44c378be60d341a28a24985f1bbc37a86470c11303e03385f3180207440e68227063a303a191c4f1086e0c8c1134c2b80ce17cc60fcc1f17c9309e2b7838109c2137c1c44c23888e15dc1c484df0701307e1c583e7070e139c2b8854908a60e0260dc5f317ca0dfc1d183a7177715bc5dd4c198af62aa2604c239159a2fd460481d09327140c4c94ac5958a1c0a60ac2430449302e0018227044a07340e88c01063a302a604c31d181130462f68224981f17cc56c822518170d1c604c275055d30162ac81889803074417481cc97fb081c0e64bf9840e073a5fac239159a0ba40e84bf18042172412f81ea97df073419281ce97d707ec0e64be980520e9a5f2c06707c92f86281846e97bb08dc85f832703a12f66021813897a715f42cf4ab78afa2ada557c5cf155d01be281806e9753017c12880210bda17245d4813097a314844ff4bcd84520c7c1124bc988fe2ad42414bc784920a0c13f81e7000608925e2c5ed0b9218da5ddc4e10bf92ece20883d2958317c41298ac086070c0c1134bb187f20ec41c04bad80ce17cc2e78029144a2ea60f38225068a2e961718b94974308a45ca8224973310443b9c3d30ee6028a0acc5ed04a617245ce8b9906920564112802503d6079c15f8b94973317b412985c9173a2dcc114834f17312e762bf85810c6d2e6603181a895b317cc56c4b9584f60c7c1574b918a121b625c6c1fb0b8617923a0c46d0e82208a5c0c021170107e60dd81b9003607e40254b858376))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c18b817102ea29044fd8a7b005600c44f6863d031f170c61e4173836a26dc0db8343066a044a097c18f089e09c41b9836102e628fc097418f84e2063a041c27109ba0b7c18d8083031f06440c7836104d628fc15d40838636151c227827109ba0b7c1b9858f031a09bc041816f04cd04ce13480d9037224040db895f0376231c0da89b701aa169c1bb81ab06e216841af813305b60b4416b89ed14ae29042ec8695152a044c227856d06ba18242d285dd15f61a0c541854709b62c7a1aec1b9120206dc4af81b5136e06ac32986770cea2a3457d854109ae2b12134c0d9036a26dc06a81b706e216ac2d0837b0e721ccc39a8af1152a044c57d86dd0c1618644f3413381b20df41af8133037224040db895f0376231c0da89b701aa06ac1b885a106f60d8488c875f04d628fc1ac914f06f22a0c1ae89ed00621cc454682690c122bec2eb854709b207d454a81bd089e17ec06d89fb00d209021aec0d906fa0d7c099835c86fb06d44db81b706860cec089869514ad0d7e0db80d912be06d44db83710b420c4c18d8a410e2e2bea1aec1b9120206dc4af81bb118e06ac1b083590bba2a0a1acca3f04d6136c38c42698ca619cc57d85470e0504ce0dd88c704da09c44f685d91529036606a81bb036a06ac0db835f04d204f418788ab01b216142c5858909ae134426d84dd13a2274c4e089d702660cc4089835906ba0a841368271130a176c4ea435d836a0b6c2ee898486b3169c1bb81b51126221c38d86830b4a194c33987568663169c2cc837706d21a4c89685a4826706d40db8331066e269434a811281b306d4134813d037622ac187835f01aa0ddc0d581b706e20d644c2803104da0b6c1ae811301b2275439c844f06fa0cc44d2869513ae04cc53d80db01e21de44d0910706f21af40c286530c6904ce16d826d006206d40db837106f601a4035816f130e04cc120878f037a1f0c0c2437d85b609b401883610df609ac37f40d9837606d445581ab0b560dec305861b0ad2271c05f899108861d941998aed01b10d761af82db037606d409e88ab04da00c418781ab0b560dec39983370df60a841b0816f112609ac06d8587089e1c744ea86030c150d660da8269027a06ec455835f01aa06ac0db83710b421bf41ae835905a20b7c16b89a513ae26842ec89d5089e1a5408985430d061a5c4e985650e36224440c837d0e2f19d43044543836a06dc09e8695022606ec455844f061e169c0d58543143e0df44ec86ef0ca631d43818883110a213c40c871714e11a562d3859906d21a548968a1e86bb09a409e81b501aa06dc1ae833306620cdc4c889a50226077c2b489d50f52276430e885510d70ddc1b482cc90ab1c7c2fa8c608c3b16641b4861c8f530dc42d084370e5f0cd4304461d8b52167c30bc64b042515a62d5837b0c3a182a1aec269027a1bf40dd81b5115603540d581b706e216ac2d0837b06ba0994138899113aa185c30585db0c06187c30e89c1138e044c617844d0ad210dc38e837d0f510d76134813d0dfa06ec0da88ab061e0d7c0d5875f06c20d74135871913821cbc2ee89d68eaf1c0c4ec472f84d204f40da835f037622ac0d586fd061e1d7c1ae836104d61c644e085db13aa0a84443886f06e2168439786090ca61af2397c269061e04f406a81b5036e0df44ec84d90e0619642fd8653134218ec4c3471980661134385c1330dff05bc06d46fd836a1ce439b89d50bb2275a37dc03104da41fc0994269836e09a44bd86918b420dc421b86090c8e0cd4253c5f10de90cd62cc83690dba133c8964269836a06dc4918335037622841af85ab0dee0c44253897905be137434886ef0df609a41328271126624f44bb861d14c91bee26e82df0e6a06dc1bb81ab06e20a8443786bd0ca6196415589468d2306dc0da80d50b320da463086910b2e044c0da81b7124615b439a81bb114206ac37d897704e2113c150837310de1bfc35e46fb836a06dc491856d0e6a06ec45081ab0b560dec30586030e3a22344488893220e0a8435e82650dfe24f440c861f088625ca348c735036e06ec45080d5036a06ac2d586830d76218c4378889054209a41328271126624f44bb8a650c3a180c38c8112894f1bdc1af84a70dde03540db81bb1142140458a8033006225a42ee89308a0300641e181bb03720132029c05300622c52253c6f70b4e16641bb8369094e16a42cb85a50bd2191c37944a7836a06e434a86930249084e2f886f281ab16641b486c901aa165c2cf85c504261a4487242fb8d8e1cbc253421381aa16841b886c9086e06d40db821305f6050c0a086cf12510bee364859906d2165c341859f037606dc34e82fb0a0204fc44e844f0886258430d895885f70bec27c46a1837606d4452827113711a760da81b7137604fc4b14567836a06dc5984501837606d4452844f088626e430d89b089f306d40db81b911c604fc47542fb8a0213e417bc1ab05790aee041816f025d084e364859906d203542cb86830b3e16841b88437036a06dc10982fd05ee0bec34e82bb12f204f44eb42bb86be1a0c0dd81ab036e1cdc16f84dd0d76218c435886f1116213c15086fb057a1bf409e856b0ace22844b989750576099431586a1126d1bf630181bb036a22ac538826513aa18744c846fb8c0606ec0da86fb027a22ac538844313aa186c4e346fb8c06) (ReplayFast.packedGroup 6 0x16ac2d0837b09f200b448b88a50322014c34e82df016a161c2278443089a26e44d889ad0c1602c430f85d10c06044c4c685670682099418d8a3a816b020c27c80530d3a137416f8191036a06dc01689170a7606ec45280d5035616ac1bd80b50226158440c858f112209bc8a480d70c16180c38e835b0e3205fc4d680310bb6260a06bc08309f2014c34e84dd035606d40db802d122e14ec0c880b50226158440c885310da0b7c0dd88a513721af42db8684816b020c27c80530d3a06d40db802d122e14ec2cc81ab06d202d406b85a90d060af206bc191010613e4029869d09ba06d40db802d122e14ec0d580b50b1e4524137881910da0b7c0dd88a5039226c40cc856902e2263435e856704ca026432b871901ae26cc0c689ac833306d401686030322020c27c80530d3a13740db89170a7606ac05a881910a606620e4c6030322020c27c80530d3a13740da81b7005a245c29d81ab016a206442980b1033326e4350854482ff4524137870a82e716a42cf869f0d3205cc2f785b482e716642d58433097630b205ac02d036a020c2af89b101621a842ae89b509f2014c34e84dd05be06ec45281b7122e16641b885ab0b420da405a85a90b3e1a0c34c86bb10da0d644d68399152617bc26786090de502d601686a1036a26e404184f900a61a7426e82df036e245c29d81bb114a035430185bd02e229c42b3885310960c6c135914f02e6136432986570cb217e42fd89b3133626bc0bf8986816316ac1bd861b0c15014e0c881b5005a020c0db80b1016a014c2ae8561136a0cc40894191836a00b406a81b706e21684399873515e2044c39789bc816b06d401681b7010613e406a84d709a2136c4d989b5135a0cc4089818d0bae1a840da89b9066202c40dd88a50b320dc42d585a106f60da40dc85dd130600c416d80db0ef209ac1bc885303e615140e986030c0e18144c689b104c60e6405a84330be630bc0258b14831b06d40dd88a5036e245c0368383135d02c60da81bb114a113c22689b90bae26b2029c083036a06dc01689170a7606ec45284f903562064356858f110a1f14869883904de452402989b90bb2175c4c189ad04da0b6c38c4053810606d40db802d122e14ec0dd88a509f203542d3837706e2168431c827100a6194c30485a50ace16fc26c85f90bf626bc4c380b1136605fc4cd82d70e320e0c4d6417f836a06ec452837706e205fc03480db00620ac40e4898282ff0dc41bd824103920e0c2f140b1836a06ec45281b7122e0dc41bd80f30cca05fc4cd8069048206f40e4898300620b6c0fa4053836a06dc48b83710b4227a44de86090ce626cc079848e805b020c27c81bb036a06ac0db83710b4204fc2b1889d0162044c399805312c2113c01684370c1230bc32985ef031a1a74339867512b6250429a84d701ea1ab45ba88390a0a12320c6c1b7010604fc0298563036a02c408987330b420dc401686090ca610dc61784f905be13742d786b1037606dc44e8961089e06ac2ef86bd10da206429b853512ae0e0c4ad402d837606dc041813f113a014c4b0844f04e206d405881130e6600b42b184f901aa06ac2b386ef0a7231840c6869d05be13741b988190e0221b435e418d837606dc44e8501162a00cc01889550bba24ba099cabb0e3903661b885a10bd230ba029c1b5036e02c40898733005a06ec041813f113a158c27c80d50b560dec0dc860b0c0605c438e85670dde223444888930a72318488380d90d3a17642eb8053125d03660dd81b7113a06ac16f84dd0d7a2064380844305422564132861f127102c601681bb036e020c09f889d0ac603542d38377036a06ac2d5837b0162258430585690c32186c30a81711272256405f81330ace099404a844316a62d8439a871f151e2d742d28b590d3a1acc35a8ad28163020c0da81b901b202c40c6869c8163180c0dd81b7027e227422782710e72158c27c81ab09ba02c40db853902e2259206cc083027e06dc06c8939037622742b184f90b320dc42d083690b520644341869d09ba075c29c89650c12194c35c8863138a41ca06cc02d0106158c09f84f90b3206dc1b885a106f60da406c85a90b3e1a0c0c8869d09ba075c29c89650c121b7432981330d7244ec4318093138a06620ebc08309f206ec0db813f113a113c2b182f6832306d40dc818d8d2a0cc409240d9837606dc09f889d089e1ce42b184f90356180c31186270c56256404b813301b21a74198895d09a20e7206cc4dd01b104ce0db83710b4214e429a896512b619bc30440d9837606dc44e844f04e21ce40d580b19032214c2a2402d837606dc041813f113a13e406a81b506b60d0c0c6833f0676044c49c894d0ad21a544b0869d089e02c4018802d0ea624bc3dc87a903be075c30e8bf30e3e21aa041c1b5036e03644db8083152a04cc1a1833f022615a450b4133836e03644af81b5136e16ac1bd8083152a182c0b88afb0636151c30181b9120204cc54b84dd05be09a40dd88c701aa06ac0c881130ada1c74448889310320a842218265150e187c50b41918b560dec30581bb118e06d44db81ab0ad2186c50b8a8704ca15ac221837282e71fbc35e417186e2168421b812f951e1822041c1b901b224040998a9709ba0b7c13481b712be06ec46381b5136e06ac1b885a104e2113c0418afb086e18243238173025e)) (q (ReplayFast.packedGroup 6 0x2eaa097c5f3144a090c1bf8403036a06dc0b2802d173e18a4211825317262e2c2da8a6b01b30ddc1b8837b06d219143248bab14de2e3c058c4a51595020e0dd81b707d6450c04890bf2195014e02980b101b2020a089d0bf01e316e45c440d98b420dc439740838162014c2cc83690106014c0da81b702ca00b45cf85e90de603563238a6a816304bc029c02d036a06dc0b2859906d22ebc02980b10b3e035436786cd13b5035656d89b6816306d40db8165005a2ebc5cf80530df22e9c2cc8369016203644db898d0d9603544df40d98b3206d41b486cf0d9a26444ed80d58b2e189c3118314816306d40db8165005a2ebc5cf80530df22e9c2cc81bb06d2035436786cd1156276c05a85970162271a06ac1b5036e05940168baf173e014c37c8ba70b3206ec1b489b7114a1b2c05a89bf1362165c058c6250c420c52029c1b5036e05940168baf0b420dc421b80d500a616641b489d9137a1b4418789e50b3e180c06c80b105f22e3a058c1b5037602c445740d9837206d447882d105be26ac34a89e2816b090c0dd81b5080602d206ac02d036a06dc0b281bb06e216ac2d0837b01aa10dc5d780d90c1603c44ec89bd115e1b444f285690c3604cc05a899681e30dec2d581b50b420dc406a8437005a06dc0b28baf01b2182c5cf859906d21be45d38113136e1b2c07889be822716640da83690d9e1b344ed80f18b2e185426740d99372275436789de81ab04bc06a8053005a06d40db816506e216840dc811301b204cc47789c913be18940788608826706d430d8171139903662f4871f036a06dc0b285a706ee0dc437b86f30c8e16945d380d90c36272c32c82ab1339044e097859906d216a432581130dee084a089c1b50b560dec3058112825f0dc42d0817e81ab00b40da81b702ca0dc42d080d502fe100c0dd81b50b560dec099860b0ad202fc59e812f115e02644cb412f86e216840974133836a044e1b885a10e5e277a05ac0bf016903c633889a301e22d9206ac59906d21bdc37780830dee1bbc201802d036a06dc0b285a706ee06ec38f85e917561bcc3238b8f0b4a035459e80bf0ad2097c5c5886b0572269a06ac1b5036e05940168ba706ee06d41b880d501b215a44ca86590556262a06cc377036a0dc44ee86590556268a06ac377037606d41b88099115a196415588a280a700b40da81b702ca06ec2d5837b122e248c44c8053124a182c0b889290d9e2ebc37785690c360352029c1b5036e248c48b8165005a16641b480530d2224a43678baf0dde020e30b85a880a706dc0dd81b5113200b40b283710b42014c494843701b2020c313862501ab244405f891d016b026459e40838b420dc421b85e90c1206dc0da81b911be19c43378913123e03d45b240538c7206d40db8923122e05940168b9f0b4e0ddc37b86cf0bf62ebc48786ef0e3e17a437985b10c8e16945d389270cb2244c31d85e0805b06ec0da81b701aa020c016814302822264029892504e2113c05a81670c0605cc0898337026505ce0b38603016a06dc041802d028606ec0da81411132014c492844f0e7206ac1b885a1030a16f45388853103214e429a8929123e10dc30486dd0cdd059e2cc836902e616bc0c68167099e16a20b3c18d0ca605cc2d780b5036e020c0168143037606d40a0889900a6249422782710e7206e446f80d503560dc42d08113185e0cdc21b89290a720c443818885110e170c2e0881905422fcc61484d109b60b6c1688166831b05cc05a81b7010600b40a181bb036a050444c8053124a113c13887390372237c06a85a706ee0dc42d08609031a24a4089853906220cdc0c884dd0b7e16944934173816a06dc041802d028606ec0da81411132014c492844f04e21ce40dc88df01aa0dc42d081730c1224a429c8311031a044c377833718c217e448d819109ae136c48f8383123106460da81b9036e237c2d381ab0d520dcc44482d105be1c6c48a89270d06287a0c6c5a106e2182430e4185836e06d40dc88df09a213744908331124d05ce05a81b7010600b40a181bb036a050444c8053124a113c13887390372237c06a81ab0ca605cc494853906221c0c442881909ae134426e891f1242249c33b83311226044c16b858c82e716841b8843702e605fe2f88c2e82e716841b884370c8e035e36e85b4816b020c0168143036e06d40a0859906d215742b084ff09fa157c4908113123a05cc0db8083005a05040a181b50abe24742b0811306e2168431280b506220c3449489130ce2182205ac02d0106050c0a081b5036e1584089855f123a18ac48883330c0606e446f855d12420cc449382df0376226402989250163113c13881ab21a1014e041802d0282050c0da81b70b560dec30580530ac2157c089861b1239014e041802d028605040588053036a06dc2d5837b0c1605c449483110a721cd40dd88990372237c06a81ab10321b1c44287c50e5a1c0c05a891900660eb205ac653036a06dc2d5837b0c1605c449481bb113206e446f837706e2175c2ed8927121a1964018826d030a18d448940b1836a06e40db88df09b6137448c85d7124d014e01681b50106050c0a081b70b560dec305817112520c4439a8603037622640dc88df01aa06ac2c38443089a247448c80b10c3e175c0898911124e0cdc13282df147500b604180d5037606d40d581b706e2) (q (ReplayFast.packedGroup 6 0x1a2420687f68d8f204c54f46bd85ea0c0a35cc0eb1df11ad60758e5c8d67100c3c946b18e3e1bd214fc29f1fd9199633286ae8d430a7c0b9469f81d63bea34ec0eb1df90cae19582268d330c0c12c842b0ec51a5e3dc87d7000e137234ac25303551a4e13d82408d23254404f468d82961cf43eb46858fae0a3a33ac52707d119ce17082a68ce30314027466f83da2a72332c7110c25196627988da8caf13cc4fb463b900e2cfc4384635858207aa315c80110461502314c0eb1da5189e12881aa8c4703ac76e4621853a040a30ec689222a208c236461b8a0a06ca2c8c5910b3a10ca30cc25303d5156625283968113022404685592251185e2b88ab48c0f1be486b460587d20f942b7854b0a5917ee04487f1011d17460db81bb01110c9619383250ba20dbc193832501ce02222fcc3e50ae214b22edc325063a2b622ecc94f08d5175e1aa86a68ba3023c22e80888b1f0d14157458d95e602322c5c3e9223e2daa2c4c01b03d1161e20588108b0b0acc0f2425f80b2097a2b4c3550b3d05f60be886e8acf094c5e645638e221a9a2b0c50507a1156e12981e68aa708040284547804e0ee425883a48a8b15242a883e68a870a6c53643f780b6106c1fb83e48a830e5c59f846e8a77090c0ec45338456305218bc52106622d341f442e780b20c5c12f82e7062914c628290b489ff131c27cc027074913c638886d889bb0a440ee811f85ea047a26dc2910db20acc38886ae89b3100c59d425f8476097a26bc2430c6d123617e850713ed110e296802c88270bf428388da87c72eec1f44235846a093411241b3903e11b20adc1b302b50bb62d882ec87771704513439d80ae23021ccc05b227d0df61d78bb086f3019c5ad422f88a208ba1b0c00b0fcd0d7e2f48b5481c744ac071435d975a2aba097c5bf025d044e2df811286b7008489a43598bda42f21a0c3bf21b90cfe07690788677016c1f1433597522fc2199c5bf14550cc62f78b62865f017c5c24159836a056218dc05f17010c5e32590d4862b192c5b443138bda2dca187c2531789099e2f98266835700940d540878656021a181c05f22490be6013841285ef018485342df8b9e2fa216dc5c107750b5e1ab90fa85a3173c56742bd88c62d5a15dc063161d0ac61a58c448553155c27842a18be62892024c4ef009109be01289f884d7156c197426989e6127c241426780ce0f9a132c32d0aa610da12fc5f1060508be22983868427105c12287a283e714cc2c8853083af091449a8613039321043da41ab8b9a0b2c0f5419985d60aaa0cbc5af03230fd41c3845307c906362b9859e82b709c4227815a830b12940bfc50510e105ce4a48781000105c602d83e682cf129440440f18b9a16d206cc6f30dde192c55b40d58eb6221a04ac1bb036a271c4688095144502d62e28314812f16ec5c4409188564362041c7130d1d01ae24b860880a7031c59e40318416012a016c053036a06dc0b2802d173e06ec06c808301e201ac2dc8b89070e0c641d990bf00620ea457e8b93163a002c3b687530d121ee440080b5072501ae07881b5036e059401680d9010606ec1b885a10456024458e80d500d625b44ab80970d921b3c21b896e812f014c07881b5036e059401680d9010606ec1158091163a0354035896d0ac6255c5cf822f06e216845d781970be230bc04b8227044625ac315914481ab06d40db8165005a2e7c07881bb0456024458e822f01aa036404180530b320dc42d585a11186232c2b18171175e065c0b38213012610d430487b3087105c60dd83710b421b2436784371199059e02981b5036e059401680d9010603c40dd88cb0ac6230c5cf822b01222c7411780d50b320dc42d0837b175e065c2f88c2f0426024c3bb817f0c1102d620181b5012e02d459e8a3103b22e2a018c02d036a06dc0b280d9037642fc58e80f101aa020c029859906e216841bd81b902e205cc01888ff120623942b18167061e2ebc0cb85f1185e084c04980950c1223d40bfd13b224105ce0088a81042105c601681b5036e05945b2416786e216840dc86c90d9e10dc482403183da06ec0dc803115fa012c0018005210904be35f85de82271afc2f040f1836a06dc0b2802d173e03640dd85ab0b42044c20040d5836a06dc0b2802d01b2020c5cb8b9f06ee06ec1b885ab0b420dec1b480d50c9619143268437175e2e9c5c78a6f0df2140c5558401217e2e241548a4e81ab06d40db8165005a2e7c06a81b5036e059401680f1025e2e9a099c22b044d03c62cc83690b2e00b40da81b702ca2ebc2d08371086e03640418b97173e0ddc0dd85ab06f61924537850301e216e45c490bf08022a143668aaa81e300b40da81b702ca2e3c5d580f10b66036404183770b5616841b48aad08020164114825317160b3415c8a7681e316cc0da81b702ca00b45cf80d9172e16641bb83710b5616841bd83690c162e8c0788bab0b5230bc21b8baf0e2604bc5d3864914de140c57085f515c504be0da81b702ca00b42db8b9e81e32e7c3228a6a81b306d40db8165005a2e7c1bf80670be60f9c0978a6b173e2b642f98a2501b22e2c1288b3d01e20fac115823903f22c743e08afc81b30dec2f98a250486100c033837706e20da40e98263214e2e4c06c85b502660ea41c48485092e29bc2df8bab094a0506346839682671d445c782b90b7e) (ReplayFast.packedGroup 6 0x7b415981e9024a17344e64625837606d485745a986fe16642d5836921ce1bac31285a90b9610ea4eac4f305ea00b24e9c017156527462a8849c939b173c26449cb89d60492074c28101d127262e181ea938b380c704840b1c010d3e1a78126920f241c15549c180320482395c6ad2026142478246ad8a0a140c787450b8d5a1cac285455580b600220c4c189180a15541c549bf89d60e224d6c9ad0bcd26f613b8224935b118c4d649bb80b208e411042038466080c0e647838e1e1e0a4dcc485110126de19382d8892b12544d2458f85c2163a3a0c48b0e822522460c48b1181210e3e587131085097612e8c6a822f017c08b800884af442c236424d84ae09324dac5ed0b922f1c31749b38c3e3b8c76c85031dad187e88085090a0e3d8a2c5c025024111562a2858a84f3115430f82789363019c2f9822490871b6443b8842935726ac0f9432b80c60cac0b049afa23614b24d5c52d0a962f92186c5bd0c6d07de0fb89aa85ab0c3416a42d98aaa44a216ac2d505b126b614280e4935708cc0e649a78c9200144c8847e934b192424049a38116115c0548a789343192424b847e8b17137c2c5499d8a92137c2b78380932326441c4494b8566252a369c5030da519ee88f912f07d119ce33d86ab064e19ca4cdc0c500e9265e33b85e4932b2eec1fc844707d126461c58bbb09010ede1db8a490bbd262e139898a8c5b437c316486d8316028a425c7b90fae21b40ee476d8b821db22b5c05d10950fc62b583f082b71ce40ad43bb804e0eea0ffc05f03fd1f1602c87c487c701841f146998bd61a6218bc5ef062d154e00d855284b7017c12d46358b9a18d230cc5c90c31159e2f68566846b016411a498f802e2c4a3bcc0650ef119d603286748a8f17042a343f78bd60fda27fc5c1158d0cd62e584fe865f0cd4010832e931b037400b804e931705ac1a98262930f062c0b5498589e605aa087c021021d24160e889050399260e12985c903cd093612682ae84b717340108251065e18d412d497b92f23d7222fc45f14c90c4e17a831292f3170c4bbc5ef224116262e182010b1107fe2f885c303fd25d602c8b508ba301642e8497380be089a12dc35b04a2096c5d0496f8d7e0c524b6c2b309191db6030842500461db24b5c0eb1e5923fe47f890a92d303ac78549658bde00144b242bd857a02f23e2c5f10f89259641c81fb0b8609bc1b881cf22420aaa151c2a317f1258e080818b12c304b4092495f881624ea4aec4030281256e3fe8801216e23963ac8a6d11ca196a485d08320de0e4c48581d883ff0cbc128813106b6089418381ff17291de62f787788ceb17bc33a49598b9a2c6a4abc5bf21fd176625285d908d6206c411906f0e8e2394536495581d63bd2472c293050e23922ecc4a50bb2196a4a6c0eb1da9251e0758f06928317b47d4493d8be63d9212dc2c704b607aa49cc5f3200124de22d892e92671ccc39a86d492631794497c2830c1524a60758e58924f129415c889908d5136626c846e924b17ac05a4923894a2ba2490c6452129247e32290e69073170c41c491d890a19fa48dc6450d7e19e248cc4850c8a19fe85b8877051e19fc36b40f18c8a03c248bc5bf21cd24563dc8ac892271c4c36949118a0a0f4a487c28101cd10f62bc843c8eef1ddc113490d9452196a485c1ed1549241614981ed2111240e0758f1692030fac41448ff8c72183a47ac0eb1da123c60758eda91df141c48548ed919224d2475cbd514c5239e15c893491cb430c0e748e381d63c9246fc0eb1e2523360758ee6913b1d4c3dc87d7113920a6282898f0ac10c9619282aa8fbf1a2443888130fbd12a641484a8919714144b3444386d216841b8830b0885078e2e5800501d6078a463c51504cd230e281910491830a7420948b389620e82457c5790b3d22b60758eec915703b475b48a581da3aea451c2b302491db61d183e3074d1a963b686a491432f7c5a88d72913b076c52f8a6c9133198434b489381d63b82448c55514f1158e1598562911b3d043228f3e90df1914437488b85fa0a42443c0eb1e01220e279826690df1afc33e43e385ee10941f18c7290db0a4412182f5054120660c18a788ba3174440c486b84720742431c6bf0d4921562f8822890a714241e842658d7e074433e82650cf5213e1db860a90970abc8708841860a088241cca4503f6073c62f81cc903317b45a847c596a2174611c85d083c7078c0d587c5125a15fc55447f78be23eba33fc6f70cfd1fc62f78a1c8cff0a4c33f47ef845608823f3c29d1eb91f1649681e3016e06aa08bc005022d078e16584c70f8a13fa08bc43104b2078c08b88048f8b07a402481248f870c7415547b5853a0a322edc5db162e0a9a3d4c8c9159110be217841f07011e4e208900c8d1b1a34148478f8a0a208c40987df0ee91de629383e68c231c443084777844a0bd445944dd8f721f5c26e476d8d560d445e9476581da3d223b1c0ed1fc51d7e245846c8eb703b47eb4757881a259a3a8c0eb1ded1cc6096804c8d7303b435c472f81da3a3a38ec40d21451c660778e568e2f03b40758ed88e170c1c11446ff84b21bfa381c0eb1dbd1c060768e7e8dff00140038229100a0bd43aa46fd81da40b20d8c1af036203fa37dc0ed1d511be60768e6c8da303b475a46cd81da3dba06ac0d505fd1ad607686b48d97)))) (q (q (ReplayFast.packedGroup 6 0x3ac29481e302c613cc4ec80f5029e42b45f681b900322c4432b884b0566049424f8b83001a21c232bc753001a2e0a294cc09029d04f60918121093e0acc09e439d829e0e46604844282a7192c2f78448829f03d4019838d0b4e16640da85a1037213240798125004a0acc32b80eb093a054c2018529073a31bc252838907520e443fe90b7219a0a444ea814e873b100c29485a10b4e12742cc839d05220bd4016910307150e761c68599037606d42d587d70cc20c6c21d8253148a0e72294c1bb037231345bb87b50fa21f5c8418753072600341d4804d1615054e2d080f50b4e00cc1c681b9036a16642648125093a0acc0a98c4d16ee1ed43eb875311020034585415380660e3407985c3037206d42d385990992049432b80eb0886001c29489650bde0f941f485b50dce054c56c452980660e340dc81b50b4e166426481250cae03cc2e180250376001c05d85a101ea12740758443056614ac61e802d0dc20bd418782910fa21f5c8418661029e0e241d485290cb22eac2828c3e8cb30e345a588b713ba2ce2294cc6f174e30ec2528774873b16ec5b388b7179d053e237846d094a31bc2458b8681eb00cc1c685a70b3206d40dc814f01d60e740a780eb036a06dc07a800302c2058c29486e9099d14a60da81b7029e03ac07a800302c616642d084d50a5103d60a7864501d606d40dc812102461a8c07a81e321ce276207ac1b50372053c075812101ea048a0a7c14f088600cc1c6809701e50e7632b90b2829f16fc47b41198b7e43f2079c5a70b320ddc0da8369037213241668124812f170c87e403381e6025c07580330b8223da079c09701d600cc1bb81b506d206e447b80f3024a16fc2e182cc81e7169c2cc85bf0991025e01981190b4e16640da81b70372025c5b8814f073a196409290b31382127c582800d0efe03cc0b1477f888617bc2674659873a053c04b8b71006604640da81b90566195c1658bdb0cb2048c24f86a3027a25dc2214659803e00645a48b05001a1d4c3dc8935124a307232bc5a70b320ddc0da8369037213243be439d829e025c5b8811906ee06d41b481b918261964159839d0cae127c3bec2cd004a048a32bc119012e2dc40a78c130cb20acc165865717b519660da81b7037204944e0849f160a00340bf8871172613cc0b14657812e053c5b88033023206d40dc839d093e048c00f801916922c1400687530f7224d432a8c1c873b304c2cc85a1027a2e4c29585050efe00b20a7c0970066169c2cc81b50372000c0f181210246132407ac6a321f9025e0198119036a06e40138b010242048c159849f012e03d209ec1b5036e04f207ac5cf036a06dc47b878d01ea04f60b0816305ea195a07ac5cf11ee16ac2d0806508020e2a04bc1b9036a009c091849f02420acc58085cf006604642cc81b706e216ac242846b10461d1c14882f511ee1e340b0907b03c6019489085e9029d01b6159849f12e100ce2d385a1093a00cc0388b70806704640da81b9006603ac0368299053a2f2c6108771004e2c045998121024607e400882b3093e2c4404b846b10461d1c14882f5005a03ce2798870812f06ec0db81b901ea03ec44a80c70f422d62036c0eb0232169c2cc81bb036a16ac0dc80531842009c09081230566127c14687d70cc211bc279839d0f122ccc55e8b1080a703ac0da81b70916014c001816102c60bd432c4053836a06e409087cd024500ce1b88377055616842d3849d023200cc5c98ba7053a122c04b81bb117606dc4a285ab0b4206e485f8b1d00da290c3c4840115fa0bdc0294033823200cc14e8c210b42169c24e807080670dc41bb82ab0b42169c24e81bb036e06e409e848b18421e2458880f311c2226c01983b312851bae514828e81e716640dd81b5036e16840dc80f302de23a4599813f216214ac47c413d836a06dc4a2899f027e04f446d411986ee06ec0da81b706e20dec0dc8c17117e0464159858b000e03ac5cd844316ee27b43c48c4d05562c2c14e831b169e279c59585fb217e1df43758bc093cf06ec0db80c702de226a0f1c063088504665bb81b903761e2458588bf03c606d40db800d0232279c4f6844300c6058417a8a1a93db173c87e49e78b4e0ddc62685a507662e3449fc5bb1781046645f85cf01d6046447bd0fd088716642214119804e169c1bb83710b42313424e82ab053a23dc08c887c91ef06dc0dc88f6917f169c1bb81b706e216841b481b916022f8c0758b9b16ee27a462882cd05720ecc45f8c4d093a0aac14e88f7947a23dc079893e917f2f8c15c81b903761e245858389090a22fc0f681db0b821edc85b829105fa43f462a48bf801a22fc4f3828d0fa21f5c837873b03b600dc08149e987660cd24f3c2930532073c5e0461585f212fc61244c78b8a1a9c30a85de83c700a40da81b903c6131c09149e597f62dd414e8c3a93c72d248828c1c93bf170c0f249dd93be304c4ee8c1c93bf103420b8c34914706d40dc908320de0e5c0ee849f11451df60dd81b7000e022a04ac1bb036a1df404a49dd881610445a449db88e200b24ecc599036a06dc2d0816302c20c2429449d78e3a2fda4e6cb3916ea1c745b846eb801e0fac07680eb0dd62ffc5c781530a622fea0a9c37106f6054a375c00f045616e43a986eb05322dea375c7d70f5e03b401285a70b3206d40dc81c7051a) (ReplayFast.packedGroup 6 0x17cc3c888070752100c2c183e881830ddc0da83690372030209fc027027e0434016413f827e100c0198501160600b417b8b4500ce17cc0dd81b701d62db45c7800d035a000485889510ed62c84063816f014214cc039413f80661404581802d05ee2d140dd81b717ca0fac8588b210016031c09f80eb16da00045c7876b02de01d209fc02d004e043204ac3dd03b9012e46481d8805b00cc0168b21037606dc60190bf16fd00c61f58530805b00cc5fd85990b4200c407580ed16da2e3c5ff852b0022141401682f520d100c601981bb036a00c45a2831b16020dc2018c03109e600cc5fd8599037606d42d581b9012602545c7806313b20be45fb8435081a012c1e981250246202c15980250032420c8378bd71606076c063818f07250256049803109e600cc5fd8599036a16ac2d081b9027614ac29782f917ee10d42068095180e012c1e981250246202c159802520de24d45eb409580660be45fb85f109e60ddc0da83690372012c0928123004a2f5c16681610e3e171426b403180662fec0dd81b50372078c5c7803117ae009418d8123168a127c09f82f917fe14143ba881d051207e46038253012a100c48841f98822244209fc1b9036a00cc0188bd7004a048c24f81bb06362d140f18b8f17f616642d58bf7086a103409f80c7160607e45da8013100d00c601981e3171e2fec2cc85ab03a62c045fb8371168a10d4206813f018e2c0c0188bb500260a2a09fc1bb036a06dc44f88a9027e23421b8c599037606d42d5805f0c4a10fc12c8432851700cc0e98b0117ee078c5c7836906e200b418582f506ee06d40dc8b6d0d1241a4400850517fe27fc25f849f059a1dbc090801f1689087e0058688831f00dc44b416189e610341e988a31015012e24f803305f2275a019c04b006501ae14c8948806701ac01982f901da06d40dc8161004a162c1658123093e0acc0da81b7043e063c5c9828b05ea4472145c2b3093e063c5c98093184a11942cc81bb036a16ac1b481e309e6428429284351852165c1878c1d13ba1c4c46b8842831f2c140c78c251436024c2cc85ab05ea0bf40168c2909e61484609843513c61a24187886111b9087e0dd81b506362d220c7c00d16e105860c7801f02c108562f589a8831f00cc0768377036a0da40dc85290245058601982f900d62f6c10a8b0516e200343a987b90fae05840c7421580d600cc0da81b905660ae430a8124831f01ac01982f916922f6c49a8291183a0bd4871837b005905863268649184a308415c87b482bf007c086414f85321ffa025c03301da0ddc0dd81b506d206e400c89c10096048c1008390827b193c0c740f58c9e172461e406b80d60f0c01980ed00d60ea417c859906ee06d40db85a106d206e410f80f5027a125c0a784f308e211d409281230566000c01282cd0b7e438c58d90e713ba14bc1c981610ff61ff417a8289216e0f4c4f2828a829f00b41b8803301da0ddc09e8497055601ac1c1821f01ea0ea41b4826703c60c2c3278c3d13fe175424f8395039e1ff40af90b716ea053c61d41e3836a06dc0f1413d806603b40da81b706e20da409e802d0902193c18581e380c6058a09ec1e309e600cc5af82f900d6087c07a8377036a0dc41b481b9073a0b341c5812507d6127c23c813d0616148461e86df0baa174c48386790b52073c32b413d87d613cc291813d0b6a16f42d489cd13ba2a6c584413d842a04f21cec03301da0dc41b480250b86270c8a0830a83c700cc5af821f01da06d40db81b906f600942e18123138611e487c911d03c50dee01980ed0b320ddc0da81b70b420dec1b481b9059a04940908479000605841ce852f21ce27cc150439d86f60da461e89f310a9078e2cc85a103c60f7c297421f837606d41bb8033037203b400f8123097e0da4090831b059903d6019806b07522bd459c800d01ea125c5ac8a29029f0a7401981b503721ed414782b305ea276c09240f5806603b41bb81b506d206e45af868910020e5424f80c18efa0492035c03301da01ac0dc81b50006048c090837706d212fc166838908e211cc016821f21f101ae01980ed036a0dc41b481b9029e01ac1ec81250242270400f80c1005a0bd418580f50c9e120424b865902be2ef4584839d1875057e24f840d02be2be457f8015100d057e0af8a9b16cd196657a8b41073a2d62060c0c10711195e1bd8377041a0dc415381b703722f7c5ba8bbd161227940f888f28b5310343b783cda13e0f321ecc06b029e078c01980ed0b320ddc2d08369059a12fc3268483181214ba035c03301da01ac25f864d090619341c383d9089101ae0a781e3006603b41bb81b506e216841b481b9059a0494090801f0b0600b418583890be2193c03585a88b0711c41c4452982420e4625f82cc83c7160c019414f806606d40db80ed02c6148c1bb8009004a05841b481b907120e1c23a8471024a0b3409e8215089104f60dd81b70b561684887840081eb06ec0db85ab0b420e1c85f840080a71d3405040338066014c07a8c4d0b4e0ddc0dd81b5036e0dc42d0837b06d206e424e8b77027a42fc539883300221a243eb88010f6a0acc4958124806306ec0dc8019006104f602980f5127e3132029c13d029e0e4402981e2873b42ec0078a2883c716dc5bd4053853a014a09ec1b503720e74075852903c604f40da81b7073a)) (q (ReplayFast.packedGroup 6 0x15240e542d58e660cdc58c82d488c7155c21b434386861c6a142c463050a16f4305444b8b06147422547bf8f7e01e2229c3f5070102962f78ad720d62c8c22980a485071afc2d7812f0bca0a0c10648af892e26921a5c6ab0d4e0d2c4574a178906120450ac4b507a7124c1c0408d85fa14241e9880f10261ca485b8149051e03dc344408b811644dc046467d8b6219f2502c45308c202ea4fdc389025e116c24c49f98c8a1afc35584b3098a0e024fbc41d07c927ce1d283a388a20e8a2c5c45b0b15117622e838693db009432e48c980b623224f3c01f210d2796242807093c7129423549dd89e61c724edccd10b6e33524eccbdd01111ace04086b31211275e157823d040a07324eac2b904251eae3278a7e8d371eac5d94201a10242a43cf407b840201ea1d3c3a70de21a6a4e6c57515511a460638691035926fe0308b24920313bc4df458f863a163a431c233055e0d2c1aa8228909f13b42d244ff8b82179442785e0897709d41ba83670be2185216dc4ff11020f5c16d84df0aa215dc1178380885f0ecc2e084bb0c9a0e941cf800500e210bc241431780b60c5a261c5bf10c505ce2428900828f04940c58146821300440b940e5898610841d040a58bde12641c1851d07cd01ee2e18ab900360f0c18c8109009e117456f80a500f60392317c5c50c5d270629183fb07ea0fe4032849107020c842bdc57b0afe43c2190c16b02c60c8460242e185c20a8456c8c37007d026604c81d8937b1f9406c49a798020934608499f955204aa074c43f01d2030a4cec2790bcd266603383168237046c0b5497580c6089c1128305060225d24cac02707452646184830292eb092415744bd897e12f48034099813200f20cfc51f033e058a345c00b0e9d0f561ea838a8acb1594345482b863a0d14185462f8e3e17a431742778bde20aa072c27701c9259601383b3021621f42a38577083212641c083f90709257618583470449251614c829d1dbd250e76a893f8b723c1a495c5b91e45241e2dd8fd291f307c447bc2b9109923ce15c87fe89c313841c045fd868a17f2234c66108d123a618f8307055d1b6e1df838881af1b6c06b48e188ce157417d452988ba14a2345c68b0e35237618e8347055d235e0cb867589220e0206cc5f30cea034c293830901b121162d788448d372c8c34d833a91a3154c1f348c98bd622fe1fd85988d47125c35140e988ae03a245dc4a5140922de1b78363044e08842f68262816f017c0d1819b016e08a45e6830a9153105c12280529147114c1c0489f9ea2226e2dc8fee912f16ec726489585fa1baa426c2992111210e1df8380907707c4007804a869f0d3c0d448399ed20a74735482b8a260f9a3e6ce6105323bf214fc7cd05320a7a3e6ce9105363b023ccc7470f1d190e78a8f1d0a063cba2a4c36f06ea0aaa217c5710a92124421783810aa6449a239c123025613ac2394479803e066c09143bb803e11e219fc5c1004e190c19f84bd0776151c2b88617224614441c043578b020d5c2f885ed0b3d0cae180832a831f12943e887d7210619840c7478d96462b5c242895c8d63192c2f486b08f13017c02c8c788eff0ef41c344518aee0e1c228858a8efb003c344461788fe185c241474d8c92125c016470d870e0ff42c546f79e2616e476b402d805a11fa374c38b07120fac56a46e1800e001405e46df942a0762016c02d13210936016824c88ab00b422a467b805a19ea351c02d134d1a6e016899c8b1f00b42c7465f805a265232ec02d107115ae016856a8cb300b44ba442f805a10ba18bc02d062d0b9e01682e6893300b424c4399805a0e6211ec02d0479195e0168c528c5b00b48704625805a2e92107c02d041d18560168ba08bfb00b45ca45d5805a309a2d6c02d181516ae0168c228b5300b460745a7805a30aa1bec02d06f916860168c1a86bb00b41ae4599805a307a01fc02d007d0eee01683ba8b1700b44264589805a1972287c02d0a1d160e01685fc888f00b422344fb805a13ea2a9c02d0b5914ce016912e870300b41c042af805a0aba295c02d0a5e042c1ee80030a5514be1d783f5070d14ae4ce83e8821316240848552812301840484529810a44aa280c40d154d135e252882a8993039432f89bc88f3066c4848475824611ce172813888e33efc2db8fc6888713cc85a44358c9a438a219c3eb07950f7e24f83dd8b8243021ecc02310f90e7620683ce815f14c4057861a8723102c47e437b8e5205221bbc50307a10dc62e590e686d317c422442f988220f3a17bc50321690a2e28490b483c7018463641bb8c5a1d2a0dcc6f7124106de2428998836b094c608418f9076294a0b0c3a9141504fe2e090fc81e70a7437540c18e1a00f2019c5ed135100b6019802d0be61404581813f17ee2db400680c101d603b42218bff035a420c0798a5312ae3032079c0c101da03ac221813f005a17cc2d385a107520e2424e809712ae03ca060c02d0be6169c2d0818f0752058406084cf08920e24326849c831f00cc2808b03027e2fdc5b6800d035a41bc01685f3036a06e40c7849f024a03040af82b305962d145eb8aa7126a07742018c070486171431b869b0891063e0198501160604fc5fb879916d905862d3813f0b320584264802d0be616841d484cf093a0e220b0c49f006614045818b6d001a04fc5fb802d00ce) (q (ReplayFast.packedGroup 6 0x2b9246bc4df1395221e1c489d1070d1d4654a88871df2140c3a8452d80c2078c048842b0a9602041eb81a50a59234615c884a849712943b7403f8496095401f88dd12e513e624f84f891330034448c4a5091622c240ec40d00a9200e2f980670d171294315444b934222bc24f89dc87b713cc83a43d7803e030a1d3c2ef17b10e6e11d8059116d02160428a34865b0cb489c41df85c6077a1c1c5f303c329d420e88b8832f001400383fb164641ac0cb81e107ae0e6c63b83af084a10844488380832f00141cc85af07b60e9a01bc5af000e065c01b906b07f62b5c45c88d0806f27ec1c180371006121444c848b08960f0c003819707160fe41df83810b7e16f41d485af0d16335c0068aa7103a100c6fd81a514091a2e00384a50c561a2c3fa8c7a8d1700443c8444b9abe112c7ae85bf0ba60f0c33e8f5f19960a4c34590b714da3d1244cc9fb1cd200dc1d483830b5e16fc2e18e651cce2ab473a8a5321021a5a401c03707520e0c4fd88991cd216fc4018e7491330e0c4fd88991abe112c2df88d71ebe0ae44cd4899806e0ea41c18899100712944014899870616bc00385bf1ad600443448aa7104644f240ecd6b1f0200441f2c417154d00de1c18aa513f60e2424283e5103a00dc6af844b0b7a16fc7ad8f5f1cd2004447682b91e8900de44c8aa10b7a00142df85c31ad63d047c08a23002205bc4198245082e1c9c55381010f72076409681ed006e014466b4aa1894a050455084170b7a359a44cc8990b7e39d244cc4a50282105c2de8e70903b37bc69385bf1bf612945508dc287cb0e2424289fb155620742df88991ebe39a415c83e4933720cc425489987121214555881d0b7e0e0c0038197154a16bc44c899b1ad60ae44f186611095266e242800700221a243a788230e4e278c236894909e60a741f4899b1f0922661c18389090a16bc5568899080605042528e749133001c1f484f3113211b2556c2b91ce9266e2148498903b0e0c55289fb08960e24242838707d6001c0cb80050b7e170c6ad8f3b1e82278c40e85b70e1e3cfc24c8e6508520694008816f133602ea555c38313f6235e2df8f451ea212947338aa11ab90e0e1c187649173001c591906b15ae1dde2a284e70a6710a41c04383870603b42e18f388897170c79a438393f60e0c7ab85bf1ebe39a415c8aa907cb212c4198d5e8707112c15c8383109642041f28d6308ef20cc37c43e58b5e41ac56b83a9165d0e0e1f2844b143207b42df8aa50b6216bc003819707060e2c1c483f90cbe11ec28b88428707001c0cb82b9027616c42d788d7092e11dc248849307d20f9c2998a21084e0fec1c180070eee0db453288b887cb0f94225c5bf08952aa659183fb08ee099a225c0ed1ee90f9655287b7216e196c17e82b90f6e42dc3dc90810b5e001c37c88330f6a2aa41d483bf0726100c1f483e515ae112c6b64aa9a0d60e246b184971ad12a9638b85af13f6001c0758ed50b7e170c7708ed1094a18ac0c787590c5216bc003811f8572077408f865a95430044458461d801a187254ec42707012a6e007801318fd2a66177907c952f00547464a9595263fa42848fd6952714142838fe0951b0fec3bc4a2380221d3a50fc7d1051927e61f780110a6124de282875e8ccb0acc332425784ae0412498c5e5126e177a382c9310bbd0db61ba836d048214364ae822686a314341c0418d8d7e130c3558351031909d620085511101035636780d50e09077e13a81df041922d616588b487472b1c1da83a281d3007c07448e18996238246bc49311ad18262a68608938316fc4fc49a38bda288a052c05b01491a46005869090c708dc431469b88221a6a1ddc0eb0775045e01181168adb000c4d142e7846a0b9a2b2c0ef13810cfe076833e868715b41a144c38c8a130a072c02701c911e60758478867b0cf42b249b5849226d20ffc02103fd27f62e489fc8bfb0b8c2fe44318862287a12ec5c904b908d62f6823482b30cbc0ac46ff8bda1bfa350c0110d412a1635f86450cf20ca44374a838d5615e4353446188c2011c48747b18f6207624fdc005134b17044d2412f870e16fc4fd812f0d7e1654498445d800a001c06180bb140a11745504a81800a001c12c80c294f716e46a14a778b723aaa53ac5f315ad28160028007140a2a8a539c5b91b9d27f600280070c32094c0da85ed03ce27f42fe822894e316dc7b442f787de0bda537c5c709f129ae2dc8e0694af105c2069032949f3de47b2840b1eb129262dd8e46948b16ec80244af895e0e02521c5b919550f161e2838085bb1f9c7e982dd1e89238629a88e094830dbc89447e78fce0a6414d8ea28fcf1f9c7344a3f9fc616e47a44a3d8b7640fa51dc5b9206d28ae2dc8ec28d5316e47de44a98a1e27fa0d4c4a90d5105762ba834902ba06a2289c7c11ba910662b8851308320e0250bca170a360e022eac5a707ea0fe42ea85ab06fd0b1e282910485830b1c16082ae945317bc29083e091d7141c47587c8944f17cc32c4a2586121ac2511c25900be089429480bc943f008c53a4a1d8052173c0f3433b8a3e0cea50cc2b903b527ce2e083b30bbe13a403847098e121002377c2270dde155c3ea46e781221b9c18149a5876627ca231c91b10de0e2c19484628e37001c3a64583845a0fbc1b045499ee60a747a44337824a049c07581a88397) (ReplayFast.packedGroup 6 0x209c1ad805f04a201ec16280ed13ce03a408e81a51791253e13f89b31dba44146eb47e99dc63b5476c82e310de0cbc76e42e39dc63b8476a8dd7103a3b620ebc1d71da50b160be89590dba0b8c0be89c30fd209fa15fc35b104e094402f82bf058a18523f4c5f1224201ec0ff85bb1e5a3c747858de519821294007907685071afc14146858fd21a1240fc4a510e1167e0be80251db21c5c2cf4721801a394a36ec17d0d6f00a44d246a5903e1d7a2cfc71b001115ce13f8aed12cd13c64038a0712cd11a625f857282fb05f42cf44638c8a16d488687210dba126433c419385ea13c20bec46308d209fc0be85891636191435f89710caa24fc44e850303ae16e479081931cbd075e2dc8efa8327102c14c8745093e1aac159894f143d05f6231827f08d22c6c23281f313660e8c34186530c8a1afc26789710caa3b5476e840b0e8a127c25084a309861aac352871106ae0acc56181d7138e1adc0be8192932f008c4d2492b8046042a231c4691256118c2b44137878604da4b8c2db0766035a231c92b1636118c2c4495b8b72397a4a7d08320de2be41c9492b96363b641d18463892e118a47fc29905191b1e34486c6914f0acc57d478b8f4a23fa234c4690b3f0ccc768446988d213e62e68ee088d3167c3c5899704fe13e4453892b08d2129449f446992e2140c2dc81c1129e220424284690fae29b477d494f996e2b544a78a6c914f3c0478782b9094a229c6628881090a256c73144f985b60ecc57a8971196e327414c8a6d0fae198427c8be095eb229c6624ad5997212945f04aaf87d60c6251bc88115aa0c6250ec4a512a527ce33b8388932f1e2c2c48569092e22044b88cb7193a0ae400a814e92e307c4495c5b91243397c47b8efa914f07c478088f71cc522762dc8f268f17167c3c58ee304fe140c769889d1daa2074558886f1bae0bd41818edc913b0b6c1d98cb31ca6003427c887085e3433c84e89f305e121be20580548f173b6c3c585b71dbd1e2e76c8649092e3b6438b802c8def25143ff43a39dbe16dc76d401d803a0e8a31ec5bb1e5917362dc8f248b3f0b8c87e85898b7624aa2b4c5b91e31131e279849f214913061f1858885c73b6c2db82e2876f07043ff43338b723baa174cf190b6e3c72171d0fd1dbd0b060908c19024d09fe37b89ed04fd0a0e2e686a7150615a40d541fd8d7e19142e68029114e0b041db8333098207f4141849915090b06014810b143a09e486742838b9a0b0415785d7155d09fe57e82830dee082c13f428385062bf432a886e85070ba478982e305063b9c57a886f0b7e1bdc32286bf04ca04bc31e83bf07660ef477b8f03120a0acc3558a83093e12641c088090aae246a174cc0910dd0b8e789828304ff21bc2df86f7039e0a4c5f781cd0c8a28dc08986bf1dee09fc2f282af07520ecc22f87231e06130c353849f05661e2c1ca42838b6e3c5209bc051026e221a06bc5bf0c8a1afc26782830bca0d9417182e915061a9c263892101ae167a437c86f113a2bd47738f171dee176416d8f0292b70a644b8489d9dae21bc57a8f1711020b6c2428f0313c6208c34480151cb521be78b886f0ded17664ad85d890df32ec4378f1515e63c0c72d889915e921be77b8ee715ea21bc0f68a190f7242042ec8af31e0521be7738af5039e0a4c53687d12106176478183b300e217044cb45d98bb220dc52946df882e091436f46e3857222722b9c5cd0c9a03b45af82cb21921abc2b98ab50dc616d2024c02501da07a4093813900924372153ca85054e21ba57acaf515fb3c542db8f1295f7420c837839515f342ac0ed4af59e222056351871b10292bce01389a489d70b2c30c43c587820f12273c49714020e241f583a90e91013627584e7009910063278401092e12442f7867b144115be14c86ea89c315bc2704af18cda05aa576cde7081a3c5a574c5b91a012b962dd8efc95c716ec74a434f869e048a570c5b91fe11156326848108aa4322331c6630cce431256dc07115ab0fac24283d121de44c2569c36f04c52b3e02d808a953b03bc8768adc8837106c54e4acb888a0bea45cc2fd051d14ce20e8532897322e4843447381da12e400f81a508e5285e5f282670ae2106c24c461797ca154c13344a9892628542548a170c2e0e7a23ac475025519d62a88674957316c433e8ab90cf1085e00f821682bb05741bf4ac789220d42562c2a9086e0ca40e84abb9d4e396417e8e8a95730ca421b4ab7892e192423d4ab398822812556c01d00111f0e0e88c010f852aae1fd806501de0c82028c01900a10f4e26f83d2954b0d9c1204aa1896a12ac2298aa1075e0e1a550c4b50956114c50a838a8a9b153433c4a35946a0e0254ac3fd070d28d624987ea945316742d1849d07c70ebc1c443b98bde31cc1f183b8895f13042574a058b820ecc38248a388a6124c51488a3070d27de89c885493bb1c6c500865f141515de2e0912088a70fe4229441997ca106413343e18ade15dc1f0453580c227da285c5350a15152e639854b137d0ee6013842501ca0fd41d084b107010e962e0912307720e924e5c0110026002c64f43518a2e0d424cdce65002634e22e2cec302de3c921dcc3b90701108e1d9842307110b5e2e282d6884717ac211852a868b0d341a2836706c6090411048a9854a0aba39bc0c711511cd639c87350e6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ea57ac0a515e92be66f784231bed2bd62cf8af50c962be42118f8095f7357c2118d6695f33d7c1af8f5a95eb17bc520c2d314f510962f7813b148202a42124aed8b6e3d3a56ac9571ea12b3e6b380111ce12b0e4e58c7b001a34da2a0c661210212942a04ab7801635aa53dc9571ebd290644e8425884a02942f78f491aba255c7a8893f929e1a240088e66913700dc2da4425814a3d141dcc63d084a0ee242ecd5f002239a225cc5ef027602a213bcd15099e345a052c0a50bde04ec05480a500b617bc09d82768153016c1fd8ad7045e05c425c80a9011509de1fd8ad7045e05c413b8acf10ba039e53c8a4101cd21762f783fb02e2147402d827710b915e6344868a814b02942bc893f002a29ea2bcc0a50af119c62de843c828f00546a440a5814a19c40308013140e051c2f784690b3e255c2e2c5b92091051e33880a500261d3c393874b0f2e17bc03086890d161d4c09d89571136212c31582b3093e16e476185c50532051a44dc5ef12ae226a54dc29911e5281e3f68a0694a716e482249dd8b724162490cd8b099e3622338c0a50ce217bc4ab892114a62a6c00a800f156e36b44ee8c88956f019c15c884b2102281c6a04a9b80ce1a242cf8801140e36b2529c0671b0627745038a9b0fd9248633885ef12ae248449f80151a92293646889bfa102198441b493f8bde255c2cf89be9243362c4a78689002a34ea338c671002617bc4ab80670d122004503893f00261a2433885ef12ae019c34586a18b72390a338c0130bde255c03386890e9e200439386a1140e19c42cf85bb20a62a3c8278921098e0a6468b89b9129119c63388fe5151e13aa338c0130e96437c20b8245098e1ea455380a10ce233c2503c5210c9e0cc42008a108d43004c3a787270e961e5c3a986890bde255c033868b0d42212c31582b3093e16ec503829902de051e4a480ff08ce04b40a34a218316049250fc5b920b9281e7658a07151e3b22503c0130e96437c20b8245098e1ea455380a10ce232ba350c5ef00261a2434589571d2e281c7fa8a8f1ff2122c3504a0780261d2c86f8417048a131c3d48aa7014233e4338c1ed00320ea433849f78b72385a4eec64f0632100444049c78b723a424dfc5b91b6915e62dc8d848aa3193c200c3f50aa214842bc8007080126b62dc8eb48af314844578bd107a615e4510494f9046200441bca53106e278a49fce3b0b3e3852490ce8f0b3e3aea48ac9ad009d22762f786e6814b227405288a38c7a0ee244ec4250149152e00785b9190910962d1842315650ee62298418874317bc4df851d0a961094639802307720df41d0485d878a41aa421c3fb0c2e41aa29ac05b0bde0fec29a443d8bde10f23f4c2b91c51029605285ef0f9b4484390c5bb0b72405a052c0a50e42004c3e347778b7e16f480f45358a6a1dda3e3c5b91b251dde1338277070e147442147698b763412390c5bf0b7240642cf8fce8def09cc131836313ed19e633c86e6814b16ec2dc80a5202d1b9e83583fb15ae154c0b846dd9c22131c676467980b641ac5918ad7045e1dda32fc5b91f9d190e2dc8e248c7b108428e837e8b6316e471b459f8ea623422b9c5b92015156e4ee8ab68a9b0e2432f847a89f316ec80e43e187c2228a275c5bb1fcd131e0f88873122911a62dc8fe2887b1b9c2da43a380be096460843298026259a154c05915bd05f607689e6823b01242d885af04fe170c2df85bd0b8205f408e8333009216fc0be827f0b5e16c42e185bd0b8204742df85cd0b8224fc2de827f0b723c842dc840b1e32129483688010eb212941548881197e3bec162c1f114310aa62428140823b3b447708ed91daa3b7408e84a520da1ff485b90cd10ba3b4c15c87690cb50a0e12287ca82fb05f414180490b1216c42d7871b092e282c2e9867d0cf2280419482a90a1905f602484650e2e05f41d142838092170c13f8283066609fc02482830b7e173413f8049058a0a0a171c9a1098e22ba162c5b90b12125c490888103e232fa141c3a30b7e16f42e18ed10b823b547298edd08163b8424b88811da632cc15c800d0b5e1d4c34b84f084bb21bc779417d8b62125c50588af13420ef42e9854d09c104767718ee11db23b544378edc809305f403d8049058a0094165846909d6209c08e81d704fe16ec2dc8de10c86330421e8f2883af1914141411d82fa01241658827004a13ac23482c5129e1c84659404983ae0b140be827f00f61b7408e804905c6097413f8f0d1e623c7c6618503001e15ca12ec26f004a01ec27c82530bda09742ad861500b2167c2dc8de11e4e207478c459f9e1e32e47828f071aa2003c17b44f9804a01ec27c859f113a103440e8cbd1e36397400782990ea61ffc42382b30f8e1f2a2cfcde91bc621bc6ef44f999723c243958ddd087b003c8824049823a1b740be807b04fe13e40248f0d15da330c007868910260f3c1f58a010c79012627c8049006619242c440498dba047402082c504fe03b40be826f03ae13e403d85bb0b72167c7978f0b1bca3304794840d001e1c4c1568e610f9a1bdc52682b3087a01222cfc8af134213cc24f8de10e3a3c1a27cc465023a1b740be807b03ae09fc76a8cb31bae394c0069077093e09bc2cf804905661bda08ec6dd02fa0b1413f811d09f20cbc3f485b91e4e3c8478c886f1e0d04760be82bf0b66) (ReplayFast.packedGroup 6 0x3c10986710e5b16e46894671842604fc00a80130ce11bde2dd8eb88ce318e46a046118d7e130c3dd86a6880308043dc42d585b63a72109c13f001e19c4109840d0a0a173442c82d506be100454785bb1a41100600a8013213601646a442d58be210342828859001e0b544ab8d1e85ab005400986112135084e01a813f0426003c2004213827e19c401a872d0426004c37b909b00b20b5237bc13f0ce21bdc39642138be2003c00a8013006a084c3b789571a211dbe01a846b8c7234fa109c00f094a0ae40df821308d626e4686472d806a2a5c09f46f7894a06fc4dc846a8ce319c433c86710dee04fa385c24d0e160aba37bc00f15d205ce18c8173110106fe4118747103641bc50c81bf14d91abe2db8fce8d431c7c32585e90d6218243764679940605cc0384671827e003c009803515e6363c67e863980b2426a308c0591a8917360fc880b20de070c56441efa0020b6c685413f83de16c409f803503de150c1b54551848a1034841906f0f4a1dbc5a389348a871a2429ac80110261e7a27ec5bf11f50c5615c88e7107a40ac547902c83df04fc0f78035084a1a244098823062a244420585bb0b721dd47208e3f093e25ba18ac4250a0a207c35041ef806a04fc26f86c90be20c544ab81ee888f16e47ec41ef8a6a28f43a987d70a8630e40f74315835a191c27e85bf0d7e1534223871f062a1a9c24f88a689fb1b2427e8a8f0aa115a608f8a3a8aa340f47ed8c3303dd15362df8753108e06b420b824511da201c48582b3093e18e430886ae8a6b3f7c7ee88911d1913f60d689510d12200420b8245098e23b4403855901463444159849f031641c20f7c75310be1f5c3dc84a5103e13f40f744df8a0a1d5a25cc417048a1e2a1f4c40d122104fe1f4813f00b212e42f88577093b16e424e44b98be23f342dd8753201e1ee43eb8647023e1124808449d8b76411a240c5b90b7639021f4c13f006a0fa419e85c1006a43f423dc5b90b7640d21f4c753015e1f5c3dc8fcb0be201644ab811f200d04fe09f857305b617042dc8fe31a2607c43a987b916362864824413f827e0fa432144258b7238ba1f4c0350b720cf4717413f806a04fc1f442d586be369209fc7530fae1ee416d842505b604fc19e844706be0b540f885b91fb2286481b44478b7240ca212c689102607e426384018b72342a1f4c0350d12204c3a987d707d229140fc87c70802095c1af8fcf2032150c80b43e9951e0fa42008d9487d31a2440981f9098e1ea41f48cfd03da1afc1e1801912291006801825720290fa60fc88ed200e0ae47e543e18b76389a19ec9e50c350c5e2dd8fdc85ab33bc68785431a210b167e99023058a341212bc3ef0a6107be15c88e71432196c536868f03de0b52052c29904ad00d601a83e1062e1fc405280368663193c29085ef000e0cc419e83e887c3029401a864f0a4217bc44d84830902137c20083e0875b105c40343359ee607d62db8f6e806b00d429a889d0069036600b8126806b00d40528d63066a029401a85ef01b23b64212859f03e90cd60088e6c83eb255c7ba40a5814a2a340fa40b3864202cc8a640a5866a01842f783ad014a00d42b443ad8a42193c19883e9223e10a433a854c866b22740fac0d9014a00d40fa83350743193c290837f04ce0cf62a883f90712111c23d43358bde354c00985bb0b3e3c742678f1e83eb02946a7801303ea00d477c8067140d07d605280351df214841338ef50aa22dbc4514035806a17bc33c41e38aa641aa07fc3ad0e5a1e9a01ac0d9006a03fc769803501fe17bc0f181f512ae3b820f1c0d9006a03fc76a8d4b1da6228c1d881e300160b6c65941e38b3e0cd47704127803e049a07fc0d903c603fc01a85ef1a9e07d44ab8d5883c703640f180ff006a17bc0fa89570b99078e06c801301fe00d42f7868912ae200c77f40ff81fe00d406c81e2865b03ac84d41e3877217bc6a880130b3e16ec78684cf1e1503fe07f80d98ef20fe429380d305761f9406c40ff806a2bcc77a40d9865a036201ac465006a12e407f41278856268c0f140ff81fe119401a80a5093a2b0a07fc465084a02942f7859f01fe255c6b540ff8bde255c2328035003e0e843448061084a1d4c42582b30bde18ac24f874f0e4e167c0528f7b0b6e3e1489080371cea049c0b7833d025a0a1c07f43a1814a119401a86f70742217224ec9d3063222041e18671006e0fd41fc870512ee13a424e46f7806a109405285ef0dee02942f7876d0b3e3d7a37bc6830c96290201ac89d0069119e4bf8df48833335c0a6c00d1ce900d62f78957006a053421280a50bde07d46b580111ce900d62f786e7084a053405285ef143a00d44ab8dfa806b17bc4ab803484db215437b8226806b17bc0528a1d0ea61a243648d6b00ce212c31582b5006a09b47c0433d82de127c000878120ea0514233896284db00043c08a8f1f0a39d40b7829d0916041201ac74b21be1a244248417006a1ea20fac0670a82234201ac245154e028401a826d03ea1ef4444833d0c250536212889d014a10640a6463d8006269220cc85d05b62b0a0a6c14d15e90dc62298882829b02942f787530f7229ec29780670b3e18f42648027029a37ec19a83b106fa10620a6c59f0e96437c05282450f5207b40a68afd0c960dc257ecd6b19ae031c0858403014129ee2f78def11ce)) (q (ReplayFast.packedGroup 6 0x2c4344881f10461d7c07f9087124103fe3448813062a141483a825705ea0c0c7f540b1803e421c6bf82571f9d01f674685050be2255c74b881f067a3a2a018c03500620474075807c812b004c00a8d4080fb03fc03e801514e501f607f820d006a00c408e8195012a005403e85f10236255c75d407d802a01f408d8ea8812b003c04a80b113ea17c44ab85b91a3502c60df80b1106d02560078013012a10340f785f100c6255c0048019191107be2ac80b1a10213e204ac0130d922ca459385f101a6255c1218da5037e0ae425280b113c611bc04a8409082a134c28541dd98123a920cac0ff001e00540098035006204740ca8af31949065616d89f51a7903fe07f820d042616e46048e4280fb138c20682b903ba01f43dc818b2152018c184886902d503fe01a8031023a08340f780ff09fe06543a990770f72127c53e8c0900c609e484d8d16832b00d4018811d03a63024139902e81ff13fc292840d0a021d4c83b81ad0f721284251895109c620ec0ee80a301420adc0ca844d01fd14966048a3a89ff1d4c27cc2b90f7213e20f7c1ef041a00d4018811d0ea61ee427f852505b617042dd8279163643f469045258d12204c3a987b90be216ec13c89571a0e408c18c90fd07d60be43bb41ef806a00c408e80350ea61ee42dc827903dd13fe15c84f983ba138e12180d286ab062c4c2411b8612018c292811b14f909e60f8853b01a509ce29287ab0981083601a8031023a08340078015002634ec4fa8ca284db16e427c420d841a16e454784f8841b11ac01a8031023a074c2f880630612034c15d826d098209cc11d84f304c60d941aa820d189e259a106c5c1155a15dc304820d0dda192c27f884f09c6178c13c839e89f316ec7f644f18b76386a260c0630612034c4c582ba897b16e42dd90568237046c004446b806a111a212c5bf0c210da61f58831142101ae2dc8e9e806301ac076803083b716e475f40a588161b1c3ce8aa6806301ac01a8031014a076c1b485b1002a10943ba8c091ba910962128c091d2d109628284a5214a374454786711c350da60ed80a50b621a244098505103e16e418a8e3f151e0d7c44b4315881624420edc0a51c5a384c6e58299028630247194143831e29b2052c0a5002a076c18a814306d10f86604904e8287050c4558a8f0ded050e0a18c0911490da618a80150e5d0c5620680150a0a173442c8315151e0d7c2dd8eca862b302476441db814a005453b40a58a861d4c3eb87b9014a3f5c18a902f0c9615341af902a814b1d4c3eb87b90d12001c2f889570ad2208c40088371fbd00c60358035014a00c41b489fb001e076a1b4c9fb015e388a0edce2302e6324a018c06b006a029401889fb001e1a24411887300560da405781da86d33f342358a8f1fa624dc745403180d600d405289fb00610b5624f87da806300c400a836905aa33fa1b4c01502e63292018c9fb0d12204c3a9803103b607e430d84851102340c547876883b71f5c3dc80070be2255c08f9010806333b47e68031063104fe1d480d6814b001405289a51c410296052802b13f61542052c005014a00544d28e9a814b00143a9868900021f5c4118781134a3ffc67e8fcb110212140528e9a80d70da4212800f03b601ac1f0813e884b076c035813f06d20f8400980151a4a18e464543e18c9e28b41f08b5f092e29fc52443e18f5639246e88a9b1c310ede71885b71c5d0da601a806b0849076e09f803500d60da425481f1001e1d4c2dd8e270f7200ac54781db0be2133c3f4846a86d301ac09f803506d212a4649436980d604fc01a84a91102125c1f0406b876e0da4007801500d604fc01a8ca70b76112c65643b7806a04fc0358369002a003c2548ca486d301ac09f8035076e12f427887ab0c9e0da436e44bd827e0edc278813f00d61eac01a8fdb006a131c67743b780d604fc01a84c10ede12a43d58689097a204c32784f9097e0eda25ec1ad20de239c25e476f8952154236ec6dd1a22131c3b746dd835a41bc34188e70edd154667e84c70b76400c5479004898304fc01a855109531704327842f0766130424b849105e212a422d8a028aa304fc03587ab08d513e668384c7203d11ae36e8fd0876f120c4d084f3176613e219fc7590e8e047a109c1ad20de0ae41db8a1880d711ac00a801300d6084c09f833f0c9e00642f88a5d0892352219fc64f006a0cfc0a1864f003229740198d448287103415c8245101a01f42a881430cf3202c5d9433f867e006452e8d3c88d701ac109813f006a13c42f8864f067e006452e84490e961c3c344881308d612f47528d99211e406225ec2b90ffe0a643d58ea088d7104455783ce80d7084c09f803500d6004c00a846a80d712f43a787270be2006452e867900d612fc3d5876fa07a2a6c756406b8c9e11fc24289a900d519e60d68951082e19e2035cda100d63ab225ec64f0e9e1c9c19f80191d36297414c8d8f1292121423f88f30979084e09f803504261dbc00980150c7234ea3b7c4f11d1a00543d581ad12a20e3462c8fdb0cf30914436867889e310342784679882e201c476849f056641c2109c13f05b6220424b8906827f084c2d88213027e003c01a876f0ef2325433c8c930be21dd44ab8c9a8eeb12940df87748ef3084c09f8035002a05cc6e5476f842604fc00a8dc68ce316dc70b4213827e) (q (ReplayFast.packedGroup 6 0x1bf239cd1310a061cce2428a128e5b0f6437ec071090a280c1f586891162204c24f83cf08060f72376c79911710eee24f83ba87b307bc37683d913d23dd21ecc1ef0dda1bf415c872d0c7a1ccc6f9811707b23dc424f8753089e217c2f880831eed1cce15c88ed089e17b47b8472d83de1bb416d86ef8dde333a37ec1ef0dda1adc79c42138386084a376c5c107661bb420189948ddb1bb40078689102628bc1e746f78b723ec2376c2db0dd91bc63eb90c686ab1a441aa89668ddf003473646ed83de1cb236ec5f1044d1b2647390e905f11a6e24f82e4889f1d4c3dc87d7023d0466316811886872afc52f87fe84e30bf447541f98b723e9a06dc50503f2104412287730d36202c1a189510f4a223c050860f13de113c13880da88f31d1c47242d585aa136a1a2c41110210b9602f847912120b941a282cc885f16e479b41ef885e07ba304c05f047203744ec43a58b7234721cfc2430fdd07be1cf811714120e7c01183a50b8207ba14dc29b053218220f7c1ef0872042a34fc713172107be01181ee868f019c2f989b115b20d1c569895c87bf100c1ef469d9b3e0044755468d85fa243233ed03f0b6e40da1bec0111cc90b7e16882df08420df2339c5b71fb119be00a86658532225231fce03006237c21d7c3af1529185e30b800d002231fa30bcca3001634ea0d8c1b11946003c73341b1802a06c2308cd39001632822a5cac31396152a304c29d1e7d0a6e732829b1d0917de2fb8c8d002a322a2fbc00f001a370a2e9c5d3001e004c63c45d3991a002c69345cd99d6002c6be45b18b6232240088cae8b63002c0068d4883870ae40e181c5119e28622cdccc7001a39922c5c00f002a32c22b4ce730b6e39ba2abc2fd0a121a3227fc2b9120912ae6e985b71b9d116e11c8904885b3b0c2db8eca87c31a24208824511da2124332439f94121704217842d07660f8428782f114060e7c22d8438874b166c2c984ab074910b61788071085a18fc27f442d85e218fc21644db8a1223f417e880f216e21dc26d455187d60be22a6c5f70c1914e62d986588a4b116c13a40d58a7203520c6c5bf03190996322826487c32a841f045118c2e0e1a287c5a3156507f60fe897085e31704178450b87ea0e2a27fc491142913e62ab8ac489ef148c55544e38b821dda269c523153912d61fc838a806306f401844a99fba19147ef44958c8a19ca235c5f10ddd111617e878511f90f8621785c107c20bc425a844487c31a8c1f044458766162c50144398b820bc450289cf06ea1692216c3dd140610b433a8070883f16e47df43e381de144424a43e190fa042c24b84b507c610e219ec5b91f210b16667800b1ac507be20f86f083630034664411b81de046a08cc05f10a901f6184811c806301f40d880310231065684090a90679046600a85b90da100c601882c5036201f42f88957023200d4226800f002a1dd40b98cae806306c408c807d006200d4226800f02e606520d8c07d058a046401a846b03de11342f88957000e16ec0d68753000241bc3eb8781023e229414c81b1088a03b48298a8f07c1111634488491002102c363906d12ce2a9c222855d09ee133417d87390e6618320f7c07d13f6001c0f7446b80fa046401a80af089b03ac08e44098b72238a162c07d01da0b14234433d88162a7c3ce8392858b0b1403e811908120cf42f889570a0a2b8c00a881f0d12208c49b8ff8858b01f42f8857712ae046422682c508c716e434f42c5951e14142318015103e0b12231c5051d2e3a4c22fc40b10b111364aa8e8b082b005405744098b761a7219ec9fb120d0b163448813151e14c418a83eb1fea0e1c2df82738d7e0ea41de8791093e118a08cc07d006a046423582730b761bf2139c5f112ae28f415c89fb148a26fc34b411980fa00d413985f112ae0464076902e82330b1401a807d0be2255c139846b0c8e001415c869721021cec19e8119092e0d041c48a11077a143a19ec8810786121424b8ea9002a0a64426866f02050b1601a85f10aee03fa139c46b00fa00d413985f121fa255c51d82798286249c14984850cfa174c1c4427393f603fa106c8f9203106fe02e908a822713f422f811280fb01f43d08030832b00544cb8ca480fb00c403e8195002a003c02f81bf0222002435185bb195906fe02f800f21161cb20cac0350062017c0df84a903de17c44ab87ab0062017c1068a2d0ea61ee43eb8195023e2772106c0350062017c22385f112ae1d4c3dc87d70ad107be2f889570ea61ee43eb81ef0cbd06fe018807d0be2255c3a987d70f72017c2f88469023e171208ccfd7205e342415c81f1109a3aa207fc5b9200101f601a811d0062024c03e8013001e03fc0b98789212103fe03e80350062003c009801501fd01f601a811d037e01f428281190d12207c40985b9062a08341af85bb20b9083660485bb20c50466018861b02fe1d4c242849f0f7222041ec85f10b76255c162407d951e00d408e81bf0a0a01f4344881f102616e418a811920b101f603e80310ea61ee43eb85f100be15dc4ab81ef823e16e480c41bf80fa00d40f781bf042616ec2df903e83df191c10985b90be2112481b41bf842616ec58d903e832b16e47f540ff9a7e4234653407d806201f40098015001e34ec8468ca281630f0c097407d8062007c01a811d00fa11ac28285f1067a) (ReplayFast.packedGroup 6 0x10921b7cf3712ea37aa017c2bf1eda33647a18dfd04021fec12284b90f7202840d6802f15910d5e2df836f057e0eac1b88c8d06ae33321b8c2bf00160fb41b88df087db12e40d643ab9e6e331c1b8c503042d0dbe6b08d271ab60d5e281829b897219e20b1c5b30b5e130c0c686bf06ae058c1358494842f002c4b341df80be422c34189e70a96077c5e18bbf1ec6333c6b1840b0d8e259c55388070a6e0fb42ae83ab05f5077e2a581df0f4204744658f6d1ac21e0473541df88163db46b08e6b0f022272091c08302a617cc03380830246426c66781df1be6105c10b8f39048a1b9c48542178356009412185551215077e033909b1eee17cc12d89e71e7239b40958403083a02dc071843f048616fc267878b0a921f4445c828f1db20bd40c3412b803e279c033909b042e1002091c0831316048c033909b0256135414d834703be08ee11d8554864717cc033836306de098c5e6429b80ce426c09584d5071a20940efc29b0fe216dc6688df503be3592179c62b02821d1c333828e853737e479f8d6919aa077e12281ba825717cc20b8df50b6e133c6fc41239316274c2f9806713ce007c1b884010806107405b842901c610fc14d849f025611d409181df05e613bc4ce429b84860dc400f89e713a617cc033862b02821d143a3848509e6099c1b6832308a600fc259812b02460acc179828d0f461a0414d44018be6019c1bf86051356164c2ba847486e3279c4e985f300ce066c19582170806107421480e3087e18b41618909093e12cc1b88744842f17cc5f2821707ea038a15fc40b082e37c20a6c5f3013f170c15f4083810617c404f879d029a047431f8f751e723d8c336805f1be61004473466da1361bbc227463f8c7e017c02c8987132a1294336463fa13618fc7b5840b0a0a0c54465880f116243344f3846d119e37ea31fc4a50c7e19b64af8df113aa3cda31fd09b13ce152c0bf844f1e6d053604f85f1061205347ba8f391ec6061c15c840b098237cc49a84f30d0d053618480630be218fc7b5832d030e335c2608dfb09e60534882463f861217c40c384c109e622ec42c840b0c7d061e03189e70336061c195866c8f3b020c04f88611ec60094205800900be01646f98d630f3a002c03d8cce8f3b2a9c3ce86ca90c3027c430811d1686017c02c898712ba12944cacf6b02e622c24aec11d130e257444bc8971ac1261e4c384a5075a257c6f849778816232a485c1bb1ac521f61d68807081637c204fc5f1006a019c4c58f411e72426c252862b0f1a027c344469b848608ac4d8454d8852242a041c0830a9a161c34d8025003e21f234dc5870c3e002402f897711761a6a2c3cf771eea161c7b149879bf6137c7b5454d810604ec033898b21361534086815f068e08ec04f82c484770fec53a823b04ce153c2b6454d930e007c2a68a1d1f123d046fd8f7b0a0e0bf43448245082e212443d860f0bea1b5a4c5c0250219261e2f980670aaa26147bb8f751ac639b438982fd20ea20cc3a584f310f21c3c13386d51ede0fac2ff8794930b15e47c48e750f0235aa4bfc50705fa248a041c083023a018c3d08009004a21f42a6cf771eea153479c487d90fa25de7c48f6b1bf6102c4bac993119f1214374487d894a1a6c4108f6d0f523cda041c083021a21f476c8ee1004a2934768487d821a00941c688030f4220942e988b1013e3ddc0e48f38904b1e841fd8a7504ce08bc634409f916212945268cc710aa356a041c083023a218404f8f771eea3ce47b181c9081637cc4f3882505c921860318b428d37233c6f8409f813e3e247b5840b12f9027e344880110421e9c43e4083813e020c76c454d839237ca041cf751eee17cc033854d1e72072415c833f1be621844f3869b0105153601285551ac61a244248f6f1006333c7ba8f770e2617cc13785c312e225d415f896f045637cc201854d0f8125c687c85c30d8a19424b7cbe506fe147c229409f8be6019c34481ad0ea618ac4a8849f094a3dec77085b710063e144b7809f1e8125be4018cd70be6212c15989091bf61b9c20b8245037635aa04fccd70be600942e18555057e1b146b58dfb08ea031c20b818b013d258e01b897692bb102c3ed495581f21f220e4c8e703920a0a493c9870145247625287a89217007c0cd8a5b12111dde3a6877687a70ef41e94907920e334c0b98622920f39c4311800d015d06de1f581b691f741d473848eb801a39c2472c4bf2191238e2058e671992234e00688ca919f21bc6fe48b1956e335a453d0f31ed1228e01091328377002c0dd489d8f42047244bc0111cd522462db80b11ed121b64368cd88ff7437c4a887fb10161e7a447c64721f122261f780110ff1220e553879d0ff121f63d08df090db003473b486980c214cc86d48558016254a427c00b14391e0617e87808d8b168c1df86c50e09075e16581d6906f129404148199e9e16dc7a5480380ca0cb23f8c5b71e7510963228417048a0e4c21287fb0e22234a3f7c0ef0a4622ba3f4c91d0f911f7e7bd85b71f091ef62df83c3063202c449886c1110d0d2e35f834a8f7735942db8d688f53105c12288d88507105c14147a7882e15623d2c4a50f091e6627988ae8f13004444847858022254a3c0c50720e91de6283881e8eef3de43bac5b71efd1dce4288f3a80af015c1ff88188edf140c3ef4769801e)))) (q (q (ReplayFast.packedGroup 6 0x17cc033868910921f2c12182a113622f34552830a820f148c3ae8add223e10ec2bd84f681b700bc06d81071e8e3db47b587a10d1a0472083c1071e960404576410780be04043ef85f3089d04060768497115e268425a850b0a2e12b41c040db81b63d1c0a68f3281b700bc06d8f6d1eca3cdc7358101023a0bf42db8f6901da279c45783db1ac10406451802e81b705347a18f3b01b63b4417e80ed13ce356c73285b720ea1e6479f40db81de057a037c8d90486011613785c30be6019c635861515d500be0178f4d005e01147b38f71120e01ba022c5f300de001c0178f711ce2188c022851107f6359c56787810d123e0c34580351f0231c479e4045805e01bc3118e710be63dc41c18d67008a096c79e80350f023e0a022c06f005e3dc47c08a4d008a045479e406f805e036c7b38f7101f237dc206806f00c60402037cf671bee103403781019dba141442c8f811812041a037cf671e9a2d0c79e81011f0201bc4ab81079ece10344ba8f8280df10342f88f831ef201bc2db849f02c63dfa080c24b103a20047c185f1067d03e602f909081b700bc0af80671ee23d3484d80db1dba262c79e8035068e3e0c11d82fd0a0e23ec6b340db805e019c84d8cd30be63dc41c688251ace002c344868b1f023de42678774805f00bc07c8f4902023d1c2058e670c52238c49d831500563d444058813210641bc0838ded09be0e4c00883a9071212144c98f5301b617c46388f32820f001c3138f330d120e4c00883a91aba263c4c680dd020e07b429d843e82033d242f98005000e399c314812b1bda144420b83eb07f60fd46ae84c9002205bc5118aa70e961c9c1d4870f071201d424280c702021cc4664412b870604ac01a81151e6504ae7338d5d002218a47a585f31ea6141c2db889b103e3d3c3228f5081f300bc7a4802f01f204ac7a381ab1bda17c413c8ad50816129449d871d023a13cc260427982563d1c2f8882118e23d420d5c05f01f204ac7a3840b04f2141444e412b806a262c79940f99e9204ac07c81ab1ea63ccc7a3850308160a6c02f89751bd90a6e20582791bda2ecc40585bf097109e684d8cc913ce085c6ae412b81f204aa12acf6d1efa1e1c6b641ab81f204ac7a98f470c4e06ac2818ded04861c745cc849f031622d2095cf531ea221bc7a340f98be603e4267881881f303e47a884a50be6019c84d878d04aa141c84b88bb080604ac2e9895284ab336442a8d6c81f3262c7a880670be6150442f8ed3094a0e347a98837056603e479987a91bd903e62a6812a8177019c25285f30c7500de4078919132500be0178037017617c407c8f6312ae17c47ba82551e720ae40ca869684ab17c47b785b70b8644847b940f981f202ea0c7c46b0c8e129a07cc44d01f2048e2058505062a202c4079083219a11b42428b07071103e62f88f6512ae17c47b585b71ed243f42e182791e6d02ee05d8f6f1eee1c5c7b1861f0b0e0bf41c885b721523dcc09186bf03e502ee1c680bb11e23d947be8a4f1cde187c18a88cb05fa03e205dc44d0176063c26785b71ed239cc20588cb02e626020c7c5b30b5e02ec12a818f0b6e3da4143c40b05a9063e7b68173031d09562d985af0c3e02ec05886bf025e0ea40c782fd03e64204330839508da127c24286ab05860a9a0f9c5b30b5e1f5c43c82910ac61b620c7cf6d1cee336420588d2817703ac08e89b301760bf44918f6b1cea102c18a88cb01f3264c40780f906f502ee7c4845f1ed900de01785f3006e255c01b85f30246063c28883fb006e07cc05d418f806e17cc0c7812283e717cc322889a831f00dc2f98383099e02ee05d88f11efa39bc3c08d64817702ec2db85691f0e1e046b440bb8b6e1c0a01bc1f304aa045428883fb0176358c6f986f900220f941d48963006e221a05dc1f304aa045428883fb07f217cc0038979006e01ec22980bb0a3a105c33d846b05ea1f7c00384a5031e18ac0a082f3051e39cc07e8688822b0e0c08a4255806a3cec4b18850822b17cc002800704a226c41bc8bcd0172090425d811513bd07ce0f98f750df21b347bb87170e260bf412a85111be60fec20b8d63144620cc43b88470daa17d430642558be6001c1c18d6303be00442278f3883e7011428883fb03e60c8c075821d868e086689c81f584820a841b3830a83e7011428883fb0be601ec003854b130a287444940bb9bf6174c50e404581d6011421489af04ce114c01bc6db077e00dc2748930808b001c2f9838303be03ac1b6800517ca0dfc30289ab0b2615d422e83d70176095463182cd024a0e9c02280370bc5077e2f98005000e09441bc80b9016e1b8209fc41708cd048e0fa84cf1ee5020e1df85bf0d8224c2017c123010630240ef82bf005e3ddc7b1813f00c6016408e89b31ac60bf483a8e6c827f37cc5a18f39048a16fc3c5880b05f20fac1c38f6f075216dc2128f72805f0afc1c68041005e018c08e89b303e604fc10c81730b7e22047b68f371be2121425c881b0f91086616581ab14c2087410c80f1150e0ab41438a46827f018c08e8059057e04fc17e8a87043206ac1ab413f9eda336410b8d6c805f0afc84d8009004a16fc14d802f023a26cc1b78745027e127c48884db1016191425c846685370afc2df802f06de04fc2818745093e058c14d846682c7058c267413f9be23d942db8f69027e) (ReplayFast.packedGroup 6 0x193c2f8805f089e11247af41a9808204f4014404180820b6c06b8f45008200a40d48f550be209e46f7807b03723cd213ccf57022205cc4a641b98632255c1f586c91ebd06a602080d7005200d403d8f348083010401485f10aee28a4051c3b300e2221c2748a04808300a406b8f5704b601046f780a31e6a00d47aa82c7220a3b54279894d0981028e06b8ccb1bde096c73480a31daa0b1c3448f55104606a4279827883531d7c4bd40a381a6090c0318309027606a47aa8411220a06b427989510146062c4a6816a8353149c13c404181ae3d147ab825b1cd22ee45db802900be17c40ff8f35006a3d540208ed5119605fc30d8407081e113c2438489035101062f88309027625340c3402981ae00a40f78e691e8a3d8402081b91daa0bf41538def00f63cd459b82b91ebe006425f80ed2192297427990751abd0a9e01480410537017c076908a837309bc020c0d7005207bc7b08f4504b6010479a81b905363b5417e890d0e9e3d7c07690b70c9a12fc47288b9031a1f9a14dc1ef01ae37bc07780fb1eaa441447684f3057223947af41b981ae00a40f78f4504b63d843d08ed505fa0a6c7aa85090d121d3c43d90b70d3e1b5c0dc88b8853700a406b81ef1eb216dc0808f5c820f23147ac40fb80c607bc0834041805207bc06b8ccb01f637bc12d8f611e8a010476a82fd0e9e42dc45c87e7092e192433f84f30a1209e47aa4041805207bc06b8ccb01f637bc12d8f611e8a03bc031829b1eaa010488284110ea613cc3eb88af055a0b7414782f50d9e0d540b48a4b1abe060c0c083f2853707bc291827881f7008412880d7005207bc6658f451cd23d844518ed505fa05347aa8509011a27c420187290eaa2012014caf3005100de17e85070d121d4c3a788230fae1ca401b87c881530f647b1403781f60522014c02901ae39a47a28f611eae3b54054829b1bde23047ae850705fa0a9c7aa83451766104401b8f5e854f14441fd82a681f703ec45c429b9daa3d5c14d805f21163d5c7348383054f357c4dc8270853705cc7aa40a981ae3d147348f611eae00a476a8ccb04b602a46f782c70f023d546af906b14ea154c13c40a981ae096c7a28e691ec23d5c0148ed50f02357c0578f550be602a2014c02904df018c1964029853600a43b8854a80530a6c01482a7132e09ba153c0290e5a0a6e01480d71eae096c06b8f610a0644143d08dee84771fac48d8a85086d00a606b802904d2152c11d825a80530a6c15382cb1e8e33246f680291e6608ec1228d5d0376100c15f42cb854e0a6c35b821d199a3cdc6f882cb0ee23582165c24511da06ec15c8403125a3daa161c02701d6043215fc02712de0ec4459421d804e0872014c5cf00521684210852f057e099c28a8381076212c416842bf85be12c422942a7932e0a6e06b8f550be6035c7b08f4519963d5c73487a11bde09e4279851f045e357c511829b0ea6433479a88d10ebe3d7c2678f5c845f29d4117843a8537035c6f7827909e617cc51190cd10ee11b43af84851eba03c42858f5f0876244c5f283eb1eb217fc3e0427984ce0dfc1f583fb0806357c3e0869b037509be7a48f53118637b2134cf551cd60b6c0068ccc84b739a40068cca84770fec501421d821614bc4b289e90a8e10e20dccf5f052606e43f341e7892e0da450040d7805e03b406b8777005d058e4758cd282bf1d54518412b86460872083c5f3020d035e01780d7025603b40af823b01f2193c2f881630c721d342b480110f75058e3a685f70402112487c87b90fbe239c2cd415f83ce3d940f3874d14e104ae06b802f0256058c0af826884770b8c40c415f88160f1c12d83c702be0474171840b0475057e031909b02be152a134c4e71031096e07784e7023a08ee87b808d0ad1058e23281630362399c0088d5d00b21d9484d416381da102c1e382e30476058c08e423b8476018c00482e3065a00942fb90f70b36072420c423b88ca08ec0d88765022108ee1e387a1023a102c2738163a1ee20443ef412b81ae04ac0b1823b11223d9211dd0f5199904ae06b802f047604ac7b68f471ed637c40e48f37004a03b40048059112d04ae017838d00ce17cc083806701da04ac84d854a847700bc02f881682630e24074c459222d035e01780d70c9e17c422480a5005e046c0f3864f1ed63d1c0748df10ea621f43dc874f093e03b4473872713fe268423f8f370a323da42428e6b004a0d3c096862081d300bc0f38f6b03ce17c408d811d00be03b484d89e71ac239ac0b7844f1e6e04c407482f5031605120f3c99915520cc20afc64d01de00b4248815f2192146c51a81ab87fa1dfa0afc4b707a61c3206bc0a501ad03a600f825114620c6c074845703ce16bc07140dba0ee09a44b340d7805e036c0d58f471eda035c6f8815f023a1d4c1f287d7075222e4505883882bf1934077844902be24f206bc02f01ae017c0768b5f11ca426c2398ab481af00bc7b28ae701de08ec2db8f6907c622bc4d080d7077a138211dc02104a218d42db8f69092e0a9a0d5c02f01b6193448b41638be600bc08ac64d0891036e01780db022a3d94076815f90fa127c4d08a70827f125c324855b096a0e2428585b50a2e0e042768ab8822b0e3401780670be6041c080813f02561f7c08a90f6825703b4033909b07f629d42aa8267004a15b4191854e822b)) (q (ReplayFast.packedGroup 6 0x38400d81571bd2392c3a780010d121c9c85b87ad1026170c0a78e3508162a7c553896707d60ea41c2848506dd055e070801b0b8606b44a887530fae1ebc14c814f009216e43ff828f056607ac1219039081a28343ab414f85321ffc14782b305ea07a456c81ed0456071a070c0e1026700540078a4281c304cc0708a728267006c09985c90492186403382b30ea604743eb883d029e055c4e190fd1d71055e3eb883d09be43f4757413382ae03842e185f1055103862e182990ea61f5c3d785f10ffe0a3c15982f503d203840f680070266071a154c5bb1386448475c41578036170c16082f50ea61f5c3d78689100217c40ab85bb0551055e0ab88ff04560acc113800701c10b063a987d70d12200414790bb0532170c154c5f118e243f476387a71d9503860f582c1153204e42c984e5133d010620b81ba80370aa4020801b01c21adc187419380b20922020c0e10d6e096c07086b700823d5c7a282a900c61d4c3eb80290bda094c11482f5051e0d6c3f3404181c21adc0208def05f23d5415480631ec2096c28188c312ce1d4c0c98368861f018c12480288553009435b80e105f23d540208f611daa14247a282fd1cd200a483a82a904910be607086b7004a019c0aa802880eb13cc000876b035a254406381bb013a0f240c5807502da0592117c5eb0dcd064e43c84030bda094c18781930451038635b865f0d6e190c03d822f01c21adc02085b920363a7c2dc8d01001e199408e80ef0e9a1c82127c5030d12208c4098733226108be03d822e849317b412989830c3206d42fe8228845f08bc07086b700823a9c2dd85b91d3609240078d00849309243a988791d3a1a2440988230a062f84898896707a2132c201853d061e123c38887610da61b6444283110e0d092674e88c31d4108fe17c9020845f0f7c07086b70b7240048058299002a1d4c46187ff0fae405415983132131038602086b7011603820aac253036a18644c185fd0541022e2f9805b07f629d40aa817115ba0f545638457011505562f9805b07f629d40f18adf0aaa08fc0b8856d0ae205541178253054108fe2f9805b07f629d40f18adf0aaa05c42b68571047d038603d86b70f8e1adc1e385b91272019c2dc83df0d6e1c842678d01018e03840da822b074e1442070c6b72032170c02090150e260094022824f04923a7c2ed844101c20a6445e43df8d6e010416a43db80920acc17e8a1a87a700540078ca4874f0fac3e042dd8536334a020c0410d6e17c416e888f1fa50b762dd8f44808301041d389fb13fa00a20b1c29b02c5078e0038ad707f6078c1f34041874e0102154c0591abd010635b8041027a3d5a020c6b700823d5473480290b92094c46a80d305ba3d7476a848b0a0a18743a08ccb0552357a020c6b7005201042e4825311aa1d4c15082dd0de10ec63a590df220a1044279892687570a6c73843a78d6e170c2f887cc872b122c30e4391848606ea1c1c7931c450dee2dc876286e3139c7f5436f8532444203fc07f00410db62dd85b920bd0da606b8f5a86bb004c00a8d3e86b7192487c43478b7240d207ac0f501ad0d1614d8f7883ff0a6c7b3402183fe0082191c015001e32a20a3c013028d0c6e2dd8a1e84a316ec2dc89791fd9077e205878682bf172446a4157853220b447f40ff81fe3d52087c51d10d10086010810f04a20d7405484690042043c128835d01520f641b5410f865e0084017810f004211a2087c62702ae057c010832f03be00bc08785c305fa0cbc41382b305221f4c43a831b11561bec34f88a486370cbc1a28a5282bf077c1b44157865e008401780210599053614d8f70804300844fd810e813f0a6c7c140218646008432f802106460cbc08782d5013e140c1ad8ea10646043c01082d5013e140c0a6815706b60bf4281832f0c4e0d1c752887910221cf4201815e82af140c08e815700d5027e19180210b7224e404f4021864605341b680210636111c1978627015e00541b88e9286370cbc7fb8fe1081624ec3138ffc80430db4191836f06360bf41a78251065e008431383711d9212944b689c886e321bc515431b86da0dbc191814d06360cbc756897f0c4e3ac218dc507065e0b1c3eb86270cc211bc252831b20790dbe0a6836d0646043c179850505be0d6e003829906b60bd41ab436d829a0da6226810e82af001c14c835b05ea055c14788db14621f5c2428403215210cc1c5435b853200541288229044216bc115882706b60acc0f688ff0f9e071a191c32f06450d5e14788db0fae12148548a1286ab01ec0d8434f802a15ba0efc1df021d0d1e4948ea511de3a820efc38303bd02a60548f48805f00bc7ab4345904e0acc14c828d0b721f5c805904b205242a41c843318566053a191c02f00510c6e2dc90371fb225fc80042f38b7240e216fc5b91d890b562dc901a85a32a4c40f8fde859b16e482542cb890a104a163c299117100a60148f5a857f168c36082ad877e1c12030c0610b2a10a4551429b8c0600a213cc00d220906e642387ca8353140c4b383df10e1010612d885d00361552014c04103de035c14d8def04f23d1401481a91e6a00d47aa85f103710a6e020829b04f10a9e07688e484f3035c02081ef04b63d14014864f03523cd401a8f5504f237bc47682b91ebe12fc2df83e084f301040f780d7005206a479a825b1e8a) (q (ReplayFast.packedGroup 6 0x288404e40398566002c0008767018e06ec34881d50316258401c410d803204320c9c159114e038487b415f881a140483b868912ce1574266881309ea2b2c1ce4159866a022e04581590c9207bc019802882b3022c0f7810681370bf4222855701362032045c00301ae022c2f58159006a148479d855b10a1056606b808b0bd604fc84980030ee61f7c0ac808b11a2035c117815e82e314441a083f508a60d440b0c42706fd057e2b488330f75056606b808b0bd626a432488188117022c7b280d70b6e3da40aac6490065022e0aa80d7000610d406b87ab01161f7c3b9808b01ae17b410082b90f721f5c32d811f051a43dc2b482fd00c625120aacf470116206207aca7f01ad022e24b86e880f717c4385406f8f56035a022c0d70051006e2dc85bb1d81000e022800302b2006c6f6806f06aa3d1c20687f907d6280440c406f800601147a48025003601140018ded01ae01bc0458f47023a103428288590d2a3d42001c07b01ea000c2fb40f5804a01ec022800302be37cc0018045191a006c0ac80d70326349c07a8abd1bfa1f5c0aa415f808a000c0ac8df10036035c045811d0a0a207c34a8dfa82b30094022801b00de035a001c07b00050386206897480070114001815f0035000e001804503ae0384077801b01ae17240ac82530bda018c19581b5045209041828bc7136a0d642be90930b2d000e0b0811d03ae152c00d804501ae094c2e487530d121f5c409817105fa055414880030566159c0da869303c905c66b68f6d012e3df20b0c0e10036011406b838d0bd605841fd83f715ae05c456383d482c303840eb801b008a035c033816104a6159c0fa81b483af038407ac01b008a03d2078c40d01e10386070801b008a057e06b8025032505061af87de81c3152c07040f1894a233c0a040e1808a038407881d71ac6006c022874b0512057a0ebc01b081a01143a58289078e25f412a40f180360384022874b051203c46b1815f812e3dba078c0e10036011406b83c71582137c08e40e1808a03c40708f6d1ac2333455e87d7004a055600d804501ae022c30c811d0566222a070c0450036035c3a987d70b92019c1298567036a0a8412082f504f60382078c01b008a035c0af80f11ec635847358f6901ae1e241af8f6a81e3011400d80d70ea61f5c0784133853a0e52078c5c900ce094c2b381b50542090417a84bb01c316141484097881a1e1a037c0670491011603d8133008a01bc4fb408b80c60922037c01b012e01bc070808b0036025c037804501e2057c234840d0b7225f47f840f18036025c206806f008a03c4553814f875204ba04bc06f008a038404b87ef088d025e03780450036025c0a78155124a111a0aac09700360114037814f088e11a400d804501c201942f585b90af23fba0a7c1d701e311a42dc8feb1fde12941d64097808a16e41288fd880df09b4022c5b900de01140a780e10036025c077871b1b9e0a6417181eb1c7d025e0378045029e038400d809701e2018c16040f18b7238dc71f8e4510de075c721409780de053c02285b902be006c0528e3e80df01140a780e100de16e43f78e2e80df01140a785b9012e38bc07080630b72006c71b806f1c7e00940aa406f8be603c430185f30b72390c7228971094a25bc201806e81b7103406d408b81de112a022c14f008a0384077874c808b006c2a182a9029e006c07080630582025c2dc90290b720e340458d13208a01146d342a98036150c00d80e1029e025c03182a90583009412442a980c616e415482c103ae16e40d69083206e1e9c81942c1871a17cc04580f10be616e4344868b20b236d4022c41707220112154c0631a1617cc07885f30d121a2c68d414f890216ec00d814f0a860d1a14bc40d12f9058629180fb04ce056427b414f8b7604f42dc88730f5e1f5c2e18025029e3b0209ec5bb052d038607081b101c204f408e85f302c20aa41ad8ef885530584070813d0036047403385f301e215e477f416181c22b9409ec0e1003604f40b082a91c260b0470a86a30e3609240528e18858325dc2828e19103e17b40788e1c8553058400d80e10202019c2f98e1501e215e470e416181c213c209ec0e100360aa416082d10e361a8c124868902c2204c7ed829502790b46344881305a20a5404b84df1fd10b461c68fd705f231642f6815f016a0b4217ccfd70d1220042ac8fdf12b219540eb42c185520b04070801b05f216ec187413d827a3fda187c68910263f747f982950f563fea17cc01b0b7602947ee42c181c213ac00d80e10d120b0417c830f06261a54409801b1fb60a544ac8ff686271a24400882306263f7c49b8e968627092c44c8e8c861f1a2440983e91fb90be64bb83168583204c4008cef19e2092c18a829519f233d41af8cfa85530aa4070801b020217cc07885b91fc602ec7f742a981c209b2073c0e70b1a29e20b0c16107c90a5e2dc8d1883d71d3c85b85ed04a6431c114415b899e3c920abc5b91d810386012813302ae29cc070815b0b92092430c806707b5056e0ab895b0b86038417e87530fae0a44159815703d6090c0ad4295881a23f20adc01b0ea61f5c45c8297052a06b44a88689109216e475f84170c1e184c050871502b5055e0ab80e083d3142453141578e9e000485b87ad058e170c0a7804881c303842c580e105be055c198861882af) (ReplayFast.packedGroup 6 0x321a26ccdb502123c92156c4db07023104156448389061364654443b880610ec1c98593096d13863fa821f1a79010602083b689bb240409c44db8b460ef444340a3884614bc05144d98906004464144cd8a0644c487783ca83c701c450181e314a1132676685b71d8913063d08c8b109e375225bc3a9110d12d6008800b195512ce2db8da6896300440058cac894f16dc6c944958b6e3552249cd9f02123aaa248c5b720450396072849887830e2c1c483c108a5044e10581130a7d123e6a885d91aa5123674d80111b1d1226076909a890f16dc6424483801a002c6a044818f123f8a23fca1d1fbd11e66cb8dab0bb236f223bc35f20ad11d6723835f1c9911ce794835f1e5911ae22e8ea288cf16dc748445f8b6e3aaa22ec5b71d3d115e28490748883140c3af44398b6e36c221bc5b71a8510ce79787a11c9d109672487a11e55107627c891a88333f547e68fcf045e3f2a139c5bf04e604ba207c3ef0d8d101e3d08e3e880335543d08d3086df1e841b74061834a0182118c4f904610ff6149826487ef34d42ec8d2e87e7114c1f6c4990db50fa679887a11ca1063625f8649031a120a1f2c9cf13c22f921f1c06310810d1e1a38fd487c308e429f43df80c6093411243db8c5a0abc0d180e28603018c11b8301116d092602f862d0449038e02f83d7087e115c07142258452092411243d584660aba111c24d0bda0c2c157823304450f361af904c87930b6c67743a7847a07320cdc8e9023104860cd801f02410e6623c868a857f0afc7124395a0460e462db901887070e0c3c3438f8b6e402a1c2c5b71fc5043e2c9810e86fb17bc45f436f9c86176471b436da05a16dc814418f91d2218c28e818e86d33c942ec8f1886bb16dc721435b9c5a176471943599bce17646ef4355849a18da13dc27b20010d1e18d81eb83d63f3a198cf0b065716dc783431b90a61dec45c43178ce63f720e5c233040a072a0b5c1a102d50c4e6da81c91b6d0c462c9842912dd00fe01f8224861f102c1e6839285f3004c05742d1a04e408471586c91fa90b163d0827e85871b9c698403b80160d0c01d895285832b3411c82050ad50afe2db8e26855312944324137841604da148c7e110fd09ee2db900484ab3f4c7fc891d04a909a62ec8d230f8237020b5c0670a3e0c140b5425b9b2e1f046824041a07640146878da3048a010212ac5b71fe5094612685ed00c6269c114824984660c14157422f80160bda0fac8630c6d07ae2db8fd283cb16fc15f418781d6061a0f1c1ef1451035618880d4831b19140c6413d827a276a0f0c35d112d02a60f780a883ab1204233416386da43da02bc59d00ad050618d87de820f07840f140938e323a3a045c0211e710076049801c80ff01fc001403d892612d2010c021000500a6014803d1be607bc6f780d70bda022c32489a8807b00a4083803d1bde035c547808a820f000c0148deb053637dc0458163020e05020b1c0291bfa0a6c57c8df101ea37ba0a0cdf1124a37ec5268dec820f00a4045803d1bde00a46fe8dc30a0637d408f8c8d0bee1fd443882f7104612946939131028237ea01ec03d0052022c14d87b31bed022e0148466807b00a46fe838d05362be407a8df08053022c00e803d1eae053421180a8803b00f4001802905363cf479a85c7020e00742cd41079e6a0a6c79e84230dfa3cda014c03d020e058c0ea8a8f0051075673480291ec207547aa8f450bda02d47af88d11066357c59183fb142d0756127811f04b5058e0f28163006a0a6c0ea8f6682c7079401e829b1ce2027c0f582db02c507ae7a681eb0be60e6457d878105863b720f5c6fd1ecd07962f6810714d2108c0f285ed020e00f405a8f6b1e8e09a431e844e83cb1bf416d80f510d9041e01e8af3020d075e12f83090d41075616d81630df904b63fa88230ebd047e2818a3681eb140c56d8a02813b0a6c7bf403d8116000c06b803d013a2a3c79c8f491eee035c07a8f6304021ee43eb85ed0caa3dd415c811f0136018c76c40f580ce035c4928f75057217ac425908101ea0ea41c9840315ae358c23b875321360b1207ad06b1cda20cc6b1409d800603d401e81d5025a035c2f480b50139075607a803d000604b47a1881d1e82103479d8e651112264c6ad8141890a08ea096c00301ea00f40968f411e6e129406b85eb00061e346ad837d143904b606b89251e6d03d601e814101ea04b4078840d12ea3e220a0c141007a03d632380f483770acc26e419386020e6a0acc661210213641cb4141807a04b40a08f471ea2035c117893f1ab9050606b85ed007a04b40a08f6d1ed6129415c848d023a018c0264141949a3e244218a4d01ae17b40338d6b02b2100c1bf84f31cea20cc008878109ba05044384159949a35ac06b85ed00ce39d441980110f02137440381419dc200ec4018cd6825b195406b407d89e6141403e86b0807b022c19a8003007a1dca04ec0f11e8100f601e80d7013a03c40a0409d807a00d4453404d867e253a01ec19301ae08bc026403b893e0acc00087670e96437c0638039071e00ec01e40998b26109c4b7404d80061dcc04580d71032064c0ac80670bda02644ed831911020fd42648019009a274204cc09d0b6e02646b2409d9ad2026600580c7157a21543a580010f72212c24f90df0ece0acc01c838f013200ee01d81d5025a))))) (q (q (q (ReplayFast.packedGroup 6 0x74c56681d10f8619645fa85d103da26ec2d782ab04862f74193839b018a03740478d0f07fe00341568593096e1ec2056c02d007201041b686730472074c0e887c30f8a2fd4155839b0b6e279c81c88c111bd010601c80e90082035402c823903a607443e187c517ea0a4c4dd82ab17ba0c9c1cd808f015a029c1f580090216409418d896881ab0354074c041007200b429c80590472074c074845b05660ae408d865910d62fd42e88acd0b5e0aac0f68bdd064e0c741cd808f1376029c1f58243001207643dc90a90ac225ac1ff81e5055a221c2ee8a828237016411c81d10f861f145fa829320aa0aac193839b011e0d8427b40e980b208e47f38acd03a21f0c3e28bf50ba207b44dd8ffb05563fcc1218503064e102c0ec808f0f720fac5074041805a00e402080e90916016411c81d303a21f0c5fa89bb05562f74193839b014e023c52e83eb1052265c2db894681d308e40e981d10f862fd4155839b132e0e3a06ac0390472074c0e887c317ea0aac0f5839a808300e402c8239005a2b340e887c30f8a19645fa85d103da26ec2d782ab04860c9c0ec808f0f7216dc1ff90810cc20ab42c9888707520e4c20590450882416a01cc0390082368c06a81e3200903567ee802d205a176481f8c0920821e0413f80631fba1e8419683b70076343a020c0390082078c13d4041805a00e418b836d0b6e0a742458d9f092609fc3d08137076e00ec6854039805a00e402080e9002203540f1901681ab03a406a81e3201e04dc682822f0dc64094604839481d3078c6cb40d583c63f4a020c02d0072010406a80110d120294371853501d202bc08d8e410f423c8a08dc0110dc6029417b8433068e1e8423a40e98022411c1e68e3907de415414584f681ab0e3423c8dab181236fc0708d3301aa02bc3d08d5681ab047c27240419fce36247f68011143a029417b8ff91fe60d7c7fd4039805a00e42db80d50082078c2db80e9026e340409686e30a060e54604901a81d32bcc80540d583c63f3a01cc5b700720a74016804101d2029437187ff0d121d3c37582b7056a208c42b85350e4e0bd408d848b0f0a186c0d98441020a128406a81790cd20bfc12386ba823741141818e3681d316dc6d3848b0bb2186c6da8401181203846db40418022003464284db04ea0c6201cc02d007216dc2408d84807316dc7f7802d0b6e36147f18011091630240d985031fe100b60e9819502be00e46d18011005a010413f86e30cfa03a460482fd208103a683a84f3054d01060af80391b46004401680ef00c600240cc81ef0dc619f432690e3003e010201cc15f005a07bc14e85b70072193c08d827f04f60ce40748d9e807316dc016829d02be40e419c8d9f0072225413f40398b6e057c01680390dc640da01cc5b702be066468581ef04f600b432690e30f4212fc7178a5700720d0a074c689021220042428389071603a4508415f82be074c0cac86b17ea0aac18e817d0735057e0ca815f005a07bc21a83b108e60d743718c0920450d76052834706b910d60ca815f005a07bc1d88473086a409478582fd08ad10d605286890dc61d3c4098729086a11dc1f7905f05fa07a223bc3d109e60a2c1539066886b3ca421a8f2c88e707bc6cb86e3014a36f421a8db887630664272436187d60c6a0ccc53f041618041e18237033201421aec6e308ed0d1e1f785f1014a1a2437180011002204c239876b0f3e1e5429d8474832b16dc016815f03de065419c835d18120d1a1aec0a50dc630243d59058867300440068c8500320c6429f820b078603b407c8520832b16dc14e8339032a07bc80d88951e0d0ce62db829d032a0294375835d0bda424c19c435da0b60bf47904195802200346db8d55190a2abc18d415f80c603bc01681ef03a60024110815f032a365c80b801107de1b8c3a58395051220c4153419583de074c03180ef001208840af802d053a06541ae85b7202a1bac17a801f1c4a09141d8435d8022129a0cac1ef03a6018c07780090442057c01685ed212606541a3c6e307290886031823910d62fd43e1822105562f74053819282bf018c0778009023600b4232834706c20d7424380a50dc63194633815f003e391a243c0a520c90d861a3806301de00b42f6909306ba002437186890a6a007c726435d80c60cb42724347868e065405286890b6e14d42034347805a0a742f69093032a0ce647986eb0e9606b417a828921060c0c3cf835c832b018c196800d0022121a016c02d00b208e40f781d3159a07443e187c517ea17440f6829313760aac1218bdd07360c9c05380dd011e0ce41f581d90f7241bc18b8195068e3bd20cac1ad032a003467a402d83de146c7e98d8900223f7401680a51fe500b628d8fdd1b123fb41f7801106c2046c0168efd090a05bc084800105261dac3df43619fda0fbc0088ffb05163bf407785ed1fda0fbc0f78fd300c600242d6822b0f42386c29a873f06c20cb467b453b84561f0c4b9402d8c9e03b4016451b83de1abc18b85b701da146c67981110a6f0f0c105853f06320064290c085009d146e07c8e170fea14d228cc8331b0914560d583fb01cd142e0f283b3110d13de3d08f1c88ef11dc82e43cd879a414a0f5c99703d513c629f8319003203b458644ef8b6e3a8a276ce910b6e3a5220ccced083235fa275c00d00223202272c00d0022) (ReplayFast.packedGroup 6 0x1060168041014f082c300831911020f0c33b85250bcd01066c0803d1b0600b430b8a39015e353c0538d8d00820aec18480f1046e046469540a781c21e84695403d902a00b601680c90079024e02c80ac80ef1744749403d807a00b456683af0ba224bc059403d83c600b6016803d08d6289c03b846500b208e401681d30cb221ac5fa85d1159a16bc15581ed17ba0c9c18e808f13760e6c12180ab01ba07643ac83ff129e0ab421685930272131409282b308b613b203bc059047200b40e987c510d62fd45668293055607b45ee8327063a023c4dd839b07d6090c05381d9210e1ee43db90a9216e01dc14784c905fa1ad203bce8d1d32214c049403d805a00f474f802d09de00f603b803c80f3080c4d88ad917fa23740e840778be6019c01680771d2a01e475c83991d9604dc6a385a9046608dc11585a707d617cc65687c11ba6049c1ed83e50892082417681ce80f3019c6a384890b4e16a411583eb195a1f040a88dd280ef16a411982370456169c1f5802d019611942db8e91026e2df45bc8d430be6019c65584b50f82373c3d083db1cbe0b3c3a986890e96212c315870f056e1284251807700f20344067817702ea0dca028c5a9046608dc2d383f9021e01440cd40e98a2632ba065c5a707f2019c2f9802d019616dc75a8e91074203ec762859301d2145c75f837f0a66373c0e48ec30da2115207dc3f50cea0f02065c5a90456169c1f5802d0b6e32ac6a187c1019500f60cc803d005a351c2588ea31d5e03ec3a582891d82025c17b82570992398460484c081f700f40168ec1007a00b475c8d4709623a8c75783ef01da03e43658dd280a304d4028403d833200f2065c6d101f2373a01ec02d007a1174016845f005a10dc2db802d1956002c0528ebe807b00f401680cb1d3634f4652800b043e208c4098e8b0dc63a941af87391d4d032e016845f005a16dc6558d430016087c05785351cbe1e84255403d805a00f42db8eab1a863afc74f84b5014900f601685ed08ce16dc6a18eb5096a424c3718ec2805b00b42f98659007a00b4064c42303960f94059c1ef0a160bc2030c575150100f6030802d0b4e16a41fc83eb04561f540648d97007a046c5458f0a807b01840648fd31b2e00f481280b30f023c2a059c0610192365c0088fd3202e00b42d4822b0b4e0fac0e5803d08ca02cc1f2815f1c4e096c37187bd0921032601685a90b4e0fe43ea822b07d6018401e848b01921abc14e80fb0196046c19840cb891600b42d4822b0b4e0fac357829d01f60cac01681cb08ca02cc1f2815f0b4e0fac2d4822b0d5e00442db82bf0f821b8c68087bd0729032603084a6810742040dd4061805a00f423285a70b520fe41f5822b010604a45458161149a032479681370b7e33043e080611bc9032601685f308ca169c1f585a904562a2c0b08a4d00220fe43ea84db0396019c08d80b313c2057c085868900020d0c400862b0ed60adc15a843b0946128403c821112de06bc0bd817901960324620873506e5042e0e585a70b520fe43ea811b016627840af8e4d0b7e042a0b0c5a90b4e0fe43ea822b07d611940e58fed1dfa046c0598ffb13c2057c70d82550f821ef467b4129805a00f42328d8908f230242df81371b7e139408580371aad042e2d385a9010e0fe403380b30215020e01685a90456169c1f583f9007a1194245812900222a2c0b0829d149a16dc04184d90b7e04dc65f87c11bc20186093801f00c20ab2041c5a90b4e0fe43ea846509b6072c08d80b313c2057c34481b31002020a085c0eb0215058601685a707d616a41158a8b07f21f540e584650b6e3bec08d80b313c2057c33887c1026e33ca0afc5a9046e169c2f98311049204b6229820918820efc2f34129805a169c2d4808707f2119403390eb149a16dc6da8c090b7e36dc460849501d604a4085c19f055903ee3ca87831291020e279843b06fd014610383c500a100f6041803d201e36ac7f3802d0b4e16a41fc83eb04561f545458f1d02364154059904d01f6414c0e484f71c7103ee2d4822b0b4e0fac1fc85f30d0616fc3de8277055a1f041888e38816708540948650807b00b41d085f3022a042c01e812d0166169c2d4815107d608ac5458f2f1e52379479681c91e1502ce2f9806701de148c56e875d016603ea096c15102e100f62f981151b7e36f42ea85a7007a0ae41a080d507ea114c1a88d5701d20dfc17e8db90a662cdc699410b805a36242ea85a70b520fac06a822b15163bf206cc0d90d31020e0968083005a169c2d483f907d608ac3ea84b31516046c1744083805a0e142d385a907d608ac2598011151616dc78c80830ca2042c10a82b9208a23b43d08e36810716a411585a707d60fe409480830f7a25bc2998d130f8238da094c5bf0b5208dc2d385f307be026410486c30252114a096c02d025a1abc2f9811507220ae43da87d71066129a096c02d074204b41d085f3022a17542d385a9007a0d041f583f501aa08ac229835101d20dfc299815f151616dc7908f271e4a07246f0415f887216dc18982c2825b00b42f981150b4e00f41a083f508a60d44074837f0a6619c42db8fef1fe214647f588470505046e29389bc821716dc82440e98a2e058206ac0ef0a46159423e40ad90d62fd419240419812362a01cc419023e3f52016c0ad008200e402c8239005a)) (q (ReplayFast.packedGroup 6 0x32c32c85f110d603244dd40cb869a175a064c5bf0c8a163c1a540c18ba200e201dc0390f8a00ea02bca39047a0e9c0e882051151014e29f820b0c0222041e18a65019d00ee0608057007600e411c853f005a21ac15286590b5e2b342e88bf50a72016411c81ab0d8a08144eb890f0bf62bdc044818307d60f8c1c0834d00a60b4435f8a8280a700b45fa886b054a275c11c8059159a06ac487808907c6090c27f80c900a6003456681ed0095030602b803b007200b443582a517ea18b44dd82f5052619642d785d10a7208e4063828f0fae42a433082c110560d2c27f9011019a3c32029ccff00a6341a02bc03900ae00b456681ed10d60a9414985d117ea14e402c82390a7e06ac10289d7121e17ec57b808902da09ac1f583e3048607643dc873b215208040658105090a0302065c00d153e3262064c74d092e03bc1c484610111015e01c802d17ea21ac152862d13760bd402b8293007608e427f86590b5e174429c80c7058220ac1a586851a3e345c0918cc2818f2b3429c8a01092e13e4060c7dd0711014e0d586450b7e1afc132823b0526121424c913112962a0a01dc039005a00ec060823910d6174456682a503da015c02940c1807600e40168ced001a08e44358bf50ba22b3415281ed00a603047e680af05823bd2060c0390472174456681ed02fa014e7e88e11189e2b2412280530f720314854855115ed00ee01c82390a7e00ea02bc20317ea08e42b58608807700b401c8bf510d60a945668205055e00ec2e880c1189e031c00685431c2a387c0d588cb00aa376c70e805705922702063ccfb1922038467840c1959a07b443582a50cb216bc2e88bf500b208e41608089018a037c49780c7001a03041d489f30bbd031e67a8cb7024633c201dc039005a174401d84e719e900ee3fa803a814303b40c6409b8bda28e4064830107bd025e51c80c8807300e404b9001012e00e4016869d1fb2028481485d9013640da050c7ed01f5025e06580970072364c0088103202a1d2c05790df1e0e09bc3d08d011c4a031c20882450141040e01c80cb1b2600447e7802d0caa1b8c80c40cb812e00e406581030022029434488011026042c057879f080e3c82085c0110d12204c400802d0caa1194057879f06de0da2081c5d9005a026c6da40cb805a361400880a5143a3fac32a8fee812f00e404b80cb005a205480540cb805a032c00886e3014a1a2440080fb2092195482240fb805a1924500849702622842065cda702aa139c6d8409780723f3c0168fe302aa0dc201dc813100200b432481e6807300b401c803b012e123437190070c8a195409785bf18121afc1de823106860e2c1598a83093103261d1823704a1025e01d8039005a025c05384eb019202bc07d83ef05ee1b8c34480cb10261e1c08190fd1812138c2088e28820708fc71540fb805a28e40e98d2d1aa20c0437182511b32365460488c31b350326275802d1472032407d83ef0d12204c08183d081f7017c07d41038f421ab2065c655151e409a064c4eb015e1e846a84097807600e4016809700220fbc06488150d12032c4098382819f19dc2f340cb8dc61a24808881318120f443d0872a819300b432a81550dc6404204bc8151b2100ee01c802d007a025c0648011019617640678103015a40f41ad8245082e00ec0258aa71a2207b41d488810c02006433b8914820717640168655151e0d6c821803b0f023444137827e819f00b451c8039007a025c06480cb0bb2017c06780ad0f4209fc3c0904301f7034401f40cf8caa2a3c067904281a308cc25d81cc819f1e0416240cb8022032c81580cf1c5a091420b86e3035a1e2c2df902e819f00b451c80cf181200fc817823309fd033e008802d20621e8413f82fd0dc61bac1fe902e819700b432a86e3205d03260168d9d0bb2369404dc655015900fe02f85f1007e08dc0cd4097807a00e4016809b002202941f7874b0dc60a2404b83d1079e157c2018405019227e417b80cb015a1092065c655151e0fa2064c02d147200443a787270dc602940648c49188e413c0978c09075209948288791052613d417d88e109a2040a064c5ed0caa16f471d805f074609640fa403f807e074204dc03d007200b404d85d9015602cc058826f02e63562059c5d9015a36ec02080a4815b00b451c8645025e16fc60486bf077a099411882a50716202424c849f1506130c159872507aa2412055c5d9005a28e42f68655151e370407083f707460964181823704a2088c6ac834902e6038a04dc02d013636a405280a70905026e0168a390caa2a3c6d68daf057213fc11b8251091e1b8c222809b0aae120c2018d2f0316017c540908a8083120c2ec85b0807300b401e80411f9a3f2c0558203147214fc105860111020f0c01c823711d219dc00c8119122902ae6bf8fcb07de3f340168ced083213842f8864713f2204c77a83d100c60aec18484f30dea28e44314041805a0104008803d01563f5c0568fdb1fae00b451c8653035a28742548fdf04e616fc35f812f04ca12e41d483bd04620a947098aa70f220e2c316805f0806127c24c83d70b02130a056c65508fd02ae008802d07de02b44fc82f7143a0294344880110261e7c0558ff518123fda056c011015a02947f240ad805a28e40e98a8f1fd20a2c35c8ef901f20c0412840ab8caa3ff470e89911dfd) (q (ReplayFast.packedGroup 6 0x1be041802d006201ba041c031005a035c01480830b7a017c2f491210282013419a4083806200b406b85bd00520c0c183805f0bd209645e683a30c961c7c31786370c82100c120807b05ce1b0c24f86a701060e5a04ec13502a200b40188345006217c42db857701390546018802d008a04d601680310c0604d401680310052045c2db8a8f1eb904d60148f59022e3de204fc3b3013e0b6c1d283b3013e054409a88f915c104d61d9809f005a04d40fe85b920c105461d982df013d04fe1788a050c160dd428785a4813f00b404f8431005104d60168162826300b432d87d7105e2532097c5b71dd504a60d38124823716a42d3822b021d046680d80311eb1024612c83030a5a019c093842b0122096421e80170dca18cc14280bc821f0fac545410b8bf20f9a065c0cb037a01fa065c33d019603ec0de81ef076607f40f28886820b16dc70541039f56230c7e340a38b96247c0f780a281f702840fc80cb0be6133c077c5bb01d316e47dd40a18196302405040e78b723e72067c50905fa214c85481f28143033c05080ca81cb133c7e340a1878e06f42dd85b903ca3eec7ce8fbf0b7e191405080b108163ec40708503050e381c08e83bb0e89032e57981bd00fe032c35440df858e3f22065c5b9037a01fc7ce85b9037a01fc7dc85b9019606f403f8fa7037a01fc06f85b910423ec206fc1bd00fe16e42dd80df1f7616e407688af09e605f420580e5042e35da072c0ed00be426c67140df81da16ec0de807f01be0b8c70540df81da16ec0de807f08963a1400a854281b3383c4378e048197087406540cf8b723ee2065c1bd00fe1aa406785bb0b72032a067c5b91d023e7400a80ba81973ec40808fba818706f400a899a813f00b404f409d805a027204bc5b90051021e0578031002a0f4c08f8ea680af00b408e403984c20d2421f402d805a289c01c404180b60fec591906b032e14bc24d911309320cec073402d8186010401c802d0b4e02ac1fa80528083032c01c80410be600b406785a70b52015c05583eb010e08ac119823701b2037c03080b314720abc04b80e501d2293415c8abb166e3722074c0e91a91039601c8ebb0906167a06fc02d007202ac06c8e8b1d323a3c74b8061094a1ea46e340d9807217cc0338ea11d263adc1cc8ec8817f0bf428390cd0fd102b62978423017d010601c8041084617cc016852f017d01060568039005a032c2f985a70b52015c1f583f5045608cc11b8087019e02ac020801100c228e40598053055e025c54580d906b2377206cc7c10dc6330a067c5a90466169c2f980671472063c05940418072169c2d48087046e08cc1fa802d0be6015c06580ad0156018451c80b300a60abc04b80411b22366c6a884eb006d010601680390be6015c2d4822b0b4e0fac03383f70082033c0268269006e3562067c6e31b5902ae2d482370b4e0fe41fa85f300ce28e443180aa819700e426a802c818f141c39e866112aa0522056c0ad018700b44b28038818314bc42d83b501c902fe16980710cd62812056c039005a169c2d48a3907f208cc11b82af016602b428e87e4815b00b401c85f300ae16a42d38087046e08cc51c82af0166025c1fa83f900ce218c05580530c2e08ac1f58061015a35fc5458ef4815b00b401c8057099e02b45458ef9143a3bfa059c3f507e502b601686531b0e24846958d83123a3632055c5f30b7a0d5421383ed083501862d48237046628e415785a707f20fd4030862d00a60a842948349017e10a41f68532812f147c0d0830502c901de31680c280db17cc048842b06060964158830c80c3049c4e980910856036403089ae80af0e8409f403995e600e201ec5bf0d7e191402b8a8f0e46099411d84c30d4e0a4c242806c807300e401e8e8d1d3600b440a80771d5217640568eb080ef00e401e8e8d005a055432a8ea90bb23ac201ecaf3007a01dc01c802d0356015c51c80970cb208e42e885af0a7e02243628139015613fc75240ab807217443e2823909fe116c75d8ecf0566038406f8dd4812f00f4063802c807b2bcc03b8039005a00f46a18e9f012e3ad42ec8ec30caa3afc09180a51cbe09bc25a409789ce055475f403d80ee00e4016803d012e3a7469e80a7194a002c11786e303ba3a9a04bc03d00ee00e401680a7012e176405580b3015a01042078ec8816719545478caf045e3b3a055c0ab0165025e0168d4109060fbc04b86e31d75025e32a80c11d6d01de57980cb012e00e474580cf1d1e1f1403b886f1d31033e01684650e5e1d32065c0391d2e025c01680c98cb216bc04440978072025c5798e8a812f00e40648e971d2234ec1f7802d01963a3c25284d713d61f646e38e93012e395a065c15509ce3a4a064caf3007200b432a8e931d2234ec1f78e8b0183053c3a440898ba221ac3e2853900ae0d9c35f80c9019626ea01dc3af00e219dc502403995e600ec01c80c101123f2c80382b908b50226016803900ae0d8c51c803b018219642f8823900b221ac2e88acd0b5e14fc0f680cf08b613fc1599043207a344400680c7205e06ac362813901be0d6c48780370dbe0224481849f033a13ea06fc363034618b400f8805024a16442d540c78cb217c406340cf8076030401c8fdf019e3f5c4a787f507c233ba067c465007600b43ad874c818300e401686450182015c2df86bf06ce) (ReplayFast.packedGroup 6 0xb6204dc5b71f61023631982d70c6101f62dd806480eb16dc0004071884617041d98071132e280c297870500b60fac1fc84e90f820e04115842103a207341ee852b0cee24bc2578844807b0354269400180f63e8416d8ce7000200347424001807a01ec7d081ef1f6a032c79f80a700760b6c673800100b63f0420880750be2040a03dc03d071a029c01d800100b63e4c0508f3f0a6a1a240cc8e85001a339a01ec03d00f63ed40f78fa1014e00ec000805b0ba235ec04d853480f717b4053803b00f601f43a586890512208c0468fa105b6339c0648eef015a1ce47e340c99046029c066803a815b000402d80a700760c2415d8c5d045635ec3e083ef1f7501d6053803b0002016c4b388cb12fa3bbc7e3830901a6317412180751af50236053803b0002016c03e86891002103414b824b09be259c7e38fc51dde13cc512407d814e00ec03d808d19ce0b6c7d0807d1f8a000402d835f01c23f1a03ec07b00fa3e8416d8ce7011b002c2e88d7a80fb029c01d800101e2016a03dc0a70076000402d807b1f8a2bcc0788fa080f701f40648d7b00b202347e3807b06ca3cfc000805b014e00ec0eb82e71dde127c3ed840d1f420b6c3be8ce680fb03246bd8059011a3f1c03d8365014e00ec4008823015a01f44c482e6819302347e38f3f014e00ec000805b0026032467382db1f4210343448329100201f405640c99e7e004c053803b0002016c3a5870f0b063eea056c00100b6029c01d8fc515e6092c7d0408d9e7e029c01d808d1f420b6c3b48ce6811b029c01d800100b602b414b4001814e00ec0468d7b01923e847428011000202947e040018f423bbc0468d7b00be007c742816f00220c0c1d1825905ea08ac000409b81361a2202ec25900b9023601e87a11dde029c01d80c91f4208e41d18fc108163e4c053803b0f8a3a140468fc681931704011811703de3ed40658f3f00be3a14053803b0f423bbc3c785050e7e1d0c0648fc70be21f146bd8a6305ea089c7dd822b07de1e52064cf9303de3ed401180a700761e3c3a18505022e032c79f86ed05fa0a4c531886b1af502b600a8e84814f02b47da80e91e7e032467385a70b520fec05383eb046635ec3e0805b01220f940af8eef01d23cfc2f986591af6046c74240ad81a23f1c2d385d507f6029c74280d51af602b477740d181d23cfc06881651f690346604846501d23cfc2f98fc50cb204dc6bd83b919ce002c50e8fa0807b00f47dd40c99f7600f42328136815b02b4279810f04cd02b683a82fd1f25029e11581610b523cfa04dc0111d0900f62dc8f3e8077029c01d8d7301a200f47d2403b807602b201ece7d01363e3201dc03b007a029e5798f98807703447d28f8d014e337c06580591e6e03643e2886b1f5e00ec73e80c9020a002400f805a807b03447d28f8d014e337c01e8fad129e0364344403d81a23e9c7d2803d085d03267c68f99000e3cdc0688fa5119a01a445085af0fee2504044897f1f59029e08980a703f23cda053c0a71f4e032409b411383563e9c2db85b91f563cdc2e8805281a303247d3409b813602b60568faa8137034404d87a100b503467d3827f0b721e0479b8faf023e034466f40ad8b6e3e9a04dcfa7015a3e9c2dc8f370022026c66f810501a23eba04dc6891002026c7d481130f4e3eb208fc069014d034600585f10aee133c7cc8a1d1f5900fe02f80d1147200fa082c03704fe2bcc04d8f9901322874553814f1f5903660068e7c81932054056c5b71f55026604c8f9908223e7a04cc417081a3ea204bc0cb00c901ee12f823500f5019606b8f3480b7381c04b8dc5023e323c006810500b6380c0328a8f013238044e288828133371408f8c8f001a016c70181750dfa3812032c05b1c0605d47028e0f01ea05d47028e0f1c0e371408f8c8f001a0414329805b1c06380417b80c91a52383406c85d11c11016e0828065023e02b424d80670a2a016c6e280651bb2383c0ba80991c0902b602d8dc500ca376470781751c0a2c8c04ccd290f0237fa032c17102ee381c03284d51c190196056806502e205dc2dc8029147238040ba8e0500b6383c25281670166164c04c8e090be60c044b7822502b2100c12181b8815b05c44b2817680b7054c70681751c0a02b402d8d29023e323c0058a1d0c7a3802056c0ad06fa34a2056c5ef02f6255c2f78179015a04fa0bdc00b023e323a0bcce0102ea381450e89571c19047e16d8319023e05ec0be817102ee05e41fa8e0700a6025a0bcc1791c0505f608f817b02ea1ef208fce0f023e37fa0bdca8f0209047e0ba8e051102047c2428e0310062cb46ec8dc504e234a20bcce0102ea38147068e0911020c6424283eb13c643bc54f40c99c0e05dc701817914d6032401441799c0205d47028d2900160bdc3448e0f10260d7c0ef8e08827f14bc211813e82ef075401689ed1c1505d670385b7102a382a082c1051c0d05c62db8e06828b00a4093813481033e9401680311ec5017602e808104fa1fca090c2eb05de073a062c0eb024102060408c570fe502f603380bc809316f402440bd80fe06d4129820f045102e61578c4306a901ce2678ec2802f005c02f825908560de405e4001800205143b5818b00e6031405c41658f8a0e820b0cfbb045a35ea0a8cf91045a35ba01ac02d006904d614d8f3c80070cbc0014083813a)))) (q (q (ReplayFast.packedGroup 6 0x16c18183a3063e16ec03d8a8f016a0c2c1b281a300ee100c49d80df1f29018602680d91d0216e40214051809a010c06585ed003a036405f80c30176014474385bb016a03a2028c04d0086032c07680910a220fac06c80bf007e01446b781511515014606c8043009a02fc061803f003a032c05d81bd006e16ec07485b9151e031a021c04300c200fc02680d900a200ec2828087003a023c3e2886b0cb20a4c2d7835705fa3f0c7df895f0b6e3f24044807a811f010c01f804d01b2014401d801d011e048c6bc408f808600fc02680d900a200ec057804d01b2014401d803f003a004403cc1231d05010e02680d900a200ec01f801d0086016c20680479222203c86688cf15dd010e030803f009a0364028803b0a0a021c1d1823306060bd42f6800704b22f342e883570526073c312804304120aba021c5ed000e09645e68303000a0d9401c81a307b6011c021807708a20492030c04d01b2014401d8087007e007407580071cca00a406b882f0b7a17b412c83030fae16d45e682f5217201ec4468a8f12760c2c20181a31501014600e80ed00a200a404880d680a301440308079000a169c042820b0786013a030c0d9000e17cc00285d50b5208dc119808f013a0d94090806104c60cdc09282290afe057204ec2af186e1374092834906a60a82047c5a707f216a411982370be6001c2de808f049a02e41578229083630dc1a488d70db5023e2de85a9046617542f980eb000a0d940908061066e04942138b9d139a0dfa028c05101da02442f98659000e17542d485a7032208dc1198a6507b604840308125034a04b2030c15914a90146076805100c204da043c04d007e036473c8f33010e00ec2d485a7017e08ac1f58a8b1add021e02680d91cf200fc043800d0139021e057803e809b00fc00e80ed005a023c01480d7012201347a380af02e606c2026c02d003a023c06b85ed000e0134014830305ea03b4048803f015a39ac7b5835f010d02b6016801d011e035c2f68007009a00a418182f501da024401f850506ae020c0438e771cea198c32a8e72811f00fc018808f015a141405785b9038a05d40b340ad811e007401f80ad017e29dc0188299028616e423d9039206e0b2c11d40bf8be6041a056c031005a02b414c8143017e17cc2dc85bb018e1e046d980f7899e36d2063c16309aa418205fc03105e6141c17e82c711821e043eb87d31b463694330887508de1b6424f8711098502b6018802d015a078475987790e9e058405f8eb0815b00b42f98a4d00e716e4039801a811f007404789c7002a28742dc8fd91fde1354136408f807e02bc03ac015138d00fe00e803f005a03ac0768075015a023c5268462815b05bc0b2408f807e102403a85f3099e03ac2c44075805a113201fc01d01b203ac00380ad11ea3bac01f803b018e3bc403a83eb07de0e2c6a6823910d626dc047407581b203ac775807501b200fc01d80eb015a23d432a88ad0816302477984cd090a10741c540c781b200740758e55018e1e946a640c781b200fc01d80eb015a23d42e887c504ba22b201fc0d901d602b447a8eeb01da17cc2d485a70cb208ac1f580c701ee16dc03d803f00c103de07580d91caa353400880ed00b61f0450e8cb50f7a3bc2063c0d901d6395405688f50be619646a680110b4e0fac2d4822b01da024402d87c1143a32d47788655026d02b606c80eb066502760b98cda810f00b430f8ab1010e02bc352874f1eda3dac05f8f68810f021c07b80fd02922f542364087851e0d5c3eb80c71ed9007606c80eb003a3b940168942803b036400e8087005a39ec2d48239023635c2043c0ed003a036404e80e701da0074043809d8052024402240878cbe007404e8507010d027601a82d4810f007403582fd05320b1c20987d7090a1cf45918a630f8d00760bc80ff003a05e428280ad010e00a47a280451cd202741818f6105ea23040988f5d0caa3d7a056c0d91e6a3e2c05680cb1c021af41ab401d82f200740bd80d900763f2c74d8031002a00dc804417b81b210540438e7a82f30364003802d00763e2c73d8f9d105e1f5c0bc81d105260a3c45c82f50dba3e8a0bcc02d045608e46b883ef0f2a2a442b040bf8c8a02fa0bac2fd06ad05c640a800081b3001406c416f812200a20b3c0151d89059614d8edc8037006c2b441618b76351c17c8eae82af00b40ab85bb0ad1055e01681571ce505662c782e0817b07dc03385f3017a0f945f585c303f617841078c4b0cad054e057803a829f00042db8f9c827f2a3c0774105820a184208fc0110b523e7417b803a8227205403a410f8b6e3a02082c00d002231f2081c5b71f7103c6008854281b3197403f40d581960112056ce7b05323e2a053c03b014e2bcc7cd40a7814e034432c85af0ba22fd443580ad00b6064c56886e905560ea433b8930815b2fd40568bdd058102b65fa8239159a0a04056856a81a32fd411c8acd00b20e1c57b808f08c2060416040cd80763ec41f78d75014201d2064c0c91aea1d4c3a586890fae0a2440080cd03a216a4149803b0dd622e417a8fb70be216b44b989a500b61e7c7cd40cd819a00ec08d8e7e819b3ec411583ef151639fa064c23903a20a4c3e288951f6d02b67d881d1054a01d2053cee904721f1443585a91f6e0a4c01d831b1f1d02861f5838b00b208e4435808f054a) (q (ReplayFast.packedGroup 6 0x1a40778001002200cc245838d00a6019401483a301ba0172029c063007a00ec0d984f30a06010415d8309046e014a037c00100da0004037848b01de00cc1c6803d007601c403280291e760c0c4c882f50c0e0102038c22101bd01be077806f01be0884732406f80da0002030c02b010a022a019caf30065014e0c48070806700ac01e803b1f3639ec7ce80330082014c2dc8f350ba20182029cf9d1f3e20fc01980411f3a00ac7cd8e7b007a00ec029823900c335c400882f680a700f401d802b1f3600cc020850300a61f5c8548bb300dd014e0a781d1054a0a4c6008f8b007a00ec0158f9b006601042818e7b023e0a3c6b882f5137618b402d827907c23372019c14f151e00cc0658f34806717c47ce802b1f3639ec01e803b0cb235c400883ef00a63b9403182bb061200cc221807080a7004401e8531007500ce115816d151100ae0f7806100a6205400085bb006600ac01e803b00b600a4049808e80a7014c40a80010b7616dc019802b06060e8c17a807b1d023e4408280f28067014c0198155000216dc03f8ce2806700cc32480010b6e16ec014853719c500ce019805280f708e479d405382e207bc03e800500a601ec29c803d0076016c047c08f0a6901ee02985b7007a00ec6718e81001a036c037c00500b5014e03f8536802f049c0558016807b039c01e806f00f617cc32c8085028900f6029807b00ce17cc0748d7701d63bac2918add0eba02f42bf8453095a00f2075c07b00a63a0440a811b000216ec79d40e980f6044c029c06f00f6014c0648d74800b001407c40e7800a0432072c00515e1036e00280da81bf001452e40dd800a06fa06cc0052115033e002909a817b001419040b9800a274a059c005146502ae002908c80ff00140884009800a0022038c00502d1014e037807b1cfe01bc03d80670be601fc04580ab00e202cc77485990b5206441158a6702be016c3e08ce100a604da059c06f00fe046c04540ab80de01fc045806f00f63ec42db80ab000101fe03786f700f702f403f406f80de119405e802080df01bc038c3eb0b4d01be002810d00ce01c42d48233046e17542f9859900de02cc51c8593055e04e461b812880df0014000807100ce002400f805b0b5208ac2f9865900da1f0403740718172032c211807100f502e62328029012204d2038c0130b7601c400040a181f6019203dc1bd00fe01ec46480ca810b16ec2dc8001102a3ec2038c1bd00fe205437b85f3037a01fc34480cb016a019c038868b0d5101c60de807f01cd0106050841f1e8601c40208fa280e3021401d80b91f6e01c402d80890f4217340578ef281930fec2d340c38042025a04cc099138902fe19186ee815b108c10e40a780fe0b92044c00513cd01c62a180a11f6e3a24008800d1afa33ac4fa80a6808318f40028aad19d601046be808900e200ea044c005008207bc7db8aad0159021604280a11f6d02162f98067017e33ac0448465018635f40428fa3084601c40658f4281872c8c1fd85450215021605f85f30b9a28740428fc8817f001405c810d007502e6002811100b60b6c7d1831907d60e7440980b91f6e3a243448011002a35f42788f4281730224053c1731de50226002806301423edc053803b15e63e8c05c8fc90112422c18c805b07d6135a044c0a11f6e02e47e4808915e63e8c2e68a1c81730224053803b15e63e8c04285ed1f863efc6be81df102609bc2e68688810b021407240ad8b9a1bf2053cfbf000a16e42db8f430002169c2d48a39016608cc11b816b055d028640a847081133efc08980a1047202242d4803a81433efc2dc8f428113001452e8fb7047216b42d780a101a2010411083eb1f4621ac1528bf50582022402d84d71f91028611c8fb71de602bc29f8ceb001a3a22020ce89000a28cc16d8ceb1f2e07bc7db800d0ee23bcc09980010082054a04ec5f106121f1432387090de5023e0828688810f17743f140858b6e3efa03dc5b91aed01de40a801a80df16dc671406d8b6e35da030c1131f39013e7ab802d1f3500e606883eb014d007635e8028800f20541364005803a036407580ed000a001c01c87011f1e3ba47d88061011616dc000806f07860c64105853f07ea013c27e805300da0212037cce1001a0322030c0d901da007437b803981da00745798007005a00e4017c16f005d00e601c8007017e03b400e8095009b17cc2dc849d099e167c8244039805a03b400e837b1e91001e579801d01da0134030802d1eae00bc075802d023a03b400e8f63005239b47a48005000e01bc18183a313660bd418f90750616358c1b28039034601dc06e84030dde259a030c04d003a036407580ed000e1c047c78ee901160324008800d1aea338430480a7047221ac5fa80a10f8622dc155404d81b203ac0de811d009a00ec00e80d90e0200540768f8f15e63e6c052874f1f6642dc163813f1f6d013600e80eb01da06f408e8af3006201347e6872f0eb61d4400a80a50e96259c3ab8fe50f2e100c37f8e14809b00c400e80eb01da06f408e804d00c23af4109850905fa22942dd8eb9099e1afc06781f307d61d4c18c832280c300c400e80ed0b720146337904a809b0074076836a80873f5c14c8ea8803b2bcc00e403f8052045c0ff401d809a010c06585ed007e007406c80eb000a001c028803b105e1f5c030801509be) (ReplayFast.packedGroup 6 0x7a015c0750055009601280ad01760012012c001004a00ac020800500ae16e47ec87a100790106012802b088e000401880f5013e000201ec4a520ee27da015c001005a00a414d8ed3001e3d347a385bd0bda264408b830304b23d4c00282f50a0601542528290804b00ac000802d053600f40228083004a3e0a01ec001005a00a402f85ed022e0cfc4a78004807300040568a4d000900ae1098000804b0004056802d035200fa00cc0070939004e0d4809e800b009401580210b724004002802b00020084016801902e609bc08e4005804a16e400080130032140c01285b90056000c80a8d0104f20014712402b804a197c2f6802b016a00942dc90190002009401c88f9005616e4680803b8b7a17b42da800111020f0c33585e503da23da01cc06b004900ae39080248033001c00081d30ae6013a009c02d0231003e003809100410026059854a800f205401c80250026001c0078015001200646564007800e00ac2a1803c802700ac003803d004a016401d80390a86004c6d9403d800a00e440a8176807716e4012401184b2004400b40398b76009201ad0e3000500ae01a8025800200b400fc0050051005e12c805f07ae007c15e808c800f0004016802b0072001c014801701ad001e0038039020200e4000802d08ca009403b40398072205423d4039800200b440a88a68057000401681ef007200d4014802b004100e60f78f550b762054802403583de2054390402b800200b400b8f54804300842f98003000200ac01a80390b7616e43b690171f9e133c10640398be60004016876d008900d60158001005a00a42dc85bb000600842f9803511f202b480b84cf203100d601680290b7202b47e7402b804217cc000802d007200a42dc80c9005600d41368cf301823f3a01cc0b9007216e416e40398eda340201ac003004217cc000802d005216ec2dc80350072028c26790168073200c68d4035800200b401480150b3d00ce03385f3000200d401682190a1900ae0008035005a074c0954021805600840018033102a000401680d7002a0132019c02b102a0084000802d08d2035a015c021000200b406b800304da009600a85f3000200b424e81150b3e0502010c001005a035c2dc80250042000401680d70b7603246d94025804a0084000802d04da035a012c02108ca000401680d7006a000c52685bb0b72050425e81630f7a07943c0813d1e4607c439b896f02ee10a42998453118d00860018465000200b406b80150be600d4064800d004229342dc80c70f02056c2678001005a035c1c6806720b2033c68d81f10e6e213472182b30622029c52c80c48043000401680d70be611941c68067006a16e47f88feb099e3fbc25287790a821c4c1d68efb10be385c34783110566031452c8908801b03242f985b901ee00042f98a4d094a1e346c24003800200b41d580210b72000c2f9800d00e629347484011816e038a006c003000200b41d585b9015a3a7a001c001005a0eac2dc80031d55002e48486b3093e086c433846e8007000c000802d075626b4000802d075616e40068ec3000200b41d58af30022002c4378e9e8017002c000400d801a0046000802d03b60eaa006c00d00220084281840b004a0ea41c9830f0ffa0fac8668c30804b140c012880f219a20d4236402588161e6c1e540218006000401689ad07550046000802d075616e474f8001005a07f400d400d800200b41d5800b80620b7a001c81502ae00060008025000619740004003800200840f7800301a900060068033071a025c0058001151e0174020400b801a00440008033071a00f401d800b00b6103401c80a100a6011c67480550055014e01c8033071a003405085ed016a0002023c05b081a00a4007897d005500e6019800b0022000466d80470bda00e425280b51f29011e00680cb005100e60068029001e016c019803d20ee00ea005c7a1001500360058001001a1f1406884f907d601045668659002200f401d8377101e43348988485010e0e22006c039001a041201cc0110002002c01e803b0d12014c409848507160e241f5845906ee445c04e8040801b0004005806304060a8c02e807f00820c0418480d3055e0d4c072400b806600f401d800b008200343e280391a9a001472a80f100b500e601c8011007a054a01cc00d001601043e2801100660e3401e803b0072041403f805b0132011a01cc001001600ae5478040801b00040058041005600cc1c68a8f0185002e01c805d001a002c0088033007a00ec65a812319c9003600685d1020a01760088033007a017401d400d80160044015800100660e3401e803b018604742f6800d00bb01fc070805a801b02d41548ce8801700e4007800b001a017401480891ab501760088033007a00ec69c85d100f2395201cc011007a093c01d4011805600f402e8061002235d401c80648023004473f406580563ba40308f8f007a00ec3e2886b00820a4c066831a80bb001402d8033007a150c01d40018056017404d800080bb0194000805d025e00cc01e803b0246040a032c05d01de000403280291da20c0c1d182f5007a00ec28285b700f6356c83a8e6480cb01740008033007a00ec032806d001602bc7758a1d05ee3bc41af804080db1744036406580ba00ac01e803b00ca02bc09b8cb480cb00ac09b85d102090176000810f00de))) (q (ReplayFast.packedGroup 5 0x2e00480070d12204c00080310016232c201892b000a0c542dc80111fd5002e0078446800f001c01580070002002c00b802d001a02b4026802e802f001c000802d012a02fc03f8028801b001c0058009000200b400680830e9e1ca400b8e6d029a358c7bb801d03d1005e0038009000200b41ec80050ea61f5c3448813002e006414a82c71b99006600380170012000401683d9000a020c0058ebd1b5e38f414c86cb0a0206dc0844017800e000404182cd00be036400480010ea61f5c34488130106002c47e82c70806005c001400d800e0004004802d03a63d8c040903100862252005c0df0016009c002400b800e00040168a3f000e0164000802d001600a40a6801f01b217b47ba80bf089d002e00380010062002400585f30bda000c00a87530fae0b1c82880a52061002e0008213000e00040188009005a16e4028807280130024005826d001a002c00485b900320004018802d0c8a195401a8021023a00547f58ff11fb2230c3d08e168033001c7f1400b8002006c0068655004200640118009005a04742dc8655000a009401d800305320054344834f0ffe200441182f50566002c0c3403b80c6000c14c8015065a016c64b402580c616e4000865500060a6400a8031069e0bd4023826f0caa008452b8d0b12fa347200dc001001200b401280670b7616e400d8589053e005419686eb00a63462012c019004600140008009006200b42dd847b02c6162407087a102ed00660048019000e0004004800d005a19540108003023a005414c80630dd616e417a80b1008e344a011c9e9001900260068001005a00a402f80d90536003c00f8005022e008c01f80090b9602a47a680830ede027a00fc001005a00a406b835f00210036006801f000200b444f400d8082000401d803115e6001400f802500aa00340a3804900ba0f1c02b8063009e3b3c14b8dd480930004016826f019e019c024405d8bda051c000802d0b7201cc81b8d1b0532019c02dc34f00a70bd4023400d800200c401680690b720504029800d206d01560008031000a008451d80538b72390c0709060809f005414c800100620d3c17a80471a460a5c64d404780021d4c3d781f110760e7c0e340418002003c3d08056802317b402f80d9002100ee00f8001005a00a414d8f811dc203742f68991002302240084025803e001c000802d0b8a3dd200fc01f004a001c015c001005a28fa012c01f004a00ac00389ac8057001c00080250572007c14c88f90b720a343e8906f0056010424e8e37126a00ec8224041800e344a015c00700be03646894025800e000400f802d00521e8476c401f800200b4012802b0386) (q (ReplayFast.packedGroup 3 0x186c0bf853111961d4c3a786eb099614f443c8729038224cc0a583f10095000e0008005005a070c00a80030bda01ca002c00500ea0014000802d0052017c06c81b0800b001c0048001005a002c014800f05363d1c7a68117000a061400f8f508017002400380010062002c00685050026001401e875712ee1a2470e8dc71c3e386441184410caa05da009c00700260002006c001001a00140188009000e005c00c8a9319de26e40d94019800e17cc50e80210b723fbc05a826c802f000441d82430012002c09d84470be6019c3738bcd00650036000800b0062002400380ad07922a4c70984c710e20ecc7ed849f14dd) (ReplayFast.packedGroup 2 0x4016800300522bcc022800501060042001c5b90002002c0038005007217cc0018031001200b43a987d7018e0b1c039400b8006001c00480af0016000401882f28017002c0038009000a000c2dc80371d55002e002800905fa001c28380010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36920 : (runProg 6 (evenMask 217) (s36920,get4 s36920 0) p36920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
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
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h75 h85 h89 h98 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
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
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36920 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3651,(R Z7771 u118 118),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u116 Z1025 116),Z5480,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1974 u118 118),(R Z6508 u89 89),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2754,Z7098,Z2754,Z2754⟩⟩,⟨⟨Z287,Z3875,Z287,Z287⟩,⟨(R u96 Z1244 96),Z5707,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u97 97),Z6722,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z2998 u114 114),(R (R Z7222 u74 74) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z481 u9 9),Z5007,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u85 Z1500 85),Z5980,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2311,(R Z6851 u118 118),Z2311,Z2311⟩,⟨Z3176,(R Z7443 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z705,Z5192,Z705,Z705⟩,⟨(R u96 Z1658 96),(R Z6220 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R Z6984 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3412,Z7562,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,Z7793,(R u65 Z126 65)⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5560,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2014,Z6590,Z2014,Z2014⟩,⟨Z2827,Z7137,Z2827,Z2827⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4763,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1333,Z5788,Z1333,Z1333⟩,⟨Z2191,(R Z6751 u74 74),Z2191,Z2191⟩,⟨Z3044,(R Z7261 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u75 Z559 75),Z5067,(R u75 Z559 75),(R u75 Z559 75)⟩,⟨(R u96 Z1548 96),(R Z6058 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,Z6881,Z2338,Z2338⟩,⟨Z3249,(R Z7479 u118 118),Z3249,Z3249⟩⟩,⟨⟨Z766,Z5242,Z766,Z766⟩,⟨(R Z1813 u97 97),(R Z6332 u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2480 112),Z7012,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,Z7602,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z174,Z3821,Z7816,Z174⟩,⟨(R Z1147 u118 118),Z5603,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2038 48),Z6624,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z2873 116),(R Z7164 u118 118),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z351,Z4848,Z351,Z351⟩,⟨Z1395,Z5828,Z1395,Z1395⟩,⟨Z2232,Z6790,Z2232,Z2232⟩,⟨(R u116 Z3086 116),(R (R Z7284 u74 74) u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z628,Z5116,Z628,Z628⟩,⟨(R u32 Z1581 32),Z6114,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),(R Z6910 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7499,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u50 Z898 50),Z5272,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 Z1859 98),Z6374,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7036,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3510,Z7627,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3857,(R Z7848 u118 118),(R u65 Z233 65)⟩,⟨Z1194,Z5682,Z1194,Z1194⟩,⟨(R u112 Z2074 112),(R Z6686 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2963 50),(R Z7199 u74 74),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z400,Z4908,Z400,Z400⟩,⟨(R u96 Z1440 96),Z5865,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),Z6811,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3144,Z7409,Z3144,Z3144⟩⟩,⟨⟨Z665,Z5144,Z665,Z665⟩,⟨(R u32 Z1642 32),Z6166,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2404 48),Z6951,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,Z7538,Z3337,Z3337⟩⟩,⟨⟨Z968,Z5309,Z968,Z968⟩,⟨(R Z1918 u97 97),Z6420,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7077 u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3579,(R Z7711 u89 89),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3661,Z7775,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u116 Z1030 116),Z5506,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1984,(R Z6520 u89 89),Z1984,Z1984⟩,⟨Z2797,Z7103,Z2797,Z2797⟩⟩,⟨⟨(R Z294 u66 66),Z3880,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5730,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2143,Z6729,Z2143,Z2143⟩,⟨Z3009,(R Z7226 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u75 Z541 75),Z5053,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨(R u85 Z1512 85),Z5998,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2315,Z6856,Z2315,Z2315⟩,⟨Z3190,Z7457,Z3190,Z3190⟩⟩,⟨⟨(R Z723 u74 74),Z5217,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6294,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2461 48),(R Z6989 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3420,Z7566,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7798 u118 118),(R u65 Z130 65)⟩,⟨(R u85 (R Z1094 u81 81) 85),Z5565,(R u85 (R Z1094 u81 81) 85),(R u85 (R Z1094 u81 81) 85)⟩,⟨Z2018,Z6598,Z2018,Z2018⟩,⟨Z2832,Z7143,Z2832,Z2832⟩⟩,⟨⟨Z333,Z4776,Z333,Z333⟩,⟨(R Z1355 u89 89),Z5807,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2214 u11 11),(R Z6757 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3048,(R Z7265 u74 74),Z3048,Z3048⟩⟩,⟨⟨(R u75 Z563 75),Z5071,(R u75 Z563 75),(R u75 Z563 75)⟩,⟨(R u96 Z1558 96),Z6071,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,Z6888,Z2342,Z2342⟩,⟨Z3259,Z7483,Z3259,Z3259⟩⟩,⟨⟨Z774,Z5255,Z774,Z774⟩,⟨Z1818,Z6340,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z7018,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3465,Z7608,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z187,Z3825,(R Z7825 u118 118),Z187⟩,⟨(R u85 Z1175 85),Z5629,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2045 48),Z6639,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),Z7168,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z356,Z4868,Z356,Z356⟩,⟨(R u75 Z1405 75),Z5833,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2236,(R Z6795 u89 89),Z2236,Z2236⟩,⟨Z3105,(R Z7288 u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5123,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6134,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R Z6915 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3320,(R Z7515 u89 89),Z3320,Z3320⟩⟩,⟨⟨Z920,Z5288,Z920,Z920⟩,⟨Z1873,Z6388,Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R Z7044 u74 74),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3528,Z7632,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u32 Z1215 32),Z5686,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6692,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2969 u57 57),(R Z7206 u74 74),(R Z2969 u57 57),(R Z2969 u57 57)⟩⟩,⟨⟨Z405,Z4924,Z405,Z405⟩,⟨(R u96 Z1450 96),Z5871,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),Z6816,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3151,Z7416,Z3151,Z3151⟩⟩,⟨⟨Z669,Z5152,Z669,Z669⟩,⟨(R u96 Z1646 96),(R Z6182 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),Z6956,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z7543,Z3352,Z3352⟩⟩,⟨⟨(R Z986 u81 81),Z5353,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1923 u97 97),(R Z6432 u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2718 113),Z7081,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3613,(R Z7717 u89 89),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3668,Z7780,(R u1 Z40 1)⟩,⟨(R u85 Z1071 85),Z5526,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1993,(R Z6532 u89 89),Z1993,Z1993⟩,⟨(R Z2812 u51 51),(R Z7119 u89 89),(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨(R Z299 u66 66),Z3885,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5741,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u98 Z2164 98),(R Z6737 u89 89),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3026,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3026,Z3026⟩⟩,⟨⟨(R u75 Z547 75),Z5059,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1523 32),Z6018,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,Z6861,Z2328,Z2328⟩,⟨Z3211,Z7461,Z3211,Z3211⟩⟩,⟨⟨Z740,Z5230,Z740,Z740⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6308 u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z7002,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3437,(R (R Z7583 u89 89) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z158,Z3758,Z7802,Z158⟩,⟨Z1121,Z5580,Z1121,Z1121⟩,⟨Z2022,(R Z6612 u118 118),Z2022,Z2022⟩,⟨Z2836,Z7149,Z2836,Z2836⟩⟩,⟨⟨Z342,Z4817,Z342,Z342⟩,⟨(R Z1359 u74 74),Z5814,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u75 Z2224 75),(R Z6763 u74 74),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3052,(R Z7270 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z590 u11 11),Z5083,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1573 32),Z6088,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,(R Z6896 u118 118),Z2346,Z2346⟩,⟨Z3264,Z7488,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5260,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1846 98),Z6348,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2512 113),(R Z7027 u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,(R Z7613 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3830,Z7829,(R Z191 u66 66)⟩,⟨(R u85 Z1186 85),Z5648,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2058 112),Z6646,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2942 u89 89),Z7172,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z366,Z4878,Z366,Z366⟩,⟨(R u32 Z1419 32),Z5837,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z6801 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,Z7398,Z3121,Z3121⟩⟩,⟨⟨Z652,Z5135,Z652,Z652⟩,⟨(R u96 Z1605 96),Z6144,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z6937,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3324,(R Z7520 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5293,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6396,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2660 116),(R Z7049 u74 74),(R u116 Z2660 116),(R u116 Z2660 116)⟩,⟨Z3555,(R Z7701 u89 89),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z267,Z3866,Z267,Z267⟩,⟨(R u32 Z1221 32),Z5697,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,Z6704,Z2110,Z2110⟩,⟨Z2979,(R Z7211 u74 74),Z2979,Z2979⟩⟩,⟨⟨Z471,Z4935,Z471,Z471⟩,⟨(R u96 Z1457 96),Z5951,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2287 112),(R Z6832 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3155,Z7421,Z3155,Z3155⟩⟩,⟨⟨Z677,Z5164,Z677,Z677⟩,⟨(R u96 Z1650 96),(R Z6198 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z6962,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3380,Z7548,Z3380,Z3380⟩⟩,⟨⟨Z992,Z5414,Z992,Z992⟩,⟨(R Z1946 u34 34),Z6444,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7087,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3617,(R (R Z7726 u89 89) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3677,(R Z7789 u118 118),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u85 Z1082 85),Z5540,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2004,Z6576,Z2004,Z2004⟩,⟨Z2818,(R Z7124 u89 89),Z2818,Z2818⟩⟩,⟨⟨Z310,Z4751,Z310,Z310⟩,⟨Z1315,Z5745,Z1315,Z1315⟩,⟨(R u98 Z2176 98),Z6744,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3037,(R (R Z7247 u74 74) u89 89),Z3037,Z3037⟩⟩,⟨⟨(R u75 Z554 75),Z5063,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u32 Z1534 32),Z6032,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,(R Z6875 u118 118),Z2333,Z2333⟩,⟨Z3233,(R Z7469 u118 118),Z3233,Z3233⟩⟩,⟨⟨(R Z749 u11 11),Z5234,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1796,Z6320,Z1796,Z1796⟩,⟨(R u112 Z2476 112),Z7007,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3446,Z7597,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3762,(R Z7811 u118 118),(R Z162 u3 3)⟩,⟨(R u85 Z1127 85),Z5585,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2027,Z6617,Z2027,Z2027⟩,⟨Z2840,Z7155,Z2840,Z2840⟩⟩,⟨⟨Z347,Z4825,Z347,Z347⟩,⟨Z1375,Z5824,Z1375,Z1375⟩,⟨(R u75 Z2228 75),Z6784,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3075,(R Z7275 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R Z617 u74 74),Z5104,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1577 32),(R Z6102 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R Z6904 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7494,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5264,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1852 116),Z6367,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7031,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3505,(R Z7623 u118 118),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3852,(R Z7844 u118 118),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1190 85),Z5661,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2067 112),(R Z6676 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2959,(R Z7193 u74 74),Z2959,Z2959⟩⟩,⟨⟨Z378,Z4900,Z378,Z378⟩,⟨(R u32 Z1426 32),Z5856,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),Z6805,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7404,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z658,Z5140,Z658,Z658⟩,⟨(R u32 Z1628 32),Z6158,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),Z6944,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3328,(R Z7534 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5305,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1905,(R Z6408 u89 89),Z1905,Z1905⟩,⟨(R u116 Z2672 116),Z7069,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3561,(R (R Z7707 u89 89) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3871,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1236 96),Z5702,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2121,Z6713,Z2121,Z2121⟩,⟨(R Z2993 u114 114),(R (R Z7216 u74 74) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z477,Z4986,Z477,Z477⟩,⟨Z1479,(R Z5962 u74 74),Z1479,Z1479⟩,⟨Z2305,(R Z6837 u89 89),Z2305,Z2305⟩,⟨Z3163,(R Z7437 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z688,Z5184,Z688,Z688⟩,⟨(R u96 Z1654 96),(R (R Z6213 u74 74) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z6967,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3394,(R Z7557 u118 118),Z3394,Z3394⟩⟩,⟨⟨Z1018,Z5453,Z1018,Z1018⟩,⟨(R u98 Z1955 98),(R Z6500 u89 89),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2748,Z7092,Z2748,Z2748⟩,⟨Z3644,(R Z7730 u89 89),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3654,Z7772,(R u65 Z24 65)⟩,⟨Z1027,Z5483,Z1027,Z1027⟩,⟨Z1977,(R (R Z6514 u89 89) u118 118),Z1977,Z1977⟩,⟨Z2787,Z7099,Z2787,Z2787⟩⟩,⟨⟨Z288,Z3877,Z288,Z288⟩,⟨(R u96 Z1245 96),Z5712,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u97 97),Z6724,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2999,(R Z7223 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z483 u9 9),Z5024,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u85 Z1501 85),(R Z5986 u89 89),(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2312,Z6852,Z2312,Z2312⟩,⟨Z3181,Z7453,Z3181,Z3181⟩⟩,⟨⟨Z706,Z5197,Z706,Z706⟩,⟨(R u98 Z1749 98),(R Z6222 u74 74),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2456 48),(R Z6985 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3415,Z7563,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z7794,(R u65 Z127 65)⟩,⟨(R u85 (R Z1090 u81 81) 85),Z5561,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z2015,Z6592,Z2015,Z2015⟩,⟨Z2828,Z7138,Z2828,Z2828⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4771,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z5791,Z1348,Z1348⟩,⟨Z2200,(R (R Z6753 u74 74) u89 89),Z2200,Z2200⟩,⟨Z3045,(R Z7262 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R u75 Z560 75),Z5068,(R u75 Z560 75),(R u75 Z560 75)⟩,⟨(R u96 Z1549 96),(R Z6060 u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,Z6883,Z2339,Z2339⟩,⟨Z3255,(R Z7480 u118 118),Z3255,Z3255⟩⟩,⟨⟨(R u75 Z767 75),Z5243,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R Z1814 u97 97),Z6334,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u112 Z2481 112),Z7013,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3460,Z7604,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z184,Z3822,Z7817,Z184⟩,⟨Z1148,Z5618,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z6628,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2890 u118 118),(R Z7165 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z352,Z4850,Z352,Z352⟩,⟨(R u75 Z1396 75),Z5829,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2233 75),Z6791,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u116 Z3087 116),(R (R Z7285 u74 74) u118 118),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z634,Z5117,Z634,Z634⟩,⟨(R u32 Z1582 32),Z6120,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R (R Z6912 u74 74) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3317,Z7500,Z3317,Z3317⟩⟩,⟨⟨(R u50 Z899 50),Z5277,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6375,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7039 u74 74),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3512,Z7629,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3858,Z7849,(R u85 (R u65 Z237 65) 85)⟩,⟨Z1199,Z5683,Z1199,Z1199⟩,⟨(R u112 Z2076 112),(R Z6688 u118 118),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2964 50),(R Z7201 u74 74),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z401,Z4910,Z401,Z401⟩,⟨(R u96 Z1444 96),Z5868,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),(R Z6813 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3145,Z7410,Z3145,Z3145⟩⟩,⟨⟨Z666,Z5145,Z666,Z666⟩,⟨(R u96 Z1643 96),Z6168,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6952,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3339,Z7539,Z3339,Z3339⟩⟩,⟨⟨Z979,Z5310,Z979,Z979⟩,⟨(R Z1919 u97 97),Z6422,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7078,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3589,(R (R Z7713 u89 89) u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7777 u118 118),(R u1 Z36 1)⟩,⟨(R u116 Z1031 116),Z5508,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1989,(R Z6524 u89 89),Z1989,Z1989⟩,⟨Z2807,Z7104,Z2807,Z2807⟩⟩,⟨⟨(R Z295 u66 66),Z3881,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5731,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2146,(R Z6731 u74 74),Z2146,Z2146⟩,⟨Z3018,(R (R Z7239 u74 74) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u75 Z542 75),Z5056,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R Z1515 u89 89),Z6002,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2319,(R Z6858 u118 118),Z2319,Z2319⟩,⟨Z3207,Z7458,Z3207,Z3207⟩⟩,⟨⟨Z724,Z5222,Z724,Z724⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6298,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2466 48),(R Z6990 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3433,(R Z7579 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z7799,Z141⟩,⟨Z1095,Z5574,Z1095,Z1095⟩,⟨Z2019,Z6600,Z2019,Z2019⟩,⟨Z2833,Z7144,Z2833,Z2833⟩⟩,⟨⟨Z334,Z4779,Z334,Z334⟩,⟨(R (R Z1356 u74 74) u89 89),Z5809,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2217,(R (R Z6759 u74 74) u118 118),Z2217,Z2217⟩,⟨Z3049,(R (R Z7267 u74 74) u118 118),Z3049,Z3049⟩⟩,⟨⟨(R u75 Z564 75),Z5072,(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u96 Z1559 96),Z6074,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,(R Z6890 u89 89),Z2343,Z2343⟩,⟨Z3260,Z7484,Z3260,Z3260⟩⟩,⟨⟨Z777,Z5256,Z777,Z777⟩,⟨Z1827,Z6342,Z1827,Z1827⟩,⟨(R u112 Z2485 112),Z7019,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3467,Z7609,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3827,(R Z7826 u118 118),(R Z188 u66 66)⟩,⟨(R u85 Z1177 85),Z5630,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2047 48),Z6640,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),Z7169,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z357,Z4871,Z357,Z357⟩,⟨(R u75 Z1406 75),Z5834,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2243 48),Z6797,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3108,(R Z7290 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5126,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6136,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z6932,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3321,(R (R Z7517 u89 89) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5289,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6390,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R Z7045 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3531,(R Z7697 u89 89),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z261,Z3862,Z261,Z261⟩,⟨(R u32 Z1216 32),Z5692,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6696,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2975,(R Z7207 u74 74),Z2975,Z2975⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4926,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨(R u96 Z1451 96),Z5872,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),Z6817,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3152,(R Z7418 u118 118),Z3152,Z3152⟩⟩,⟨⟨Z670,Z5157,Z670,Z670⟩,⟨(R u96 Z1647 96),(R Z6184 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),Z6957,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,Z7544,Z3372,Z3372⟩⟩,⟨⟨(R Z988 u81 81),Z5362,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1924,Z6436,Z1924,Z1924⟩,⟨(R u113 Z2719 113),Z7082,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3614,(R (R Z7723 u89 89) u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3670,Z7781,(R u1 Z41 1)⟩,⟨(R u85 Z1076 85),Z5529,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1994,Z6570,Z1994,Z1994⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7120 u89 89),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨Z1307,Z5742,Z1307,Z1307⟩,⟨(R u98 Z2167 98),Z6739,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3031,(R (R Z7244 u74 74) u89 89),Z3031,Z3031⟩⟩,⟨⟨(R u75 Z548 75),Z5060,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1531 32),Z6020,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,(R Z6864 u118 118),Z2329,Z2329⟩,⟨Z3222,(R Z7463 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R Z746 u11 11),Z5231,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6314,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z7004 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3439,(R Z7585 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z159,Z3759,(R Z7808 u118 118),Z159⟩,⟨(R u85 Z1122 85),Z5582,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2024,Z6613,Z2024,Z2024⟩,⟨Z2837,Z7150,Z2837,Z2837⟩⟩,⟨⟨Z344,Z4818,Z344,Z344⟩,⟨Z1360,Z5815,Z1360,Z1360⟩,⟨(R u75 Z2225 75),Z6779,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3055,(R Z7271 u74 74),Z3055,Z3055⟩⟩,⟨⟨Z591,Z5097,Z591,Z591⟩,⟨(R u32 Z1574 32),Z6090,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,Z6898,Z2347,Z2347⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7490 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5261,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6352,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u113 Z2515 113),(R Z7028 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z7614,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3831,Z7830,(R Z193 u66 66)⟩,⟨(R u85 Z1187 85),Z5649,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2061 112),Z6648,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2946,(R Z7188 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z374,Z4879,Z374,Z374⟩,⟨(R u32 Z1420 32),Z5849,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),Z6802,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7400 u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z653,Z5137,Z653,Z653⟩,⟨(R u96 Z1606 96),(R Z6150 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z6939,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3325,(R Z7521 u89 89),Z3325,Z3325⟩⟩,⟨⟨Z936,Z5298,Z936,Z936⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6398,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2662 116),(R Z7050 u74 74),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3557,(R Z7702 u89 89),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3868,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1229 96),Z5699,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2112,Z6708,Z2112,Z2112⟩,⟨Z2984,(R Z7212 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z472,Z4939,Z472,Z472⟩,⟨(R u96 Z1458 96),Z5956,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2295,(R (R Z6834 u89 89) u118 118),Z2295,Z2295⟩,⟨Z3156,Z7422,Z3156,Z3156⟩⟩,⟨⟨Z678,Z5167,Z678,Z678⟩,⟨(R u96 Z1651 96),(R Z6200 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z6963,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,Z7549,Z3384,Z3384⟩⟩,⟨⟨(R Z1014 u52 52),Z5417,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1950 u34 34),Z6446,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7088,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,⟨Z3618,(R Z7727 u89 89),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3699,(R Z7790 u118 118),(R u65 Z117 65)⟩,⟨(R u85 Z1083 85),Z5541,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z2006,(R Z6584 u118 118),Z2006,Z2006⟩,⟨Z2821,(R Z7125 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z320,Z4755,Z320,Z320⟩,⟨Z1316,Z5746,Z1316,Z1316⟩,⟨(R u98 Z2179 98),Z6746,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3038,(R Z7257 u74 74),Z3038,Z3038⟩⟩,⟨⟨(R u75 Z556 75),Z5064,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1535 32),(R Z6036 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,(R Z6876 u118 118),Z2334,Z2334⟩,⟨Z3234,Z7470,Z3234,Z3234⟩⟩,⟨⟨(R u75 Z761 75),Z5236,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1797,Z6322,Z1797,Z1797⟩,⟨(R u112 Z2477 112),Z7008,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3447,Z7598,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3763,Z7812,(R Z163 u3 3)⟩,⟨(R u85 Z1129 85),Z5586,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2028,Z6618,Z2028,Z2028⟩,⟨(R Z2865 u52 52),Z7156,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z348,Z4831,Z348,Z348⟩,⟨(R Z1383 u11 11),Z5825,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2229,Z6785,Z2229,Z2229⟩,⟨(R Z3077 u52 52),(R Z7276 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z618,Z5107,Z618,Z618⟩,⟨(R u32 Z1578 32),(R Z6104 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R (R Z6906 u74 74) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7496 u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5265,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1854 116),Z6368,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z7032,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3506,(R Z7624 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3854,(R Z7845 u118 118),(R u65 Z227 65)⟩,⟨Z1191,Z5671,Z1191,Z1191⟩,⟨(R u112 Z2070 112),(R Z6678 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2960 50),(R Z7194 u74 74),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z379,Z4901,Z379,Z379⟩,⟨(R u32 Z1430 32),Z5857,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R Z6807 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3132,(R Z7406 u118 118),Z3132,Z3132⟩⟩,⟨⟨Z659,Z5141,Z659,Z659⟩,⟨(R u32 Z1629 32),Z6160,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z6946,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3331,Z7535,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5306,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1911,Z6414,Z1911,Z1911⟩,⟨(R u116 Z2673 116),(R Z7071 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3564,(R Z7708 u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z277,Z3872,Z277,Z277⟩,⟨(R u96 Z1238 96),Z5704,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2130 u97 97),Z6717,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z2994 u114 114),(R Z7218 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z478,Z4992,Z478,Z478⟩,⟨Z1482,(R Z5964 u74 74),Z1482,Z1482⟩,⟨Z2306,(R Z6838 u89 89),Z2306,Z2306⟩,⟨Z3164,(R (R Z7439 u89 89) u118 118),Z3164,Z3164⟩⟩,⟨⟨Z689,Z5185,Z689,Z689⟩,⟨(R u96 Z1655 96),(R (R Z6214 u74 74) u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),Z6968,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3395,(R Z7559 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u116 Z1019 116),Z5459,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1957 98),(R Z6502 u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2749,Z7093,Z2749,Z2749⟩,⟨Z3645,(R Z7731 u89 89),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3656,Z7773,(R u65 Z25 65)⟩,⟨(R u116 Z1028 116),Z5501,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1978,(R (R Z6516 u89 89) u118 118),Z1978,Z1978⟩,⟨Z2795,Z7100,Z2795,Z2795⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨(R u96 Z1247 96),Z5720,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6726 u118 118),Z2136,Z2136⟩,⟨Z3005,(R Z7224 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R Z484 u9 9),Z5027,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u85 Z1506 85),Z5994,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2313,Z6853,Z2313,Z2313⟩,⟨Z3182,Z7454,Z3182,Z3182⟩⟩,⟨⟨(R Z720 u74 74),Z5203,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6224 u74 74),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),(R (R Z6987 u89 89) u118 118),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3417,Z7564,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3708,Z7795,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 (R Z1091 u81 81) 85),Z5563,(R u85 (R Z1091 u81 81) 85),(R u85 (R Z1091 u81 81) 85)⟩,⟨Z2016,Z6594,Z2016,Z2016⟩,⟨Z2830,(R Z7140 u118 118),Z2830,Z2830⟩⟩,⟨⟨Z329,Z4773,Z329,Z329⟩,⟨Z1351,Z5792,Z1351,Z1351⟩,⟨Z2203,(R Z6755 u74 74),Z2203,Z2203⟩,⟨Z3046,(R Z7263 u74 74),Z3046,Z3046⟩⟩,⟨⟨(R u75 Z561 75),Z5069,(R u75 Z561 75),(R u75 Z561 75)⟩,⟨(R u96 Z1556 96),Z6068,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,(R Z6884 u74 74),Z2340,Z2340⟩,⟨Z3256,(R Z7481 u118 118),Z3256,Z3256⟩⟩,⟨⟨(R u75 Z768 75),Z5253,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R Z1815 u97 97),Z6336,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u112 Z2482 112),Z7014,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3462,Z7605,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z185,Z3823,(R Z7823 u118 118),Z185⟩,⟨Z1167,Z5624,Z1167,Z1167⟩,⟨(R u48 Z2041 48),(R Z6636 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2921 113),(R Z7166 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z4851,Z353,Z353⟩,⟨(R u75 Z1403 75),Z5830,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2234 75),Z6792,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u116 Z3092 116),(R (R Z7286 u74 74) u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5120,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),(R Z6126 u89 89),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R Z6913 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3318,(R Z7513 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u50 Z903 50),Z5284,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u116 Z1863 116),Z6376,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2612 113),(R Z7040 u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3514,Z7630,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3859,Z7850,(R u65 Z238 65)⟩,⟨(R u32 Z1209 32),Z5684,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z6689,Z2083,Z2083⟩,⟨Z2965,(R Z7202 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z403,Z4912,Z403,Z403⟩,⟨(R u96 Z1445 96),Z5869,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),Z6814,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3147,Z7414,Z3147,Z3147⟩⟩,⟨⟨Z667,Z5146,Z667,Z667⟩,⟨(R u96 Z1644 96),(R Z6174 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R Z6954 u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,(R Z7541 u118 118),Z3341,Z3341⟩⟩,⟨⟨(R Z984 u81 81),Z5312,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1920 u97 97),Z6424,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7079,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3595,(R Z7714 u89 89),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3665,Z7778,(R u1 Z37 1)⟩,⟨Z1036,Z5513,Z1036,Z1036⟩,⟨Z1990,(R Z6526 u89 89),Z1990,Z1990⟩,⟨(R (R Z2808 u51 51) u53 53),Z7105,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z296 u66 66),Z3883,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5733,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2159,Z6734,Z2159,Z2159⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7240 u74 74) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z544 75),Z5057,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1520 32),(R Z6012 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z6859,Z2326,Z2326⟩,⟨(R Z3208 u118 118),Z7459,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z738,Z5224,Z738,Z738⟩,⟨Z1765,Z6300,Z1765,Z1765⟩,⟨(R u48 Z2467 48),(R Z6991 u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R Z7580 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z152,Z3735,Z7800,Z152⟩,⟨Z1114,Z5576,Z1114,Z1114⟩,⟨Z2020,Z6602,Z2020,Z2020⟩,⟨Z2834,Z7145,Z2834,Z2834⟩⟩,⟨⟨Z336,Z4781,Z336,Z336⟩,⟨(R (R Z1357 u74 74) u89 89),Z5810,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u75 Z2219 75),(R Z6761 u74 74),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3050,(R Z7268 u74 74),Z3050,Z3050⟩⟩,⟨⟨Z565,Z5075,Z565,Z565⟩,⟨(R u96 Z1560 96),Z6076,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,Z6892,Z2344,Z2344⟩,⟨Z3261,Z7486,Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5258,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6344,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u112 Z2487 112),Z7020,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,Z7610,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3828,Z7827,(R Z189 u66 66)⟩,⟨(R u85 Z1178 85),Z5631,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u48 Z2048 48),Z6642,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),Z7170,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z359,Z4874,Z359,Z359⟩,⟨(R Z1408 u89 89),Z5835,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2247 48),Z6798,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3109,(R Z7291 u74 74),Z3109,Z3109⟩⟩,⟨⟨Z650,Z5127,Z650,Z650⟩,⟨(R u96 Z1603 96),Z6140,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z6933,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3322,(R Z7518 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5290,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6392,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2616 113),(R Z7046 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3533,(R Z7698 u89 89),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z262,Z3863,Z262,Z262⟩,⟨(R u32 Z1218 32),Z5694,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6700,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2976,(R Z7208 u74 74),Z2976,Z2976⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4932,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u96 Z1452 96),Z5883,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R Z6830 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3153,Z7419,Z3153,Z3153⟩⟩,⟨⟨Z671,Z5160,Z671,Z671⟩,⟨(R u96 Z1648 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z6958,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3373,Z7545,Z3373,Z3373⟩⟩,⟨⟨Z989,Z5368,Z989,Z989⟩,⟨Z1928,Z6438,Z1928,Z1928⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7084 u89 89),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,⟨Z3615,(R (R Z7724 u89 89) u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3672,(R Z7787 u118 118),(R u1 Z43 1)⟩,⟨(R u85 Z1077 85),Z5531,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1995,Z6572,Z1995,Z1995⟩,⟨Z2815,(R Z7121 u89 89),Z2815,Z2815⟩⟩,⟨⟨Z308,Z4733,Z308,Z308⟩,⟨Z1309,Z5743,Z1309,Z1309⟩,⟨Z2168,Z6740,Z2168,Z2168⟩,⟨Z3032,(R (R Z7245 u74 74) u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u75 Z550 75),Z5061,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u32 Z1532 32),Z6026,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z6866,Z2330,Z2330⟩,⟨Z3226,Z7465,Z3226,Z3226⟩⟩,⟨⟨(R Z747 u11 11),Z5232,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6316,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7005,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3441,(R Z7586 u89 89),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z160,Z3760,(R Z7809 u118 118),Z160⟩,⟨(R u85 Z1124 85),Z5583,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2025,Z6614,Z2025,Z2025⟩,⟨Z2838,Z7151,Z2838,Z2838⟩⟩,⟨⟨Z345,Z4821,Z345,Z345⟩,⟨Z1362,Z5816,Z1362,Z1362⟩,⟨Z2226,Z6780,Z2226,Z2226⟩,⟨Z3056,(R (R Z7273 u74 74) u118 118),Z3056,Z3056⟩⟩,⟨⟨(R u75 Z599 75),Z5102,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1575 32),Z6092,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),Z6899,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7492,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5262,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u98 Z1848 98),(R Z6358 u89 89),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7029 u118 118),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3501,Z7615,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3832,Z7831,(R u65 Z221 65)⟩,⟨(R u85 Z1188 85),Z5652,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2064 112),Z6650,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2957 50),(R Z7189 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z375,Z4880,Z375,Z375⟩,⟨(R u32 Z1424 32),Z5852,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2254 48),Z6803,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7402,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z654,Z5138,Z654,Z654⟩,⟨(R u96 Z1607 96),(R Z6152 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z6941 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3326,Z7531,Z3326,Z3326⟩⟩,⟨⟨Z941,Z5303,Z941,Z941⟩,⟨Z1899,Z6400,Z1899,Z1899⟩,⟨(R u116 Z2664 116),(R Z7051 u74 74),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3559,(R Z7704 u89 89),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3869,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1232 96),Z5700,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2115,Z6710,Z2115,Z2115⟩,⟨Z2985,(R Z7213 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z475,Z4970,Z475,Z475⟩,⟨Z1466,Z5958,Z1466,Z1466⟩,⟨Z2303,(R Z6835 u89 89),Z2303,Z2303⟩,⟨Z3157,(R Z7435 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z679,Z5178,Z679,Z679⟩,⟨(R u96 Z1652 96),(R Z6202 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z6964,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,Z7550,Z3385,Z3385⟩⟩,⟨⟨(R Z1015 u52 52),Z5427,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u98 Z1951 98),Z6448,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u50 Z2745 50),(R Z7090 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3619,(R Z7728 u89 89),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3701,Z7791,(R u65 Z118 65)⟩,⟨(R u85 Z1084 85),Z5551,(R u85 Z1084 85),(R u85 Z1084 85)⟩,⟨Z2007,Z6586,Z2007,Z2007⟩,⟨Z2822,(R Z7126 u89 89),Z2822,Z2822⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4757,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1317,Z5749,Z1317,Z1317⟩,⟨(R Z2185 u74 74),(R Z6749 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3041,(R Z7258 u74 74),Z3041,Z3041⟩⟩,⟨⟨(R u75 Z557 75),Z5065,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1546 96),Z6042,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,(R Z6877 u118 118),Z2335,Z2335⟩,⟨Z3235,Z7471,Z3235,Z3235⟩⟩,⟨⟨(R u75 Z762 75),Z5239,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨Z1798,Z6324,Z1798,Z1798⟩,⟨(R u112 Z2478 112),Z7009,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3449,(R Z7600 u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3764,Z7813,(R Z164 u3 3)⟩,⟨Z1133,Z5591,Z1133,Z1133⟩,⟨Z2029,Z6620,Z2029,Z2029⟩,⟨(R Z2866 u52 52),Z7157,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z349,Z4837,Z349,Z349⟩,⟨(R Z1385 u11 11),Z5826,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u75 Z2230 75),Z6786,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R Z3078 u52 52),(R Z7277 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z621,Z5110,Z621,Z621⟩,⟨(R u32 Z1579 32),Z6110,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),(R Z6908 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7497,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z5266,Z883,Z883⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6370,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7034,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3508,(R Z7625 u118 118),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3855,(R Z7846 u118 118),(R u65 Z231 65)⟩,⟨Z1192,Z5679,Z1192,Z1192⟩,⟨(R u112 Z2071 112),(R Z6680 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2961 50),(R Z7195 u74 74),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z380,Z4903,Z380,Z380⟩,⟨(R u32 Z1431 32),Z5859,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),Z6809,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3133,Z7407,Z3133,Z3133⟩⟩,⟨⟨Z660,Z5142,Z660,Z660⟩,⟨(R u32 Z1633 32),Z6162,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),(R Z6948 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3333,Z7536,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5307,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1912,Z6416,Z1912,Z1912⟩,⟨(R u116 Z2674 116),Z7073,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3566,(R Z7709 u89 89),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z282,Z3873,Z282,Z282⟩,⟨(R u96 Z1241 96),Z5705,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2131 u97 97),Z6718,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z2996 u114 114),(R Z7219 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z479,Z5001,Z479,Z479⟩,⟨Z1485,Z5970,Z1485,Z1485⟩,⟨Z2308,Z6848,Z2308,Z2308⟩,⟨Z3166,(R Z7441 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R u96 Z1656 96),(R (R Z6215 u74 74) u118 118),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),Z6970,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3397,(R Z7560 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u116 Z1022 116),Z5473,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1963 98),(R Z6504 u89 89),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2750,Z7094,Z2750,Z2750⟩,⟨Z3647,(R Z7732 u89 89),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3660,Z7774,(R u65 Z28 65)⟩,⟨Z1029,Z5505,Z1029,Z1029⟩,⟨Z1980,(R Z6518 u89 89),Z1980,Z1980⟩,⟨Z2796,(R Z7102 u118 118),Z2796,Z2796⟩⟩,⟨⟨Z293,Z3879,Z293,Z293⟩,⟨Z1255,Z5727,Z1255,Z1255⟩,⟨Z2140,Z6728,Z2140,Z2140⟩,⟨Z3006,(R Z7225 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z539 75),Z5028,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨(R u85 Z1507 85),Z5996,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2314,Z6854,Z2314,Z2314⟩,⟨Z3184,(R Z7456 u118 118),Z3184,Z3184⟩⟩,⟨⟨Z721,Z5211,Z721,Z721⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R Z6226 u74 74),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2458 48),(R Z6988 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3418,Z7565,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3713,Z7796,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 (R Z1093 u81 81) 85),Z5564,(R u85 (R Z1093 u81 81) 85),(R u85 (R Z1093 u81 81) 85)⟩,⟨Z2017,Z6596,Z2017,Z2017⟩,⟨Z2831,Z7142,Z2831,Z2831⟩⟩,⟨⟨Z332,Z4775,Z332,Z332⟩,⟨(R (R Z1354 u74 74) u89 89),Z5794,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2212 u11 11),(R Z6756 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3047,(R Z7264 u74 74),Z3047,Z3047⟩⟩,⟨⟨(R u75 Z562 75),Z5070,(R u75 Z562 75),(R u75 Z562 75)⟩,⟨(R u96 Z1557 96),Z6069,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,Z6887,Z2341,Z2341⟩,⟨Z3258,(R Z7482 u118 118),Z3258,Z3258⟩⟩,⟨⟨(R u75 Z769 75),Z5254,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R Z1817 u97 97),Z6338,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u112 Z2483 112),(R Z7017 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3463,(R Z7607 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z186,Z3824,(R Z7824 u118 118),Z186⟩,⟨Z1168,Z5627,Z1168,Z1168⟩,⟨(R u48 Z2044 48),Z6637,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),Z7167,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z354,Z4854,Z354,Z354⟩,⟨Z1404,Z5831,Z1404,Z1404⟩,⟨(R u75 Z2235 75),Z6793,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3101,(R Z7287 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5122,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6128 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z6914 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3319,(R Z7514 u89 89),Z3319,Z3319⟩⟩,⟨⟨(R Z904 u17 17),Z5287,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1871,(R Z6384 u118 118),Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R (R Z7042 u74 74) u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3527,Z7631,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3860,Z7852,(R u85 (R u65 Z239 65) 85)⟩,⟨(R u32 Z1210 32),Z5685,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,Z6691,Z2084,Z2084⟩,⟨(R u50 Z2966 50),(R (R Z7204 u74 74) u89 89),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z404,Z4916,Z404,Z404⟩,⟨(R u96 Z1446 96),Z5870,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),Z6815,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3150,Z7415,Z3150,Z3150⟩⟩,⟨⟨Z668,Z5147,Z668,Z668⟩,⟨(R u96 Z1645 96),(R Z6178 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),Z6955,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,Z7542,Z3351,Z3351⟩⟩,⟨⟨(R Z985 u81 81),Z5345,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1922 u97 97),(R Z6430 u118 118),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7080,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3596,(R Z7715 u89 89),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3666,Z7779,(R u1 Z38 1)⟩,⟨(R u85 Z1070 85),Z5524,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1991,(R Z6528 u89 89),Z1991,Z1991⟩,⟨(R (R Z2810 u51 51) u53 53),Z7106,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z298 u66 66),Z3884,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5738,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2162 u34 34),Z6735,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7241 u74 74) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u75 Z545 75),Z5058,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1522 32),Z6016,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z6860,Z2327,Z2327⟩,⟨(R Z3210 u118 118),Z7460,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z739,Z5227,Z739,Z739⟩,⟨Z1770,(R Z6306 u89 89),Z1770,Z1770⟩,⟨(R u48 Z2471 48),Z7001,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,(R Z7581 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z153,Z3756,Z7801,Z153⟩,⟨Z1115,Z5577,Z1115,Z1115⟩,⟨Z2021,Z6604,Z2021,Z2021⟩,⟨Z2835,(R Z7147 u118 118),Z2835,Z2835⟩⟩,⟨⟨Z340,Z4782,Z340,Z340⟩,⟨(R (R Z1358 u74 74) u89 89),Z5813,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2223,(R Z6762 u74 74),Z2223,Z2223⟩,⟨Z3051,(R Z7269 u74 74),Z3051,Z3051⟩⟩,⟨⟨(R Z588 u11 11),Z5077,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1561 96),(R Z6084 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,Z6894,Z2345,Z2345⟩,⟨Z3262,Z7487,Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5259,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u98 Z1845 98),Z6346,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2511 113),Z7021,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,Z7611,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3829,Z7828,(R Z190 u66 66)⟩,⟨(R u85 Z1185 85),Z5645,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2050 48),Z6644,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2936 113),Z7171,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z365,Z4875,Z365,Z365⟩,⟨Z1413,Z5836,Z1413,Z1413⟩,⟨(R u48 Z2248 48),Z6799,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R Z7292 u74 74),Z3115,Z3115⟩⟩,⟨⟨Z651,Z5129,Z651,Z651⟩,⟨(R u96 Z1604 96),Z6142,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R Z6935 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3323,(R Z7519 u89 89),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5291,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6394,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2617 113),(R (R Z7048 u74 74) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3553,(R (R Z7700 u89 89) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z263,Z3864,Z263,Z263⟩,⟨(R u32 Z1219 32),Z5696,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6702,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,(R (R Z7210 u74 74) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z450 65),Z4933,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1456 96),(R Z5934 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2286 112),(R Z6831 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3154,Z7420,Z3154,Z3154⟩⟩,⟨⟨Z676,Z5163,Z676,Z676⟩,⟨(R u96 Z1649 96),(R (R Z6192 u74 74) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),(R Z6960 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R Z7547 u118 118),Z3375,Z3375⟩⟩,⟨⟨Z990,Z5389,Z990,Z990⟩,⟨Z1934,Z6440,Z1934,Z1934⟩,⟨(R u113 Z2724 113),Z7086,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3616,(R (R Z7725 u89 89) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3675,(R Z7788 u118 118),(R u65 Z115 65)⟩,⟨(R u85 Z1078 85),Z5537,(R u85 Z1078 85),(R u85 Z1078 85)⟩,⟨Z1996,Z6574,Z1996,Z1996⟩,⟨Z2817,(R (R Z7123 u89 89) u118 118),Z2817,Z2817⟩⟩,⟨⟨Z309,Z4743,Z309,Z309⟩,⟨Z1312,Z5744,Z1312,Z1312⟩,⟨(R u98 Z2170 98),(R Z6743 u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3035,(R (R Z7246 u74 74) u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u75 Z551 75),Z5062,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨(R u32 Z1533 32),Z6028,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,Z6867,Z2332,Z2332⟩,⟨Z3228,Z7466,Z3228,Z3228⟩⟩,⟨⟨Z748,Z5233,Z748,Z748⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6318,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z7006,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3445,(R Z7587 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3761,(R Z7810 u118 118),Z161⟩,⟨(R u85 Z1126 85),Z5584,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2026,Z6616,Z2026,Z2026⟩,⟨Z2839,(R Z7153 u118 118),Z2839,Z2839⟩⟩,⟨⟨Z346,Z4822,Z346,Z346⟩,⟨Z1371,Z5823,Z1371,Z1371⟩,⟨Z2227,(R Z6782 u89 89),Z2227,Z2227⟩,⟨(R Z3073 u52 52),(R Z7274 u74 74),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R u75 Z600 75),Z5103,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1576 32),Z6100,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R Z6903 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7493,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5263,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1850 116),Z6365,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7030 u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3503,Z7617,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3849,(R Z7843 u118 118),(R u65 Z225 65)⟩,⟨(R u85 Z1189 85),Z5658,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2065 112),Z6652,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2958,(R (R Z7191 u74 74) u89 89),Z2958,Z2958⟩⟩,⟨⟨Z377,Z4882,Z377,Z377⟩,⟨(R u32 Z1425 32),Z5855,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),Z6804,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7403,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z656,Z5139,Z656,Z656⟩,⟨(R u96 Z1608 96),Z6156,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),Z6943,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3327,Z7532,Z3327,Z3327⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5304,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1901,(R Z6406 u89 89),Z1901,Z1901⟩,⟨(R u116 Z2671 116),Z7068,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3560,(R Z7705 u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3870,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1235 96),Z5701,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2116,Z6712,Z2116,Z2116⟩,⟨Z2988,(R Z7214 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z476,Z4979,Z476,Z476⟩,⟨Z1476,Z5960,Z1476,Z1476⟩,⟨Z2304,(R Z6836 u89 89),Z2304,Z2304⟩,⟨Z3158,(R Z7436 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z680,Z5183,Z680,Z680⟩,⟨(R u96 Z1653 96),(R Z6206 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),(R Z6966 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3393,Z7551,Z3393,Z3393⟩⟩,⟨⟨Z1016,Z5429,Z1016,Z1016⟩,⟨Z1954,(R Z6498 u89 89),Z1954,Z1954⟩,⟨(R u50 Z2746 50),Z7091,(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3620,(R Z7729 u89 89),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3703,Z7792,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1088 85),Z5558,(R u85 Z1088 85),(R u85 Z1088 85)⟩,⟨Z2010,Z6588,Z2010,Z2010⟩,⟨Z2823,(R Z7127 u89 89),Z2823,Z2823⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4760,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1327,Z5785,Z1327,Z1327⟩,⟨Z2189,(R Z6750 u74 74),Z2189,Z2189⟩,⟨Z3042,(R (R Z7260 u74 74) u118 118),Z3042,Z3042⟩⟩,⟨⟨(R u75 Z558 75),Z5066,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1547 96),Z6052,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,Z6879,Z2336,Z2336⟩,⟨Z3248,Z7472,Z3248,Z3248⟩⟩,⟨⟨(R u75 Z763 75),Z5240,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1812 u97 97),(R Z6330 u118 118),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2479 112),(R Z7011 u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3820,Z7815,Z173⟩,⟨Z1138,Z5597,Z1138,Z1138⟩,⟨(R u48 Z2032 48),Z6622,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2872 116),(R Z7163 u118 118),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z350,Z4839,Z350,Z350⟩,⟨(R u75 Z1394 75),Z5827,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2231 75),(R Z6788 u118 118),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u116 Z3080 116),(R (R Z7283 u74 74) u118 118),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z622,Z5115,Z622,Z622⟩,⟨(R u32 Z1580 32),Z6112,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R Z6909 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7498,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z897,Z5267,Z897,Z897⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6373,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7035,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3509,(R Z7626 u118 118),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3856,(R Z7847 u118 118),(R u85 (R u65 Z232 65) 85)⟩,⟨Z1193,Z5681,Z1193,Z1193⟩,⟨(R u112 Z2073 112),(R Z6684 u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R (R Z7197 u74 74) u118 118),Z2962,Z2962⟩⟩,⟨⟨Z383,Z4904,Z383,Z383⟩,⟨(R u32 Z1432 32),Z5864,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),Z6810,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3141,Z7408,Z3141,Z3141⟩⟩,⟨⟨Z663,Z5143,Z663,Z663⟩,⟨(R u32 Z1636 32),Z6164,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2403 48),Z6950,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3335,Z7537,Z3335,Z3335⟩⟩,⟨⟨Z967,Z5308,Z967,Z967⟩,⟨Z1917,Z6418,Z1917,Z1917⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7075,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3572,(R Z7710 u89 89),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z283,Z3874,Z283,Z283⟩,⟨(R u96 Z1242 96),Z5706,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2133 u97 97),(R Z6720 u89 89),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z2997 u114 114),(R Z7220 u74 74),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z480 u9 9),Z5003,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1490 u21 21),Z5974,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2310,Z6849,Z2310,Z2310⟩,⟨Z3175,(R Z7442 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z697,Z5189,Z697,Z697⟩,⟨(R u96 Z1657 96),(R (R Z6216 u74 74) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R Z6983 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3399,Z7561,Z3399,Z3399⟩⟩,⟨⟨(R u116 Z1024 116),Z5476,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u98 Z1968 98),(R Z6506 u89 89),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u50 Z2752 50),(R Z7096 u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3649,Z7769,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36920 ok36920)
