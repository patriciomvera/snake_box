import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s38586 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3506477) (lf 945866977925742612) (lf 1106053)) (node (lf 1342130966965354539) (lf 6346436649659320827928) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 114912455614661) (lf 8043699252721969889338) (lf 114912455614661) (lf 114912455614661)) (node (lf 15436906690) (lf 945849388893880362) (lf 15436906690) (lf 15436906690))) (node (node (lf 1207006484530167821) (lf 3260771) (lf 7748398213060121411620) (lf 1207006484530167821)) (node (lf 7583703057) (lf 9371765730346996776988) (lf 7583703057) (lf 7583703057)) (node (lf 14027448463) (lf 9372062998708729348180) (lf 14027448463) (lf 14027448463)) (node (lf 8255332435) (lf 747672307484540936) (lf 8255332435) (lf 8255332435))) (node (node (lf 5704491029) (lf 954870334661230632) (lf 9224480015829785559082) (lf 5704491029)) (node (lf 12416622761) (lf 9298086841542593069086) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716100) (lf 945844441829752844) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1153058410315055288) (lf 765688905285713932) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 270361) (lf 7379472327789397770256) (lf 270361) (lf 270361)) (node (lf 516153) (lf 9298239969427482083368) (lf 516153) (lf 516153)) (node (lf 1126021967331868874) (lf 93469293232154) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105599) (lf 6272640660667535507470) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 1098968476816801818) (lf 11208302727)) (node (lf 97318390292645) (lf 9371783742546483036184) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188956235) (lf 9372080998813587701818) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8120770601) (lf 909835987185123398) (lf 8120770601) (lf 8120770601))) (node (node (lf 1171471) (lf 3277173) (lf 9224281854147646013476) (lf 1171471)) (node (lf 1523894) (lf 8043699236229295472668) (lf 1523894) (lf 1523894)) (node (lf 5436448785) (lf 9372081032898448162936) (lf 5436448785) (lf 5436448785)) (node (lf 136905641074869) (lf 6272640657369000624136) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 117659959230598) (lf 981897981551394894) (lf 9076743949046417866822) (lf 117659959230598)) (node (lf 138001394393259) (lf 7379481348182792060968) (lf 138001394393259) (lf 138001394393259)) (node (lf 14430134471) (lf 765700456868823054) (lf 14430134471) (lf 14430134471)) (node (lf 69827243499579) (lf 9224110704167666089996) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413499013) (lf 7379517363785671557136) (lf 99517413499013) (lf 99517413499013)) (node (lf 1450145) (lf 9372080991117006307372) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 141303619682330) (lf 16980353229) (lf 16980353229)) (node (lf 3211529) (lf 9076897040647423164430) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3195211) (lf 1107978974740693018) (lf 92918464454791)) (node (lf 6936768500368374268044) (lf 6420178592157042720796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132458639373) (lf 9150566955237920948296) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980222125) (lf 1157560358258262098) (lf 16980222125) (lf 16980222125))) (node (node (lf 7600770206283894702214) (lf 3375485) (lf 9076680881059448520742) (lf 7600770206283894702214)) (node (lf 1499191) (lf 7379454321087469649950) (lf 1499191) (lf 1499191)) (node (lf 63227757764691) (lf 747686057956655112) (lf 63227757764691) (lf 63227757764691)) (node (lf 69826975260759) (lf 9224254817156718952456) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6107144219) (lf 9297843639466133225488) (lf 6107144219) (lf 6107144219)) (node (lf 12685107373) (lf 8043618178033072422952) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 90170758299668) (lf 14564384981) (lf 14564384981)) (node (lf 68727732084797) (lf 9076689873965052117004) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 127005875314855) (lf 7896125277042280857616) (lf 127005875314855) (lf 127005875314855)) (node (lf 125907840344261) (lf 9298086850338686091310) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070879) (lf 1157536165915082788) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 891802890870751252) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454317793767399558) (lf 3473751) (lf 1098993765584617498) (lf 7379454317793767399558)) (node (lf 11745452199) (lf 9371702679952213475356) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 9372081008709192351820) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084739278) (lf 639585915622244360) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 97316511015053) (lf 927848735286345744) (lf 7748515309948968140842) (lf 97316511015053)) (node (lf 12819292327) (lf 8043600158137004769310) (lf 12819292327) (lf 12819292327)) (node (lf 48933972254741) (lf 1157562552315494408) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144050661371723990) (lf 9002650696090946486284) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 990895282853224588) (lf 7526983229984559317008) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228309023) (lf 9150512894450206359592) (lf 4228309023) (lf 4228309023)) (node (lf 50033349713947) (lf 141300800765972) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186634616894) (lf 945833992576466958) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101716168335525) (lf 6198808653873847435288) (lf 101716168335525) (lf 101716168335525)) (node (lf 113812943986823) (lf 7822320307239519846454) (lf 113812943986823) (lf 113812943986823)) (node (lf 1826977) (lf 1157536166049300518) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 909820588183601172) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 1098993765584617492) (lf 1597575)) (node (lf 102815948431499) (lf 7822176175558769311768) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 9150512904345811009594) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 1107978977626996778) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3211625) (lf 7305793448880598712356) (lf 95117487743109)) (node (lf 16174686383) (lf 7822257242551085383708) (lf 16174686383) (lf 16174686383)) (node (lf 122609439694991) (lf 9150666042126304673878) (lf 122609439694991) (lf 122609439694991)) (node (lf 64329148440629) (lf 909801896485797896) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801155093) (lf 981891932828155950) (lf 7748542345840383574084) (lf 46732801155093)) (node (lf 16711622825) (lf 9298122870339612098590) (lf 16711622825) (lf 16711622825)) (node (lf 65427317907527) (lf 1098966829160628236) (lf 65427317907527) (lf 65427317907527)) (node (lf 69827377979499) (lf 945832893064888332) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319065) (lf 7895981161854204739600) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9372080988917983051816) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 141300398063642) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 7305793436785970806798) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 882796790993436698) (lf 13355835527)) (node (lf 95119232770189) (lf 8855337958876459368472) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221707) (lf 9150512912042392404040) (lf 120410282221707) (lf 120410282221707)) (node (lf 197920146653224) (lf 945864782056669254) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 43433863667727) (lf 3211639) (lf 9076897052742051069988) (lf 43433863667727)) (node (lf 64325524299797) (lf 9298086840443081441308) (lf 64325524299797) (lf 64325524299797)) (node (lf 14027448525) (lf 93469293944874) (lf 14027448525) (lf 14027448525)) (node (lf 134705544077493) (lf 7748380183268449107976) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846089) (lf 1135026965952036954) (lf 9224480031222948347974) (lf 48932092846089)) (node (lf 16845856939) (lf 9150368779262130241576) (lf 16845856939) (lf 16845856939)) (node (lf 16577650887) (lf 891801246435426318) (lf 16577650887) (lf 16577650887)) (node (lf 114248139087094465260372026) (lf 7748380185467472363532) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1026915284316102788) (lf 7896044212248988041232) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1614019) (lf 7600896323561772761134) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 137449758998554) (lf 6376087631) (lf 6376087631)) (node (lf 3293453) (lf 91262015455252) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110510650499205) (lf 3391821) (lf 945863679390810138) (lf 110510650499205)) (node (lf 34637770743847) (lf 8043492070646436053020) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432139) (lf 9298276015816687157320) (lf 14027432139) (lf 14027432139)) (node (lf 138554572898476) (lf 1157562559697469558) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7600842271574514024582) (lf 3473789) (lf 9076689888258703278118) (lf 7600842271574514024582)) (node (lf 1396180759832100919) (lf 9297915704756752678942) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 7718232147) (lf 882780302412906504) (lf 7718232147) (lf 7718232147)) (node (lf 13798732086666477846614) (lf 7748542312855034740744) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 50031738740763) (lf 6420169578360718196752) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 9371783751342576058408) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 93461307203604) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227422780) (lf 9076743917160580661260) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1035923583082487942) (lf 8043708236831480463376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182341) (lf 9298122879135705120814) (lf 125908377182341) (lf 125908377182341)) (node (lf 14966972575) (lf 1157560355171254308) (lf 14966972575) (lf 14966972575)) (node (lf 3440925) (lf 1107975676205760532) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624254603) (lf 3473755) (lf 1126034055449444378) (lf 13624254603)) (node (lf 12819226791) (lf 7527046286976412385308) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 9371927887421373104206) (lf 1695823) (lf 1695823)) (node (lf 139653413453998) (lf 7748272096877392019464) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 6493974569610265067656) (lf 878288799225069596) (lf 7453376411968333201450) (lf 6493974569610265067656)) (node (lf 3825655849) (lf 9297996769550045495326) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 88520081489932) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050110474928310) (lf 738667307118788620) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551816850933027127310) (lf 6346436645261274316816) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 8523341855) (lf 9150539916047970631720) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 141303619682324) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204578889951) (lf 738668406630465550) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 6789194545579406164104) (lf 7822122132363240767512) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466157489772093634) (lf 7822347328837284118582) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810593) (lf 1157559255793827878) (lf 1810593) (lf 1810593)) (node (lf 3227943) (lf 1125993373518610452) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 11074084997) (lf 3522871) (lf 1126034055449444372) (lf 11074084997)) (node (lf 102266125508746) (lf 7379481339386699038744) (lf 102266125508746) (lf 102266125508746)) (node (lf 936859236700815496) (lf 9150566947541339553850) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1892551) (lf 1157533969039278148) (lf 1892551) (lf 1892551))) (node (node (lf 112711552835717) (lf 3285391) (lf 7453376408669798318116) (lf 112711552835717)) (node (lf 11879653521) (lf 9371783744745506291740) (lf 11879653521) (lf 11879653521)) (node (lf 14966972559) (lf 9298239996915272777818) (lf 14966972559) (lf 14966972559)) (node (lf 68727329169461) (lf 1125974681820807176) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282175623) (lf 981891933633462330) (lf 9076743947946906239044) (lf 12282175623)) (node (lf 67624059232299) (lf 9298140884738121613342) (lf 67624059232299) (lf 67624059232299)) (node (lf 119311441748167) (lf 88520215658510) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732068411) (lf 6125057699778824273932) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 1315079681447624741) (lf 7527055287578597376016) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105535) (lf 7895990184446622285868) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 141300800765978) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 7748524301755060109326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 3342661) (lf 1098969576328445978) (lf 1122313)) (node (lf 11611234445) (lf 9371873814539030609944) (lf 11611234445) (lf 11611234445)) (node (lf 981896882577490058) (lf 9298113886230101524552) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980517093) (lf 1126008769299300422) (lf 16980517093) (lf 16980517093))) (node (node (lf 87420906365067) (lf 3408249) (lf 7305676356389798494246) (lf 87420906365067)) (node (lf 12416622757) (lf 8855419025868775440412) (lf 12416622757) (lf 12416622757)) (node (lf 14027432137) (lf 1157503178686709768) (lf 14027432137) (lf 14027432137)) (node (lf 1117027413064843444) (lf 7453250292487068925960) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12416393353) (lf 5756068777307456864272) (lf 9076897073632771997770) (lf 12416393353)) (node (lf 4094124061) (lf 9371756729744811786280) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 945833992576573454) (lf 5973401673) (lf 5973401673)) (node (lf 140204578660539) (lf 7748398199865981878284) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 30239724216359) (lf 7527172381168909221904) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 9297996778346138517550) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 1157516374705487908) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 111055640674324) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001391241) (lf 3162451) (lf 909835981346619418) (lf 92919001391241)) (node (lf 11142112670088899641358) (lf 6420223628153316507676) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 112713566560397) (lf 9298113888429124780108) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175128751) (lf 6051162634893771505672) (lf 16175128751) (lf 16175128751))) (node (node (lf 44531361898509) (lf 3383707) (lf 9002956955159259398182) (lf 44531361898509)) (node (lf 16577405111) (lf 8043555122140730982430) (lf 16577405111) (lf 16577405111)) (node (lf 981902380739748034) (lf 909815644542287880) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 140204444672231) (lf 9224317867551502254088) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 85835946946058649289785356) (lf 7822122127965194256400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 7896107275837910876200) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 107762944606228) (lf 14564270233) (lf 14564270233)) (node (lf 16980599005) (lf 9224479999337111142412) (lf 16980599005) (lf 16980599005))) (node (node (lf 22542605918217) (lf 7896161305839299887120) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 9150666020136072118318) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761945) (lf 1157518573862993958) (lf 761945) (lf 761945)) (node (lf 3408159) (lf 891803990382395412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 909820592747806859) (lf 3440993) (lf 7305658340891777351716) (lf 909820592747806859)) (node (lf 1450033) (lf 7379481341585722294300) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 9372081009808703979598) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974449) (lf 765686706262409224) (lf 1974449) (lf 1974449))) (node (node (lf 7674638256168252833928) (lf 981891931620196380) (lf 7748542331546732412970) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 8043681222930297585694) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 747686058225090572) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147449) (lf 891789696731086860) (lf 8121147449) (lf 8121147449))) (node (node (lf 10551960982613844549646) (lf 7600815242275805528080) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325179) (lf 8855401018067335692328) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 141304022384660) (lf 138003676356819) (lf 138003676356819)) (node (lf 17114783935) (lf 891790796242763790) (lf 17114783935) (lf 17114783935))) (node (node (lf 828759099802173576) (lf 9150287705672744402968) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 8486466157489704943750) (lf 9371900852629469298742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105553) (lf 882798996258062378) (lf 2105553) (lf 2105553)) (node (lf 3457321) (lf 1098986069003108372) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 13221798021) (lf 3375425) (lf 882795691481792538) (lf 13221798021)) (node (lf 24741897609229) (lf 7600896311467144855576) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9298239979323086733370) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1157540566109143108) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 9224263839749136498724) (lf 7527046280383705464964)) (node (lf 12550856885) (lf 7896107269240841109532) (lf 12550856885) (lf 12550856885)) (node (lf 7583965263) (lf 9372081016405773746266) (lf 7583965263) (lf 7583965263)) (node (lf 139104933028053) (lf 7453223270889304653832) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429905031) (lf 1144024269602144328) (lf 9224480030123436720196) (lf 14429905031)) (node (lf 67623924883483) (lf 9372080983420424912926) (lf 67623924883483) (lf 67623924883483)) (node (lf 122609976631495) (lf 738678859104550926) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243696219) (lf 7453223273088327909388) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 99517413531813) (lf 8043564121643404345360) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 7822338316140471222316) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 141301337702426) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 7748542316153569624078) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926082057) (lf 3260743) (lf 891806189405683738) (lf 40134926082057)) (node (lf 103915460010125) (lf 9298239960631389061144) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921869) (lf 9150548940839411433544) (lf 44535388921869) (lf 44535388921869)) (node (lf 16980517037) (lf 1157559258209747018) (lf 16980517037) (lf 16980517037))) (node (node (lf 113811198697611) (lf 3187075) (lf 9224137740059081523238) (lf 113811198697611)) (node (lf 16443154597) (lf 9372026939125384740892) (lf 16443154597) (lf 16443154597)) (node (lf 14027399313) (lf 141296371187720) (lf 14027399313) (lf 14027399313)) (node (lf 66528440377399) (lf 7305793433487435923464) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 2080612379) (lf 7600743184681767469072) (lf 9224471030620763357266) (lf 2080612379)) (node (lf 8389107765) (lf 9297978760649094119464) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 1157559254183215118) (lf 5973385241) (lf 5973385241)) (node (lf 138555311210682) (lf 9076680866765797359628) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 161631833489447) (lf 8855337954478412857360) (lf 161631833489447) (lf 161631833489447)) (node (lf 178125984563269) (lf 9150485876150976970798) (lf 178125984563269) (lf 178125984563269)) (node (lf 8523603999) (lf 1157532867380150308) (lf 8523603999) (lf 8523603999)) (node (lf 3391763) (lf 137447140966420) (lf 3391763) (lf 3391763)))) (node (node (node (lf 6198790635083801870468) (lf 3490133) (lf 1126008766681628698) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 7822176177757792567324) (lf 11879702695) (lf 11879702695)) (node (lf 14027432133) (lf 9298140910026889052236) (lf 14027432133) (lf 14027432133)) (node (lf 17114652879) (lf 7453115184498247565320) (lf 17114652879) (lf 17114652879))) (node (node (lf 82209907429036952849072140) (lf 3506559) (lf 9224471006431507546150) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 7379508364282998194206) (lf 16577454263) (lf 16577454263)) (node (lf 1744981) (lf 1157559253780561928) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 639588114242846732) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 85837127663781805736230924) (lf 6198817656675055681552) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341807) (lf 9298059825442386935848) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978131) (lf 141300532297748) (lf 67626206978131) (lf 67626206978131)) (node (lf 2089087) (lf 765690004797292558) (lf 2089087) (lf 2089087))) (node (node (lf 2751782921) (lf 9298140877041540218896) (lf 2751782921) (lf 2751782921)) (node (lf 179225630408775) (lf 9371864822732938641460) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827037) (lf 891803996489564198) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 1107976775717404692) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42334217707533) (lf 3539297) (lf 9076545771971115532324) (lf 42334217707533)) (node (lf 7583703087) (lf 7895990175650529263644) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 9150666041026793046100) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255348851) (lf 945830694041583624) (lf 8255348851) (lf 8255348851))) (node (node (lf 150638596145172) (lf 954870333990141982) (lf 9076743933653255077930) (lf 150638596145172)) (node (lf 12416639157) (lf 8043699237328807100446) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 891801246301208588) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 136905641107641) (lf 1107962482066096140) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 999903581619609742) (lf 9150341744470226436112) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819226783) (lf 8855419032465845207080) (lf 12819226783) (lf 12819226783)) (node (lf 999920078253867210) (lf 141298250317850) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056895) (lf 1125977980355690510) (lf 1056895) (lf 1056895))) (node (node (lf 58827026571307) (lf 7379409281792660979736) (lf 58827026571307) (lf 58827026571307)) (node (lf 40136939708425) (lf 8855337977568157040698) (lf 40136939708425) (lf 40136939708425)) (node (lf 23757471850) (lf 909820594022334506) (lf 23757471850) (lf 23757471850)) (node (lf 3309867) (lf 945864778902454292) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 1138821) (lf 3522863) (lf 1098989367538040852) (lf 1138821)) (node (lf 1342130966965370923) (lf 6420223625954293252120) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 119310502125765) (lf 9371864826031473524794) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 1157540564364312618) (lf 2007269) (lf 2007269))) (node (node (lf 95117487743115) (lf 3309923) (lf 9002776810074652622884) (lf 95117487743115)) (node (lf 11879702701) (lf 7379535384781250838556) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 9372081013107238862932) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 765686706262458376) (lf 2007157) (lf 2007157))) (node (node (lf 5704687637) (lf 981891932425502760) (lf 7748524331441874059332) (lf 5704687637)) (node (lf 12416622745) (lf 9371873817837565493278) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 945832896219463692) (lf 1761367) (lf 1761367)) (node (lf 1153058410180837560) (lf 882782497342177292) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 270353) (lf 7527046280379342618640) (lf 270353) (lf 270353)) (node (lf 516145) (lf 9372026945722454507560) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 93467145748506) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 7231871352502177021966) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 1107975676205760538) (lf 13355786375)) (node (lf 97318390292621) (lf 7527172385566955733016) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486246157188972619) (lf 9298077857433082495048) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 197920146980936) (lf 1157536168196784198) (lf 197920146980936) (lf 197920146980936))) (node (node (lf 25840603766799) (lf 3309941) (lf 9002956954059747770404) (lf 25840603766799)) (node (lf 1482805) (lf 9298077833243826683932) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 88520082333708) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461525) (lf 7231871349203642138632) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117659959279750) (lf 981901280086278228) (lf 9224317901636362715206) (lf 117659959279750)) (node (lf 12819325099) (lf 7822203205952626606120) (lf 12819325099) (lf 12819325099)) (node (lf 16577650899) (lf 1157518572252381198) (lf 16577650899) (lf 16577650899)) (node (lf 67627683373115) (lf 6272640659568023879692) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 125906229502117) (lf 7527109330774125920272) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105521) (lf 7379508373079091216430) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 135250735710234) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 9224470993237368012814) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110512261111943) (lf 3244363) (lf 1125993373518610458) (lf 110512261111943)) (node (lf 1433647) (lf 6862900449926877265948) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 9150666034429723279432) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 138554573095116) (lf 1157562557281550418) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 9224254833649393369126) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 7822176178857304195102) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 765700456466169864) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 7748524298456525225992) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 50031738724379) (lf 5829873768000938803216) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 8855274917277769089064) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 141298250317844) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227619420) (lf 9224263826554996965388) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 127004935774343) (lf 9371864802941729341456) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713432342661) (lf 9371873826633658515502) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967038159) (lf 945846092506480676) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 909817289648668692) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7379454317793767399556) (lf 3490135) (lf 1108000964973576218) (lf 7379454317793767399556)) (node (lf 105015105904783) (lf 6420241642551826022428) (lf 105015105904783) (lf 105015105904783)) (node (lf 13758931085) (lf 9298122896727891165262) (lf 13758931085) (lf 13758931085)) (node (lf 139654084739246) (lf 6051171642093026263048) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 114908697059469) (lf 981891930814890000) (lf 9002893906963499352106) (lf 114908697059469)) (node (lf 16577454263) (lf 7600896314765679738910) (lf 16577454263) (lf 16577454263)) (node (lf 64327135043605) (lf 725157614727577612) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144050661371723958) (lf 9076437672385918910476) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 990895282853224588) (lf 7600770206279531741200) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 9298086847040151207976) (lf 8523341879) (lf 8523341879)) (node (lf 67626072694811) (lf 115459526115348) (lf 67626072694811) (lf 67626072694811)) (node (lf 14093889002893577273406) (lf 1098956382188765198) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 92919941079177) (lf 6346382606463792283672) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023060679) (lf 8855337975369133785142) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810649) (lf 945847192018108454) (lf 1810649) (lf 1810649)) (node (lf 3326245) (lf 945849385739436052) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597579) (lf 3359031) (lf 1108000964973576212) (lf 1597579)) (node (lf 102816082649227) (lf 8855193843688383250456) (lf 102816082649227) (lf 102816082649227)) (node (lf 119310502109321) (lf 9371873833230728282170) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547813) (lf 1157560355573907498) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787525) (lf 3260777) (lf 7453367401470543560740) (lf 112709673787525)) (node (lf 11879686313) (lf 7896044218846057807900) (lf 11879686313) (lf 11879686313)) (node (lf 13893197967) (lf 9372026971011221946454) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 945830694041632776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801187861) (lf 954870335600754742) (lf 9076707919149887209540) (lf 46732801187861)) (node (lf 16711622809) (lf 9371909846634584522782) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897094) (lf 1157559254048997388) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 69827377979483) (lf 1098955282677186572) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1319057) (lf 9371720687753653223440) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 6862972516317008347180) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 108862456250394) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 7748515294555805351950) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1368199) (lf 3227973) (lf 891803990382395418) (lf 1368199)) (node (lf 11611234469) (lf 9298059816646293913624) (lf 11611234469) (lf 11611234469)) (node (lf 120410416439435) (lf 7896161336625625464904) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266891) (lf 1157540566243360838) (lf 8255266891) (lf 8255266891))) (node (node (lf 1215997190170869775) (lf 3252619) (lf 9224471005331995918372) (lf 1215997190170869775)) (node (lf 64324987297813) (lf 9298113862040845713436) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 725156514947497992) (lf 14027448521) (lf 14027448521)) (node (lf 1135043461982748884) (lf 9076545756577952743432) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330573028833030774804) (lf 1144034165206794330) (lf 9002956974950468698186) (lf 10330573028833030774804)) (node (lf 1126004373065261226) (lf 9297942731852075089960) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 9076798002144061571270) (lf 1157533965415399438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 9002758782482003574796) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1026919682362613892) (lf 8043618164838932889616) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1630403) (lf 8043618181331607306286) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 137447611514906) (lf 8523604059) (lf 8523604059)) (node (lf 3211535) (lf 93461307146260) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 1098986069003108378) (lf 92919001325701)) (node (lf 25841409253391) (lf 9297870667660967264284) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 9372062992111659581512) (lf 114912724082829) (lf 114912724082829)) (node (lf 138553767592108) (lf 5239505895649074839560) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 1187857) (lf 3506557) (lf 9224263840848648126502) (lf 1187857)) (node (lf 11437512784544570728486) (lf 6420241643651337650206) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 7718264915) (lf 1157532865501102088) (lf 7718264915) (lf 7718264915)) (node (lf 13798732086666477846582) (lf 9224281838754483224584) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 6107389979) (lf 6862891436130552741904) (lf 6107389979) (lf 6107389979)) (node (lf 16980091061) (lf 7527172394363048755240) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 93469293232148) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025498824769596) (lf 9224317869750525509644) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1035927981128999046) (lf 9150512881256066826256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412670172896167502018) (lf 9371909855430677545006) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587295) (lf 1125990077601628196) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 1125990074983677972) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11476787339) (lf 3318163) (lf 1126035154961088538) (lf 11476787339)) (node (lf 11745419407) (lf 7822194192156302082076) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139655) (lf 9150666037728258162766) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 74768535683080) (lf 1974385) (lf 1974385))) (node (node (lf 7674566190327676371080) (lf 900827138327379996) (lf 7748524317148222898218) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 9371783745845017919518) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 738667307118895116) (lf 134704738771155) (lf 134704738771155)) (node (lf 2039929) (lf 747674506507747340) (lf 2039929) (lf 2039929))) (node (node (lf 10551960966121102983182) (lf 6420223621556246741008) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819325111) (lf 9298113868637915480104) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 135250735710228) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889919) (lf 747675606019424270) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 828759099802173604) (lf 7895909108658213191704) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7896134315035445444742) (lf 9298086854736732602422) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777873) (lf 1107976778603741222) (lf 1777873) (lf 1777873)) (node (lf 3260711) (lf 891820483057057812) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 13221568645) (lf 3359035) (lf 1126035154961088532) (lf 13221568645)) (node (lf 102266259726474) (lf 7600842268271616311320) (lf 102266259726474) (lf 102266259726474)) (node (lf 972888033719779464) (lf 9298140900131284402234) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892519) (lf 909834887673495620) (lf 1892519) (lf 1892519))) (node (node (lf 112711552966797) (lf 3375473) (lf 7748524313849688014884) (lf 112711552966797)) (node (lf 16174686377) (lf 7527172387765978988572) (lf 16174686377) (lf 16174686377)) (node (lf 8191291231262545068174) (lf 9372026973210245202010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681428) (lf 6125057697579801018376) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429659271) (lf 1144021520219095098) (lf 9224317900536851087428) (lf 14429659271)) (node (lf 34638576050203) (lf 9371927861033094037534) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804250415315) (lf 141296773791758) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732002907) (lf 6272631652368769122316) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 160531650773029) (lf 7600842263873569800208) (lf 160531650773029) (lf 160531650773029)) (node (lf 1548473) (lf 7527109346167288709164) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 115454224113690) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 9002902898769591320590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 1107976775717404698) (lf 22541666230281)) (node (lf 97318390243469) (lf 8855392002071987912728) (lf 97318390243469) (lf 97318390243469)) (node (lf 981897982089117834) (lf 9371900862525073948744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175112397) (lf 1157562556476244038) (lf 16175112397) (lf 16175112397))) (node (node (lf 113811198713999) (lf 3424633) (lf 7453250308979743342630) (lf 113811198713999)) (node (lf 16443187381) (lf 9150566931048665137180) (lf 16443187381) (lf 16443187381)) (node (lf 16174948557) (lf 88519813005320) (lf 16174948557) (lf 16174948557)) (node (lf 1135041811574325428) (lf 7748398197666958622728) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14563877001) (lf 6198790635077291409424) (lf 9224471026222716846154) (lf 14563877001)) (node (lf 8389107771) (lf 7379517376979811090472) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 945844441963970574) (lf 8120901719) (lf 8120901719)) (node (lf 139654890217690) (lf 7305793435686459179020) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1324087980348211239) (lf 7600959357463881646096) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 46734412161093) (lf 9371783754641110941742) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 765702107411333156) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 115454224056340) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110511187435657) (lf 3277139) (lf 945864778902454298) (lf 110511187435657)) (node (lf 97318524510375) (lf 6641584557038233780252) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832738507) (lf 9371900864724097204300) (lf 14832738507) (lf 14832738507)) (node (lf 17114734799) (lf 6124949611188743929864) (lf 17114734799) (lf 17114734799))) (node (node (lf 26939175854089) (lf 3408255) (lf 9076743931454231822374) (lf 26939175854089)) (node (lf 12416639143) (lf 7379481342685233922078) (lf 12416639143) (lf 12416639143)) (node (lf 117661972979906) (lf 1157536164036034568) (lf 117661972979906) (lf 117661972979906)) (node (lf 140204444672215) (lf 9076897037348888281096) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 85837127537679366701088780) (lf 7895909104260166680592) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9298010295745849426076) (lf 8043681228427855724584) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16711884953) (lf 107760797122580) (lf 16711884953) (lf 16711884953)) (node (lf 16980598973) (lf 78067070566414) (lf 16980598973) (lf 16980598973))) (node (node (lf 2751782949) (lf 8043735258429244735504) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 9372026949020989390894) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 761937) (lf 882796797234806822) (lf 761937) (lf 761937)) (node (lf 3473695) (lf 909818389160312852) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1155085) (lf 3473761) (lf 7453232293481722200100) (lf 1155085)) (node (lf 3288719405) (lf 7527055294175667142684) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534031) (lf 9150548947436481200212) (lf 52232104534031) (lf 52232104534031)) (node (lf 16174948529) (lf 882780298318872584) (lf 16174948529) (lf 16174948529))) (node (node (lf 221205) (lf 1144021518205829148) (lf 9002920928561263624234) (lf 221205)) (node (lf 3825541145) (lf 9150485867354883948574) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771141) (lf 765700456734605324) (lf 134704738771141) (lf 134704738771141)) (node (lf 8121131065) (lf 909804095509004300) (lf 8121131065) (lf 8121131065))) (node (node (lf 12819095695) (lf 7822176171160722800656) (lf 12819095695) (lf 12819095695)) (node (lf 12819292335) (lf 9150548923247225389096) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 90162369667098) (lf 138003676356811) (lf 138003676356811)) (node (lf 17114587327) (lf 945833992576516110) (lf 17114587327) (lf 17114587327))) (node (node (lf 828759099802157192) (lf 9297861658262689251352) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1646665) (lf 9150666024534118629430) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 1157532867782803498) (lf 1712289) (lf 1712289)) (node (lf 3162411) (lf 1107993268392067092) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 882795696314450053) (lf 3408193) (lf 891802890870751258) (lf 882795696314450053)) (node (lf 33538124898317) (lf 8043618169236979400728) (lf 33538124898317) (lf 33538124898317)) (node (lf 58829174317131) (lf 9372026955618059157562) (lf 58829174317131) (lf 58829174317131)) (node (lf 8121098313) (lf 1157559257807093828) (lf 8121098313) (lf 8121098313))) (node (node (lf 7527046286980976582794) (lf 3506545) (lf 7748542328248197529636) (lf 7527046286980976582794)) (node (lf 12483739828) (lf 8855337961075482624028) (lf 12483739828) (lf 12483739828)) (node (lf 5436465169) (lf 9298276037806919712880) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 7748371176069194350600) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100066162573446) (lf 954875284275494988) (lf 7748542346939895201862) (lf 100066162573446)) (node (lf 11585104751533025091610) (lf 6420241649148895789096) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804653068499) (lf 1157515273717448718) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243696187) (lf 7748371178268217606156) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 99517145063557) (lf 9297942718657935556624) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 8043708252224643252268) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 134148203487258) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 9002956941965119864846) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989885655154697) (lf 3293511) (lf 909820588183601178) (lf 1188989885655154697)) (node (lf 12684992677) (lf 9372026936926361485336) (lf 12684992677) (lf 12684992677)) (node (lf 51132458688581) (lf 9298122893429356281928) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174915757) (lf 1157560357721391178) (lf 16174915757) (lf 16174915757))) (node (node (lf 113811198697607) (lf 3219847) (lf 7305793449980110340134) (lf 113811198697607)) (node (lf 134702591025317) (lf 9372080982320913285148) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948497) (lf 738678858701897736) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 7453367386077380771848) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 32437673631771) (lf 7822104113566684741648) (lf 9224480037820018114642) (lf 32437673631771)) (node (lf 4094009373) (lf 9371765736944066543656) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 1157560353694859278) (lf 8120901705) (lf 8120901705)) (node (lf 139654822838458) (lf 9224254819355742208012) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 161631833538599) (lf 9150485859658302554128) (lf 161631833538599) (lf 161631833538599)) (node (lf 178126521434181) (lf 7600977388355065577518) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967070935) (lf 891802896977936420) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 747687700647411732) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7379382255801213173892) (lf 3539285) (lf 945866977925742618) (lf 7379382255801213173892)) (node (lf 11879702671) (lf 7895963154052764991516) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 9371927886321861476428) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114652847) (lf 7748263089678137262088) (lf 17114652847) (lf 17114652847))) (node (node (lf 82209907429036952849072136) (lf 3539327) (lf 9224480013630762303526) (lf 82209907429036952849072136)) (node (lf 1499303) (lf 8043591150937750011934) (lf 1499303) (lf 1499303)) (node (lf 64327135158341) (lf 1107974028146950152) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 7231763265011608305676) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103364831715468) (lf 6346391609265000529936) (lf 103364831715468) (lf 103364831715468)) (node (lf 4228341791) (lf 9371846801737359360040) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978123) (lf 111055640731668) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243728959) (lf 882783596853755918) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 2751766537) (lf 9371927853336512643088) (lf 2751766537) (lf 2751766537)) (node (lf 179226167279687) (lf 9150539922645040398388) (lf 179226167279687) (lf 179226167279687)) (node (lf 1827033) (lf 891803994342080550) (lf 1827033) (lf 1827033)) (node (lf 3195173) (lf 1125991174495322132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42334217805837) (lf 3162467) (lf 7231889378995314442276) (lf 42334217805837)) (node (lf 3288702993) (lf 9297942725255005323292) (lf 3288702993) (lf 3288702993)) (node (lf 14027448523) (lf 9298239993616737894484) (lf 14027448523) (lf 14027448523)) (node (lf 7852679251) (lf 1098953083653881864) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946361877) (lf 981891931754414110) (lf 9224317886243199926314) (lf 1946361877)) (node (lf 12416639145) (lf 8043708244528061857822) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269854716114) (lf 1157533965281181708) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153058410315284696) (lf 1125976880844013580) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1318945) (lf 9297915697060171284496) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 9150566937645734903848) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051474) (lf 91270269943834) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056893) (lf 9002749776382260445198) (lf 1056893) (lf 1056893))) (node (node (lf 58827831894059) (lf 7600770210677578252312) (lf 58827831894059) (lf 58827831894059)) (node (lf 4899528713) (lf 9150485882748046737466) (lf 4899528713) (lf 4899528713)) (node (lf 1892581) (lf 1157536166317735978) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 1098987168514752532) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 1597573) (lf 3391797) (lf 1107996566926999572) (lf 1597573)) (node (lf 102816082665643) (lf 6641584554839210524696) (lf 102816082665643) (lf 102816082665643)) (node (lf 110514274869385) (lf 8043708259921224646714) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876165) (lf 1098971778372239402) (lf 1876165) (lf 1876165))) (node (node (lf 112709673787531) (lf 3342691) (lf 9076563786369625047076) (lf 112709673787531)) (node (lf 11879702697) (lf 7527109337371195686940) (lf 11879702697) (lf 11879702697)) (node (lf 113813078204559) (lf 8855419057754612645974) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867123) (lf 882780298318921736) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 29139004497941) (lf 954870334929666092) (lf 9076689904751377694788) (lf 29139004497941)) (node (lf 16711622837) (lf 8043735266125826129950) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254343) (lf 1157540562351046668) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056315) (lf 891789696731136012) (lf 2056315) (lf 2056315))) (node (node (lf 1319071) (lf 7600833256674315042832) (lf 1319071) (lf 1319071)) (node (lf 499761) (lf 9298275998224501112872) (lf 499761) (lf 499761)) (node (lf 6241869853) (lf 141298653020186) (lf 6241869853) (lf 6241869853)) (node (lf 2105593) (lf 7305658328797149446158) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1171591) (lf 3547567) (lf 1125990074983677978) (lf 1171591)) (node (lf 11879686315) (lf 7822320290746845429784) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 9371864833728054919240) (lf 120410416455883) (lf 120410416455883)) (node (lf 197920146980904) (lf 945864778902454305) (lf 197920146980904) (lf 197920146980904))) (node (node (lf 43432789811215) (lf 3342709) (lf 9076743930354720194596) (lf 43432789811215)) (node (lf 64325255864357) (lf 8043708243428550230044) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 10805583892) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 7305658325498614562824) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1253401) (lf 1117009268907638868) (lf 9076897071433748742214) (lf 1253401)) (node (lf 16845889723) (lf 8043564134837543878696) (lf 16845889723) (lf 16845889723)) (node (lf 14967038151) (lf 882794047180668942) (lf 14967038151) (lf 14967038151)) (node (lf 67627146502203) (lf 7231871351402665394188) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 810742502202318980) (lf 7600896307069098344464) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105505) (lf 7379517380278345973806) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 141303753916442) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 9224480000436622770190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 84122371432581) (lf 3293515) (lf 891820483057057818) (lf 84122371432581)) (node (lf 26941189349415) (lf 7379409283991684235292) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249052440094493409292) (lf 9298239987019668127816) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138554573095084) (lf 1157560360539963508) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 7600842271574581174410) (lf 3416479) (lf 7748524314949199642662) (lf 7600842271574581174410)) (node (lf 65425170161703) (lf 8043537107742221467678) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107603027) (lf 882780298318979080) (lf 6107603027) (lf 6107603027)) (node (lf 65428660084791) (lf 9002902895471056437256) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3959676955) (lf 6198808649475800924176) (lf 3959676955) (lf 3959676955)) (node (lf 16980091067) (lf 9150422822457658785832) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 91270269943828) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227619388) (lf 7748542315054057996300) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 127005875364007) (lf 7822347307946563190800) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 9298113871936450363438) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587351) (lf 1157540563961659428) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 945846087204503572) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597722763) (lf 3539287) (lf 1126015363751493658) (lf 9597722763)) (node (lf 12819226795) (lf 6862963500321660567580) (lf 12819226795) (lf 12819226795)) (node (lf 14832738445) (lf 9371909873022863589454) (lf 14832738445) (lf 14832738445)) (node (lf 131956832059566) (lf 7231763262812585050120) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 114908697059465) (lf 954870333587488792) (lf 9076680883258471776298) (lf 114908697059465)) (node (lf 16577388711) (lf 8043618172535514284062) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400632852) (lf 88520081440780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371592886) (lf 9224011624975863758860) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1302559) (lf 7895918111459421437968) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9371873823335123632168) (lf 4228243487) (lf 4228243487)) (node (lf 67626072629275) (lf 141301337702420) (lf 67626072629275) (lf 67626072629275)) (node (lf 14093889002893308837950) (lf 1107963581577723918) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 97318121808009) (lf 7379400274593406222360) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007083520135) (lf 9150485880549023481910) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810641) (lf 1157540564095877158) (lf 1810641) (lf 1810641)) (node (lf 3162407) (lf 1098971775351734292) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 106661890015364) (lf 3424567) (lf 1126015363751493652) (lf 106661890015364)) (node (lf 102266259734699) (lf 6420241640352802766872) (lf 102266259734699) (lf 102266259734699)) (node (lf 972891882211819716) (lf 8855401027962940342330) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15369543845) (lf 1157562554597195818) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 3309929) (lf 7748515306650433257508) (lf 95118293082253)) (node (lf 11879686289) (lf 8043618171436002656284) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 9372081014206750490710) (lf 14966972615) (lf 14966972615)) (node (lf 68727597867061) (lf 1098953083653931016) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224793) (lf 1144021519950659638) (lf 9224281871739832057924) (lf 12282224793)) (node (lf 9150418326558640242840) (lf 8855419026968287068190) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12618104422856315822162) (lf 1157560353560641548) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979451) (lf 1107962482066145292) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1351717) (lf 6862972500923845558288) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 7527055302971760164908) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 141300532297754) (lf 8389369933) (lf 8389369933)) (node (lf 3252619) (lf 9076680867865308987406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 3260741) (lf 909818389160312858) (lf 1630343)) (node (lf 103915460059277) (lf 7896134288639582126104) (lf 103915460059277) (lf 103915460059277)) (node (lf 981897982156300482) (lf 8855392028460266979400) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8255266859) (lf 1157559257941311558) (lf 8255266859) (lf 8255266859))) (node (node (lf 1216014783430656015) (lf 3277175) (lf 9224480012531250675748) (lf 1216014783430656015)) (node (lf 11363716799950966136868) (lf 9371900838335818137628) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948559) (lf 1157502079175065608) (lf 16174948559) (lf 16174948559)) (node (lf 1135043461982748852) (lf 9224119709167897591816) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10330573028833030774792) (lf 1144046259834699888) (lf 9076743951245441122378) (lf 10330573028833030774792)) (node (lf 1548349) (lf 7379508369780556333096) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 909815644944941070) (lf 1777753) (lf 1777753)) (node (lf 140204713140411) (lf 9076545758776975998988) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1026919682631049348) (lf 9297996761853464100880) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663171) (lf 8855274920576303972398) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 141304022384666) (lf 6376087583) (lf 6376087583)) (node (lf 3244303) (lf 107756703137812) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110511187370117) (lf 3490125) (lf 1107993268392067098) (lf 110511187370117)) (node (lf 34637770743823) (lf 9371657643955939688476) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849541) (lf 9372081006510169096264) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114734823) (lf 630578715964833800) (lf 17114734823) (lf 17114734823))) (node (node (lf 9346855575561) (lf 3539325) (lf 7748542329347709157414) (lf 9346855575561)) (node (lf 12416639143) (lf 6862963501421172195358) (lf 12416639143) (lf 12416639143)) (node (lf 12470512453668972429395) (lf 891801246032773128) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13798705064518622036022) (lf 9002956938666584981512) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 15944730714125) (lf 7379400270195359711248) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 7600959370658021179432) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 141298653020180) (lf 14564368537) (lf 14564368537)) (node (lf 16980599029) (lf 9076897039547911536652) (lf 16980599029) (lf 16980599029))) (node (node (lf 1035927981531652230) (lf 9298086833846011674640) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7822338331541218279556) (lf 9150566940944269787182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 778333) (lf 1157562554194542628) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 765703198936973332) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13624270987) (lf 3375457) (lf 6272640672762163413028) (lf 13624270987)) (node (lf 12819226767) (lf 9371720694350722990108) (lf 12819226767) (lf 12819226767)) (node (lf 44535523106831) (lf 9372026966613175435342) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657395039200477232) (lf 738665108095533064) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7674638256168252850316) (lf 918841536836894748) (lf 9076689890457726533674) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 7600959365160463040542) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 738678858970333196) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147509) (lf 765688905285664780) (lf 8121147509) (lf 8121147509))) (node (node (lf 10551960982613844549658) (lf 7379454313390888255504) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12819325103) (lf 9371900844932887904296) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 141303753916436) (lf 138003542139083) (lf 138003542139083)) (node (lf 17114816735) (lf 765690004797341710) (lf 17114816735) (lf 17114816735))) (node (node (lf 792726454291169416) (lf 8043483061248158040088) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8486430125394151096454) (lf 9371873831031705026614) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105561) (lf 1157560355305472038) (lf 2105561) (lf 2105561)) (node (lf 3309863) (lf 909834881834975252) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 11074117765) (lf 3506491) (lf 747687700647411738) (lf 11074117765)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 972891882211819656) (lf 9371927876426256826426) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16577781959) (lf 1157536168062566468) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 9002902910864219226148) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 7600959364060951412764) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 9298276025712291807322) (lf 5436465229) (lf 5436465229)) (node (lf 13724936103172250681396) (lf 7231862342004387381256) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14429905049) (lf 927851487487967304) (lf 9076897070334237114436) (lf 14429905049)) (node (lf 67624193450027) (lf 9298239963929923944478) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384979) (lf 88520215707662) (lf 14564384979) (lf 14564384979)) (node (lf 68727732002875) (lf 7231862344203410636812) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 160532187643941) (lf 7822203192758487072784) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548465) (lf 8043618180232095678508) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 115459526115354) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 9076689875064563744782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3211591) (lf 1125991174495322138) (lf 40133852274697)) (node (lf 11879686309) (lf 8855401009271242670104) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 8043744296414825070664) (lf 1679437) (lf 1679437)) (node (lf 16175112365) (lf 1157540566511796298) (lf 16175112365) (lf 16175112365))) (node (node (lf 96217938911371) (lf 3449251) (lf 7748398214159633039398) (lf 96217938911371)) (node (lf 12685058213) (lf 9298140883638609985564) (lf 12685058213) (lf 12685058213)) (node (lf 14027432081) (lf 141296371138568) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 9076563770976462258184) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 6420151563962208682000) (lf 9224480033421971603530) (lf 14564139161)) (node (lf 4094074925) (lf 8855256902879259574312) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 945833995731091470) (lf 5973401625) (lf 5973401625)) (node (lf 139654890217658) (lf 7748515293456293724172) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1324087980348211239) (lf 7822320286348798918672) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1459212463857270853) (lf 7600959373956556062766) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 1157518573728776228) (lf 8523604047) (lf 8523604047)) (node (lf 3457297) (lf 134148203429908) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261177481) (lf 3293523) (lf 1098987168514752538) (lf 110512261177481)) (node (lf 97318524510351) (lf 7379454319987958022172) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793849485) (lf 9371909871923351961676) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114734767) (lf 7231754255613330292744) (lf 17114734767) (lf 17114734767))) (node (node (lf 82208726765350394861289480) (lf 3441023) (lf 9224317884044176670758) (lf 82208726765350394861289480)) (node (lf 16577405111) (lf 7895990176750040891422) (lf 16577405111) (lf 16577405111)) (node (lf 119860996235458) (lf 945844441561317384) (lf 119860996235458) (lf 119860996235458)) (node (lf 140204444672183) (lf 9224470989938833129480) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 85837127663781805736280084) (lf 8043483056850111528976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 9150562459341049888920) (lf 141300398063636) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 16980549821) (lf 738668406630416398) (lf 16980549821) (lf 16980549821))) (node (node (lf 3288670247) (lf 9298113855443775946768) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 729169) (lf 1157532867514368038) (lf 729169) (lf 729169)) (node (lf 3490079) (lf 945847186716147732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 7748380198661611896868) (lf 24740957921293)) (node (lf 3288719401) (lf 7600842270470639566876) (lf 3288719401) (lf 3288719401)) (node (lf 12322848423588720623686) (lf 8855419056655101018196) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16174948529) (lf 891787497707831304) (lf 16174948529) (lf 16174948529))) (node (node (lf 679957) (lf 900827138461597726) (lf 9076707904856236048426) (lf 679957)) (node (lf 8120639529) (lf 9298059819944828796958) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206597) (lf 882794047046451212) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950812216) (lf 945832893064839180) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14966579343) (lf 7895963147455695224848) (lf 14966579343) (lf 14966579343)) (node (lf 12819292319) (lf 9298122875837170237480) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 90170758299674) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099733975230) (lf 1098956382188814350) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400875) (lf 6198817661073102192664) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 9372026953419035902006) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 891806195512819754) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195179) (lf 1126007667169984532) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 9597689991) (lf 3440961) (lf 909817289648668698) (lf 9597689991)) (node (lf 11068316686594672508940) (lf 8855274908481676066840) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1486237360290627659) (lf 9298276008120105762874) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8121098281) (lf 1157560357318737988) (lf 8121098281) (lf 8121098281))) (node (node (lf 7527046286980775231620) (lf 3178869) (lf 9002920925262728740900) (lf 7527046286980775231620)) (node (lf 1491124) (lf 9298059818845317169180) (lf 1491124) (lf 1491124)) (node (lf 5436448841) (lf 9372063014101892137072) (lf 5436448841) (lf 5436448841)) (node (lf 136905641205973) (lf 9002749773083725561864) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117658348617862) (lf 981896882039767116) (lf 9224281872839343685702) (lf 117658348617862)) (node (lf 12685107371) (lf 7527046293573482151976) (lf 12685107371) (lf 12685107371)) (node (lf 14967038163) (lf 747686058359308302) (lf 14967038163) (lf 14967038163)) (node (lf 69827243630683) (lf 9002749775282748817420) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 125906229469349) (lf 9371729694952907980816) (lf 125906229469349) (lf 125906229469349)) (node (lf 1515681) (lf 8855419034664868462636) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 134151224066074) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 9076743918260092289038) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989886728896521) (lf 3342663) (lf 945849385739436058) (lf 1188989886728896521)) (node (lf 11611185293) (lf 9372080980121890029592) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 9371909869724328706120) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980418765) (lf 1157562556744679498) (lf 16980418765) (lf 16980418765))) (node (node (lf 113811198828687) (lf 3244411) (lf 7748515307749944885286) (lf 113811198828687)) (node (lf 134702859460773) (lf 6346436652957855711262) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855378520966094717072) (lf 1157515273314795528) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 7748515291257270468616) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50029859676187) (lf 7895891089861657165840) (lf 9224480056511715786868) (lf 50029859676187)) (node (lf 8389107741) (lf 7379535391378320605224) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 1157562552718147598) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 7748524300655548481548) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 7600977371862391160848) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521466949) (lf 8043708253324154880046) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070927) (lf 1157533966891794468) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 765702099425329172) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7379454313395251101828) (lf 3359063) (lf 1098989367538040858) (lf 7379454313395251101828)) (node (lf 105015105904807) (lf 9150341751067296202780) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432077) (lf 9372026965513663807564) (lf 14027432077) (lf 14027432077)) (node (lf 15503843503) (lf 9224002615577585745928) (lf 15503843503) (lf 15503843503))) (node (node (lf 82209907429036952849055752) (lf 878297594512916496) (lf 7305793452179133595690) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 7379517371482252951582) (lf 16577388711) (lf 16577388711)) (node (lf 46734814781461) (lf 1157560353292206088) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310192311) (lf 7305550241306580729868) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120957017759884) (lf 6420178585559972954128) (lf 120957017759884) (lf 120957017759884)) (node (lf 8523341883) (lf 7822347321140702724136) (lf 8523341883) (lf 8523341883)) (node (lf 67626341195851) (lf 111061479538708) (lf 67626341195851) (lf 67626341195851)) (node (lf 14093889002893577470046) (lf 891790796242714638) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 89462576903014139050622984) (lf 9372026932528314974224) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 179226167328839) (lf 9372026952319524274228) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827025) (lf 1157533967026012198) (lf 1827025) (lf 1827025)) (node (lf 3227941) (lf 882798990016725012) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1206988891270283277) (lf 3195235) (lf 7305676355290286866468) (lf 1206988891270283277)) (node (lf 3288670225) (lf 7379508363183486566428) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 9372026969911710318676) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255365235) (lf 1125974681820758024) (lf 8255365235) (lf 8255365235))) (node (node (lf 5704458261) (lf 1135014319085289502) (lf 9076897056040585953322) (lf 5704458261)) (node (lf 12416639129) (lf 8855364983772758523934) (lf 12416639129) (lf 12416639129)) (node (lf 1098997070630109380) (lf 909815644810723340) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410315284664) (lf 738667307118837772) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 270367) (lf 6420241635954756255760) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 9298140890235679752232) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051466) (lf 141298384551962) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 1056889) (lf 9076536752677232869390) (lf 1056889) (lf 1056889))) (node (node (lf 1342104577880981547) (lf 7895918115857467949080) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5973286981) (lf 9298059835337991585850) (lf 5973286981) (lf 5973286981)) (node (lf 1876163) (lf 945849385739436065) (lf 1876163) (lf 1876163)) (node (lf 3391789) (lf 1107994367903711252) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1138823) (lf 3473717) (lf 1126010965704917012) (lf 1138823)) (node (lf 96218878664843) (lf 7379454317788934766616) (lf 96218878664843) (lf 96218878664843)) (node (lf 119310502125705) (lf 8855364999165921312826) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 1157559256062263338) (lf 1876133) (lf 1876133))) (node (node (lf 112711552835723) (lf 3178857) (lf 9224137738959569895460) (lf 112711552835723)) (node (lf 11879702673) (lf 7600896313666168111132) (lf 11879702673) (lf 11879702673)) (node (lf 14966972619) (lf 9150566962934502342742) (lf 14966972619) (lf 14966972619)) (node (lf 66528306159669) (lf 891787497707880456) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46731190542357) (lf 954870335063883822) (lf 9224263857341322543172) (lf 46731190542357)) (node (lf 12416524441) (lf 8043744273325080887326) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 1098955282677243916) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979507) (lf 909804095509053452) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 1319069) (lf 7822194185559232315408) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9372062974519473537064) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 107762944606234) (lf 6241820749) (lf 6241820749)) (node (lf 2105585) (lf 9224119712466432475150) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 765703198936973338) (lf 11208351879)) (node (lf 103915460059301) (lf 8043681219631762702360) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813212455051) (lf 8855365006862502707272) (lf 113813212455051) (lf 113813212455051)) (node (lf 197919609782312) (lf 945864784204152902) (lf 197919609782312) (lf 197919609782312))) (node (node (lf 43433863553039) (lf 3162487) (lf 9224317882944665042980) (lf 43433863553039)) (node (lf 64325255864341) (lf 9150512887853136592924) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965201) (lf 10805583898) (lf 7583965201) (lf 7583965201)) (node (lf 139104664330421) (lf 7453232278088559411208) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759285257) (lf 1144030866671910996) (lf 9224471024023693590598) (lf 31337759285257)) (node (lf 138001528610987) (lf 8855220874082240544808) (lf 138001528610987) (lf 138001528610987)) (node (lf 16577716439) (lf 1157532865903755278) (lf 16577716439) (lf 16577716439)) (node (lf 114248065300118170422165562) (lf 7305658327697637818380) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1026919682631073957) (lf 7822257235954015617040) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9445588753034933305504) (lf 7822239238048180518958) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 137447141023770) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 90162369609748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 909834881834975258) (lf 92918464454789)) (node (lf 26941189316623) (lf 7600770212876601507868) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 9372026963314640552008) (lf 114912724082885) (lf 114912724082885)) (node (lf 131956697825452) (lf 1157562559563251828) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 7600842271574581174406) (lf 3441021) (lf 9002902911963730853926) (lf 7600842271574581174406)) (node (lf 1396149973103861798) (lf 9150341752166807830558) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 7718215763) (lf 882794046778015752) (lf 7718215763) (lf 7718215763)) (node (lf 69826975031351) (lf 9076689871766028861448) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6107160603) (lf 6346382602065745772560) (lf 6107160603) (lf 6107160603)) (node (lf 12685058221) (lf 9297996775047603634216) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 141298384551956) (lf 14564384921) (lf 14564384921)) (node (lf 114852675792889672658288700) (lf 9002956940865608237068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 819750800968704134) (lf 7896134284241535614992) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 117111747289221) (lf 9371900848231422787630) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038111) (lf 1157559255659610148) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 1098968476816801812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476770955) (lf 3359067) (lf 1108019656671526938) (lf 11476770955)) (node (lf 11745452175) (lf 7379472334386467536924) (lf 11745452175) (lf 11745452175)) (node (lf 8117504253868195217548) (lf 9298140911126400680014) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084542638) (lf 7305550239107557474312) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 97316510998665) (lf 981891931351760920) (lf 9224254835848416624682) (lf 97316510998665)) (node (lf 3825655861) (lf 9150422816960100646942) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 141296639574028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028512710705334) (lf 76967558938636) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 34636696870927) (lf 8043492064049366286352) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 8043735271623384268840) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608357357961242) (lf 134151224066068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816759) (lf 1125977980355641358) (lf 17114816759) (lf 17114816759))) (node (node (lf 101716168319113) (lf 7600761203478323494936) (lf 101716168319113) (lf 101716168319113)) (node (lf 127007486173319) (lf 9371846809433940754486) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105565) (lf 1098969579348983846) (lf 2105565) (lf 2105565)) (node (lf 3211559) (lf 1107978974740693012) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9463472261) (lf 3506487) (lf 1108019656671526932) (lf 9463472261)) (node (lf 95669055742090) (lf 7895981166252251250712) (lf 95669055742090) (lf 95669055742090)) (node (lf 7969930299079227113608) (lf 8855419042361449857082) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2023655) (lf 891820489163980868) (lf 2023655) (lf 2023655))) (node (node (lf 112711552868493) (lf 3342697) (lf 9076680879959936892964) (lf 112711552868493)) (node (lf 16174686381) (lf 9297996768450533867548) (lf 16174686381) (lf 16174686381)) (node (lf 13893165199) (lf 9150666044325327929434) (lf 13893165199) (lf 13893165199)) (node (lf 66528305913909) (lf 1107960283042889736) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429708441) (lf 954870335869190202) (lf 9002956971651933814852) (lf 14429708441)) (node (lf 1531963) (lf 9150566932148176764958) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822150) (lf 1125988426924900364) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727732068443) (lf 1125976880844062732) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1315079681447624741) (lf 7379481334988652527632) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564833) (lf 7822203208151649861676) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 111061479538714) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 9224254820455253835790) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 945847186716147738) (lf 13356032135)) (node (lf 12684992683) (lf 8855364980474223640600) (lf 12684992683) (lf 12684992683)) (node (lf 927853687049044106) (lf 9150539933640156676168) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181262891) (lf 1157560357452955718) (lf 7181262891) (lf 7181262891))) (node (node (lf 1216014783430770703) (lf 3342711) (lf 7231889380094826070054) (lf 1216014783430770703)) (node (lf 11363716799950966136852) (lf 9371909845535072895004) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 725157614459142152) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982617780) (lf 7305676339897124077576) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 84628054252200188107194376) (lf 1144052856904466556) (lf 9224317903835385970762) (lf 84628054252200188107194376)) (node (lf 4094124077) (lf 7822230227550390878248) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 1157536164438687758) (lf 5973401685) (lf 5973401685)) (node (lf 139105067032763) (lf 9224119711366920847372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1368103) (lf 9371783738148436525072) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9150422825756193669166) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 747687708901818404) (lf 6376054863) (lf 6376054863)) (node (lf 3293455) (lf 108856348983316) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261111941) (lf 3457359) (lf 1126007667169984538) (lf 110512261111941)) (node (lf 34637770711055) (lf 6346436651858344083484) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980293) (lf 8043708269816829296716) (lf 13758980293) (lf 13758980293)) (node (lf 16175128783) (lf 630578716367486984) (lf 16175128783) (lf 16175128783))) (node (node (lf 26939175854093) (lf 3359103) (lf 9224281855247157641254) (lf 26939175854093)) (node (lf 1515703) (lf 7527046288075924013086) (lf 1515703) (lf 1515703)) (node (lf 120410953392339) (lf 1157533965012746248) (lf 120410953392339) (lf 120410953392339)) (node (lf 13798732086116386258998) (lf 9076743914961557405704) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 51129237069845) (lf 7600761199080276983824) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091053) (lf 7822320299542938452008) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 107756703195156) (lf 16711885001) (lf 16711885001)) (node (lf 139105067245789) (lf 9224470992137856385036) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1384489) (lf 9371873810140984098832) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 9371927869829187059758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 778329) (lf 765703206922960934) (lf 778329) (lf 778329)) (node (lf 3359007) (lf 882796790993436692) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13624500363) (lf 3408225) (lf 7231871364596804927524) (lf 13624500363)) (node (lf 7010555477762724118670) (lf 6862972507520915324956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 9372062995410194464846) (lf 52232104534087) (lf 52232104534087)) (node (lf 1974481) (lf 747672307484491784) (lf 1974481) (lf 1974481))) (node (node (lf 7674638256168252850312) (lf 954870333855924252) (lf 9224263843047671382058) (lf 7674638256168252850312)) (node (lf 3825639449) (lf 7822320294045380313118) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 1157515273583230988) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147481) (lf 882782497342128140) (lf 8121147481) (lf 8121147481))) (node (node (lf 86441664369572614550798350) (lf 7527028265980833103888) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 8043744278822639026216) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 137449758998548) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114816703) (lf 882783596853805070) (lf 17114816703) (lf 17114816703))) (node (node (lf 828755251310133384) (lf 8855139800492854706200) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 9150539923744552026166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777825) (lf 1157562554328760358) (lf 1777825) (lf 1777825)) (node (lf 3326247) (lf 945863679390810132) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 13221601413) (lf 3350935) (lf 765702099425329178) (lf 13221601413)) (node (lf 33538124898341) (lf 7379535382582227583000) (lf 33538124898341) (lf 33538124898341)) (node (lf 972891882211803272) (lf 9150666026733141884986) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16577781927) (lf 945863684692525124) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 9076689887159191650340) (lf 7526974222789667537028)) (node (lf 8855234388183685070992) (lf 7822320292945868685340) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465225) (lf 9372063002007264231514) (lf 5436465225) (lf 5436465225)) (node (lf 13724918087124272185396) (lf 7305649318299359805448) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14429905055) (lf 1080973874818842696) (lf 9224471022924181962820) (lf 14429905055)) (node (lf 67624193450011) (lf 9372026940224896368670) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 141296773840910) (lf 14564384967) (lf 14564384967)) (node (lf 68727731871803) (lf 7305649320498383061004) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 160532187676709) (lf 7895990169053459496976) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548449) (lf 7527172396562072010796) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 115457378631706) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 9224263827654508593166) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926016521) (lf 3227975) (lf 882798990016725018) (lf 40134926016521)) (node (lf 11879686285) (lf 9298140881439586730008) (lf 11879686285) (lf 11879686285)) (node (lf 44535388921925) (lf 8855401035659521736776) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517069) (lf 1098989370558283850) (lf 16980517069) (lf 16980517069))) (node (node (lf 113810124955787) (lf 3506553) (lf 9076563787469136674854) (lf 113810124955787)) (node (lf 16443220149) (lf 9371927859933582409756) (lf 16443220149) (lf 16443220149)) (node (lf 16174948553) (lf 88519813054472) (lf 16174948553) (lf 16174948553)) (node (lf 66528440377431) (lf 9224137723566407106568) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 972878685320454280) (lf 7379382255796850196496) (lf 9076897078030818508882) (lf 972878685320454280)) (node (lf 4094074909) (lf 9150404808059149271080) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 1157540562485264398) (lf 5973385289) (lf 5973385289)) (node (lf 1144052860663316666) (lf 9002893890470824935436) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 161631296618535) (lf 8043681215233716191248) (lf 161631296618535) (lf 161631296618535)) (node (lf 1459212463857270853) (lf 8855337970971087274030) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 882795697723179044) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 135247849275412) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261243017) (lf 3424597) (lf 1107994367903711258) (lf 110512261243017)) (node (lf 11879702699) (lf 7600815248872875294748) (lf 11879702699) (lf 11879702699)) (node (lf 13758980237) (lf 8855419052257054507084) (lf 13758980237) (lf 13758980237)) (node (lf 16174932143) (lf 7305541231908302716936) (lf 16174932143) (lf 16174932143))) (node (node (lf 82209907356971112272592904) (lf 3473791) (lf 9076897053841562697766) (lf 82209907356971112272592904)) (node (lf 1564855) (lf 8043564129339985739806) (lf 1564855) (lf 1564855)) (node (lf 119861130453186) (lf 1098966828892192776) (lf 119861130453186) (lf 119861130453186)) (node (lf 136905775440087) (lf 9224479997138087886856) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 85837127663781805736280076) (lf 9371648630159615164432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 9150485872852442087464) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 108862456250388) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 747675606019375118) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825541159) (lf 9371900831738748370960) (lf 3825541159) (lf 3825541159)) (node (lf 47834058006599) (lf 7822320306140008218676) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194915959185433296928) (lf 891803990382395425) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522847) (lf 1098969576328445972) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 9002758795676143108132) (lf 42333143965709)) (node (lf 3288719377) (lf 7822203199355556839452) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720590862) (lf 9150566961834990714964) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 7986913395) (lf 909801896485748744) (lf 7986913395) (lf 7986913395))) (node (node (lf 679963) (lf 918841536971112478) (lf 9002956957358282653738) (lf 679963)) (node (lf 8120639513) (lf 7600977379558972555294) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1157532865769537548) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775554777) (lf 1098955282677137420) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14966841503) (lf 8043537100045640073232) (lf 14966841503) (lf 14966841503)) (node (lf 17114325175) (lf 9371909852132142661672) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 90168610816026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 1107963581577773070) (lf 2105473) (lf 2105473))) (node (node (lf 32438747504683) (lf 6420178589958019465240) (lf 32438747504683) (lf 32438747504683)) (node (lf 4899528773) (lf 9372062982216054931510) (lf 4899528773) (lf 4899528773)) (node (lf 942187) (lf 1157533967294447658) (lf 942187) (lf 942187)) (node (lf 3244331) (lf 909835981346619412) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1122439) (lf 3473729) (lf 945846087204503578) (lf 1122439)) (node (lf 11068316686594672459788) (lf 9150422813661565763608) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246156383649867) (lf 9372062984415078187066) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 7583899689) (lf 1157562556342026308) (lf 7583899689) (lf 7583899689))) (node (node (lf 7527046286980976582788) (lf 3195253) (lf 9076707901557701165092) (lf 7527046286980976582788)) (node (lf 1523892) (lf 7822338307344378200092) (lf 1523892) (lf 1523892)) (node (lf 7583965261) (lf 9372081028500401651824) (lf 7583965261) (lf 7583965261)) (node (lf 136905641205941) (lf 9076536749378697986056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117659959279768) (lf 1144026468625399884) (lf 9002956972751445442630) (lf 117659959279768)) (node (lf 16845873339) (lf 8043555127638289121320) (lf 16845873339) (lf 16845873339)) (node (lf 135804116164807) (lf 1157516373229092878) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243630651) (lf 9076536751577721241612) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 125905424130181) (lf 7379508356586416799760) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105529) (lf 9372026947921477763116) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 134149076582426) (lf 14832803997) (lf 14832803997)) (node (lf 3178761) (lf 9224317870850037137422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188989886728962057) (lf 3162443) (lf 1098971775351734298) (lf 1188989886728962057)) (node (lf 12684992653) (lf 6346391615862070296604) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 8855419050058031251528) (lf 44535388872717) (lf 44535388872717)) (node (lf 15369609389) (lf 1157559258746617938) (lf 15369609389) (lf 15369609389))) (node (node (lf 6420178585566483398790) (lf 3277179) (lf 9002893904764476096550) (lf 6420178585566483398790)) (node (lf 1098981675520925860) (lf 6420223629252828135454) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 747672307484598280) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 9076680864566774104072) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3959660571) (lf 8043465042451602014224) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 7822257249148155150376) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 10804740116) (lf 8120901657) (lf 8120901657)) (node (lf 68727732084829) (lf 9002902897670079692812) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 96218610196615) (lf 7822338300747308433424) (lf 96218610196615) (lf 96218610196615)) (node (lf 117111747322053) (lf 8855364992568851546158) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587355) (lf 909817295487451172) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 882795691481792532) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7379454317793297612932) (lf 3424599) (lf 1107996566926999578) (lf 7379454317793297612932)) (node (lf 96218744414351) (lf 9297915703657241051164) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 9372062994310682837068) (lf 14832738501) (lf 14832738501)) (node (lf 17114456239) (lf 639585915219591176) (lf 17114456239) (lf 17114456239))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 7453367404769078444074) (lf 79724190736521)) (node (lf 2023607) (lf 7822239229252087496734) (lf 2023607) (lf 2023607)) (node (lf 64327135158293) (lf 1125988426656464904) (lf 64327135158293) (lf 64327135158293)) (node (lf 135805189939383) (lf 7748272099076415275020) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120958896832669) (lf 7379409277394614468624) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228309039) (lf 8855364989270316662824) (lf 4228309039) (lf 4228309039)) (node (lf 67626072694859) (lf 111059332055060) (lf 67626072694859) (lf 67626072694859)) (node (lf 14093889002893577470014) (lf 909805195020632078) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 97318121824421) (lf 9372080975723843518480) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393167559) (lf 9372080995515052818484) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 909818394999078950) (lf 2105567) (lf 2105567)) (node (lf 3260709) (lf 891806189405683732) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1207006484530069517) (lf 3228003) (lf 7453250307880231714852) (lf 1207006484530069517)) (node (lf 7583703081) (lf 9297978754052024352796) (lf 7583703081) (lf 7583703081)) (node (lf 14027448519) (lf 9298276022413756923988) (lf 14027448519) (lf 14027448519)) (node (lf 7986896979) (lf 738665108095582216) (lf 7986896979) (lf 7986896979))) (node (node (lf 3557007381) (lf 900827139132686376) (lf 9224471008630530801706) (lf 3557007381)) (node (lf 16711622839) (lf 9150512888952648220702) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364932) (lf 945832893064945676) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445854497302812229816) (lf 747674506507796492) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270365) (lf 6862963493724590800912) (lf 270365) (lf 270365)) (node (lf 516157) (lf 9371927866530652176424) (lf 516157) (lf 516157)) (node (lf 1126020867820241098) (lf 93461307203610) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1056881) (lf 9224110705267177717774) (lf 1056881) (lf 1056881))) (node (node (lf 1342130966160048171) (lf 8043492068447412797464) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 4899512329) (lf 9371846811632964010042) (lf 4899512329) (lf 4899512329)) (node (lf 1892547) (lf 945849391041364010) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 1126008766681628692) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p38586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x233c436522589a615e24fbc0a7014a27da911c54909f52bb61d484ab0b7a487457685f5084a15241e9522199ea33dc1d3521d8b2616541e94d439a8635041d34a13884a124a4fdc9fb0146284a8a8c81b070d2ed62fc915103fd2bb6255921d0be92b4e57680a7014a2b4a576caed01462ed290fc3a907a1206640c8386a43b100c249521b87560f8400648798f3621e2905d20b02a11ff646287fc8127061c2d1809302c121d63cc88750bad48662c6821f088a2004426c8771099206640c88cf91a2233a90bc1f1005e105290ac54f0e01484e6dc8db7074d33be1458347033233b66778ced074d48461458347033209026e5cdcb1b9a0e9a907c34705160e9a906c3bf082d482e3e683870f3220826a3cd451a8e0e9a6e8c5c10af1373e6e78dd1074d4826017800c9a9b352c6a683a6a40f107c8ccd199040146ee2fc91bb036d48168a48840a407184430052018c1e18028ffc0af0fd21eb645587ac88670eb421951fd8ece183c374481391a2204a8edc32904250fa61d583e88ecb1de43b251d9918a1f1a8d3c387112e226440f51a5915622f28afc0670452025242ec8d110b9450e2f883a50746023c0764d798f061e046bc87150e3e1c9464c4b438f0e1e145a28b3d0c362d0a6bcc7830f0232266448c150e271c4c6104c898e3a1c24609478b835e1e1c3c187810bce177c1d183910e661cd42ab830f06523224330866308d2090c13780bd0176123c2458579075e18043c591430c5e388c30286071c2a46546bc51439bee18143038df3228635e61fb91da997347641ec478f90d620ea3c5c78f1bf637dc21188410f161f9c41a8cb88f1f080c3fa87f90f161e3c3f38835108a108c7118cb987ba06ec28182c1024532263c187810e6a0ca418785fb0c1e18448d38c891b0a36948fe91a5039e07640e98cb91af200448d081a91b4208548b3887f0f1b1e348af51fd9b4a1e0c3c087350652361439987870f0a17c42f685df07460e643178d910aea190c32291cd08ae3664295840d1b12090428383f7234230e43768da0a34b183c6448da5234e1e0c3c087330f0e46946c885751b32141c8fe87f50f161f9c41a81b723460f728fecc890f061e048d28d910e6a0ca46c2830f0f0e47cc68b848b0cce47ee1218202a3e7092c10151a599121e0c3c08735065236142fd830f0e66155c3c391f3234945c68b38da09913183c6449170a3e71e1c3c087f50ff21e2c3c787e7108a06dc21191a3848611a4333517181e635b2644c7830f02469c2fd8735061e1e1c3c28c890cce090c8b891a30fea1fdc3c5878d0fce20d443f81bb036e47ec8fe861f193a1b0c8f951fda34e1e0c3c08735061e17ec3c38c890cce090c8b891a30fea1e2c41a87e703761fdc3c6887f07b61b148f9d1f30bf147ee35f862107b5468e3c38783234607f28b8c7830f021cd41949170a3f306dc8fbc19523eb46bc3f251f18f0a17b42f386830a02138c6174c898f061e0439a8329191245c28dac065236947263c3878323921072644cc890bbe11a43c187810e66155c39a830f0bf6469c2f385790bfe47d43c687f723e247ce64491f2a3eb20dc43f83d907ba0fdc28184d323e6459c8f887f90f1e21142118e3909e238528f9c62f01e635828f8c7870f0646928e4c4350c85322607b91c88ff71e1c3c28c888f231e443fd51c98f061e043998575239147be3c88830a34f18446c687830f021cd419486111bee183c71785fb061e1ccc2ab91a723de18bc711857501ee38aa8f7c2030fea1fdc3c5878d0fce21fc0db916703a638b48d08dbca34f18442fd87870f061e04121824b0cce34ac234848b1c4618bc8d38422a3db18bc8f5c4232332080a8f4d18507b1479e3c887eea3cb1fbc1ee91e38f2220f23d5c8bb0f5547862f885df0aea124c290802d0245477e0e781d903a633746e491dd802206a28edc3d9036e476641d886b0fd92fce3c387850c3e18845f94c898c3e188464451d7802645aa8cfd19f0bf147564558842a3a71e443f151d1875a18028e7c6050c0147363c387832371472e1d6801708a20f4a8e4cd9901e635928e3c197238b46bc3f94851a2fa21428dfc7870f0646fa8e1c01f0019470600f81f090ab21ac42a48539122214a8dfc22b0c8946f62fc91bb8fce22ec43e51b9889e190a8dbc1d3032946d600b800ca36704246b451b189e21aaa8d7c8b90fb146b68c88420a29f453c42151ab81be00748d4c0650185469e422878f0ff2469610091a3842a19128d0c7850f060ae4356519f9106465c211519d90fe459a8cdc42122ff45fc1dc51998ff2465e4358844a32b074c6e0519383a636e28c8c8450bf21e3c441518f83a6371a0dac78b0fce06d28c6c78b0fce45e68bc82a0a3170194014800ca313108c8c3c3dd230b45844205183884246061de917f907e45f645c8826a2f71e143c0851f0dc145e616081baa2ef1fd43c587e7036d45d60329173804a00328b8c0f31a9945be0a68080a2db01948b5c01d001945a6032800ca2cf19dc2fc51658bf20f748b1c87d22c322ec41a515f8fee08028aec5f922a2080a8adc8ab0fed45368a68202a2b31e348abc87f0bf1455629084d6a2a717e48a8c7f7229f22ac43f514d8376452e3fa914991761f9a8a3c7870f020984331514581ee380a8a1c1d31b6945061d1839f037a07aa89fc3df0819) (ReplayFast.packedGroup 6 0x1e1c1cc85e7074a204406a892d0106345c006815f157201a4341879d162e01cc16382db0411345e40887810f0e03544968d17001a1e043c385e7074a0e64032806902be4ae455c4d1790221e043c380d50f06327c4968785193a17b42f383a507321a2c63e8501001a46d4034815f1a2e2ae26b6cd6d1ad11fc63c287810c2e0b920eec1dd0f7e22643f851b383024a828d8c7850f0646c240ec387025a20743dec8b50f79204600a91b28f3b06fc06a87810f0e24b40068017002a1e7451d8783193e1e1464e85ed0bce0e7c1cc926d102146ce1d1839f236549b692381bf01aa1e1c3c0892d07460e7c00691b3801e48fc0f9928a8d5f13e43574859903a0e1a0dfc3a500ca48a2041c0d50f0e1e044968859001a1e1c3c18781074a0e8c1c8806700ca06fc137922917a62c5c05189dd010a020c324485987460e7c00a800f03d248fc94548118a020afc63e91b317b906fe3c187810f0e327c2f385df07320e44033806500d2347c3c5832b0afa34f460d87171925035606a80250be20e941d1801f01dd035600f80d50f0e0e8c1cf81f1037e070c91547958f02198206ac7810f0e277400380010f3a28ec0c08073170600cc13e801f251621643ca87b301ba035424d80a118da486c408485980661e043c28787193a0bdc29f818124d91e663cc885890231e043c385f107460e9407789dd0bda177c24d84a5094231b46238bd909261144207479da4961e723e7c79b10211e7695b80730f0e1e0449687850f060e941d18391001a019c0328069256a48a455c8b171a2e4ae41638209022a322c2d9879d0276306c14c82db0d5a09bc2fd86628f3b1e0c3c08787193e0cf42c8817f0eee0e641c881570f8a1f343ce87990f9e232c0b6874706b61c141958c1a858f1e0c3c08787193e0cf42c8817f0eee179c2ef8361058e055c3e287cd0f3a1e643e788cb02da1d1c2d687050afa324a163c3610f021e143c38c9d05da1e0c64f833d0b221ddc2f385df027a324c2be87050f161d1c16388c11017234440552b98f061e043c38c9f067a16441d29229162e1e1464e87770bce177c6d08d39027a059c649857d0e0a1e2c3a38de911820b6c3ce820910160bb41634d178f021e1c1d29229162e1e0c64f892d0f0a32742f685e70bbe1a0c345868d18fa2f7427d8d170246135c16d82990afa306c3c5813b1af9345e3c08787074a48a458b85f10bbe133c2908c93092604f46368d171b2211c46c652b78bda0e941cf800f026d4ad62f383a50732057a959c7870f0217c42f383a507460e64233842900da109c64980ed02c248a463689dd15722c5c052813d1a2d4ac643b87c0a55f0fdc70e85071c314a060369280a55b1e1c3c0861304d6198a172c2e50dc54a6e19e8158a4c31a349304ccba536332c1fd8e10a52b1e143c186030d554a463c387812522186c94a52918f0e1e049488c46a557175c06c879710e54aa6952886c8f2f1e5c3da52a791264a9646887cea4bb497442b52a380de0032950c12f199e0562454c8bb11514a7e0f19292a53b182c356529b87fe332a94cc06900194a5e59d83baa52b18845c152938c1606aa948c61d16b54a3e3c187810f0a32843c38c9f0be217b420b928d8c363132945c7870f0a1e0464e8b830c42311a8d9c68d23654a26015800ca50f49fc1dc5285877a49fe59d8194a42f01ac8b5514f801e003262fd1630bf1010e2f885ed07460e7c021921698bb1e0c3c0923098a717e48a7841e97b32f64612c603245d2f665ec82a30f061e1c32482150f021e1462f8c6118ba17c42f685e724fe1a2c6299285245e17ec30284f70dda186c612840d22f638748f78dc8a50b1e0c5ec8787250a192293fcbd90f061e1c32487810f0a317c62e927f250b068c3214bd98f061e1c3c0878518be318462e8bd924f21a3493f92838c0e190a940c027001949fe3c187870c9208546e3922f0c0a386c30d861d24fb0ee493dcb3b032549e63c2878324ef180c3564ccf8f8e23143dd48978f2e225a62dc683057d300e601871718b5332e66783f719950106020800ca4eb0e8c1cf81eb03e249ce008916aa4e3492c006526f81ba1ecc3ca926d8f7a04b2935c087001949a61ed9267877649968be8832a4c7159471a526186721d2a92cc8c51185454e8a9820097ef2fdc1de47898f121f640cb51ef876a2fde41891d3032d2f9e8fa81b896771f84486c86b105d1f8e3f191ef077908263c0878517ee1e1c5fa890d0f0617c42f6861d0c362cec5f382090c06191432186ab24b20efc206525f8c321802104c7810f0e2fd43c28bf70c362f9c30e8b3b121a0e7c1cc82a1053a082430382be84131e1c3c183a3073e1914321819903e6010c027800d0412021c908525d916a231a3e1c79b0f85496e26e8d68a4b31e143c183a3073e1804356861924af06640f552558086013c0064d6d8dda35b2929c2bf053949461dc924f8bf2209c926c8b910f5492e2f683a5073e007c09b52498cfa17e2923c60b234149163078660a4871e0c3c08734a48318441f8519b887a466a91fc5f10bda005c0078416a47b00f491dc7e50f3f22e43cf51e38fde478c1ed523987460e44017802904dd48de29083f0a46b00b41f852338556065a918c3290e6948be3c387830c8548b61b7817887e30eac1f8522b8f02198a914c3910bbe05e2913c5d70ec2)) (q (ReplayFast.packedGroup 6 0x17b42f383b109c62122459c2f50f061e043c28ca10bda179c1cf8399057e14045ef868f190521262808c828f6f226c3d9c8770f6d04b60c0812c837f1e043c18a3d125e0e942f685e70732057c55d8107190613e4290800d037e047217ac3a50732179c0af82f480871e043c187851942012c37a8c4d008622c237ac7810f061e14650861b00950bd617a87810f061e14650804b0be217b430d8c4d0e6e103217ac7810f061e14650804b251a1e043c18abb0be217b417a873708290bd63c187810f0a328437a82f505ee2e2402b8a3c8deb101401887cd0d061e0c3c087851942012c3bb88c3147a14fc30e8b8900aa277c14084a70f661bd44598c61077e320c0838d6510923562459c17f00ee49ba3d9c04b094e0a043c187810f0a328429f817f116622dc45a88770f661f0406e812f00ee041c63083bf1905230e3c187810f0a32840258057116318745c448498f061e042f685df0d6a141c2958c8c904f0a8c356481b803e332a408cb890c3e3132402c52102391f5e1d58013080a0f3a3e6c60923611f1e2c8833d0e9605543ddc8cb0f6321dc3e6479d880a017a3cdc3ab24051e4e3c387830bf61912156c6030c0105261568ab71522052452642ad855a2bac09e8c148e6f0eac30192028d170eac8aa45b38f061e0439b453b8f061e042f385df0e6a15f224dc79b0fad0e0e3c3878305e3180c32242c780961e143c08c1f0c3a2d22156c14302762c4a104c6090c0105ae18c820082271e1c3c0810d8c221982041c08312ae01ec4c5408380ee01e4536404b8f0e1e042f383a50732020c02581631571035e202805a81ab209c1de40cf899e13e2026c7870f061922025c7830f021e1c64f833d0b221e1464e8777073e0e64025879311860134930874b18b62f72026c7830f0e181c32187870f021e0c64f8785193a0cf40258793118616443bb874b0d1631f4067804d0022020c49683bf2566470a069c06b0019034630683d0819f06340258793100a1e0c3c08787193e0cf43c28c9d2516033c5ee868d05e20ab2067c19d03321e0c3c3864480a701b4006404d80961e4c3c0878701a21a0c02680cf01061e043c385f107460e9407889dd0f06327c2c8817f00961e4c3e380d10d06013494d807717b2014c63e85ed241901363c3878100a631f42f883a3074a020c07889dd10921e0c64f85910bda179c026850107620efc5ec807709421112068c7870f02012c3c988c30f06327c19e85910eee1d2a026c7810f0e0e941cf85ed026e28ec0828bdd0be20e8c04180f113ba311c945804d033201d45cf40cf988e1e043c385f107460e9404180f113ba17b41cf8137196a00d451d40538f021e1c4618783193e0cf42c88785193a1ddc345874a809b1e043c385f107460e9404180f113ba17b41cf8cad006a04dc51d404b8f061e043c38c9f067a05fc0418785193a17c42f683a507461eec0678bdd009628ec29f82f7025a04ac018810701e231f44ee8033006a2e0c623804d031a06645cf8075082e09ec1d883bf17b2128490c404d87460e7c0f9404b81061e043c28787193a17c41d283a30096277402980f080971e043c28787193a034464580cf17ba012c02682f501a62e0a026c7810f0e033c5ee80d11916206c0bf87830f021e1c64f833d0eee1e1464e804b070e21bc2f683a5073e04dc069804d24960e941cf85ed026e032c3c08787125a017400687810f0a1e1c64e85330f06327c2c8817f01061ddc2f885df01aa2c5c2d983650bae2f4c250849b17b231b495980b9084e101424940d58f0e1e042ef83a5021a08241ab835f18362f4c05a922c81a70e941cf85ed026e00c43c087850f0e3274299886f0f621e0c64f859102fe1ddc02b8c47094a175c06d85b3014248a458b404b81061e1c3c0892d0bda0e941cf827d04f609dc5c18b9f17a648441038137009649c2068c7810f0e206c3c18c9f067a05fc3c28c9d0eee043c08a8113162e08241768361070e1e043c380cf17ba1e1464e85ed074a0e7c09b80d100a62772068c0830f0e1e04496827d04f609dc5c18b9f17a6012c90882070019033e40d87d10f761e0c3c08787193e0cf40bf80830f0a32743bb85f1074a0e8c17880d5147603442e785331916043c08a8b1704120d841c38171014203b44ee80d30f0e1e041c180cf02e2043c58b40d38f021e1c3c28c9d01a214ec62385331916173c3dd80d514760bc440d87d10f06327c19e817f01061ddc0878115162e08241b0838702e209f40698b8300ae32b2068c7810f0e1e1464e87bb01aa28ec3c18c9f0d1a0a8c3d8817f010624b42f683a5073e0b1c0858137249631f4018804d001a034402989dd02d6342c06b80dc82d7020c3c38781094212945ec8c47077e4aca06bc03101061e1c3c083a307320e4413e827b04ee2e0c5cf8bd300ae081c6238241094a4a7c06b80a104dd014e0288053252103461d287810f0e1e1464e87bb01aa28ec16382f10f06327c346877711621bd440d87d1067a05fc04185f1074605340688c8b021e045458b820906c205a41c380a1019e1e72068c86f0fa21e0c3c08787193e16440bf80830f0a32743bb85f1074a0e8c35f8209021a2c5c2d985d702d60284068879d81da2772163c7810f0a1e1c64e8783193e1a3415192791ad10136026804b25210356178817f0a7e041409540838f02) (q (ReplayFast.packedGroup 6 0x1e0c1d18399042a09043218435083e210c42288ab10d621fc3fc8201061e14ec8d08c8b99160c6472491671c8d322e8b88da4937b26f4645806d1b222f7c5cf87870f02179c2ef83990722184c3338de104861e2c195857d1c7a35e418c8203231a1fd2645cbdf156d316e1fb83b8937b17ec3c38783137a1912626c1e30351311e0438642937b08545ef8b9f0c5e10642fd87870f061e042f885e70c1e2e843338065048607fc32187f90fee10d4233886b1156211443f84210aae1ccc4de85650ac2392472191670f9a391a4decdad1b4a157c8b38d990f9a36824b0c991137a02a44b04bdf80d617c403785fb0f0e1e0c3c085df0c22124c33382070c8926665ee8967015226625eec0a5014e2b5a5ecc0f31a992e7e3c385fb0f06190c5cf844f1bf610d41d1839f07320e44309860f1b9e382c6c2878b1c1a15943158421108622ac43f91671c0e1f348a24bd38bf2458c1ec4ba18be2177c5d04b9f8be2177c5cf806900ca2e8655b861109252e7e2fd87870f0617c42f38b9f08ce190a5cfc06d156e17ec3c387831693109c32149b395a626ca55cc5e70bda14041cf8399057e1e146b08e3b1c2a370471c82ab09c61bb45ed4ab78f0e1e041d183910cce1984536c61304dd018e031800100c128ee0bf810705e604ba351c6a30c01284e14680ec93bb1714295495785ae0a841b7811a882712ec14a80ee882310442f58412925b12a450948c3896216542fa48b7897203b2459c2790cd922c6353859d0ead058e0c381628f6b048c08f801f060604da3bbc33d0e9116ce30283ce85eb18141e941618a86170c25585f482b30ecc24e84448227009405f40db8bae4aa40b8405782fe0cec03a815880870e641cf85e70bda0e943c08783125e0bd4021805701b601ac2d98113147a14043bb81611906058c55d810b17be0afc00892708227044c0b0c0430b66007406d806b00ae0bd43c18781125e35a400680111165044e02b82f50f061e041d285ed0bce0e64280877702c622c206dc043004a036c089804300ca05823bbc113008601943c18781125e45ac2d9c057251d044e02b800f002a1dda06dc05705ea1e0c3c083a30732036c0898011048222cc5d08dc71a16086470341138bce17c402b811308ce010c03680db003a05863c18781125e0032089c7830f0e0e8c1cc81130c91036e3c1878707460e6406d804d02274a0c12040db8be2015c02185e708ce036c242811281b71e043c185f112ad02d68f181b880af1e0c3c08785194224bc02585f10bda02d402b861b0c3a31345c492550829015e05a804301421e0c3c087851942012c1d285f10bda179c1cc806502c22aec0bf861b0c3a31345c4841500aa00c445b805713be28f425382f70a7e036c3da88990f7e04bc08381051186320c5ef83bf033201321e8c60507a102d63c187810f0a328402580b52519097e12f82128a7714ec2d948b19906041c55d40b5808600a420288b100321e0c3c083a3073e24b45c481f10c32010c3c18781125e0e942f6839f026e0b6c006811b016a0732496c7830f021e14650861d009522c63c187810f0a328402583a3073e07cc4584849a4f60eea3e0c24108ce19223bbc2f50f061e041d285ed0bce0e7c1cc82bf026e22cc2808bdf147a1f046b440439476010c3bb82f50f061e043c28ca1009617b42f383a3073e0e6415f8bdf0c3a2e240f981eb080a015c4968501147a1f060848c828deb34e43768d3a837f181c8df40438f061e043c28ca100960e942f883a30086277c077928d0f061e043c28ca10096015445840438eee0bd43c187810f0a328402583a50bda179c1cc86f50022010c0b18abb147610142808849190635a4685810b0c3a01d45ef8b8903322e82021c04b0f061e043c28ca1251a1ddc02182f50f061e043c28ca1009617b42f384050a02320c3e0861d1712015c0df48498f061e043c28ca105ea17b42f3850119061f0426f88491c321bb470e88118c2a45ea3e0cd691aaa35b426d861522f6359237ac7830f020e942f6839f026e28f440880150dea32d40198b8905ea1e0c3c0878519420e8c1cf8d6d0fe207c237ac7830f021bd462683a5073e17b409b8a3d01960bd43c28ca10096179c95a8abb020e320c28087c1116120463c08783074a0e7c2f68137147a063417a804b0bce0e640b189dd1576041c0828c8317be1404536807500ee2e846308199077e2042536c7830f021e14650804b073e0e44656861b006631345c483bf19de013251dc7810f061e14650928d009527766738cb5019a344a4c5c45100d2025a3bbc7830f0217c43bb89578f0a328402585ed0c36105462647778f061e043c28ca1009600c430d861d189a2e2445b805700aa28f44ef818105ee14fc253877724dd1f0617a87830f020e7c1cc8abb020e04146418bdf077e0afc0cc809e8eef1e043c1804b0f0a328430d8c4d0c3a2e2402a89df00ae28f445b8031074a179c1cc807312ae1ddc0b18abb00ea04145d0819917bd1dde02584a70f061e043c28ca1147a14fc17b81810eee04bc3e08877113619b24abc07300961e043c187851942186c626861d1712015c51e83a3073e07ac461892d85ea1e0c3c0878519421fc46b648c385ea1e0c3c083a50bce0e7c1cc8163057e2aec0828bde916f012c3c1878104fe0a045c4805513bd212617a87830f02) (ReplayFast.packedGroup 6 0x2dfa3fbc7870f06012c648870d181d1bd66d68e430ac238f2361c6c30f061e0491886c30dea183c3fb48358f061e0461e8c350e1630ea3fbc26710fa177c2f6852b0f0e1e043338cb508d2122c3fb8e331c5e38ac6c68e230cfa158c315919e8fef17fc29d92750bbe179c2bd8d1b106a33bc3fb48358bfe14ec93a8785106a37946be88450ac6321c30e8b6e99df1e1467785071b32348c2b286bb166e310430f8b7a8fef1fdc6d24d1b9c8603dc6d64cb1840a1e4a64dd149105121f62ff887d09ae1e1c3c085e70bbe099c333848b0af930fe92783bc90fb140c3c3878104ce45c43338469091621f47198e2f1c46363433e862b0aca467a43ec5ff0bce177c2be853b24ea34e441a8d7d1bc218ac2b29188906b0f7441a88bb108221f46918c3f0e321c742fc4c3f9a4630fc2fc867d084638ea61fc7830c561c2464d8b7c917b18ac2b284228deb183c69586f51a6e34ec2838cb11a3d1bd669e8d271a7619f437a471b8e52456445e46f59a3e34ac2fd87850f060e9438d92291af20b0414c8d1b187e1ab40dc86f50fde205c44786289af30e942f687b505391c6e69d8d1f0f0a0a7c38d915522e2346c61f8d791ae31aec5ab4d279a7634ac68f850319631e148b88d1b187e02d4160829d22aa348c35e8b56987f14ec2ff83f707f6349c8b18cb08e371b0c29d82130542090c160871b03752de671580f71b192dce6f280f71af92cde3c38785187e323c3108b78964f1e1c3c28b26915f074c0c948ab8c3a2fea38dc7ef102e22bc3f6886b107634ec1ed86cd07ee2cdc37a46c38e361b0c30983a3073e0e641c8878b1b9d1b0e30786130d8521fe3fd8b72908b1e1c6b847f781ee3902361c71b232a1e043c187330f1635f46f686c30aea03dc6f246c38f021e0c39a878b0c221ccc2ab830f0a7617fc2fd87851bc218bc65a92751a461fdc8b38de90d5a0a642fc86c316651fde31787870f02220c43f886b115621143fb84232346080a8cac71b0f16347a8c6cd230f0e1e14622870d1686305c3108bf8988b1e1c3c28783188945ee3c783dc9ae32dc43fd8c369a471e143c0804b252235e430f8c4a97a3187430f8bb8964f2f445938621176d2fce3408e4097c70b7c150484385b60a8238dc8430e36348c3c3848b0a7617fc21783a307220e642fd878306560a7c012800d0c8a115c0d08240966b1c5438f80428e37210c38d8b34910322042fc4b338f0e1e145998bf317c618745f2471b8916184c3c387810cce090c307839907220cac15082c10e3637bc6be8ded0c5a0c6433e915c8e3706ec3f787e7102e22ec44287f51a7218b438d4d399b5a03cc6b84ce79b92004466e4b358c2618443078d3d1a76347c6958ab70c5a11a459a82c11a3606e43f687ef10d6205c41d888507ba0f648b3850707ee34e469b8b378f9a349a59ac6111a56183c69d867d0c26347c3c28783053a0a841878d1b22aa45c46bc8b330d7a2e143858ce696671e1c3c28b35166e186c59951718c2245ae29d85ff0be217b4206841522c7004c8e151558c2614ec2ff83a3073e07ac0f8819b238545168de81b89a3714ec2ff81d303b2346c6588dcb8022470a022c5ff0a7600341d285ed073e046c02281369b830c3c1504d8596be2d8430d8b4c9af31e143c09291170d1c6e38d82029ad31af435d8d55a3ca06ea697c61b16e5345e7228e410f9a3872689c8850bf1342e43e85f899df17fc281850709ae38d2673c5f90cfa21f443f88bb115620d43f388bd07ba06e43638728993714ec2ff919503b249cc6694c4599362e043108c44996b14ec2ff85f10bda10348eb8414995b1c8438b8042973f00540d4471b8bf21c4638d8711008529961fb8e1e9087179c2ef839907220cac2be884314ca38346fd8d851af215942fd87870f06183c705867d0c8610d48d64a658bce177c2be839907220cac2fd86130c1e299471e8d911bc238ec6bc831904061fd43fb88bb11561f9c43f81b722ce46548d08e3894cb183c2fd87870f0618bc53286430c8a10d410a81ff0ff21fdc43588ab108a21fc2108565173d327600791c294cb18bc30786130bf61e1c3c183a3073e0e641c88def1c92191410a81ff0fea1fdc45d88ab0fce21fc0db916703a629947234c8b886a1082532d2471b95210e2f385df0afa0e641c8832b048629947068dfb1b0a35e42b285fb0f0e1e0430786110cce382c6fb846901ee47247018841108622ec455883510fe0f648b383f71c0e1f346f94bdf8bfe17ec00b83ce94cb17ec3c38783174229943218645012214ec2ff9172973f49246d24b9383a62c7a532c2430f0e1e0433384690bce177c2be839907220cac2fd87830be2190c322843508ce08545328b491c7a36446bc8cac969318bc9034a6587460e642fd87870f06090c3c086670c8a0904321843508d2183c0fd91a11916220c4358845083e38f44dec3191b2125fe5c98a6500ee25fa29dc53b01422f7c2fd87870f062e845a48ab68a7717ec3c38783137a14ec64e806d0c2637843c58645193a01b403285f10bce1e1c2fd878317be0e643218467042a26f429d8d91173e177c1c8832b0afa38f46bc8319195b08043fb88ab10fe183c71d91671c7203dc3e68e34993b26f429d85fb0f0e1e0c5a48d2e8a7711a45ef8419174201942fd87870f0619143078bdf173e18bc20c85fb0f0e)))) (q (q (ReplayFast.packedGroup 6 0x1861608dc0808b011436180a1174218445bd806082cb1e143c18c490e163102030c3a30722011436180a104de14ec2ff83a50be20e64914832b22d620d40c8816501de01848e141919c1a092c6f74165906a1e148c681650c36187c4bc4165a31a348c3c2878308ea2ee2030c3a50be20e8c077800f01d9011630986c30142011403086111bba197429d85ff0f0a1e0c1d28c5d22e237bc69187d908e237842179229196208448c691430322187c30d81648323463469187850f061af2030c78b0d860284022860f00c239243088e2f0cba090c29d85ff0f0a1e0c1d291711a461f642388e3b085e48a43c98215040a450c150829f231a0b0415181bb0fce22ec3ed81910d7b26ec23ac8ab0c3a1c345ac41918c3e06420b2cd271689018636180a1008a090c29d85ff22e211d42818ac704220a8414f82c1023204540dd800d0fda1f9c35e886b1176018441d87db0bfe14ec00681a1042a0594308839f07320afc3e68ccb07b622bc6de4ac7996201123fdc6ed0d9911d636180a1008a19740b2878b22e2348c3ec85b5074a48a425f853b0bfe1e142f385df0ff6135c35d857d083210bc6588211228626ec1eb84970a6211d42858861909e226443049bb95e602944dd47d98f0e2c9c3ec86210c3a309a3ecc7870f0a31ac30f8c28808b18445e880450fb2183c6f647d98fb20b0436180450a76083c05085ff0f0e1e0430786671c5e11a4563916b0a06045408c83dd001a20ec35e886b00c61fb466e8b3383b206e23ecc045053a0a8c29d820f042a1e1c3c0860f0cce38bc2348ac70a060f748b58833166622e40d887d9032306440df8dc8958f059436180a10bfe17ec2ef8ac6808b01145e8d17110690116308804496f7059459bc7830f0215d439940458f0e1e0433384690a76084c10781650d8602842ff85fb0f0a1e0c2ef8c5d008a37746f7867d16f60b0414c86ad1bd21bb459b83dd0d9a20e4456c89111592dee0b286c30142177c23482150bfe17ec59b829d054637741ee883311721f640df81971b6122fe44888be808b0e9436180a10a76084c91481650f0e1e04333820f0bfe17ec2ef8045166f140c563c4d7125a48ba4bccac7014625e2022c6c30be202842ef87870f02199c249853b0bfe17ec3c28783166e45c402282c1022a0a6408c86ad001a1af40308d1b19962ee43768e2d19b22d860ec80b48d7b0e942f883a3011203b2022cd230d8602843c283a50be20e8c59981b10d7a2b1c051897901de007c0224b37a2e21fea0b2c6110c260592594c5f10bda0f0c2064965814e02a44b248358f0a20d2593c7870f0a3612455c78511562d0a55bc1cf2375211671988451c91206e3c28ab682cb183c0b2881b0d8637b4705824b07460e44050826f0f0a45c461a8835964e2f44594861b1641206e0b28e4118ba39243408ded0bda177c29587850f0645c461a8d23106a090c40d82c103761fbc40b8885166e46342fc8b350e122d0c30e8c1c966f31747248e410bf61e142f385df040a15ec6d291df0ac62ade37a8b36906b31747248e410d86028429d85ff0f0e1e143c083a50be2179c2ef820f0cce124c2bd92291b4a10c42b19143166e1bd430e861f17711bd65bd861b16a5059637a83a307221b0c050826f0bda177c29585fb0f061e042f38ba1156e11a48b88b61058230d43fd8c371872092c0dd87ed0fce21ac45d87af0fea02bc0b288352342321c14f84fb19c21cd465a81a899c30e942f6839f0002004409b811c996b1b0c125853b0bfe08540d081ff238603443168ce1199607645904c878bf60c3c14c81fd042a069a41ac5fb0f0e1e0c41a8644987337742838de4986f380c2838df6986b14ec2ff83a3073e07ac6e581f08ff71e143fd8cb496c345c414e915510ff2ccc43f8c38906b17ec3c3878307460e6412084570c851bd60df86f490371b0c05083a50bda0a7491487b48deb17b42ef852b0a7617ec3c287830bce0e8c1cf881b0cba07ac5b08211065215ec2198c37053245c435686f519de37747198dbd1c5a2dbc0e986ed16f51bd63fd85df0bce15ec41a86f5186930de1d286c3014248a42ef85ed0a5635e25b0c3a3073e206c0f5865d0bda177c29587850f0608149219171186e321c5b08ddd1c6636f469181d30d762d0c693c70d17092d861d1839f03d61e141eb85071c8637946e2918d03a6186c5b04c8787460e7c0f587fa986f0e8c1cf81eb0f0a30dc69385071bba321c6de4d2787460e7c0f587851bca3714643cd2303a635c261bc7870f0a321c61b4cef99de21162838e42903714ec107821323b6206c14c87830bf61e14356839f074a1b0c05092290bbe179c2bd85ed0a5614ec2ff87870f0217c41d181eb0cce45c42498431086a450c8e68d270ff64abc6ee8e2b1ab238b46de8e1109be074c15592848ff71e1442287fb1a5d349e3c28bb91a461bb435d88351c8d2ee65798bb9014626ea40dc5ed0bbe14ac1d286c3014248a43c387810be2199c249881b1a3f0004091481b8a7617fc68f83a3073e07ac0068d1b1666206c61c487f8f0a348c35e86c710fd30e63c28c391a45347e2f885ed1a36103261cc6bd0d8e30e268dc5fb23991b0e30986c2996b2114643cc390c3a2d4261ec197187717e492687d88d8718443614b6f96de498c6cc4b6f8ac6157c6c8487d8f0a1e040258c970c3a) (q (ReplayFast.packedGroup 6 0x1f541c34dcb8aae108a6e4c4692311205618d816d0faa2052162c24b03750b0e16282c31045371662f83da9b8303dc8144db183a246ea6d6c3f707b5369607a8fa69b1b0ef426284209b0b092c0ff4d7d8d9a1b243bc836311a323443b14d7987f60f6a6b8c2c1039e072a6acc3ff1d0d34ee07b90449a731bb434b4d378312061408e4d2f88e2461c20f4d2b863e0a7a45ac60d1169349e2d2835102c5346e3b6866099df184c12c81df0391118623083d299cf033403f4ce185461ac266ec3f907b522e645c83ec99b3076c0c9427984f2216265ad1c503251d3e3a787389963090c643c66b0cc931ae1d4800c84130ea41044c418dda342c45486cc947703dc4fdc0f51f5127de07b902a91a321d446c48c58c1a0f4a45dc60d00320f4a45cc469083d22d600c81ac9167107c1f98435079d2286202802300b52266100830f113122761008c3d061e0a8c14f4899853e0a8c0cb489188e20f72444c66d112e175a443c17f24150f461d483d08f8f05fc3e3487793ee27ea29dc04d0a7521ae29c8a3a90c71dfc459479d80261e720acc58702b11dde3bd8776904b0c04907415782fe055a0aac17f02a905460bf815082a705fc0a947618ef21d823b1c7790ec51d763bc875c8ebf1de43af47458ef61d1206ec18301b903660c180d8825f0604097412b830204aa3a3c77b0e8d1d2e3bd874a8e871dec3a147498ef61d22336c77f0cd9200e4128802902f21dc43147d590ee1f523d2c8170f491ea643587a88f4721ac3d1484f9132213a425c89910951ffe44c87fe90bf22d442f4857916a215a406c8b5101903e646280f890cf2344433488391222282439c8bb11111e8645d87a090e322e444e486f9172221a2fcc8830bf1175e43985d690db21c42eb482190de175a40fc86d0bad0e1e41083868f73207c1c340f98f7203e23cac787008a1e5261cc3a9236905b60be816c82df05f40b7416982fa05a20b8c17d02e124b62de892c91631e0c4584c378f0a4852509c18b142522de0c588b69317005c4c540d1803203422d9c3a90b650bd61d482f4986b00b491b4c2987524872613c18524592fce00a915e81e3062c07840eb831603aa074c18b01d103be0c580ee82bf061c0af43cf87520f3a076c18b01d905760c3815c82b7061c0ad442f875a10ba1e6c3a907990f4e1d483d289a70ebc26944d1875e13425e8c62f08410f2e1d483ca87df0eac1f743eb87560faa1f6c3ab07d913561d784d4885b0eb42164137831204da218c3ad08611c0e3c287028e031e1438046ff8f0a1bfa37ec7850df91bee3c286fa82f306140bc47758f021dd23abc7830ead21fe033887e8827062c2094093869a024a5d0c06f08652dee0268df690f3184c8a34823870e175c43c882296f30e1c412882296e71844247802907e12d0e03280df01312cd60e981b8965318ac283855f23112c9e26c83ba958f0ebc2f685e70bbe14042be84d4939745843ed49bb8f061e0439949798cfa2fca457cc3b032521ee43d85f884bf01ac12f4845a322108c2ab884509ad22ae0098414910b18fc300487f84620842422c50322c920ee2ab84d7875e135a41ad26507b520be8c2842281ab22e406a481ba4ce0f623f7d26507711f9e30f8b428fb30b0414e47cd875a1eba1d2c0450f0a1e041d247af808a18023c9c3f70d87136c1dd46bd87ee0ed2354c2bf053d068e02287850f021b8c37082c10a063552026c781008a1e141d2804c833f47fc0dd419d90d61eba026c0450be21e043c386610bbe198c1338493075a1804037824308d2451c0268ded1c5e181470e83f707b220ec43587ed036e074c0ec8ce723863372026c0450be21e043c386610bbe198c1338493075a067c3008c5d0486451c2f686bd0d5237746f7867d0c0a10346ea83f7009a0854102829f054606740d1918d115636c459a8c3c8d5317c43c080450f0e19842ef866304ce124c1d686010bda179c36187cd0d5201143c087870cc6099c121819f0f06451c33085f10bbe124c1d686010d7a1e4a3e6c0450be21e043c386610bbe198c1338493075a473a361c0450f021e1c33182670be219842ef849300de0eb48a38243033e180435e8c5d08d217b426985030c0a10343e682a3033a1f64719867d0d86084410a81a31b7a074c61e8b3516851b0e3c387830d851f6612187870f06355416086c305411f3602287810f0e198c3c18793853e1b0e10286488d7b17c42ef8493075a11a421a892d09ae135428184d9078a1af46ee8dd507ba0fdc419917d07691af626c85030d7a0a7416081bb1aaa1fb4708886b105e0ef235ec5ed0bce1aa63548500833b0e8c1cf819d03d5067e02287850f02067c1d2c2df0dc5067e02291470f021e1c33084690cc60e94133922918ba17c42ef849300de0eb42f3857b08620e8c1cf819f1c8237b47248da50ac61af401891c31652004467381eb03a6206a35ecded0be217b41d1839f03e2105466e81d91035067e2f685df0a561e4c5b982c10bbe179c2bd8243008a0e8c1cf81bb0fda1fbc43588171076221436188450c021af48a081f1033e470a35ec67d0f0a1e0c35e85f91a461c2438e86bb19291e4e2f885ed07460e7c091801f03e2105443f46c387ba2de235ec5f10bda0f04206453b9bee0fdc6f9447595fe028c4e5419180261402022c0450c2630d2022c6130089) (ReplayFast.packedGroup 6 0x68c8c782431c76382c31586f324aa1c4402191ea8de701143c387810de51b1e02681a3008a1e1c3c086790d8e38ec705862b24aa1bce23486608d8f19e48c782430f0a1e0c3c086ed1892312c384870d1a261e44101804d07460e7c1cc83911be609fe8f88d4c83471e143c187810be217b48e681a30e32013420687f104fe1c1467d8dbd0c5a382c3768c490e12312a13fd1cd03461c643e687f10d8e1c3c3ca84690bda17c4206918f04861e1c3c287810de62cdc72486ed0916310c6258d3d07b220cc41b886f0f5a18a405780ad04fe0da42dc84a70ec6235c33646f38d8e1fc48c78719009a36e40d785ed0be2473420681a30d061e1c3c287810bce177c27b852b17de30ac6198c2f185a16c437686f30c3a1d745a788d5037a20345f0836305952fbe0d186831aca1f32387c5ed0be2103434187850bce38cc7178b370dda13dc6c48e2a8d8f1fc48c78719009a36e43e681a30d0647343c387850f0217b42f385df19961c3c59b84f70a5638647158e2f09b61bb463c8c8118e6187c3638b6917de078c8a04e1987ee1f323f8d18f0e3201343f88db89b7b14ec316870e9b7301143c3878107460e44137848b0cc1362626d8c2e99f7068c33c91cd0e32463c12187870f0633ec30386430c8a10d410a92c099f7068c33c87cd239a1c648c782430f0e1e0c6c48649086a115c6dc887b22fa0ee467d8dbd04324b026dcc53b24a136260d186790e0a473438c804d0d06463c1d1839904824b0c2348d8916f614ec9684d89842a090c5da4cf787ee2f4a3e6d1cd0e3201340d1918f04861e1c3c183a3073237cc3e68cf70c9208541208069086236249798e1f0cf22ed26c4c04d1be618b46c48e1e99ef1f348e68db90e3201346f981a3231e090c21a845719ee086497a8e191c3d4bd60268df30cf218b496046c98dda1b22979d1cd1c3326ec6c4c5751b1203dc70c4e2d8bda179c28084d28f9b0eb4022922a8e3301143c38781090619820d1c79509061e5423491cd0e321f3470d804d1c5a381c1fb862d231e090c5e9867d05ca39140d18de8a5e31e3c1ec4da1842a064a172c0450f0a1e0433e82e51c891c6638c87cd8c061f3238cce47239a386c8c78243008a1e1c3c187811b42381c3308469090638b41fb83d9106620dc8be915b25e2192410a871903f94bc68e68e1b25df10d41dc4da193764bb42128da0a5db463c3c387830f02192410287349b432e842ba8da101ee38fa3fdc6770ff548a642a890d09b64bac91483baa5d719ec26d84cca5d3008c1f752e78462019c10748119c8e19dc33d8e491022390a65accb504014b2e96581fea5cb068414f52cb842a4b2a96dc5f10bda4b6c3e052e3a4b22082970c4d925bf493c1dd52558bf2465c68987910f0e1e0c6298423086a32b492a8648a4b71b2c45688809acb359492d8e3e9acb136c2718d64a5bb14a41f852db8022105a935c09124d54b663178c52a5af2f9c0c952d59a1621cc31452d3822e031a8f4d1e9083d4b467068e070cf22f4a967c21503fd4b3614c81aca59710d432448d7912e235a964c7070e16467a963c60507521eba711ce2307ee3852532c2030e330c3c39a470f94ca38ca021c70f0e32010a3e0c7870f0617c42f383a307321f026dec3a3073e0e641c8921307ee36f267dc3a3073e0e641c88cfb07ee4882962c3f724f94b0e0348457085d4b0602691570bf2456c48681ff1be614ec1dc52bf843222ba8e6c60523991fbe1fb87eea57b49941ec47ef8fde0f62915c6070c01463e0228787245500be0c681cf231e37a43ca8045005e072412192bd090638e295ec4690f0e1e0c21a8649042a1e0443c8e070c5e07fc3fc91970846155c3998e470aca368295dc2ff0e014ae6003800301da03ac148805ea44b178c2ed854d0a8e489295bc5930af94ad600c83cea5670de40bc52af8a9215041f446258dda1892954c0c901820a1c07852a18bfa003294fc547026d4a6e92c9150a41f136490742c38a0a0b0a55bc24b156d4a46281928f89b2134a946c4d909a117262e48178a51711a41ee527b868e0a0c1d352798c220fb2682cd051a020e9a6cccd991b2a0e9a93ac6ed0c511a563768694956f2adc0d49273842a2ed2938c52b023949be26d8fd6a4db0dcc1505267856a34aa931c0050c0149867b783f91cc1495610a8200a49b11c420f524b81ea3d6a924c50707b5491e07a8f5ca48720643b15237860207c2918c4690a060faa916c2b905390aee15d9292a2d300548b4522987e6140c1f74e419c82211a04fc5fb07d9026e04f8003013537b623f8deca43b03cc7f5521985fe1bfa90ac52109a5483e2ab84d4a4170fcc0e7927c916711c4459478d8f1a1f72459c8b307b10fd61fa850507b5481e0798fbea3ff10d45e851e38a3a135a6f0c24b1bc247ca8efc243037547268ab85f923aa243421091b58aae46d28dfc50307b546d626a91b189b20ef28d1c52107dd22e61f988b8a343140c26b483b8a0620ea8cac3af0c0146261bb82a0a30f15ac2b885f4a2f7150c269517981c246a28b8c017079d45ae27684d4a2cf42f41258f8aa2cb13c42694d8da2ae17e48ea890d1b19457e1f983eca2b317e4238917aa2ab03dc80d51478f1e0f6a8a1c01300b939063c881fe9c23004c202921e9bef0bdc4114ded88020fb26f2c1d10325378618791789bbb))) (q (ReplayFast.packedGroup 6 0x1b1c65e43838d2210d41c14691805e06fc1d1839f10f207ac29d83f31a46463c3c387850f06192497682050f5e4634386861f0c362d121c1c3830e0e21e43ca846918a618ac38888110d2237543c58e1e90230e0c6f4878b1c8d1c4643c879508d2463c12187e5107e10742ab89bb10fa37ba348c02f037e0e8c1cf887903d614ec1cc8391235e45f41de84e30d2206540e98d468e0f00bc0df83a3073e21e40f5853b07e6348c38380b88de71e5423486f3017207d4103862f231e1e5423483ab048601143c187810c02180c172871110210b9633c82e48e0f1c1c62e881091af479c43ec1d3036d1fde16d811a8e231ccc39a8557061e47aa29dc3f30f0a1e0c622861f0c362e1205cc02f009a02e4303860519961c440078795005e0fcc0d1918f0be2177c1d1839f092602cc29d80bb03d6017205cc0b90f2a14ee0d185f10bbe4ab424940b9809a00bc8c782430f0e1e0c1d18399072209bc3ca922f0176191423480b9086a0854027853b0752118c120801900191fc615581948f83086491947198cee17e21c1c1a30f0e1e0c2f885e70c060e0c32183e18462119a0b2c1bf07460e7c43c81ea805f0e94017404388d23552017c1a30f061e042f385df07c212fc0218165005e463c12187870f061e5423487191c8e180c1c18643042a10d43d78e0d009f18bc02747af842a463c12181bf10f237346f7875d83a6064c8fa81b68e331e5423483e1005e392433f8165231e090c37686f31c1a06fc43c8dcd1bde074c31481b70e1f479c44746f3a31e090c3c387830c5e344c629879125950f8601786f31c861c3c1f08e468e1f00bc37986831c860ebc0d180450c02181456346f382ca1bcc387871918ba380a38cd18f04861e0c3c0862f22ae456c532470f82ca1e043c18735061e463c1218c5d0e1e01143c0878307320e44399878b0f0e177c1d1839f1b9e1984956817905b64782387c62f22b91bce8c782430f061e0439a8733061e155c3878c5d0de6382a387c7810f061ccc0d185e70bbe15e433b87810f061ccc2ab8735061e463c12183e118ba381c379c6f323d90f861d7875c82cb068c963802f1c7a01140b28e35075e48ac300860315710f0616082c785460a720b2c1a30f061e042f385df097e010e2bc8732805f010c0b2802e84ff47ec8c741658c5a18141d88165231e090c3c3878324e61912027ce41083d00be021802f0bda17c420683ab03ea463c91c804f001a18b438281a3048601143c387810bce177c388857d0cc211a41ef827f0c06135c4bc8b6f058e1fe4101831924aa3642163c045232e108c71c8e15245238d213fc7870f06311c3224207a31e01143c3878107460e44137848f0cc1013e0d1923f25b5010e01787050346463c2f885ed0bce177c021804d037e1c3c43f83c1040e0b1c38c841708ce013c13f8c2507c215dc2908e2c84ff1c140d185ed0bce177c13f85770e6e140490a47198c0a0f0c91742c7a4361e5213fc04b07460e7c13f861d0e3210140f982c7195a21f238cc3ab03461e042f885ed0bce0e7c1cc841708ce008c612800d009e0afc28081631ada2984598810b16d90f060d187870f0617c42f386490c8a0f04233470f809a0eac0d1918f0f0e1e0c2f885ed0bce082c10286490c8a0f0420b84670d8f008c8a743e18f0e1e143c183e1195a1c2c60c8c1d0c3a2d1a1f0c7830fee0f8430e8b7d0e1a2d021f0c7850f060ed664a870d1821059633c870e808700bc705804302ca381a13fc7850f02325c6568c1e82cb19f4301922f086a1e0402287870cc211a40d18dfb0c56314a021c67d034637ec315918f008a1e1c3c085f10bbe1bb4021866108d20594135849307be068c6fd862b22ae22048ea88830846155c385855f0d264a34701416588d20e8c1c8826f091e17e49788b7a80871bb48c780450f0e1e041d18391110217e468588ad0f1e21cc36586290582073c3308469008609bc24783d916f5010e3c080450f0e19840d1918f0be2177c13581cb07c2124a017c3b5005e19e40d1918f0f0e1e143c187810086059470a8e3b1bf61bb46248c4b0e1a1c245fd85f9040a2434977864882cb010c1da802f0cf218ac0b28df31c3a06fc3768d0b10e618a443c91931ba9059602183b5005e0e8c1cf83990722059470586ed04fd0596315802f0cf21c140d187850f02179c2ef86c70dda312c2be81648d8f1e1c3c185f9121a0ee421a843d0c9208c46864043805e19e4021918f008a07d4316923907da11a492a86c68e23068c3c387830be2179c23392830f811b1e1da802f0346385471d86ed23e235821dac0430c0a0eac3d7402f8086068c3f88e391c8a18ac33e86c70e32381c689915710f6474c8ea917d076a00bc70d8605191648ba017c7870f060ee421a802f1b4219221dac1a31c72463c3c387830aae1c442af82051c7e192432284350c0a13541da8e1a8fe3011402187cd87560ab2388ccad0f061e04388475d8c061eba38ccdc7037e381a388cbff0e162ff2021d2c700851c3e33e86811a2d1b1e31685f91a26465c3c8870e8087068c02686c7008619f43888dfb1be6381c31586030f0a1e0c97086aa8e2318b40d1918f048621ec2fc8d1322fa465c3c8870f1c2a38e496787870f06192494a8435076b13641da470f8c5a463c12187870f0607fc1018215195a322c3244043809a) (q (ReplayFast.packedGroup 6 0x27940198a5522e2090c8c382c1037a07a4678819b0366339453e87ed02120e7a8c3c189030a000408d5171830e0614522818b129a000400180bf22e1312e0008003073a062c0c281870742062400c8013002e32ac625894d148a27940198a55023607a40de811322e3461c5384c4b8026005c655838f07420e741cb801919da45c40e88c4b19e145c600b8ce501f645c28c3c0a319c545c6009801900020e741d08189140e453e3fb81e89897005c0d78001189545061ff83f71999392618f87349c8f0c0417c81ca9c8b138c721c3ff0dda0eec70d86288f5f005411e81ac818f164c2dd87ae818b031400380c69c83016402f84b9142538fe14e833f054138f617c8e3b8c0e06aa71cc3af07560eb42e184930bd614aa71ac437087621b2719c2fb050a06f40f84e2f803e048a715ce2b054238b61b781791c4714747114e2b86ea045c0bc8e238b82135a5efc45117bd387e2a4854107dd08e611d8235074d08ce1198239074d214642883ba9c3b0d2c4584e1b921a223270cc06d090a10ba70ac6170c013836245842e8df7151437d4e0b8f3e00f2170c02b05c20732703c01508ae08f404c4b318c1a06aa12ec37d0b9605e2114c20f0006001c0e485fb0351089e1088213044e088412e83a6834708a410782111662068a701c5bf0e621dd26fdc37306d60e0a6f9c3770ee937be1b887749bd305842e180d10a8217d26eacd0d17420fb41f888c38b76230a6dcc43d077135b611586070c95171e2e392b28347005411481a31ada36e40d64dcd8486083a6dec0070002084410781a9035a368419f8dbc9b730cfc6dc4dc78722083c6dec36d1b730a141d341638b46058a6dac59f02c536860d683010351364600881e70351362600881e7035535c61ff83b89adb08a400a81a3060206b26b2c5c702f13586066803c9a7b166c2fa4d2383520d1c0d54d178a520482686c06f085d33ee19f81ac82cb05940f185fb0395334e1a481ac999f1b8c37485450e05332e3d28830997b0fe41dc4cad985e18a2645c5bd0b86135a640c57509ad31fe1098341041d31ee30986689187150c4614c7985fe0ab43814c77845e0c841084c7586d631ce17d8c5d85160d041d34c5389c60eea626c4b70829311e0c581890042311a625c7f719e131266bd814d1a89311e0088c468fef06140c487f6988f078c02c437f8c2a0dfa516c3f300c527f60c58185031228b449e80a513f9231600c834b0c6e22c44624c458c8a191c1a58c438b421d5a619c3f70c4e0f64617c78f111930ae2a085c30be9309630787670dc12ffe00091610f4245241ed803f0372140c5fec125058204825fdc57508612fbe8a4916107b61afc0dc4be1812e2e7e1a6815e874b03c4075828707492e1636d921896fb15143804b7b8a46134a5b7c3090e051ff62c8925923b21ff43a48157063208725a3c5c506ee1b743ba4b45889e10ba533c553061604da4c0ca6700ee01ec4c04a6794ce01e44a64b43852a03c2387c1d90c521c3c0dc46e58aa6151c3724b2f8a861544090437f805a4b720a8c38106fe0544667812a94a7154c3814a05940a2cbc0838a52968315d426a4b3788c645c2598c067041e0db41084aed8b2a166c26a4ad1813a025c14680ee805f00bc93d4acf805e461a461c02f118505860178160959b00bc5764825805e20922fac02f0be90e9e01783a6958f08941074ab98c5a457255ac435154311a4217480f8faa203a348c691162129a65d88bb30e162eaa457c1cf115d29963c68196937b0ef44ddc90d114525e693f83ba90f311a41ec48118b720da4913476386d21d8a3f3caa115f204ec60046858d0a29a20a1ca3f15a2050c56647af899e15e23cac0a50146013a366c873115218a46b886cc8f17157c8d6478783b206da3c2c01903511e0e234919e8f030c6410147118666208a383c3f307b11bce33e85f88d23304c09d8ab48d1b18ac2b2867923591a1609e8ace8c37074c8dd45f1837a046a2f6c00f1685179e8cb87e08bbf1a14346853b987606521d2c06b041d0e8e437887a873f24341dd43998e162baa1c8c06f04210e0e037821285cb01a4228842e84ff183430482be840f11c48f441bf81ea351a0d1c229173d05960088c4c81731f14952816c809b004c1e7404b805a0fb2022c87110f500be3c38783231e068c01783f3017206fc1038e3d008a191410281651a4614ec8c6870d0fcd011605c81a3040e38f401787850f061e042f685e70c0a180c70a8e39008a38d427b84db009a012c30d8c7f0e163202025c7870f06012c3858c7a809b02e40d186051c2a180c71c80451c6a136c2f385ed09ee081c2ef8577005e1e1c3c28c770c3631d2022c1bf009a011401783f3034602e43028e1507fe334c01191a2840f31740dfc0b9034606fc71e802f07e6463c02287830f02179c2ef87330af20ebc30086051c4648e48d141bf837e068c05c867d074a38ea0dfc1a3017237ec316915722b626f40d180b904fe37ea05cc1bf0de60e0c706862b01721e541038469075601143c3878307460e7c1cc83910c0248ac3018db51c0e0b946898c5323a610d43248215246635321c1c0b9008a00bc1f9918f037e48e41f781a30f061e042f385df0e6614842bc41bf81720eac02291cf0d2206fc1d1839f01720eac01781a30be2179c1cc839108ce019c1c1921307fe) (ReplayFast.packedGroup 6 0x42e179827d00660e1c08587b3248949ce2f7839d0e0149562f7839d0daa1c023a3c7471621494601a84a5025e49160a680dc821700cc13e810b025d29260a28a488dbb0a8436e84d6961f21b442f850c95672acc09d8b0e93ff04ec2c88b1093db06140c3818913fe04ec4f6523f8f2e1ee291dc185030e1c843868690a4730b74150522f81e603dc7e2474f8b2a1d3a2ccc59902bd48a618e829ea44f08640c9521b87ee371290cc17f030601f290ac3032427153409b4cbf83b6074c65f51fb860a1a8438144f5851a03c2279c4f309ea17d28fac44f086147c61338212a3db49044619278a3d70fbc25583f094cb17dc53251e1869e47361418240a33310c42548432a31f1d3439c51878eae0d148b8c2b5053d45b600983cca29f0ffc0ed8cd90c4e36f643987da9a8708f430387af08c6191c462864a9a6f0ebc9154cf5880a4ba2676c5cb0ee9329626d8d3898e70ae43594c4b8022485a623c26304aa0e9a230c01708c130ae14f8bd785f20a825d1c6071b792bd61b581ad18e64a4a579c403243d2bbe2548aed09ae30ac26a441b8772106c1ec40d18752034256cc32505b20a82522c00f22d928565a285bd0861282639a865b0c0127e601480c0936f062c0c38015012d232e4b980351411221e3b3924490b30ae494948518582047a402c06300b600440f547cb8316062400780ff00b51f2626d885125d51f1608d811f005a14aa3d8c025018117c61fd8cd48bab17bc0c585f3031201640318013081906ce0c581850052121406040ff804617bc0c585f30312103407f806283370fcc02d416983a249f20aacd8b07f232da0a9c185031220120a8cdf507f2330a094cbd10c5e466205cc0b902a903fe1ce83a103e600840f540cf831606140c381890002312c0cd8015001e03fc4a6893712be04a408389b51a6e033c4db813d1b0e32dc6ba81db1a1104a607f8d3f031606144af818702722532085c7bd10b103fe0cd800f002a312c0008003073a0e5c1d0838f01fe32cc6528d511a8627e401981b3025217442c2858b12f22124177833704f6042c09c8151110d042e0c2818915e2042c5774129800600040cd8015001e03fc4fc81b3196600cc1cb839d07420e3c6a18c4b025205a40c28d510bde17a429c853f12f221245778af3066e015c28086990f621a0c57a88cb0e9504a600180010336005400780ff13f206cc6598033189635441cb839d07420e3c6a18ca502f6054c2ea8539025225e4424833704f6015c3e587b10f2e0e1c06c81671a7d054e00180010336005400780ff13f206cc659803302a506ce6598033073a06140c383a1031229540f485f1030e0614522818b017e2b6453841698336003c07f8cb313f200cc1ce8015074200040c28153229e2b020a9c397073a0e841c78d43073a06141cb83a1071e062409c815302a21f143e4811b254a1ef416081690256028c17781950fb645240d987f71a8d27e60c28187031227944fc813914292b660518d10942b03fc69f410b819e0472082c48b018103fe0cd8c4b020a06240c289f9030e279400780150002042c50a8a17027632dc6ba800101fe04044bc87f703a235ea50ac001031206140c389e501fe2854513c2990235042e5138ad90312061c4f28185023a046c0678a2502160a6450a4ad9831206144fc818713ca285c09d8d86944f06240c289f9030e2794513813d1b0d04160cd800f002a312c0008185031204146638033023a046c16087f70a0617bc1ce81870bd20e846e981e9016a295470781070a4213e45a74105800600040cd8015001e0414019899f81e632da0dec1850312046a082c105073a061c1d08d09229e2952082c39d031606140c383a1031232ec019811b020a291452a81e9037a02fc5eb8a70820b06240c28cbb023600cc1ce818b074204144cf8b2d15b207a40de80bf17462f5e0518d18933f06240c2811b073a0e843fb829903d22cf4560813b1ae9066e625839d031606140c3839707420e3c67a918f133e257c5229193158233940828d0915b2066c6764a7d81e633a24cfcce5231e062c0c3899f01f625324cfcce5231e312c67a839d072e0e841c78bd72326311c678899f230e29f41608cab036600443f291a319d9311e8c7919319ca312c67a839d03160e5c1d0838f031247346558c4700c633b46849171037a461a8e6cce5231e03ec53e51a3a2fa46bc1dd81090329464e0c58189039e00cc0318caaa31f06240c389e5133e00043fb4d09820e04144bc499f933e33925ebc0010006062c0c2918e933f267c8c98bd7031606240318c4b003633d40008185023a033c51284e30216342415c8a14819f17bc2f480cea32706240c289f9144e04f4674499f97ae062c0c48063195633c4625801b232600042f781850bd2041c082811d0a06267c0198b4f016a13e42908cf8933f17bc0c585e9136a267c15c8500a32700040c2818923192f5e6788001030a06246728bd7231b0b0408d4bd7839e0004001818b030a06245eb893713f246348c7c243014602fc671518d989633d41ce839707420e3c8c68cab002233b40d987ed0fca24348d783bb021606528c6c03f247606ca5ebc1cf189633d400085ef073a06141cb85e907420e3c0c48107020a25e4676819b17ae13e408e85030a4202d467c4a7d8062312c67a839d0316061c1d08189129a))))) (q (q (q (ReplayFast.packedGroup 6 0x92c2ef46ef830a0e740c5839707420e3c062848b1b1e16ae2af83158dba3662188c0a31a2905be2d58d9d194e17bc1ce86ef0e0609dc0c2817b03121eec18a83110e2e28f458c8ca10b5a028c385816e8f7709dc0c2817b03122bac5108c21183e16b4051836502de1d04385c2f71bb916ae0c28d9d0bde0e743ac87210b561c2c5348ae906ce028c0b787d511b21d9435a86ff0f751bbe534871717a9177e91c8d7a8ba70e5c2f485df02ae1d5c3778da911ce1c8438685ef073a174c3818c948ba70e5c2f485df02ae1d5c3778da90106239c39081890e1a28dc1888315194e05ec17b85d319220a0425391a71161174e0c283970bd2177c0ab87570dde36a404188e70e421c345888d9d0cae319c05286ed0ba6368a473cd9d0bde0e744738da30dfe244438b86ed192d24466d186ed1941239e4739239125e0e741d08d7b0c1e48ac4d348e7873a0e8438b892b05420b746bd860f245607ac6ba81d316fd1bbe6d485df02ae1bba3e9c48b08651eee3768c1c8ddf367433c824315711aee0668cb68bbf07d42f083a1071e1dd42ef923904dd177e2f0838f0eea0e5c2f486bb0eae0e3c32f86ef04d635ec32d8da90c5a17bc1ce83970bd20e8435d86dd1b3a3664300922b0e0618146ba81eb1b0e13dc0e984db16d6177c5b446ef831606144e146bb831606140ab865b0cbe270c15645d38d6a06146d483970bd21d640ab87570d760c5438685d316211aee0c286b515ca0da42e9c5b902de1f5446c876482af15640418da90dde055c0c285d317ba17bc1ce86130c22183c6bd8d8b1b461c041258bcf1ad22f322e9c1850c5a062c68a80c508d2183c2458da31b1e19f48cf41579b5207d404186830ab21bbc3dd8311062a174c35380a102ae16e42db865d18d11a9e1d0838f14d9174e0c28da90bde17841ce839707420e3c1cc8b110d4e3664308860f1b16368c2958507160d055e32887bb030e05bc3e8925923b21aec2e984a1094e1d2c62b8c91156219040ab807517391aee0b787d3112e1aec4588c928d771f5446c87d3112e36a42f785e1073a0e5c38687650c22183c38088b11922323c35386bb0a563212458c2810cd91eee0c28ae5182a16e41b487bb181e0a0425388b113b605ba458c18515ca02940518c050cba2eaa3ddc187151a22c45ca86390c76304c6008591067a01dc3dd48b1830e2a3449f833b00ea18dc60985910f771d2c3dd81568ddf156430186ef0ab2180c0c38da9072e0624488870d0c02239c4788929053e22c469f810712452446301892b0c011bbe48886008ab3180c0418da9108626ac48985ab0e1627642ac89af0c0217bc1ce860f0e021bba2acc1871b520e741cb83a1071e16142ac894b151d1bbe3078da30106329c0bd818913a6287c50e86ef1111274e6bd808303ea275c4e949d9873a0e5c1d0838f075a0ebc94149d3830a36a465385ef073a05ec1d0838f0c22183c6d187010eb6274c13780a113b22b9c60b816f0502129c4edd2a70cd927662f785e102f60e5c29f86bb1112303460c86a70a55274e5d689d3175d275e0418da9194e17bc1ce817b072e0e841c7824324f6092c33386631a2a123c3078c591b16368c3808d8f165236643538c1d1832274e29f8888935f35ec0fa839d031606141cb83a1071e274c4d7824b1a2a31640628d8f0c9e157c30083af1b31274e0c5818507420e3c328826f0cae18044e1c00b001203024d7cbb10c7218dc49f8b8a9227329c2f7839d030a05ec0c3818915d62a4451089130b5a1614300860f0e02307c29f88891836193c3288c0b24f62eca444c281094e22224d5cda90106180c316839d072e0e841c787210e4626ac6cc855f1b1e0eb4300838f072e0e741d08d990bde17840c581870c22183c6c5852b1b46141c90d8aaf1b0e262c2278ce900ee31524d5cda90e2e1c844218d7b073a0e5c1d0829f0d4e0ae44d3cd7503d6074c5c449a38a7e37da4aac06908ae10c249fc2150316061c04d8ce900f201d4542408381060a7a19bc3370171020e15183970bd236a40c5893f135a1d5c041862d073a0e841c786a7057236646ba8681187924fe0c38da903160e5c0c48955127e26ac4ed870d13b20a7c458927f13a5020e10a81871b520e740c5839707420e3c4d680831aea0864674809b08ae363c2af894b9b321a9e14f88b109a9020e1cb85e9030e36a40c589ad0eae08544d78ce90d4e268c03d80830e42252a4d1c9a30e42270a353d2c11b1e113c6c38d3f031626b44d386a7053d269e1ce818b072e0e841c784d51b3213744d3872113ad4b061ce83970be617a41d0838f0832157c2338d9913bf13c426a49af872e17a43ab8603030e36a41ce818b07420e3c04d87af08ae22c46c7855f09aa36624d6c9ad0e2e1c2c4d749ad935a1c844ef52ada4aa1ab2630c1850316044a62cc18b030a090c24580c49807300c62c872118c14a562d680b89807300c385870d18014a4e0aa8168a51b074c9624b1388e2092c027439987321c5c3868b1287330e6457252839b32157c6c7527b8486062c0c2846924f549fe0838d3ea4f703140538d14a4a349643a447638b721d8a29ed2b10f6614f49284b6f8bde061417982ef158a2b6c3508b6e8e8f17bc1ce818511b623343b086b50dfe1a0c34c8746a48b17bc1ce86d30e0109f60c2818706ae0d7457092550291) (ReplayFast.packedGroup 6 0x4ec06b810b00ae0e0418b827d076a14fc0a1855b13fe1ddc46387bd025a020c2d5813b030a062c4b389ed01ae042c02b835915ae0d5c0a78ae08287020c2d589ed0276035c085805704fa0ed429f8185030e0d740a4835915ae0d5c57083130316259c198817b0caa1574253821d0286190457c80770b1e0e1c44d87b3109a21d406c844308e6197c57d4387831606144b3821f894e22c210ec4a700ea087440087b301ba053e01880331c662b12085c18b030a020c2d5813b12ce061c3bf877b0aba2c4431b863915f2026c03b8ca281af062c0c280830b5604ec4b382810aba061c13d81430c6a09dc56b88fb01ad015e0c280830b5604ec19889ed02f6061c1cb85e900ae173c2e885350a7214fc5838b05076a49145b7814916f21d1c382923b0d321d5a02bc185010616ac09d89ed030e015c17582f705de2b841da8adb24aa0524085855b13fe48ec3bb88c1119e053c2d88b070db649ca0a7c7610d6a49ca085c3970bd21a6c39d875680af062c0c280830b5604ec4b3833113da17bc0bd81870be61ee45bc9151070e1ffc4258897119a4764958853d15e2186c085869100ae208c2c7814f0b161f9c0978b050062483202bc0830b5604ec0c2818b12ce0cc42e6866d0aba015c2ad87490732194c32a8bdd15f5015e0c58185010616ac09d8967066227b40c386390c6e050c57c8075043e015c68484448d2305ec2d5833122a2186c3dc88970f2e062c0c280830276259c0c380d900ea01dc0a187e70c7622c42ae461b8316061404185ab0276259c19881870942129c3f3855d0c6e18ec2ad814300ea1ff22e9c5910e9516ae041818502722b922aec185030e2ac409d8b0c876b020c1da8c108ab7020c0c281870d211566115820c876b06140c38ab2862b06140c480010239097e034843082af1bb436640d78ca21802041c08301ae1d9c39d40d7830a035c041918f1b3a0e741cb83a1071e06246d187390e761cf43ac82a105820a7c15181571b321a5444f88a90d9e140c283811d005a362a0abc0830e761d6406b918f1b3a135c26a850309b21b3c69c8871114d035e041918f1b3a0e741cb83a1071e19dc33d873b062a368a041c187031617cc2f48da90106360443f8ce901ae35ec1da83ad0752276447888e308ce01dc48e40d79b52055c6d1867d0106360406b8243070608341098d8f042a08ac003862b1aea184c45781c881af020c6c0825f0bc20e3c0ab877510fe33a46d4839d031617cc1d0818904c2184c63d8383041a084c33184931b1e08ac00180070c7218ec0e48a69180607cc21e80d71b0d0ed61da8d150106360427bc06b23e10ed62f0838f02ae1dd40418d8110fe33a46d485f301420ed46c784f70ab615643088d8b092611c42e9455b9b1e02840d7887f19d217841ce818b0be60e84121820d042608ac00386111aea07ac2ea8d8b0926074c65b8471019a25c22accd8f0ab615740508ca70bde17841ce818b02f617cc0c486110e02362c24984710ab21c845d48c0914322694328853f1112301a2acc18b02f606245e189cf146231bc328853f111231b227bcda9076a363c31581571b4619f42f0838f0eea020c6c084f70dba02840d7887f19d20e740c583a10312090c10682130456000c003866303d618e472086bb135913de6d483b51b1e18ac0ab8da30cfa17841c7877509ee090c3c1866889ef36a41da8d8f0c56020c6c0887f19d2055c2f0838f0eea13dc6ba822b0c0e084400181ad0352073c0db87ed232e108c2108469086a10f4330864b118a361a27bcda9076a363c31581571b4619f430d43b582ae368c6d4867d0bc20e3c3ba80831b022e840378383072210c42348243045619042418d751b1616ac1da8c890e2a1c7c64c43b58e4a1c743894157810636046d48157048609843078d7b076a27642ac860f13b20ab46ce86790c561b721dac0831b02055c1308d7b0c1e090c6d483b51b1e18ac27b83ab055a367433c86dda456186c6ba44f79b52020c6c0860f076a363c0ab82671a2a21fc67485e10be6362c24984711242174c15684f6876b0eb41da45d38316061c4e48c69180a2a94386807500ee319c5cd8641189d16ae0c581891a1646ec8b081cf03a20f645168cb68ab3363c1dac06f0722221421843118a46135a0b7c18b030a2bec4e480a31779055e0418d81041a084c005860f02ae198c31a860082af36a40418d810426002c30782ad0706363c1ce839707420e3c2d584f6810717841c785d302de0c4404186ef02ad020e2e9816f062236a42f785e1073a0e5c2f4838f0eae36740418da30eea1bfc37683b5192d0c460c581850016002447d890911c602fc18840838c1e1ad46ce83970bd21d5c0b78da90ba6329c2f7839d0742156427b80830cc609dc38186dd03ee48e491586011af607ac6ba863517251b760c2817b03122b9450d8c13182a30441b485b90e821d9417b881889ef183c6ce85ef073a0e5c2f483a1071e48e436e922b0c0235ec6cc8d7503d618140e98d8709ee136c5b345598c1e0e741d09239245635ec6ba81eb03a62c920b7c3970bd215643ab816e8ab336a44ec85e1071e1564377c7750bbf183c156416f9b52174c2f0818b071e05bc04187750bbe263438b899a82df174c6d485e1071e05bc3ba85df1b3a183c4ec922b1aea19e431692390c3635ea2efc6ef1a2a)) (q (ReplayFast.packedGroup 6 0x5aa3c0c62d0f011c5603387149143004c45047f780561fda701c00f01be007402e4df780de409a6f4c3ad254537361d5918a9b8f095c1d34d698e9a1cca69ccc9b073134261ff81db1ac133b60e992d699c3120c92041a380ce068a65ec06b0421329e1d6928099471d343254ca18c8619343994c9984561d343224c9787ee32565788ab58f1e243455a4789842a1e22649c3f703a602d21cfc3f7073e2bc63f087ed15e13246648911d0c5e43ba648c62d0c5643a2647d1e715e1322e3a68642991310d43254c85852203ba63dc2b90b5531e625c841698e71d3460b4c6f89c61b3260bc6b30d5a1c9460b4c6d8462115c3234c698e9a1aca633c21503f9316684d862b214d315e62a90f10c5643ea62ac62d0c5e44ba627ce7d0c5639da094c43d043204a257ac2a315ea1ac2610c73d0c95307e11e85ec983b15848674c1b9fb618ac7e94c19988a06b260bc54b09f12fee5fd86810cfe440260ad06b0cfe300a609c21504861d72608c6eb19c1303e3b2849b82e2126c46d4817902e2022606c5650841302e897867d2259302615e81ac980f1acc3558c05860a2df2601d0630cfa4192600d0a50cfa429a5fdd0f90cfa43ea5f0c6eb09b21ac23bec2ab0d99035e3be80d697bb17ec29486e697af138c1cc4a9188ba2a425e7c6031e8d2f3630190d0977b138c7f148b9921a465c45c83b8975f0ff427083ba975b1d9c4d78733091a11fc3a885f495e3074c5784bab8d4a1cd25d4c37304dd2e8e3028fbe970b18145c24b9f85fe1c0a417c471105e22425cec32704252e6e302860721152e5642585d69727180c85f4b858c06412a5bfc6070c0642725bcc5af161d2dbe13392e690af215c2724b6981021ea43f04b6790f246aa5a1c6070c0a3c52594c60716512cde305860920312ca63029018964b180c30390a29347138c4d14b1183a6489a586d0210c1a412a57dcafb10f522de02c88b700bd2c1626e8b04960f180c8714b0589b63f920d2c1f103492bee8be8c5a95d30fe45744aa1886a2a841ec4af987ee20f44188ab587b22ad462d4af58dd618a2578c193111221f2575c0df01292ba695e8cbc95cf074c3f847b783b61eda572c6051d292b861fc83d895b7016c905805895af0fec7324ac5881645b255cc3f918a52ace8e987f095630ca41084aaf87f2206a552c4db09ba3fea2d1c54109f1026604a80990b46057a548c4650be92a3e2de92b6951b036431346c78bfa1b1a542cf5501e63da2536c3bd14d326ec34b4a53886610bc2dd85950af52926182870294871924209809892f30ffc4bc4a3da49e0e624bcc1db12f128de0c3818b012928c62a08500945b1e8c3f04a21885e16f42bd4a1f8c56486a50ed1af236d286e15f832917ad14ee0e9853a8fff074c973819504861ffa50cc435250928561b9802e93ff17ec23f866f0cc21cac324445586d60e9a225c44b08a927b65cf809893b317ec4ec49db8686057a4ebc72f13ad27662888e1f09a5275e1a2875693a715948d649cf8bb2176c28049c98bca17ac28049c38ece1cca4d7c5fb0cc218c439949ab89a626ac26b49ad850e03ba4d5c5930a01269e29186e6934b322c249423f847e08dc1d349a3a35e45f443881950776188434b4967890610cc8f6842e92970b6c14e493f97c20262495c30f053d24a61fc83ba8e4b164c2cd84308e3b1c9438e8f9a923b18bc211479d8f3a1b32392c4db0e49244e7c984e31eb924469238f9092133d7c3178f5891e301a423d844b085d239e28a84d2919b0fdc462c3bb24ca4922458c3f924d122be194829e913707446f281b7111308546e64885890610bc219802d23d921362ba8bfb103b2bbc219481998f220462a584d29003164c2fa47ff8fb6452443e47fd9a260b043f3d1e703711f1e3758c2489ff074c68991d30fe23d721f7c02d07dd13f627f85e309f91eee3c7890d08351ede0ca868f0c511ece64d83ba8f5f130c1dd479d91061f7a3cbc32910fd1e0e1fb92de8eef074c1fb89788e9746fc269474789b22dea1bfc48306fd115622a85f48e4b138c7b047218aea255238fc5db0af51c7626d84dd1ec50b46168829c8e2b088c12b820e8e2718bc55b41578cee055a385c1811345035e0c080d68dff060c44446ef82fa20421dac60707691b763058af48db701bc6e346cf875237a234ac6770d291b3633b8d3884fb12a413e40d98502036235dc2fb1c791a662278a14874b13d41d246918ef61f1a0f7c60b18e507b60f7839b03d9186e1158ba28ba301a470341658042059220fc62f083d173e011879c8b9b16443bb410b8c0e042a2d8c54b23f5054e0168152836701b40d945ab8c0e1eba2c0c37d19d915fe1858a528abb15145c2455b89762d0a29ec605166d11161b88e028887183495a43cd97de18a21dac22b034e06b40018011041e38cc14e439987fe0eea1c3c1a9000608421c0c4af01d90d76037843086af0eac92f43178c160af40d3431385420cfc15f427d8bca17ac25583cf079a182427d4259863a311a10ec5870885036625380d90f6e22c20a7c5810bb215fa0a5c2590399052616f829c8287165c3ab412d850609ba085c015047a06a2041c5fb088e0f3c255842e80af020c02b814b00ae020c0a0808300ae06140c381471485035e29f82f71039015e0c38057151a020c0c28a4880af020c0c285ab13da) (q (ReplayFast.packedGroup 6 0x1abe6bd8cb7252635d230ec0f319650f8605d83b10be617a41f041c3817608c405d8057040a08ac31f86410c761abc01281c287cf076c0ec8dae83871abc5d08469076210d42f7839d0be60e8438591d107ce103c8a081f30e02070c4af89b30c3a1fbc694461d8316061430e8bb893671fbc666461d8316033430e89b892bf1fbc67c470b875a4802357c3b1003637a205dc3b1072e17cc2f4838f02a2119c31f86410e1602ec1cb83a102a2190431f85e90be60ec423382410d5e257c001843303420ec41cb838f182e15d419592e492bf0eb41cb838f001a10a402b832b0e660ae4956829c8d5f0e841cb8151048217a42f983b108ce1abc30981988d5f02ec0c5818512be000c06086ae927700e449d49179a2203d469946af871e04b405d891702a218ec32085e90be60ec423385ef073a105c38186ae92bf02ec48b85e90be60ec40a88467075a18ec320863f0bde0e74006806d23a21a9c20b87030c261abe357927922811abe1ce83a103e206cc0e140bb805602ea0ccc3ad245502ee0a885e90be60ec423383970c7e190448b838f01760664357870b884a015c19591d10deb196439946af876217bc2f98417004a06ce1c7812d02d234740ec8cae82d3062c0c281688333245c35740bb8742054431f839d122e07c42f485f30762119c320863b033217bc3818417071e1bd41ce83a103e20ec42f785f3082e062c0c28187031206cc8a08b55140e2b0452a8b5916ae25b40e1853f0b2202ec5a685b70dfd1bd609681c30d5f00b48a043658c2a18020e1c18b030a061c0c48b55140e2b0452a8b5916ae25b4590877f0502164419e84a706ca1c2c2d685b70dea10945a6419980020eb41d0839704820ec442c85ef073a17a41d081f10332070c70a8d370e021aba48bc1510bd217cc1d8846707420e5c120863f003e00442f7818b030a17cc0c4805b081a474448ac3e30239014e1d6805291bf092c0db4151847a05423e5c0f31b0105a65698169131e02a44af4169831606144d94151810e02440a8843508ae4bea0a8c3b1042a10d42f085f30bd21064233823d046218ec048808702a248240b48db31b761f2c68c849308e2013c12186130cc91f2e0c58185004e1f2a0b4d20900e6062c0c2928900122b6c0b487cb84d602fa0b4c5f3076217bc20784190bc2062c0c28493228223d446f8917122a029406c41518bd217cc1d8841908ce18ec31f8231047a085421a85e1071e05a409681510f36124a0a8c3b10bde17cc3328611081a1f2c58981510c5e4bfc100830f00ae155c5e8883f22fa318297fc7f9121a31868a083b8962736bc6d98d19162636ea0b4c5e90be60ec420c8467010e062c0c287b1086a17cc2f483b10832119c11e82310122021c10a8469091e3184121804f1b664bfc0a8c39d072e0e841c78cc31b9e05440b452ff842a4bf297dc2151b7e4bf497d4adb8316062456d52fb9b7e4bec97f92098756482297fccd11c420fe40ed927ca5fb062c0c4801f15b54bee6688dbf1bbe0ffc0b44d17805a345a4ddc39913761b3297cc28b03e1014e00e8052a5ef0dc419552f58b3613ea979c2b105394bbe2f28414a5db167c4ed52e98572182c3584c338c1a00640f28c3300c54b861fb9268a5bb10f48c1516d86de45b296dc54d023d4b4600c8b3118ba06b25bec06d019120463808b7d10214b2e2ce8732a593151c2a684d29493151452452c7881a105400982f4a27f150c89f52c58bbe1c0a960c5410b3a17d295ec37502411d5e1a58756a56b05e4958c02502414a9e3968774a547007c08d45a18952119c2d08644a50b4a14891856520a54a162b0855f20b14a0e1eb8476a503181c0d4527f8bf6190a939c4b308cd49be25a8466a31f0a341204dfd8c1a06a26a4c2870ccd12ee143820e845312ec11446dd85721b72619c28d0351201e6fe80f51a91127e27784d48223044400642ed83a60fdc3f78c3307b2206c24f8833107a46bc43791e7032a18a40dc81b7066a0bb43478103055e201c431c89710c5115617c8454956319c46224a1585f22ac450a91da85c31d348c787350b7e164c2bc426984d20b82932c1d91c8931d614e829f035631d40d651f98b2616fc2fa4dc783a247e260ec2651b8d28c651884d49663006459845638ac6435481785652199158e60e85630abe40b260ecc1d2069497e2ca84250af94956001820ea48f01bc107524585620b4291dc5950af948e63038644a44f0ae430581a6a41b0b7c374520b96f6148c16f814923f738bc8f8d215023d47b63078664a317462c0a751d9a3460a728d3c44713911c7e2c9871f09f542fe8d390bd217e137c7e751a7a34e49bc7ea51a789c6137486851a3859e0c0c08d518b8af61654686516d86ea0a82110c1df0441236e3e788daa2a3167c0af4803801e04da129c80311b508a614a80ec844308841298228a23b000415c829d0dbb1b7414f50e98f3e074484ed1a3007d422e26980010c12230a7aac6b30d56153c18287009a3718442468d1a9e2b00b428b8137023539963238643069e16743ab481d903a10c2461c8c3243d38f621e84209c0f12dc32142ff85f20bfc35648c387a6230c26a4d3da43e0f3c2a08d3c977b136c5de4c67861e319a639c60318e5329631592c88dff1dfc37f4b378cee3292377c7790ddd2c3659b8b0c8d9319dc364416b8c5a) (ReplayFast.packedGroup 6 0x21224c0c18b030e260454989b100ea2e5a4adc44f0b65250e1e384d4922b062c0c28189003e0044951811d00b20b04281819a900b0e740c583a10312007c40248e183a206da46ec18b0312016402d81cf07e602d244ac18b0312004c0cd805890ef336c2918cd490a313c45bd41b3830a06240d9465d996603d466a44758316061423a865d10a201ec4ad80a912f921460c58185030e252405489428cbb06140c38079014a01dc51f44758cba01dc23a465d8316061c4c2807b129d0f961ce839707420e3c6558cf907f24882027c7f7009d06fe32e91411c1d06f6309922a82af18bc0ff4087837e378a027c3e5009e021c00385ef0bc206140c481570c1e49c20d9c2df0235021e3538157010e0e7430785fb009e0f941cb83a1071e06f416081b30fc7351c3eec0f31af506ce0038189030a04742818003031606cc3178df51c12066c02c8859198638141fd87078dda1c3a0dec04f000e06f20d9c007000606140c4811d03661bc66ab80f31b1506ce28185ef031617cc0c4819b0356016414c841500ae155c26780d10cba02d41ed8837107a47548f38423037611a412192d3036519768a083fb198d066e1ce818b074206240e781f1033602d2320cd850843452c1624157810e013c005922a809f0f942f785e1031606140c4804f004a044c357865d0236047416f852b075e055a021c2430085091e0c2818922c245241ee81bb0a062142027c04f0d4d04b601c80371269013e04383e5071e04b42f085f30926091c027824d9a2a05060798d10809f18bc10a818b030e013c2388dd91b0a092c3fc9197049a23744a4842102822f42210c5ef0be610d44db8cf90c0e10f43208e0e849b18bc6c287f9232e092c2388185030e02945208141084210d403b89b719f105060a08d8a809f18bc10a824d08ea1bc45a4804f049604fc6bd46f188ea06240c28877042a10d44db807719e233e46c2824b0fea45848a4870688eb06140c38a750146291a126c62f042a062c0c281870312264c4b18939129e092c1268dd908ea10d42c789b719e2181c21e8dd300320f3c1f983d9106e456c8ea8201084603ec09c8331252911d65a4813b1af5091e1f285e10be6124c1c7812d010e0e741cb83a11bf2373c6fa8d210fc61f7411e8df508e2062c0c288e1048e093c2f785f319e6181c23a8961087a37c4320c019079e470c20a4475830e062c4a78ca90bde17841ce818502f60e3c320863b139a199c332833d0b22183c3ba87011c121c1423a87490de24a6a3eec7e308e217840c28187071e028c523823d19e601dc57b86410c762c0433386650fba2bf23f1c471047a1f8a424c01f00b51f8e0c58993030e29d42f0838f19e601dc5dd86410c762f043338665177e1f7619e85910c1e087c3ba88950e0a4942383c1b70e0e464a3e5c1b50fe91a9e6ae80f31b1d07ce2f083970bd20e3c0f943e5810e0eac308922a87c7062c0c2848f13f107ce195857d00ad07063e58d4a82af48ac0434091830a06241f183e50239021e0c58185030e0e5c1d081890482021c04883a90c0a005c29e8097000e18040ab89150bde17cc20a41578316061c00b8097075218143008007073a06141d0818900b207ac0e092a28123024404383a1072e090403982150bde0e740c581870be606240ab87dd012e001c00580650c0207cc02d8059081a18640f541f38d4e17bc2f0839d031617cc1d081f3082e18448a0849302d23464657914f03b603644b6416f831606144cc816e8fbb0e841cb8241001e024403985ef0be6105c06783ff001e18864cf8cb282af024404383a1072e090403985ef073a062c0c385f30bd2180c3818157012e003c0f984170a02033c1ce8397057e061c0c483ff1976335c65987e305562f6c3108a0482af0e841cb839d071e055c2f3cbd91b01055e10a83a1072e02443018003000e1ec42fd85ef073a062c2f981890bce136415f884907e6105c2068059039e07ac0c987db0fba456c4dc84e309b6358c26985030a3e055c6b549b99c6e18bc495c92b040121261ce8397057e17bc381818b0742062402d81f30fc636740798d668fc7138c65981db07fe2cb43478b568c7f092c3ae45e7842a0e841cb82410122180c001800700ca1ec42fd85ef0bc2062c0c285f30312047428185e702a6148c206849300b6450442483bb03b606cc4148cd702ae336a2f3c1850312046c16087f719da03fe6bd80f71bc502466a880f31b0d021e1d083970482085421a80bb0c7e024404384631b6e03fc66387f71ba607443cd8df11c261f8c1878057053e155c1518bd10bce063a3f1ce0f1be2384c5a4846908e21abc69240ff8bde062c2f9818901fe00841ab840d00b503fe07f839d03160e840c483e183d601620e1d23309c61f8a05dc1c3042a10d44dc92fd038602ec1f087f70456000431f83ad0c021e9e1ce83a10c221e9a4dcc0bb04561ec66a080f31ae91e9e0f585d4838b34fc07a8d94838702ec1f0822b086a070c21281510c7e19043d387f7038a0e841d885ef073a06140c385f303d2105c1ff83e7158204e452a47a7817608ac1f081c3084a054431f84350c8218740e246af831606143d841c59aea32dc03783ad19d208542f0818b030a26e48c58601038a031468a8ce70f4e1e8468441c5842a081415081c502a61aba4dcc3291412476a4afc65b0e69)))) (q (q (ReplayFast.packedGroup 6 0x258c07f80070002007c08c808681ff093401d896302a21fdc4a781530aea0e3c1cb832b05420b0407f83a104de0eb42f88155001a01a4214842b0382092c16287ed0fd21e3c8ad83db027611d43e282150c5a36120aac38f072e15d419582a105820e741d080030bce092c1628d550fda1fa4234878f22b60f6c3e2878102aa1f465a28d868f8b0fec66f45f192c6054401d87f7129e054c2ba838f072e0cac15082c101fe0e84137891511ba003c12085f10cbb33a40798ce48be30e3c1cb832b0be236046d48d750c5a086432045f1873a0e5c1d0838f01e635346b78d4104960c6410c8b8a82a31fdc4a7803b030a482c0c48503062a0474003801f010e1f7207fcdf51b1634a4718831902a1021e1c783970aea0cac14f84d31c3a17843ba83a104de07041c783970aea0cac15082c1049a0e3c1cb85750656062c0c3824b058a1fa48ad80ff010e04ec2f88cdf1b52033409f89488be3062c18c8cb7019a266c386899c827715d467487811a1d021e125818b030e2ecc5d8898d14de47cc0fe870900ea343a01dc7f7030a062401d8503023e047416f802d010e378c6f585071bb1021e0c481850076140c08e801f005a001c08f82c1062a1fdc4a7813b010d0546718862d136104ee0c481850a060474016811f05be26dc28380f71b1503fe0c385f308ae2b42043c3a1071e09bc0c581871bfe34cc66a824b058a1fa48ad80870276262c0a88e16810f335471385ef073a062c1cb85f307420e3c0fe8215146e341420a85f1019a263a01dc3a1071e1fdc13785ef0bc20e740c58187072e17a40c4803b00020c540d9852b010e2284008800f09f2090407f89a91bfe34cc6828d631b86092c10c8b8f141a041c53140f994d601dc4c34087807617bc4a787f7073a062c0c383970bd20e841c780f91316005427c808707420e740f4838f04de19743e289a91ac6370c0e887d1049634ca3e8c18703122c8c501810714a103e63fb80ff0f8a03e432e47c592ca37fa07cc03b07420e3c3fb826f01f226a409d47ad819a08644be413b873a062c0c28187072e0e841c78d331a0a366412580cd129204ec4ae40f9830a062400081b3073a062c0c3839707420e3c4d48d331a0a092c0668935129225744c68445133a03ec09c80f90b720da43e8816c80771fdc01d80fe84ff0864532403b831217bc2f0818504fe0b043e292a3023e1ad401d887701ee32da01dc7f7129e06242f785e1030a09fc16087c52546047c294811b07420e3c13780071312245c0c585f3007637d467c824b019a1eb420a898e8f5b062c1d0838f04de062449a839d007207c44b5403b8fee253c0c485ef0bc2061413f82c10f8a046c1d0838f04de001c48b803b07ba11a44cb403b858206242f785e1030a1f144a783a1071e1fdc137811f0a524a8c08d800713121ad44b083fb106e1eb4419879f0316061c066803b007a0bcc0d880ab015a25242db8361027205b440782c892a707440c7427f8fee253c0c2818912a60b7c0a48d17254609fc48b4997875a183c300842f0c66199213fc5ef0be610541d0838f04de265c0df870b073a0e5c13f4997831606144d08ba501462b724c4c5ef0316061c2f9898b15a2054420784251a4a06fc0b4495387420e3c3fb826f129e0eb42f785e1031606140c385f303121f144a980691316025c00691c302a2109401681191be2374c6928cc7081e27f41258169006a265a4a9c3a1071e1fdc1378953122e253c1cb83a10482181c2f785e1030a06244c48999023a1e6c29549a981ea03dc69f4999800e10bc5a280bb1c2e03d46a84989831217bc2f081850f8a253c1d687f708d210ac00691c3005a046407f89991aaa092c4c48dfe9333062c4cc8df493133554125896581ea352a4a9c1890bde17840c287c507420e3c3fb826f129e0eb40c58187135234746788965084a10ac00691c3023233040668953131201ec4e04965875a1fdc0c5818508ea10a400691c30232330450280cd12ca271a4d4c1890bde17840c287c507420e3c3fb826f129e0eb44d4800d085210ac48b847512c3340407b8ce888eb062c0c2818708ea25844fc8b8d00ea29ca4fcc0a3014e2bda4d4c3a1071e1fdc137894f031606140c3802d003e04644d48d2119e6330c50280cd12ca254c4c489c700f610944e049a9831627e46948ce3195e2814504898903ee08644d48a071a3128260c48a09141e00d401980b49413061c0fb821900ea34645458a078c0e4b32502c18b030e29e44cb8075172127e60c58185030e092c53c8ad5132e2e4405280751aaa33e24dbc0f71b45253e2f085e90af21a9c4a781c0934b103c0df80ce929f054c3788963030a06244a7802502360b0408e84cf0a0618bc0a985570316010c00188dd134a372406249a5848606ec3f6878f07b60fcc1e881be808700940c581850226010c06049638fee1f763ee8d44929f18bc0a98185009e1fdc2ab818b030e17cc1d0838f03122694137824d136e37646bd8471105e140c18a811d000e007c51b8cc119e203344a7813912c526de31781530aae062c0c3824b136e27345e8843508ea026c67c49cd9082211c8a489b98f2237824dbc55708e2108c123884093633764210c42123e5266667c8ccd049603344cb49938c0a192a0a8c18b030e28dc0a88096930b062c0c2896d014a2b02424c18b0312) (q (ReplayFast.packedGroup 6 0x13c6748077819a076401e4043807606140c4802500d64634021405783a20652027c03b0316061c5f98a371aea08544a9403b810e1a9c3fb839d072e0e841c787e3010e01dc02780650076061402b8189000e046c16087f7061e028c0a9813b038202ec12640a3838218bc210891680ef01dc672807714f9013e3fb8077010e013c01d8057061e062405182df0366345c0008025146e338c67c8cf119fa02ec67940a38fee01dc043804f0076015c18785ef0bc206140c480cf014628dc67c8cf119fa33cc05d8ce3004a047400683af0a55028e06780b9010e061401d87f700ee015c187818900020c5408d85030582028c2f785f3002e2692067c153073a0e5c1d0838f135236640798d62817301dc05c83ab2386003c32e40b983120614043801f023a140c95182c103661fdc03b803b00ae0c3c2f785e10a560ebc8e1800f014733e46788cfd19e602ec0218ce280ef028c043803b0bde17840c581850bd2062405c8025023a07cc3fb81b300ee033c35781130cbe1e9c1f187330a560ebc26a91c30d460642067c0b90fee01dc0c4802501460e740c583a100060f8203bc1850312021c05c802502360b0401d8057061e01dc12181c1019e3344660862f2299033e0e080770486021c051803b00ae0c3c0678ddf1b5e18bc10c82030fe646bc66c40cf838201dc12180a3030a062405c802502360b0401d8057061e1ec410c81d10f9607f203bc0870172028c027803b0382062c0c280c508d20e841ce81e90f62086403b86210316061c0c481d11892251c01989e280ef015c187818b030a061c58f8abd149e25a403b813d1692363a05cc0870146013c01d8057061e0e740c2818707420e3c0c48129019e02e46578d191a421fdc10c862f04de07a468e820103a21fcc58f8abd149e280458d91af0b5a051c2c2824901f60cdc0c740b9819e028c043804f00760e740c5818502f6061c1cb83a1071e06243fb826f03d205446548dcf198636cc0e880cd12ee2514499895912d625a42c2833b027a16b4139824f017205b40938ddc82a30e84051839d019e1fdc0f4838f04de04a4043804f0076015c187818b02a236bc65d824b019a07644b541518c5e062c0c28187043208043f991af02a23304125897d1596298c03b879482a3086466c40cf819e028c1ce818b0742062400f801300b21fdc0f541298146021c6fc8d2d1b7e1fdc10c863f1bbd033e03980a3010e013c01d8057061e062c2f985e907420e3c23387f704de033c094847508d205a40a88df91bbe33440aa8dbe82a310f40a84169831637c46e98cc71b6e055612587ac82a30e841ce81e9031605446d78cbb1b66092c066899082a30e740c5839707420e3c0a88dcf19860744066896e82a308645a4412987420e740f485e90be601cc233804f195e346468e8d211a5a349410c81d1087a2c72067c3a1071e1fdc13785e90be6021c03984670146013c01d8057061e062c0c28187019e34646908d2d1a4a0864094843d13062e34342927b1691033e0c48185010e007c08e83a1071e1fdc13785e90be601cc233804f0bc211d424983df1009028e3fb8087009e00ec02b81850312028c9518011140d028e04380a3009e17bc2f085f30bd20e841c78151019e0f5420781550002009451b826f0926119c0b483e508ea09320b4c98102d2338a0aac0a30bde0614043803b019e0f5402785e1073a17a41d08189023a06cc29584d50a0207c49134151810e013c01d8057073a06141d081890006001c08d82990349033e043804f073a0e8406781f10c0e069a09dcdf51c4234a431789b0819f00ec02b838f010e028c2f785e1073a06142f985e90742062414c82b9023e046c78a8501004a124c7108d291b161354137816f0ac2389a05dc62f08e2092c8f982470fe9028e043804f003218340d681a90076015c0c28189144e02461ce83a100564702043c03b010e1fdc0488007000200b400f8431019e47d42f785f3082a0e741d081f1071e09bc0df80a30176374c0ec8cc6817702ec94040cf8bde024401685f3003e021c003803b071e10c42198415073a1fdc1d081f108d210d413791f5037e033c1f380a3830a061c5608a5516a6028c09e8d14819f26cc66340a3831606145908ac1014625b2048c7f70076015c0c281890366047408d8299019e000c0348091027605441d08397048210b40aa91d10c9e191a0cdcb2112d600d450141558bde17842f486030c0a140426a84830a5505461ce83a103e238ea09dc03b019e02442168469030a062408d80030582047428181b30fee17bc2f0818b0be6212402c83f307be14ac20684d509e21bc40cd83d91bd6379c07fc839115a1fea048c03b019e06140c48003023a06cc3fb83ad0bde17841ce818b0be60e8407f880500b207ac048852b081a0efc26a4091812248aa082cb2b16c602a456440ff819e109c01d8057071e0e5c19581850312046c14c81b3030a062408e85ef073a1c0407f874d24ed03fe22785ef0bc217cc2f48501082e135493c852a819f00ec02b81850312046c14c811d03660e3c3fb83ad0bde17841cb800d065610c421984830a5613541e385ef073a17cc2f485010e0244fc40281bf019e01cc00d874d2539021e0c58185010d00ee0c58185129e00ec043c02500da041201dc94f0fee06141cb838f0076482c2ba832b0542) (ReplayFast.packedGroup 6 0x16f42c98e1f03890f462a8854d0bd6178c1e8846687c70cfc1f1450b903e217428549818b7a12a40e2497d8e121a4a4bbc389072a09ba3e0c60f0f8125be23883d892d70ca44b1c29f12c60a824b4d2e718da195c96140b3816626b213ec955258616f422b801712b6181413e82f50a9230a40e24967850a09bc1c581f092cb19dc37692d4849b1844241824c92c70be41c183911bf600ba36dc62b13a50a6e16b83230535100e2fe8211041e06b46d082850f4d012e308804b246a100c36d4961889e04a24aec24b03b245dc8f9487787ee21da4acc5231901254e82880691e09253e28e81c492930fdc6ac494780de0e9a49ac3f71185245e46185f8908b11c442249158bf6269a46ecbe70329230e3c7890d11570f6c281928f077522562818848911318ac87f47ef88e21fba442c3f903a24a1a17bc3f705ed21de3f687e50f1e1e8c486886f07b20f6c01e803f07720eec31486270b5e14fc2c386fe8f7f342c57d9161154114ce62d83b905ef0ffc761412b83b60fec0ca87db22c21e8443983db007e00f431386290a660bdc095821f112e1efa071d2910ff5025e0718096836714840d9486d808a1a5a426c5230a423ff2424c3f7106a316a41cc5f907f6451a412c8b918b6414a40ec1b7014e00f20d9c1b309ad203e14c8baa900b38ac905480385260bec0e047c18ece198a3b2c56b22d50b2e17481b105951cee24b87c084a716e40548c0e84a31d9412982508b6f0c948c4873a86c30d842db817090030dec3ba47f78c86478432347e981e63f423f1c3d311560f2a2f9c483086610b400385f308a61124319924124f2346c3eec54303891f4e2fb8d2e8ac3158491647d1861207022e9c33d0ba51f2e0bf859125c6173214ac2951a911f0e3e1812a89a3148426840db8b6e036a3e2c34313b6056c2f18802831312d40c447c18b5e4a0a13cc77f04f11ed61b892a68f63146c26b47ad839a052c72382a10f4f0cfc1b681c08f171a043c545e18d0217823cacb450c0a47d40f9895a8f1b13a40e247858cfe317c92441578376452c0ab440f89e2103a394c72904061d6412186688e07184461a46f18956071236ec1d91f751b6e29281c48d9f074c73746af9d2e0fdc74a46a78a9245ea23fc47f03891a8e23183d281b3092c06c469da52e065a0bcd2bd02f11a162b684308cbb03dc7d544df977a438426f8fdc8c432c14871461d871a090230dc85710d917d632987328be7002c9014169823a048c2a681688be30a648fd45a589b2140c97043518b4a0d440af44558b860f3c25484548bdf134c54784d68bd313c425d45e7982a1a0460145e18abe467a25dc4bb09a517568f281b68b0b07647214035806a31d22b0c0350db913ce01a911c897700d44614475806a307222ac0351a79112e01a92c0881f00d48454401806a20721f3c03514290f9601a91f887c700d422a43e1806a4b421efc03511090f1e01a8a90834700d40d143bf806a2eb21d3c03510990e8601a844a873b00d44b3423f806a08fa1cbc03509e5096601a8258846700d41194227806a089a11cc03504710e3e01a861a867700d46234337806a2bba18ac0350db50b5601a8c5c849f00d4367424d806a3752017c035005d092601a8ace82c300d40b04247806a1ed20f9c035159907a601a8824838b00d42fa41c1806a0e9a0dfc4db230506ce01680350bf60fc42de91eb09a6276440041918d3a152c2bf870305aa048204fc447013e063e001842e813f1004223842f079e001c04f418b80da1f4a0c4c08f09e9061e11a82931bf90616036869882f703b450984ba82df0b7c717416d823a05a617e813682ab18343c241538c0a113c5a28003079d05460098052828308640ff413d8aae033a09dc603194504a60368e0c824f11c497840cf887a2f4205dd1c71b0902e632b864681470c3c532407d827201f2048c7c104321e32043c22b250101de30a82ac809f0ca4150403ba35e1fc201ac03b07e61fdc0278805006a267a027c035196600ec1f987f7100900d63fb87dd006a013c01d815307f6362a027c1c5006b07641d087f7073a00c40f8803b030a061c0c4804f006a278409c89f4809f062c0c28187128a04e44ac4043a47a06e201dc0cf0de200ec0c28189009e0b0495180b88077010c04387f7030a062402782c10236047c28183db107a479c41991af0f3e0a74151800700760e741cb83a1071e03cc6a380a300ee0242051c1d1036e22240c740918316061c6728bf31a81021e02181850312013c160811b004a0502027c7f7009e028c6a2404f808606140c480bb0a06047401281410312061405d8503023a021c01883d50bde17cc027883d07b2024420a81d9130902ee5b08087830a06240438503023a007c05cccb3014703cc02140878086021c00f861c810f010c07983d50fee0e741cb83a1071e32cc0438d51014600446a08c931a8d028e2f785f3081a2122043c7f7112a3512021c7f707aa06140c48d7b008632dc00f92a3023a0b0428180b5039e1752021c9a9007636540c281890086140c08f811d09a60b04003802509b2345404387ed0f1e24341ec846908e2363c6868435076e1f42043c7f7166635ea021c1850312021c1608043000e046a043c7f716c235ea027d1e71665010e3fb8d7b008634541ed8833235e1e7c0c2818905820a7408d82a30002))) (q (ReplayFast.packedGroup 6 0x2a45bd857881532834301874d0d560c142a9805d1c2a190c37b824702b6495c1a381c10ed61cd40498d690b2a26041b787a707c60d5435a86830e0a169c2dd810504f20ba40be852f04a605fc2c582cb06c22c645ea8c9f01521dfc24c80da86c31de43b088d511b2217c3ea88750a1e11b424c817116290b2e5f58c7117821d8446d82ca82fb14bc12888c1119e4a94405885d0ec20d8424d817d02e207a428782cb08da2f0a24dc77b149a2c5c2588b0286c31dec5f68a8109622fd2174c347060a07041aa868305d2094446088cf254a1d846328b0b179602a40b842e997922c246468a3f18c509e61a3830503820d541b082e909361d845568bc7190631f419e82cb101a05fc13c449b91a6235492c880d059629dc2e68bc486c32fc456f8ba7147e2fa2082c49b0a9e1d8446988d924b21f541288b39159204141b08b628a9f2ddc5c48b6517062984297877b096312643e5449b96da2b0c5918a3f16b9091e2248453038a15cc3b48d6882b7180c3a686ab0dee190c506815b08be11640e287690e6a35a452585c10532091a193c6cf03b61b7213ac52f03d1056e02e82ad0c061d3435586430dae056a128c5890e8507a63bd85891041056e2a9823700ba180c3a686ab09a6180447e86d11ad1017650686030e9a1aac18283ad07560ea41d7815b00ba07a2114c5e30bd6119a0f4c7390e6a16fc2bc85e30ece1c020adc54f0962381a02ec74d141a180c35583050aa6002c19383af00120eac00283ad068e056c1b7823903d208fc0e0918f051e0a6402e864314ce1b542e592b50a8a1b4a0adc74d141a180c35583050aa6002c1938009000a0d1c341870511ee484453f815b0c86163414781c107c61e9c1aa83711552299c185805d0d6a08a405082510dde23d413a892f123229ec48f42758b72126c3af4251924e242c47c8907120216e40d8827504a11bbe08088e911d623cc4768537093a1bba554c009023529fe3a6830500160c9c47b9211075e00241d48005075a0d1c47e8d6906e208e414c918f00ba299c08d48fd8b2a15e42ee846691ef0c9411f48f591f223f447b88f514f714dc1d984e69043208492c87429483060c2988a40864f0d1c11281c1064e1cd4109874f86f600ba36cc76f0e69154e3a6813b0db20eb41d785530daa172c53d87390e9e15e253dc55302761b641d683af0daa0df4301874d0c8a1aac5068305067e2bda36acd690b2a37422a9c6030e9a1aac09d864509661b641d583af14f60024506874d024604742a98acf0daa4aea53dc545149635a4369c6d313b9292e2ca85bb0389153e2a7840c8db304ec56a8d690b2a28343a686030c8a12cc3558305055a2bf438081c50db21b5c2e0824689cf1624273925d0e85094e5548abb149629ec53f836304a52bf6301874d0d5615142a985db15aa1cd45068299064a188256ac60315aa180257bc67103812a86550811e95df07041f1836f023d2b7624b87ca95b716bc24b877b0f952b56301874d15a719343224acf85321cd2566c0390c2b212c0e98ea287d3185428f83e89597451c37940d1881603442a6805a957b1d9c97b4ab3809e0f9e1f388ae86cb0eac1b24aab85660adc0e04aa3801e3732550c5c125692a462ba842c951f113c302895b0a920f4a545c06d00520e722e8c3f70f7d01060348015021601042e84a7d8c0e068a0dfc43d037d0b4615982d094f30c9c0e04a7587f64bc4379418984ce01ac1078189018529ce014927894df20c48e98829229229ae0dc8a6387820652528cab916761fc2178c74d05e1293e1d7920090b7000c2f4c6090bd11f0e08482ef09ca1f0c42d4a41894a2082512c57b085916362c68a250b12162c5514a258b1a2a7c2c88c508b1b161c2c6858f15551abe42583ff0d5d212e74a81d920dd1b3e3678e6c82f305e408e43579ca239540e983f71ca60d5c72b469b8ef2490a2ebc3050d361bf2185c55306161c020acc5870a6e175c42581589277289449d89b4944b00dc0198a24947f0d9c1294621a56a047a26fc4df0c4243da51bc02b05b61eb2513c5c51ad1229615586cd03a62acc4524a15838a09248f14a13888e0712507c3f718a528363018c689413074c46e4a078a9616c495d829c8abb0ebc61285df240215748fe46e78c1e1b9a502c68110f5280e3aa86aa940315bc8f147ad8f5a0a721cbc56f0801027e23c809e830b0614036839708fa2d124fec4db24d1206691692bb25d115762fe85fb0aba20620e6c5750d15052e0a581cd1c8e1e9a4fcc06d074d27d6290802d13c705a426949e18a32276e27681c4808b19dc02286cc93b303cc74149d381e639c24e3c5fb0d6127062fd86e70d3e0a72455c3f7115526de09092150539250e30484f10796250c90f49b3a5220f6a4d8c515026604824d6c6050975178631585e09353009461c448d8242299c373447f891a11fa4d3c62b08e21782059c4af0165269614e829f061e0b0421049a18c5e486a4cfc5bb0af926761fb924886a3026c1a8864a9337181c9618457047a174424584130c8d26664cb91390cfa44da4cbc6810cfe44f24c8c991222e1a0488749918cf219ec889498d81e63f8a4c5c0f320c926267ae80f31ee1261e0798fdc859b0b349794985856200ba05ec5c1103e15ec0a7806d017a1654217498385064b0c120481f8b824aca1f8c3f123d6) (q (ReplayFast.packedGroup 6 0x21bc8d783ff03b61edc72140e38dda038c31447bd90f6344c8d791e714d51ee625484668f5719f43158d1285df0b7c177478b83a6092c8dd477f83661d1a3bdc7531c911de624c876b939635e23b4c4db11891d1e35584c08aff076c1fd8cad1af113062608f270c0618147958f2507ee15fc79487690cee19e47968f2f0aba140c3a392688ed3130430286030afe3ca43b48f2681c72234445890d115a038c1dd47699e4a3cac77584e3141e0aac416888318de1a5c79686eb0d1f0b7c48a457f81ea3baa260c57f03a613043018f3f0d1e06e23b0c31d00d61b7656381c08d1f074c3f291af0fe23bc2260c57f166a1fb43c7890d098222ac2bf8b350fca46bc0e986dd0fe2181477744c18afe1304347875f8c0a3cd2347c57f14120a8c3af85070d1d1d7e59a8a0905461b743f588ad0ff61a3e30281491e71130659a87e510de46bc3f6890d23ce074c30183f7192606541dd86270c521dfc3478d071e8e08742608d128e8701bc200457f83d20b040e9857f0ebe1d0c3ed82c703291d7e782874f81e63bc23a2c6790c5a21ea3a1d149036e090c43991610bf60fdc1ec862708d2321a388c48b0da91c260798eee8aff181477780f31e050876418883d07ee0f641ed8c5b08360eec2d78495043a161c2978b94894319e450f42ef9a2e15fc5ee427b87fe076c8dd8d131a1617e43d291d323ce21cc486803d007e379459986271ae209ec25082ef066a218c1af87b88e03136493446ff83a61bde1fb8a6f07751af60e986bd14de1bbe41e88aa8dbb180c3028f368db30e241ca831f0b111b5e8b289df0a06155c41746d58bf601ac133820f0c6a1992369c55d0ece221c28989af0cde0922368c36113551b3e10c88988b231f843f6889a8157003c2c8407d843203346f2824b0fb61f843d587a900fa02aa35ed1e723a629aa355c02b05b61aaa357c5fd0bf6052416f846c8d5717ec3d6469f804a0322348c051254519b618181368a1716bc1eb85310a1518868f684448c3f0bec2e9c3010539173625a80ea8b97115c09445b985fa0c0c14e45b5a37a0b122c8c3ad253116361ff8d608b171bb433b925a88db1d9c8fe920108da1b8a2c4c2a10e720a7c1a582f90381154e8cc843108a607122a7c7250a9214de24481c48a5b121c0e2419b8c5a18bc886412da3a6323a019c19b025a263c0198a1089cf15a40e244b18d5a1acc2a592ba894b0fec0ec83cd90e60f32251c1d111b90f962a483e4850f0e4c9628c3685070a0c143809889370fdc4d986bc8933076c0ca446d8d3e2922170c2e10071094e129829c880719dc62043e38a721f0a1f0c62b0f15034e01480d284e309c445a43718c06280a068c01301a10da6005840286c718341f0417186d205c2020c3ad00810d8600f89b086af19ec4cb4355871e37a219ec6052371061e00c8186866718446f643318b7a497a18dc31d22e10c2e2478a7285d3165c4eb42698c2609a2165c6770ff61b3437686250d2a1b2431484a30b120d8c29b83dd10f616d438488d080ab12e402a8c8484f3092c23881b7240a107a13ac38f001909c600c860d05ea38743254253803e00942698e2b23e1094601582db0241016e02983ad001a016c03492b8848f18bc867421f8c220fba0f7c5c30b8a19a20f4ceeb01e63bfa0c0c5c30b8a19820bfc767199d05c62dc817082fb0fdc0e9815b8c5e259206dc0c10922036a0a6c4db25c1041e1ca815e820b092426b40db89020712054d1bd166900e63a68a0d0c061aac1828553068e00e414781c1064a1d3436c40938b82309a02ec36d005d00e650686030e9a1aac18280db01521c042ed8c05061600e41b882990c4100e63a686030c86154c506809300ba18040f786ab01523014082830501b61d3c380852d0bb6178c7aa830b086a0d1c10a82a30d061c1439c831b08ae46e41c182412422463c13880630c2618440ad817d064e041c3578181029a0d5c01c803702fd060665f818102fe279c4f589e9094a16bc13a89f2830300e40cb8b6906ad041e08389e5129a2a6c54a8a99153a2a5c5388a8303020bcc3bf84a70b5e16241ac8710820f041c3bd85d303d2094c49b41079456041c61841e9918e23243de8897043e28a4616803310d505f60f4817d12da2d645a88b55169a1644123417d82fa0b2c252877b0ba61f2c4648897043e2dc42d78b5e82fb25d44b88adb12f5056e031815b02fa0ba44b6894904f105f61938251020e05f2128c93b1d0a39fc4a491ee82b7018c0f4815b06621d14128833315110cc64f983311539056e46088c91026225c0ad821f0c3e25320adc9ef02b60cc64a48acc83d3295c52a894514b2296c52f85af092e060c0f4431b89a615e2174c2cb0d220cf42e988c11192204c44b82e9043e041c50542e9967e2c8c1ac831a85972dac5ba8b631702162c1234279928a24cc4b9897b020e139a129c10713a227144ea89b50b5e2b720adcbf9176e056c54d417d82fa05fa123c5af0dfd05fe49e8931127224dc56d894082fb05f451a8a3913de28cc5178a290ef616242e685af24b229020bec4a70cda224c409861f142e28444f2815b86b20cc418d410581b6017432c82ac81b72834301874d0d560c142a980a9180a1cd46b4830b068e2bbc1c68299154102a63a686030c8628342a983470d560c1437b824702b607043b58d690b2a) (ReplayFast.packedGroup 6 0x27460358ab29397148c82f49c58c22204a4dfcd39166526e61cc8c9b0f0d1a1e3438628936718444d949b5914a3ec24d9c81320b526c64e792b6935f165c2be499787ee486c93489fd0c5613648108039204926561fb86032042409433c862b0bf224344ca86c3203d26561fb862b0c06408433c8916931f180c8108b290bf20fdc4c788c3203d263e2fc890d0f2526165228efc9307135c2d284d4930315ac24f497d81ea407a47bc46911e5102e20588f692f740640099019165212ea4bacde11ed116c62d886e79b4a407a2d8c8610a462184269814905be16c437348d98c1e1d9c612854b1269218681187dd10c21cdc80d48618cfe407c35a87dd0cfa4094430883322fa23642d6901891b30e6426c803890c30fec1ea80310cfe407c35a87dd1af2140c36286b709a645943878a070822405416d8be48d7320f48f3883310de076459986b90c511f76811867720411f565228e848297052c14e47b383720fdc3d945a38722024c5d04531899e168a287c5310a1d1cee2dd87dc8a1f16bc1eb873b10c2143a0b8c8d90faa05c20acc3d702b213324b9d2c90a2a05e230bc3fb19721e1a16ec2dd0c2e00ac3d64971845632f24a8c987206d253682780f31fe9251607a8faa818f031c2c98dd1024521b626d886c928303cc803493da07603cc7f049399c464ada49bc22b04e124d63708b9f0dd124ce93689848caf195c3244931885a14b623d852c869f12b425b815282c31824278916502c20f2a19ec605067a47d41a786468a6f1814732447d88fa14da1a7c34f028505d628e802502ea05a2497c01700d21e52495c5d90bb613ea493c56922d51e3627684e7038a23d426b44b589d22b12148c42f086211ec273416d82da048a078c59b0f19011e14884b50116011c078491f804a030a48cc02307d5245601491a8921713a42734519802631aa288c54113b511e62888519089a242c288847913c2139c26a490b813e139c21642d592c6187c18e832305aa0c5247cc609180e165c4ef446189da118247bc40903891bc622684ed15221bc41e7444d889a284a47ac5bb0b8610b2425c6430c9e18020c7c3cb07a612ac0c7481588b2102400985b28eeb19c491c4703845622d22d6c4f10071108650d834b0d36196c724435b8cee21ec43886cd065f136425d419f8c8e08e41b983770ccd055e317824b02ae0b14210819f065e1fb41ad9197123a16b440a4635a3ce26e230ac0f71f59149607b8fb4890718540ed884a87bf1a04809437f81ee413a086c483021a10cc308800707da33842a1842d0a4a23aa086c611075a48ac0864371931a40f2143c0f320190936079900a821b1c0c1ef800700d201bc2148ce10b7609342bd8597050e0dc412684830c222a2c1bf810d0ce2090432586ab0eea0e2c16b925286e309341ef8703000e33842dd857b090618442cb842900de2a2c1b8864b1c7e2d1c33486ab12ed0dc630883ad0c0218d41bf810c850f09341ef8703000e33842dd857b0b2e164c241861107da150c214806f00d20eb430186430c9619c4120828706e123ce3c38cb1111521d664d8d70821b093424186110cca043443a88008eeb1dd413786688e07120c38144e78ade139a476c0f31fdd23ae2298449038923a67f788dd81e6412246dce8b11ab03cc73c48878c66221a126c02d0499234e33f86772011234633d900e919f03dc7d348c981ee3b9a463c65d1fc5231607b889b81ea3eb244cc0f50cb9093630883ad2456093244bc0f51f6d17ce45488730dda1b2431187590cd604321cecff301e64132126c79b090618441f68ce10a860e7412685f30ae610a42b681c5096e27fc3328983068e34aa449c1d11095222e0ec862690eb120c0c085bf19c2001c219486b8c1e1602431c24b0f0d077e0ef81e103811fce1fb8ab4830b01b42278a8f23ea0f4c614818509f51f461de8bf710560a8c8ad892a806f1fe43f987a9121a46bc03f83b9006e064a145c54125b501ee90f92f5079d01e614587d080eb01d44a88079153d01d603a807b137d217e53b899500ea2e3a42ec3230381208603681290316122c2ca869f02ea15ea409c1b3232920362838890901719dc4cc441d867210f420e45499a76440a131c7250a92071212ac25504c600bc3d38cbc874b01241d246cb81e63bd234dc31d068e083234bcd6502411a3e0798ef68a1319e433e8f4c86cf292437143398ebe17f42fd922b03ae3c6c07b8efc83af1d7c2fe85fb2456075c3558f1083af1d7c2fe85fb2456075c78f880516f6148c34780250321075e3af8b430bfa17ec915880b03ae0b0419c84e31dd10ce63af829d054606cc78b880b16861b34451890d141e3ba20ebc5fd0bf648ac3af81b31e2e202c5a180ff0a064a3c3af8b43101617f42fd922b03663c5c07f85030dda19dc4068f1903ae162c365862f0c56229c7898f2110e222bc151869683af17f42fd922b0ebe2d0c0d98f17101603fc281880d1e32142467589350cee1bb43f688a30e3206e40dd86930d2e18ac0eb81d506ce0ce434d480d901619dc3af86ed03663c5c5a18c811e423ba45078829105a243445488830e3225f436540ff81fe36b2405c75f0c0617f42fd922b1e391d7e3af860305de1d1a3e5d1d323ce074c535475f8ebe03dc3bfc0f51dcd1d7e3bf875f179e3d243558f291dea1f0e27188a48f6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20d407188a3205e465419483e7102621fc035902b09823dac453c43d0fdd228e16380210ff620d4071880f858206ce194829f054628220bec43d2391038e3fd82c101c640bc81890270cee18bc43d85f908061edc8cb85031d02135c269855709b224743c192df08d240ac1f9891881c70b040d9817d01c618bc054867720aa0fdc59a88c30fd9038e81f903903a60fdc07146a59ee23a1c5228f0483671a940d9903d20c2074c317867722891e760e987bc8d4b0eac1d7817da07a414c0be9060883b1e7419483e7053e019c15182f90d4a203c15b873906ee11d40e08557041a0a3c10a8665032e11a43f09197083920d63a682ad0c0612c41d7829905c11fee80f82c1202a1fec80b8329156621fc0358efd1ed210f440987ef20351fee3ea90210fba0ebc31785b5080646746858f690a0647548a48b331cfe1fae52284d7027a3bf23eac3af05591e76300800b07cd0b1e010879d058e415c8119033209a1f54831804f053a4104151862f236e1ddc8d784c710f51f561fb829d054620d2163c79d00420b1c3ea87d793f640ba3eac3af2052013c14e9027054618bc1569031008a138c7d442c780420b1c3b4867f0faa41140e98507009e0a74150903705460c3c317915d0f164afc3bc8d0b04863dbc7818e8522c24a2c8d547d58cfe013c14e82a30faa141c3eb89a10ff51f5e14e82a3007213643bb47d58fd640e23b4c67f2032406c2838996858f0084163901920920ebc1568601209619dc3b4804f206d1da61d781d3208a18bc95f878b1a161d1c7b784a50fa90b1e01082c70ed114ee0e98a6f18b50b1e163804f053a0a8c3fd862f0a76414c3eb90608a7714ec33b905507ee20d68db88c30fc11fee81c903f0faf074c1fb8164858f0ab401c83af09b2414c16387768ed3407c80d83af055a18043ee87690c5e263a051c29d05420a8c051479d80420eac3ce87d7204640cc027829d20820a8c31791b7235e21ec156867b20cd1f5e1d580210fae40a433f804f053a409c151862f1102220c1568b3720611f5e33f80210fae40640e983ab009e40dc31782ad1a26412c8e987df8fe23eb23ebc0210fae19fc1d5804f053a0a8c3f591b70fbe220c59b82ad207d1f5e1d5867f009e0a7480b82a30c5e220444182ad166e40823cec79d1026418a3d6c40905391e761d5879d036640ba3cec3ab055a00843ce87ad0cee013c14e82a30fae1fae317853a8faf204c81e47ad875606cc830479d8756407c0d9c1b30c011da602790168ec307448a245c78236171c09043819a2621ec96f91d310de136457a819485df19ac32340b195560a7a010c0b1004102de1778364810b007c3068013080a38443eb807b0a2e03442a68919010a30cc08e80b707010b2e0ca87db0fbe46bc8b088731152220c16546d18a0e0fec6bc8c2f24e917c600c856084ab0954109444384b20c8c3b04409854646da0a6c50702990f9617d81ea84a31b0c70d9274838f00442b040b181ea3ec203fc3f90ed1017e0e88d0b10f645248d7805d83720f0402b40218162416c0f1905f038e008402f902d059a0b6c4a5805d0541017e010905b038e00442b0905d0dda02c426984d900be183401a82a3056a0ac4366889f1146452443987a900fe073c0f281b903820b048b68e2e80ff00840e3801120b6183401a80b109a6135c2c991dd00fe0fcc204840b07ca188c2de85c10cd617c4499866680ff008430681c723ba085482d83af003e110c8a1843524d6032c03f8f0680bf416c0588021038e00442b084d309ae164c26c89b320a2411c36885010d4e1ecc0e7805e838f416c05881e30162416c26b84d30042417c3aa905d038e40b4166921304a1071e4d990511d120fec0e387068eab182c15c922d053e12c41b5872f0eaa0ed41954313a49e2ae20b4c5c102d1008682d80b10042078e26b84d305be482c8fe89388043078c82f901d016200843ce8e8904a20b6c4a5813106251e76010905d20b602c426984d91f620aac3ce84988043416c05884d309d61fac16d80210c261eb23f5c0b104a219b44a541e3a03a417c81680b120b6134c26c81e3136a417202fc01f075e017c91289aa8da302c482d82c10da1078e82d80b109a613644d9905122ca1bfc82341c78162416c1608253136e134a07fc57f18221de2058c0b105b603fa0b2d2751b7a06520a5cc0709aa00e44d740ff8162140c4d9905120b60a7415082a301fe0b34916905d1f62052c823860d003212ec26c805d1d1235e441988710d9a272a02ec1e30042059402e81c6829726cc828850307ee20d450740ffa03a0a8414e82a30162140c4d990510ef23a240108613029502c6058902d0a06416c4e5905b136641443f5901d13aa158482e80ff0ff6411c453860d10e212ec01a84d905461b324eac01100323a2482383ff16c11fae82d89b320a2074c6498b35016a411c3f583fb115a3a243fd80130bd24172058d05b1396416c81682c1016248b482e89b320a2140c14e89d5208e183400c84bb09b20a8c366889f0a3a129428888151d1102c682d89cb0a060b0482d902d1366414414e89d5208e40740e989d720ba38fc1d786ed0afe3a2400991c3003e0afc30f8303234601640588e2a93af416c14e82a31366414430484f10976004c0ca876b1d1127561518dad106646bc8be91b7203a48b482e8a0f1f61) (ReplayFast.packedGroup 6 0x412a03bca3700ed24d61fb862f11730f6440d883709b247546e584d480ef01dc45c87d691f30ea428cc6092401103e207885b0a311ec60098605102a12ec27684e9038a146c3d888d98b7e24d2412c8d909a5189e23889cd084501de13d80768a3f116c1e74409907622421b2d1e71049038e00b8dcc818f1a0433d9068816f01ac8b94077818e01dc0718021016e4064204904e816f038c03b80c700420d946d280b70c56157c3408be312720c3c3ac871a816f41a426d8149016e0a8c3bb905886cb01dc07180c7004236941b284098c5628141f8d1af081205221b2c1d306ca41641fb8a6f077613747dc43e992ae0caa1ebc55f0bf2243442a86c3233e0f5c975407780ee038c0f1904885df3dbc5228f02832b06c40ca413d87f243a203bc0c701c61ad4010813d1172407c6c98d9720ca18ac03b905312ea105c30183f703a60ab4537800b18b604b421a843d111e3c24313823105dd01de1d580770a3d04f606380e30d6a008409e83f107d223e46c98d97207a414c4ba841702922f8c15182b7061e0cac55e8a6506da19a4176c46905d925d657d8783243633dc21b843b0a5e250e2378b0e91f30ebc010813d055a1e7435e881287d30eac010813d07d20ab428fc4170f390fa628f83e89027416433c9054882f419433c906087e3008480f88132036265452743e989ae134c2f792b707e20fa495785dd0046105a294ca6f098e0eea1b3c0b706cb14a416f89c106c9031e0718367018e1d9c49c40c7897e0ab4004874d00720b7c06389c28f6718bc4a2436781c6008445c9049203e23e482983670d8e40f21b3c62f0ece0fdc0e9891920c21ecc160829d06ce47f23d9c1d30f66282434491449273052416f83672419246601c8a6f164d23e61d582ad016d22e60f180e28abb148c2ae41e38a46078a451c2ed0eb9225e03580671ed2229c77e4835a2a21352412c79112e9203e8198021206a18ac7d482ab008a13644d643efa066203c818860907dd203e0109033206a1eac8e981db0fe23ea21f7c021206a18ac3d683ef22c91fee7d787f120a91f7e160829d054238fc15f838b0736187c181832b003e485c16388b68f9b3a345738e6a8f5b13c44a19165079616ec91d445589e245944ef88f9133d028e67682c101450fb6009802319ea101422a83ec8d8f203c027452183a24afa071c0e304f70ea48e740e384f6413481480e3209e19f4010862b2032074c3d5914523a6298a13dc27b112e09ec4fd80e304f612fc2f380210a4216d407a8faf076718ac44088530abe141c3c284cd07660f82290c52101c609ec25f85e700421eb431580f5140a45f41d5805f1cd6008c36383f30d860ab47da46c78d8e0fb23d6c7ad0f9a41a23d6c4db114a3ee23b4c43d11711b1e23485e08b6b03d47dc45219b4a09ee13d90232066418c40986bd20ad052e26a84d30b76052a13dc0e3004209ec2909015206a40bc315867d075e1eac685887b0f4a45842da902b07ee2bec4b7843d1ed63bfc5228e811f52076c84e45b58cfa4054315887b075e18040be86031dfe40c403386c70f6e3a022c0ce811ed60ebc522817d1dfd148613d80e3004214841608581203e179c832862b0151160607180210b020b0401088130b6a18ac59a90590fda0fdc3dd45b580420ebc3fd82c11a1645241d7817d0c02075c8ef92e68b030b04812862b0cfa1eac68591e722c22ccc73f881320360fdc0dd8cf712de090c2348f690cd2007c03585810191148607180210a42407c3d690648a4314841d7802110261fec3b4862b20b20fdc0e983af053a0a8c156816520d1148601083af0c022654409901a858f019c64e427b81c6008409e827b202a40d481790270cfa0ebc6858d1310f645843d091d3058e40ac1fb878315f625bc21e843b1ed63bfc5228e810f6e12640ed83e3007d0b1e33e82c684f704f413d82c10a4216d42f380a88b6b0b041d787fb027a02a2290c27b058204f480f9025202e0ebc33e87ab0b6a21ec8f38f6922fa2ccc73f8a45003a3bf421e92d915f60ee4234915f203509ee09e85210fbe20d46c98d970bce074c3c58d1310f617e495f8f7323a645f478491b7032609ec10a80251d1617b421a8824906b04f41d787690ff70ab40d947698ed2344a3efd0430f5b1eac3b4d1d30f59148609e901f204a0ebc33e8d0b10f645f4409901b19ee11c42528f691cfe291477e84d1887a316a20eca451d010fbe28183f315950f9e14e82a1067e0cac1c582be858f17e48cb8c350a4211a41f7891d07e6155c96f84d909a106ce33b867d20d104f6315862f2085038e16382c101c6413480c9029027a412433f81b32032074c160802107ce40da09ec0e3205240640e982c7058204f48258b350fca46bc3ef413da32a1a0c5c240e3858e038c09e90232066203c0e982c100424104317883520ce19ec8a2413d81c60b1c010813d0ed21074451903109b60ca414f887f05461fec77f48a3901e04f23b4c02113f60b040e9867f128a0f9e3179144827b0b043b483ab027a405c156902109b60ca41f3829f00ce0a8c77e87fb966e10f44de413d8756405433f862f0b6a342c44085f91ed245244419197055a2ccc8108e7f09b61bb42c58aa30d261d6477e873d027a1cca071c2c70582038c811903320c6074c0dc87ed0f1e2434455881320ad038e16380210ff6)) (q (ReplayFast.packedGroup 6 0x74c1d680a1049612cc43e8f3d0fda1f94961892f055a06748d7886f08d2440c88f80af015a064c8db86250f6e059c14084a701ba085c152923e898347445a089470e4227e41d6858123a2251c39089f9035e13044ac8f95096643b22d3c8eb1261160626c81af098216041568f93114a3d722c0c4b30a0b03cc7ef44b3843218fa1adc1d307f61de41e080b485e301ac133820e85531ff4150415781fe01dc01082f102ae03d430784b282af141480f835b0c1e418c33b90610e0a17fc2fd86c7207a055c7b980a3004a3dcc10c8f09055230e441390488a0b0fbc33f860f0c22415a259c67f1f6d10768cb891c87df1844829435b8c2640ba178c2f101fe0d6c19488430fad0d6e178807700420d6c31787ba86b70a9c010807701fe0bc41ad91571a1621ec8ad9161235e1eec367860f0bfe184c819902f20563bfc40689b5083a3daa1adc2f100ee18641a5c0ff0fad0bc607f8021054e1b1c3ce862f0f6640f2154ce8b13b63dca153c6e701ff078c07f41d59f6a19e47dc40ff80ee03fc15381d50c260aa2177c3f711710aa6819867d20690756010807701fe0a9c15481d50c2640ca154c62b0c2640d20eac9f3054e075407f8077004221ec8d782a905e2115417787fb0696184c1f7434b8bf6342c8b0915723aa21ec43891af0bfe0d2c1ad8013257e12ec45986b909b2485c360434b9cd61fc474642ef81fe115415381d500ee076c30990311d02004c40742a98b0212ca153c1d501fe01dc2ff802113e60aa422a89ad03a60a9c8358fb720ce18ac61d87f0854f0bbc31587ab054e479c00987df16690bbe6d38dab20b23ee41779068855303fc1a582a9209e19f482642a993e607540e980ff0a0a41ac82b867907ee419c53782a88a0b27cc0ea81d301fe19f40d9905914de0fdc154434b93e607540e980ff00421e74315906b20b2413c1fb869d17de1bb4414906905532c9c0a542a790f6017c8d787cc83ab01dc3f589f3203603fc81290230cfa00843158d771ae601dc2ff834b203211547d390210dda21ec6858871094a39fc4bd84d909da13a4022869305460a9c154873f053a205416081c50b16451420185a70eb632940ea850508d6208a1a5c67d0c5633dc3798d0b08e21e3c48684a51ed227ac4c28e7e81ff01dc01080ff0696189c30984212051189e30984b306522acc27b80671ed6229c77f434b804201dc07f88af0546013c1608a090695108655988af10b610821a5c329156622bc308901b112e406442d8a1b0d360d2c4af44b38c26184481540ff83c61a943ee8077004212cc07f86b90c4e26bc3be485793de12ea3bec6b90c5e26d443d85f922ae21c43c7919722b60bc41ad821911390d6e2fd85ff06b6004c25d88b309b225d43608a451dce1df478546c19ea61df47ba435b8bf63a347478e6b1c9e0aac00b835a8c4f074c31386c11272275405182191352272a360c1d30c5e1ef235ccd831afe410481f8fab0f760bbe15581d3114a4a4416540ff90ae275c17789bd0bf60bc427891650a0603fa178c61320510bbe2ff81d305e2189c177821901450bbe17785e90026005c72742ef85de3a12313c62f08e2189c125855723421752178c1d3035e00c405181ed042a16b41fd904d0d7200e41788d79140e193435b86c1170d275e42b862f0f3a26d44dec6132052103c74049b58c5e17e43c7887b10de1e7c0ed83fb007a4afc4b78a8c90af17ec81b84f10bd24594009850301fe3a0a259c6a50fba01dc01084b3136a18bc42b8581135f184c49ad0330cee40c22c0c3f70bf21e0c3c784d912de134c2818d790c26160242bc62f07ee12fc2ff81d3126a1ef4237847113aa215c4d78a451396086421e927c90af074c317885720ce29447db485783a60fdc4b284a50d72366c6cf87db10520fd402b8c5b077638d4081843b10ad26d6820903f136a1bb434e87bb8c26409a34ec3f703a61ef431487bb111912ce3ee86a500ee17ec1fb89810e9a00e426c8a0709d61ab4151869d042a04ec17884b3136f09240e28a27020921863178219087a1f420abc62f08e218d441e81570d8a0f72352c0770c1e1f7403b802113e61a94309902a8d4b40e431785ff03a6218482285ad136e1e2c02f92bf0d49218681c862f0bfe17ec43089b70f16017c4eb4861a07218bc1d8874d0072209c50389bd0d5a092c151886110f927ce308807690c328743f248278e9a00e426c8a07104e25e23eec0770fba1fae30990148fbb01dc307802100ee184480d902313e61f744308e7f081e008403b86112036408c4f988611cfe1f7480b85ff20320fdc01c84d9126a0eec93484711056140c7b491d50fd527ce80b862f0bfe21ec2fc8d0b1a2645f43c784a50c6a39fc7b48a451dfa27ac80c897b13df1d9440a84e9142927ae21e849a805f00bc10949e984aa279e15989e5859e0a7212ac06b0886095414f49e187f22b84874883293af17fc4eb49db948a3c224ebc17d0d4927567bb86771ee9273631a8d1293973c2c33b8f0c937b411481c86a5087a086401c84d90fa126de82b867720a926d68208677207d24e649c904c93670fe445c49af9d1e19dc74649ad8366419c4d0c67920d5267e1a3829e932f1e3c8cb88b2932b118c2f6498f8dda076c314476b8ed633620a5c603029525d67868a451eed1a1e0ed87e1111a1a1c24c49398cee) (q (ReplayFast.packedGroup 6 0x3d8a0a2c1d100620f541d883f9082205147158ac0828b1c140a28147167a2d4c3988b5b02e21d8a3bec0130c0a215a25ac0a10c2e0ebc053821d01e6397c3d986c70f1e1a747ad9163096a01c234ec6ff252236b210ec0a70c2e27140798f5c824f0fe4461411d80ce04b2057c67700bd029e10e8617014e03cc08e8471015e0a0c1fd812685071b1c738411d81e61f74363877c814f028430b821d0fd606bc0f680f31cee0c9c71587b307f60d6c3c787a307b200fc01e8503024a029405380cd023e047455f869d1de6001c000897705062ea23f5c0f31fee1f7671589f483230ebc900801f0a462dec0c88c24843b1b1c10e419d8a0620fc269917d236104fe0ce8a47027e2b8a10ec7dd0c2e028410e87eb075e1ecc3c7896f22c60fcc29e80708fd703cc7f084b31de612d63b28463102a12d450a421d8fba087423880af01e63f741fb8127824e1eca10ec7dd014203cc7f68fe11abe356c12584b30de221f48f3821c8fbf07ac45b47dd8d8e1f744e286168fbb03cc05087c70efb1df47ef47c781e63fda34ec7971de512b62568492883b107434e47bb88ea2e740e047b383a61f843f68a6a833b051409c8a86815f092c31783a1033a465c057814708451dfe16b81c0879718141e5416f82de0974906461781ee1a2c050861701ee1e5c3a3898d0efb18bc378c24b03a61bc23a3c0f320011bc64d2887d054647da34ec62f07411a2e0798f608c2f03cc07b8ef501e603dc7b080f301ee12cc3638fe2841b137426d9002839b0ca41128257041902b61f9846924f102ae07b80ac8143185c05585750142135c26a83a70a82000c0e69019089e2a443c684ab12b5073605580a1039a0b9480d46178156185c2eac5750ba9185e0508617240e0b9405546178c2e07360e680aa8c2f028423cc0f31f810a960798fbc81570284055869d203d028615289f9054a0284055847912c2412223cc0a101560a945459053088b04a421a853a854b0a9439082a5014202ac7b98445125e4122222c445021a414c12592c308d2228a152c2a5014202ac30b868b0aea11e47b785d589ae1354276844f0a8224c223cc5750832092c2598f0309ae0e9c227850308f2254c548846903a6175230bc2a5014202ac222857509ae13541d3877d0a2a147400186050de10a9605080ab0c2e0a94172868b9e1212cc7b94617854a028405584450aea135426c86fe888b25ac81e42a5814202ac1528419088a15d41d3868b0f76254a2d2cc811522145428e88ea888b043482942a58f8e25ac0e6903c81571d1c6d285a5015612fc13e40ab8b4a1d1c30b80ab113601a41d68a4501ea111473540ab8b4a185c152874701ea3eb40558fae8c2f16943a387b30efe1f747b7824b01ba3a1496184690c2d1f763d980690fba092c46b8af88fbb01a406e84451cc11dfe3a385a50f6601a43be80dd12d611147414779821a40e22d2c5a50e8e36923adc1d125ad1bce01286f28b4b1de44b087470efe1de43a387dd0eb6226c03685a48fbb1de43a380f515163eba3bcc77901ea1d1c773477981ea1d1c3ee81f50ef11f7607a87470fba12cc7a947dd8e8e25123e6ce0b10651d6e3a3875a8f8f25ac81c47bb89663dc23d9c0f5021a3eba3bec96b206d1de64b58faa8eb725ac4a24747897e1a7237ac3fb11151bce245818902511b9e0ec858c8d830fe455a46b98c661982352c6af24011a76050922e87431fb43fc8de0854b01a4152842f086615cc1d042a580d2122423e83a10d0902861528721014203dc34e80f304fa3fba34ec69d00d2111234ec0dd0e42235232cc7c70c51041e5228e7281df2b4408380ee8c330c9415042a592d60a944b082a50c3203dc07989f91de9036606c803c8c330a9405089f901ee23b4036898d0b4b2c44236c7f30fc111160e883f9156a01763f087ed00b90fc6307846c854b25ac22282a501ee18640798605042e3d82152c0a107aa0a941f880f70e8e16921f8c4b307e10a961f8844501420f54259874723a203dc1528f348c4f03cc77643f18c4e181431380f701e647441f88fe28c7f03341fd803c8c4f11144c3461981e63d6a2d2c0f3042e3bd22a7c2a31b8d06d610c81b4890b32045a0850309b222c2228c1d115c20fe440e444592d61114357870a888b028407b844505ca03cc7b0824b03a612cc1fb887d1e921f9448c886f24ea3d1a222c0f701422634172cc810b4a2d020dac24b02922f8c151830f032e47140fe40a181ee0282055c0ab090a38640d781b501ea0c9a0dac4350052373404589150486145c1f583f3165e0ee416081b51051097e222820f03e718ec3334083810617ec5ef801708a20b940f9825e810701a42fd8bdf23960b94041854e894f188433340a1814218442534581889e006a253c4a7015914063a6864f24fd13062ba8a911262196496544a781420a962ba84d709aa15041528981126223ac3b68d68854b0a941f8c5fb042d0a962ba84d709aa150428082818aea1354576859d0dea2a4210bc57509ae13542a084010006113c47a86f08157008c05541678546269206ec01f015502b60798ff88143043426080a112d643aa050d1d1014244840568f3d01ba172c7c840dd849621f41f887e4815b12cc7c881290916221a050c0a11f2204a42458435015a4b0c79e40ad962208643f087a922de3fe2050ce251c52) (ReplayFast.packedGroup 6 0x342c3c78a4d07f6287c1e292010e7529361d883ad15ca294239dce9f07f607645ff8794831f29343a185690de6201446a8a5509e218248b2818f0e76113c1e54a55943e3a72528c44f10962d12526c3b1075a39fc5949201143e408a47bd1e70c1e23dc1ec495f854a405a2d8c0a1149a295c2d8840f02a211ac4af846b0cf2201485445b1814216c481280a1144d16c60508a510cf219f452a81d90b620c6452d896114bf3dec47c8f7c94b747cc8a588de94af02845268a57081e296c33c8a2894b728cc81043c587b60f64281846909a60f142174a4d949a429a52bca5714b302845144a578de6293433c867d14aa16c440288d494ab3a7447c8e9e94a3421c33c867d210623e48424a4d8cf219f485188f92149292607b8020948f03d47e14a4180de470a51fc3fb17a528e626e92de928b25140104a35a45e407a519c0f31f8d28be0798e6c945703cc33e8fc894534094513c0f31f9511f6036847d11d610ba50fc4a51a1527564ea9014943713645a04a19a5ce3c6a069c46901a5285e21e8d8c87df27141ea83ef00ed284e879862d22652846185848f16e60fcc28185f28f03092c3c04a0d8c0e16ac0d6822b00e1282e0798fd6916f22dc8074a039d0a27fe0798e7293fb09242db49fb81e640a24fac0f31fb527be33e805e93d719f488b49dba57e275e02f8e5488d719f423542478c5a091a4eac0f31f7526f607980fe936303cc7e6487590ea2cca4d7c62f0c5a44d24d6c8d320fd222644490f2934707948ee47f78fee310c322499b887a1b6a4c9c0f31ecd261632386430476050a4bdc0f3004124ce33e893292eb184413d495f900a42b24acc0f31fb1254e0798fe8928b03cc7e149338cee44ca498c4d71362134a497c0451eed229e4538fa50cf23e8248ec1ab25f206b248cd1150cf24462451c677114524261159255010d235e317862b21cd229e33b88a691ab03cc7e448d38c5e18ac84348b98c56440245bc679202522ce45990ff0cee4402459c67d0cf243f2453c67d1f45228e33e9010912f40a4449c0f31f9d221e44390d70cfa4362443c6790cee436a436c1db07fe0e022a8c55102f1215e3158fe8908731140e7866b0c49202e317862b21711fee234869c8fd718bc75b47c388d222f23d9c43d0d950ece33f83b28f5b06bc449478d89d21e320cfc607033d142e24b850a898313045a047478c121eb22ecc67b10d914de2278536867b113c19e45898b6e162225bc2ab1345105e2ec84b6830b18140c240c7818e105a25cc933053d063e223818e874b12e41d247298c063262041c017010514c62c985308e1f113c4c946ff8d6a202a369c3af00191b2e3158c0c86d300141b440418082266a053c18d014d1a763168728891b0b7c24645978136006a25bc59708961352235c6772155107e33d90a881b307641ff878701b2222a069d17f083d012630883ab01a6123c185806b04ce00a433280c3041e12dc024808909e90d6e33b90a285072aac14e414b814e02849178156820f041c77740af8da6293a053c0a108d6055c053814b0d7a0a0c079869d0d96029c37f89a90c5e02840ab80f303c63be43be8e4d06b602bc28191651ded1bfe050815701e61af40f183af014e3bbc7f98a451ce60d6c4da83fb0d8a1adc38746cb910e3fb234ec6bd03a608640518ced0c5e0b0414e82a302561fac7f64283829611ac05081e3014e00940ab89d101e61ecc3c7869d0f463f747f385ad1fca1b2c3be82828d97074c1ad83fb0e0e140c5fe803e88d7052c3a381d3114618bc051846b10ae029c05086cb135223b40ab46cb90ae0284365815688d7029c42b88a30c5e074c05183d5014206bc1d886ff07ee1ecc3c7890d1b5a0f6462d852f08d211bc235843508761f0c3fd81ed082223fc352875f07ee074c73c900b1232234c4da47fba356304c2f647c38f661e3c6d683f703a633fc6818b0f123225947a3475f81e6055a3a3c85701421d1c0ab414b912e1fec4e288a7108602840ab80a7029603cc77889a91fd5052e3af81d3114e18bc05081e302ae1f0c0798ffd015e052c7fd47c383a6078c73a8ec702961f0c762414b8c06052a3afc8a7108602841d780a7148a3bc43af877d1e651d7e0f18f4103a61d7c0a587c31e7d052e0f183af1302052c3a684d9140e13ac3568a150546286444e48a7814e2744050850502ad1fee0508157112e228c453862f10ae029c1b3884301e61fec02f87370ec5229e05080ab02ad228e05088a302ad1fee3fd8e789147029c42b89d11319225e050889702ad2276156874d0cde49fa44bc897014203cc4e28ff6912f215c0508746910f26a4779486187f623fa42bc0a10c2d20362fb880c9087074c31780a38432028c95f4827a2ae21ec8ad91af0d9d208e0e992be901f03d4738459b8b3613e2406cd8d0997131c26591828ffb03d47f647fb9ff22a8c77a47eb8efa39da3eec6771ff913862708b78824f049c02ec1d100b91d8e469900a832b0b04150829d061e0a8c0ca915c8d43218490786a08d8f0ea48eb46a18c5e38f441f8847235e1e44367461781ee055a2bfcff10cf63fba053c0a1014e055a25ad181083d08761d4916282e303d47ef41458d4200e2053c0a1035e185c053821d096a00c40f68144828f1bb42bf4145828a03cc0e88f5b07f60d6c36381e30a0624247b2916512ca)))) (q (q (ReplayFast.packedGroup 6 0x21c1b4827480b7007c02d4ac58c0e2ada561c10d22112b068788ab71f312afe21e8338957b08cc0d4417f8c1e05fa32cc1b9016a1f94281886f0cb12aee1368173017d2a76121826d04b646ec0e081cf1a45116e3068463047a042c6d08647030e07c204bc06508b6025a3e6c1d907f61f3254dc5031b892a467a186791e7d2a168918679223d297e52f86810cf644ca3e6c0cd0f9a25ba3fbc977239a1fda539cf470cf23d2a52fd12f0cf244aa523c3670579289e7cd86791f3d284e55b8f90941b0b5c11c49338abe2f42199c02d0c220ccc0258e1f15e522fe07b8f78916f19e434090a2854b18ac15248a3800628323d6c0310f5922264998a908ff7228c45b40478c16011a1abc88914250af61ab82bc8f63007452f4787875a1e1a20bc5e5082d127651b907482b312740ac4617881e1ec20c1c183255504fe09f8a8487af157c31686811a2622042f08791117e1fea152c68107ad04fe30b813f054a289a515c6090f35289e4f690928d271bb434a81030d2527b6086922f07dd0fb630483ec8c2f185c20c895e8c2f291c0869155054b04fc51a82a50c2e03d44d38fca854b0f5415246178832185a36bc62d13990d9620c8946827f271409f83648ad7121c5d0413f827e10644e282a5946e063a09fc2a5027e28dc2b5842104f515ae4a38a270c0a293c23886d708d627b2152ca37027e20142b5894708120a924a3c9c5031d15ae83690730c5e1b5c54e413f938a0d9454d8a37145604fc050894720d904fe54d82a5145628dc4e2818f08e229cc715804f065222bc0e682f90b122ab42b587970652057415f869b0ea6392432f813e955b1d3439a876f016128ae4028a2a955710640c74aa9a3ce1bba550cdb91e4128ae51b89c51456063c20c8a278c56289a515ca37138a063c20c884501fe28ac7e5841913792a7e3158844953728dc4e28a9b06c92a763178409108a41e433b9076953727140c784710c5e1024177906e881318bc2388408953318d4377446b88d642b433c90a8952f19e47c94a959f2a19f47cb4a91a26219e489a4a8d8cee211213fc30f04fd2a262829038950f0d9c89647c38d021f0a541c16b1ee52a0676886791d9929fe42b89af8c5a18bc803485790ae3f8245cc9af117243d23f5ca7f0c561faa53fcecb0c5a3ac253dd24b1f1529de07a8efa945b03d47f946ef90621bba4d6c8d3135a18b485047af906220f41fb87af07b5222620c862f111127b68cf883b22b1230e3168a4c8d0f230c343498f9a1228b466c496987f6263a380cb410e023202077c0ef13da2b4223fc61304f50d4623888bc80ab01541a8444d92d2180c226404b88fe012a262c4d9098a47fc1e946a3802e181435145e9802e17a2539c94702ad29c626b870109a91a762b2869c94d7184c8ca4803a49e35c2070c0e101311dee331877b100528de3098a36883f19fc20f4a6781e64182236c46d19b11f0e33f91188d3b1f0c34e48278c5a209a530c0f700ed15de2ca857694bf037c007805894b311a40614027804e329a4ccc0f51ffd1bfe07b85e68d6703d47fe43df8156414a15ec6ff133219e489d426b8cfe0f7a0e4cf490cfa3d2a013c61300da122c13580270251011e15e86b2804f009c06180470391295e30382390c8d12262bd806d0bba12249544a27944e03fa370c54b0dc1295633c8a4c94a30ebc3c347bf87f21efa20ec0bd0181102631a841d107a1022526c3f9122d28a621e8afa91cf13ac4734a1fa40e03fa380c5030e01270601283af00da006c006497d948a3c6a4afc0f7054d2516283921a91ef1a0433f90ac90b7317c57047118cee287a152c2a501fd146e28d81c48df319ec34090aa8da303cc7744161889e216c4938160831f0d940c789448caf0764368425f89d204120c7c9d504be063a226c8f710fd097e12f844d245e3e9a327c8cd1f911136917897c84bf097c52c862d12be01bc4b1874306460c742b786030dba098c15986f909d61ac212fca590c9e27044b1874305d2195c12f80f308991b7623a86dc889b01bc3a1856f04c6258c7df83f725921a9c2f582d5156a145426984d9103611a42268e6d00c60d840bd82cf04a9195e96192e708ae08c432b425f84be3e9a131c8eb0521097e80c83f720421d0c2b782d512c601bc2718ab525c2206c281846909a626ac21792c3089a469c131854d1cfe018c0bd871104ce1c2c12f49c18c5a257a327c0a114520284316827b12be0cf6227806f1a1a193c19e478d889e181400988150f1a0f4a485c7250fc5063e0c7836488f3148c16f89c086cb11e480d418f928a0d940c748f7a586115c97389550462233e17486568f0f01b48b9473b9f9203cc81145b187f6076440e83d886cb03d4467418f831e27520b0c1611689063e0c78a350b620d94903849b87ee245a1b2d01919ee126c6898469086a34340948365202d16c605085b1144e0eb433c867d01e63f242ef8fc68b63409433c867d2042408c301870a893717e43c7890d093511363f6888d0f0e222c121866b094d063e2d8818f12be11340a88d130c6a2a12226c5b1031e257c51a89cd0e76111e0c581290ade111c226890b11cd1cee0508f7f1cc60fec0ec873b0e8a25942fc8d1310de3df43c788f68e77287c52f418f831e0f161d6806f22c5063e2d88a350de601bc1d689630e86063c34182e90bf2) (q (ReplayFast.packedGroup 6 0x3569228659058205fa065c0430136271406a80470406032c0798ef11ff615849168adb05823fdc149c43d10e9080e02180d5008e1a0c06580f3040607641ff89c50b0a259426c862f16823fda101c9c51ffa213441240d580860354101831701e60a4c3178485245a0b04554448585ca400a149c29307f20ebc242860b240212363aa8a70890b2b1c24290028527026c1d782931ded0c5e1d780f31cf60a4e30592010eaa260a101c0d5075e27fc0798ff1245a182c0d9c2c124021d541fd81d915be135a06ac04301aa06cc079815b87f21a0c04d815b040618bc38083af0c0e2bf44c18aa90dc20b04252829d054220a415882e90472235a101c3f9149a121433b8a710aae466c0f1900482b70fe41d7898303b21a942ba8ef902b63bca0d9c09b01e639344c185751cee06963178ac681ab010c4ff80f3075e0fec0ec86a51fe649d44b2888d111e18bc3c787a323ce3fb42d889f91eb5010e4e283af0086035481c8fab206e3a0c0d2903f157220a43039201094a41020d2c1af12b9035602189c50a0a010c06a81a5000203cc24688c31fc9035602189530086069400183af0cf2274c4c383f9149a181c31580f30c023f8430786c105263f9a021c1a5000227140d7804301aa41140d9895d20a906ce4e28faf09c63a1c246858520ad035602181a5000203544e281af01e625747fd40d5808e271432289c50c5a032c079848d1ffa0ffc32640cb938a02d60798e74808f271490e4043834a06bc291887701aa010c4ae906880870694291887701aa18b400089a107f2000c24681b3245a0ae416082d7053e0c3c1958341068a0c5c02381cf09d606e45ff80b500861fb43fa850301961e3c101816d15c2090c52c8e2a8367419c0d98a4c934306bc746895da45a0ae41b5c29f06d60cac1ca8393068207c418b40d5813603541fc895d1f722ae441481d917fd25763168a5481ab39ac7278e910c5a19e406a8917139a10d421e92610252008243bc523034a00040c6887720962c3491682b9053e0dac1958345091a12c243bc523209e3a1431683af0c0e2572291c1a50002000c43b852301e612344d0862d135e10043aa9010934312344d088c3a45a182c15c88c2934339ec3fd8a4c8a471a0c07989a11cfa0fe424687fb202629344d78ab505272234149448d8a46183c24649a18cf22c3a43bc87701e63fc4916860b05720b7c461c2d7053e0cac1a284b090ef0ebc0798e731fea18b430388c2834b026c4e28561034a2a2456e8877207e3eac81b8e8324ca4102496c0f31fc921de56e8987116603cc7388eed149a215c5288f590fbb1bbc3d286e6834b158404d89c5125a06943ee9059102618b44e6915710f63dc48ea917d0f0e2b2a3eec9c50ac21f74431c0f31ff51f764e2809b15ba15845808645063218b44e285f9139a4574486919704861f7443b80f315de3fda322c0f31ffd06964968add035e0694151856110c61914746906920ce0fe431681b3122d19164d0864509c62c4c316906b13763a42589c9c51292245a4d0c1b31341218e4968add0ac203cc3fd80f3161e39f452689af14a2218c7b34b0f8c5a126a56ec1e314a22012496c9c5125a4874822492d925a413c74286070c5a158482583af12bb4804388904c925b03cc73986070ac203cc7fa8ff10c5a0ebc461d2010e223fca3eecadd1cad191673588c31f71069614f829d06d60692230d04f0cf2412a14ac25b052a0312205c10b08c216aa149c1d924e907961b68b028137010404d41a586560e4c19582b50349026e149840b002a158408585ab047a07940f382b50382166457e83af148a38ac498851d0a2a0b5c34883c70135187e3ee8ffa8a3f0704073809a88cb3dc44ae8e868527147c9338b0f138a102c00a8561035e181c08585ab047a187c91b8293050a0384323864508ca244c496872b0ccd2c467ad80f31edd2c3e57e851e906b39f433c8e7a8b33166441a4a318cee2462489ca3109ad03860328015046603840e045718ae2244c7c4451f8c0e147a2b8cf89114e28f4733451f802a15840d780350216118611e8ab1246d102e00a860d097600d427482b50562350c5878b030b6e11842b882490816147a57ec32515f92c3e0d7845b802a116a585ced50cfa3b4a584c6770cf23b5a581c1c10466268a16cc60f05b21dc46674b018cee19e48944afd85ae0a8257bc4d1225d2bd6900904095e703cc81c4aef9eba294441041b1839e06c496791dc95c748dc0aa44f9949e13e24e1cab71ec113ee2278a8f12b60f4c97784fa8dc34804802464d83b225922a5c44f151e256c1e98415069e3992298c243104113e630789c30ece164c29886e109f10686931874d0072166c09d8c8b03424a742a584f90b2619346b44adf8a0602d256ecef117ae3cfa56dc003074d166e114859a95ab04347ef40d58e8a138c06a4ad181ee3ee2499d011200610f44994acf850e419254bca971f2d2b36873867921c506961ca83410349235e1fc8c890771066e46b819b21bd2b2e4e29039004221dc7824ac9804218ac74848d98bb616ec46c46bf821a43aa2ecc6c10fd9143e2d5810b0546073c2af862d140a178438985f90bb245f442a86c325d6451435f850e958f10f41fb88491076466a28dc51b02092aa65548b3290ef10f48da80ce90c7076443b886286d3129441442758456) (ReplayFast.packedGroup 6 0x43c82a40d59f5e138c06a89b8834b033c4e2804720b2411404d8f05087a18ac43a8803058248b4409414389c619e461f40cf80860314023804301360ebc0a18011242e071c0d28a41019e0fdc0ea41a5a09e3dbc2308a9f06aa00820a1c1a50436050c02187430136011c1d786f30362182c900875483633a3478587dd1ee9050e303804304360c6c3a186830286474411581b1248d086e4e281a5008e252404d804303aa043c067c021019e3c2a0eac0210d0624c428183db106645f46298db91dcd069602380431d0a0fec0d2810f20950696023904f008606343418679034a00843a182d50636050c59491d1045624240d8c6512471069620c862b153624c2023c043018a27140238043034a071c90e8863138a0ebc008809b0e9e03cc7ff8679133629047fb41a5808e010c04d89c5243a03cc7788e751ffe0ffc0ad805b1fed064614487a682b718ac2b2919a808f010c062804700860ebc0ad8011242e071c0798f632022007c4028de90ff62a7c801415b808e010c0ad80f3021e026c73d8ef70dde076455487a50582163414e8f63056209520adc0f31fe2043e15c83b481ab090c48440478086011c062d267065222bc158804f88ea1562023c043008e0ebc0088a41009e1a0c06a404f8086011c1d78011242e03cc7fa8f5b0cf22a7c1aa8fec808f010c04d8047018a043c4b5804f058203cc5548e76821f010c023868300b6035602189311306140c2dd88490afa10d420b8d6c818b031402789d1058203cc06a8aa9087a1fbc72f40d595523932062c4190d0603cc49885030322128477d40478136010c02380f31fda016e16a831b076a24241588474808f011c4e880f31ce63bbc3e68f5a808f106434189310a0603cc7398ff51af219e43158c5e8087026c4e280430022071c02380c51e0240e47d59037207e138c1fb898325c2140c26989ab1392164c35392c902ba035402d802081ab106421e822901a9031602389c50a0a043c02380c502b603cc1728fe082b70314087809b008e010c0e38011075e03cc7f0898300a615a48c3801f238610a43038985006a192c33792111c824b24273410f808e010c0e3892d018a026c02380430022189c21e80f3158e21242fb8add0a06181c7f384d3006a1bb426c82a314d903164c380478086071c00889c5075e011c062810f0042014c7b88281138a204c36b9058821f271482281c720aa3ebc271809b1e0a12fc317843d25ba0ef425a85570b5220ac48684d709aa244c8ad89c90a82160c20b8aed021e1c1439c8567061e21a4433820123e6213c460821b08ee1d2424b840d1845043e31788130bf103160238043038e026c062904b02b6010c0e38047018a412c00890690c5a043c010805315323dd2087c043038e026c02380c51e16412c20c80cf887a225449840c5808e010c0e383af018a033c087809b0c5e06945638ee6834b18bc04d81c709c62b1c1fb92e1122e140c41289ca819f010c02380c5038e004404d80cf0042014c0d28fb903aa1b5c7a941a58022014c1d784e3034a18b43038a0f006a20b415188830d9a48ac307906a834b126c33c8a991ef1033e20c89310a06033c0c8c43d1091033e2508f0e818b071c1d780c5019e043e1408020819f03147d681c724ce00440c6862f032224e482688811652220c01a869305622bf439e81c104721dd2062c1c700221184827862d018a008402989cd1edd0316827862d038e11847d68011075e063420c840912623dbc5948503006a0a8c15a82b10b32480482686fb0dda1c648ce804508061e3c8ad810101fa06c454e83dd13e22974234810f00a20312023c043038e27140678863138a033c02181c7075e011c0d280f305260a047fb4293938a026c77881c7002218bc56e89c50c3e05f20d2c043019e011c04d89c5002203cc7788fff0c5a19e44cd8ff700a627347ae40cf8086071c06782c5052603cc242809b038e069477b42938086033c0e38292858b071c008829301e6404431682c52006014c54c8f62858b071c04d829301e640443478419087a24c43658503108245846d6429381e63fc2140c57512260a0491540cf8086033c101d26700222bf43038035056206ce0e082391345033e02181c70022033c07981b30c5a26bc02986ef0c0e3d9c8f387910496237c16281cf0582477463382a083670fdc48b8add0ff5033e02181c7002203cc7fa862d063219e43a2915310de2b7410a86071fe6477442180348197183c91540438136271402192670b32032c0678f0120723eac81b8e83040606cc81f420387f21a0c55c882922c233742818c81135600843538229259210f406aca2301f62a4a067c0cb138a141406580430136261c1fb89d30c4e03cc4c185751fc2078c6dc83691fcd032e021809b138a032c0678f051d0e411406a9055036715849168adb05820a4c01040d5938a3ebc82283af09c626fc2c282c120ae0fc414e40cf8196010c04d89c501aa033c4a4815b05720524246415b9e16260c2ba81a50041033e04d804301960354067815b0d062ae42718829121a458466e850309ae32044128557004218bc96e87191e19033e4e289491cd6393c62989831056155c2ba91d5019e008206ac3af031a3a1406a904b161a06cc91640d58d060fec0ec80d5209a49d44b2888d111e18bc3c787a323ce00842d889f91edd))) (q (ReplayFast.packedGroup 6 0x10c0a181ff1dea403421e868d1f6507fe02184e303fe0044523804325be30fc1f98abf087a2adc1858ede83ff138c5238c3f087a28f472d4143808623a206cc04318aa01c40ff8477008631540a18ff91fde105c68588730bf21e3c68991e70f4a0054039804307ee33dc06c896f08d239e47b08065003a46ac9508a9d05b30ac46c44143808631540a1911f0086443c02183f708160b6457d8cf725be10d42388c1f0e390b660c682bd164a0b62205c1af05ef0634592840a8287010c62a848d00860bdc4c580150cf2050c3a2843522fa283c303823d0bda284a17bc2f70cf2262a17bc4e305ee4b7a246c0432226264400a8c55091a181c2d5823d156e0ad47c5849780ca037c04c448d815a3af20ffc04318aa01c40ff8477a212446c52f912b2002138c3c141ff808601c462a847703fe448c889913909c60fdc20192de88ef3fe477a8fef082e28a20ffc04314ce010c3a2917d11ba050c507843d1e7902b63a280f322fa414c55c904880e302b40388898815b01c4042c04306e101c600c8561010a2924038408580e207fc0568043075200648e18085048902b603881ff01ea2b442af824501ea14940218367057a03d421c802d0c5e03dc7db81d912ca02b48cf443981ee39aa122c0f501ee3eba038c0190ac20ea4038801922ea010c62a81ff0c1a09141b382bd156e1a2c7b94245950a284a038c04318aa07fc00c860d087201c488d9001150e1ad423b8ac080e307fc021843918aa01c47fc900d06ce0912242c0f320a501c60ff804318aa10e400c83a907be0d9c016800d00e211de68580f320c228448314461a402402a21cc043057a0d9c5424417a01a19e480442d985b205220ffcd4303fd1036021840381e6031a16cc2b505620b6458141ff8032158402181ff06ab22641b842c381e640f20ffc04303fe2924127c97b200107fe1aa80190c1a0ea402181ff058a03d429283a9240203dc3178fb71f72141c2af91570e32475442a84c5099907fe317860d0752010c16281ff201a4804122d00b049e3eca0ffc04314ce0ea4021860d058a18bc900824501e641946c98d9720c607fc8ab42458c5e3d2c784824f1e9107fe440887b22b6220c456886f0d261cfc3a08403042a08040ff87170e1a09148d6919f0d92162c21c846f0585100e30688b5108647721aac35514920d540218ec9008644ac62a860d07524804388912c86ab18341d4835501ea03dc7da8e6b24020fc632b8fb686ab18bc30683a900860d5473c900924021c4480543698632456c8ea91a50d390d560218a6700860ea4306862f01e63a2c90083178e22418a162d20105790a560798f0884ab03dc2da421b932e0e820b1cdb502c60f4a0d9c607036503562848f4e819f0ac44f2409b89020a52027c6831461011e33c86771ea1010e021860d003200d415a82b1008e013c0218019013615844e280d50086006430680470baa026c01a82a3097613644e280cf2072008431781e3008a415a067c0430032183402385d5013600d415184bb09b2271418b80f31fbe3fdc31780ce81ab218c82a40cf808a3ff204dc0430032183401a82b1056a026c027804301aa026e06780430032158402385d50042026c81f8409058a3dd204dc09b0086006430680470baa033c0108035054612ec26c83af24020b1403886d304362bd4366889f094a007c741421b8c5e10244974047808600642b0825500860064306803505620ad425d84e909da15840d781d50382011c40a81c50363007c8b6851d05ae048a023c0190c1a00d415a82b10ac207540e083af245612ec70e84e909da27140d88459038a011c0f881550ee618ec333836d0971075611a8ab0819f010c00c860d006a0ac415a80cf03aa013e194804e83ab010c00c80cf0baa158410d81d501e63f9420482c51ec5086e04d80430032183406785d5006a0a8c25d84d9062e0b1403880f30da6086c7f386cd113e129400f8e7084370ebc10d862f0dc21b3444f84a5003e39da10dc3af043610240228f64862f0064306803505620ad425d84e909da2b640e08239030e191c22c851a858b0064306803505620ad425d84e909da0a4c33784590902295c0cfc19f0c310a4e0e282491c4612443b685b7052a0702140c0451dc5033e02180190ac2033c12ac0190c1a27143c6854a819f010c06780d58032183401a82b1056a15841d7822b245631140c3865103820c8c2ac40cf808600642b080d5019e010c00c85610c1a03540ea8357075e03cc7f29201201e1fec127c5650f5646b43c8824e83ab03cc80140d5808600643068035054612ec26c83af03aa010c00c860d006a0a8c25d84d9075e03cc06a8fe1135e086e02286e081ab010c30680190976136401a82a301aa03cc3158255008a086c7f342558c5619e402191570db6456c127c43502d60854138421b8c1e185a06ac0430032183401a82a3097613641d780d503ab03cc7f489af008a480480940d5808618341d780f301aa39dc7f081d907f626bc4b286e081ab006430680350976387427489c501a906c61e78c4d24fd035633c80190c1a1b6c21a8643189a0f3a067c0f32021011e3068019097613b412785ee8087010c06289c5008e033c7d7904501363c14021905901aa3a1c00881c720aa0d5401081a5887a18ac0a140d5819e271402390450086069401082d501aa) (q (ReplayFast.packedGroup 6 0xb4002862f037e00b457e80430c0e1e6c03d9267062e070411c8671035248e452b8285086a168433387590e5a0f7c1508afb058244442c5910e800b181c900860f0ece001456c8317047205fc0d48e330ef501ee01686070086006403d844f01a20c5c61487510b6e08e4387407b810a01ec18a860700861e6c087837080f701ec042c02d0086021203dc07b062a181c3cd819080f700b4021808500f503f630382d9036608e418f82b50ea60d4a042c60705b2006493381b3064a1dbc2db82a10e6a30a41b98579125616f41e986370ccd01ee02181af08b600b4303879b062a00649338163062e1bf448e82a300f6021488d911f1ff2448431780450dda03f408089f0810b010c30383a9062a236c04280f320021184804862f0e210216042862f00410c5e15886bb05390c561d480ca8627137c08790f921ee3acc2c290e0832303d407b81911cd50bde0038ab2858b005455e42a581ea10e2087c0f5021e39c2138cafd160507fe07b8fb683ab0d9c79e41bf8ec6069433b8a66834b03cc83141919f6a0fc47d741858cfe2342087cfe51fbe195c7f34085862e4182016c085021e00b2042c02d04560e3c3038085248e0e4418d80ad030a069c18a830705f6171a0c2c6070562064462240ad863608ac92380ad0675021601681d514fa010c0c2808501ee008407a8fb91f6a3b9c315855f037d021604280211e123ecc83281a520c10756303822b00220b640d682b503660c8c1328558830b075407b81d5005a06bc0c2889a83ab010c01681d5035e23b40c2c607045606120eac607045606bc82481858e0605546228187246d059e4b88443015b0ac41da409f918a23a2042c0f32002402477a900d087a1a3203fd0011dea266c806407ba42a04dc1e883d2805b00b403d865d01ea01ee016808480e319ec340901080a71a0433f81d4805b01c4016810d013e02b403f801100f600b40298ad10d0218b450289cd22fa3d6c7ae87931ec5050e33d8fa2815b027c0568ad100f503b60088052815b010c03f809f00f600b4056862d0d0218340088ab701b303dc7a940ad8022061203fc02d021a01ec01680ad0032027c07690111fea39f47ff807f01b2404a076c07b013e02b401680d9003218b434080ed1fd639d45528a3c81db00643168681000617447f98ff10cae39ca06cc6070e1502f60c581291042165405e8488815b01ec01683ad015a036404f90111fea39f47ff807f0196404a06cc02d0c1a152a068c3cf24460f4a056c607013e00b4385807b015a1e1c3168681156e15c47b289451eb502b62a5802c813f03d403dc02d021a01ec0e3809f008601ec0168ed10086448c2b0922d0006006416080ad2225027e04f810d0059027e03d81c70086027c016862d00f60ae43058561000648b44d282c10c5a1c2c06885d11d863e4409484351005034633e8ecf224202b62ec8b32813f01ec021809f0be23fba04fc07b0086158400c88dc80f700b4086802d008601ec5678043002218b404f841700a627347b0409f881a18b4008804301e6014c4e68f7280f701ec0168043159e010c31680ad01a23ecc04f831900da45741258f6081a3010c24280430c5a299c18980d8815b010c2018416813f403420b8e791ff218b43df407b80f60104016407b805a106402180ad02862b0c01180110c1a027c20281511c2201ec068854d186603b20a1c043159e02b4008802d008618b40a18fef082e18340c289c28287010c05688dd0c5a004401680430c1a10344ad844f030a0fcc1e9827114261c7c10a842d08d20f6441b915b1b0a2a0a056c02d021a00b402180ad02863fba056c0431316010c01680d9028602b488741438c0e006427d40d981e63a2a016c02d01b2197407a80d9810a00b60168071857206bc2b0801106d648b2016c14302ce00546e68043005a297c0ff89af139a3d7a016c167002a050c06c80711b9a03d401690111ec61a043178015158900b607a80151b9a19ec3178d13005a18d47b3402d8cf618bc2fc885509b6157c2f092eb08d2140c96f83f3005a0faa0b3c0d91492050c06c862f00e203d40b38ef7202224cc340919083ab0d9c80941678cf6136c44092df142e214c1f98efb0abe1784016923125d501c606c80711189050e06c80710086050c0b38a5f058a01c406c81430ffa059e00a88c501ea059c7fd8fff0cf6181c2874167802a06bc0b390110c0e042c2d5823d056a0ac40ea81f1134e125c7b14167854a2b420a1c0d900e2010c0a18a5f02ce0b1610681ff1fee26bc3c141ff81ea03620b3c07101b21ff40a1c62f118a03d40a18ef720221a0450b41438cf6050c50b8efa8287136c2af92dd054a3bc206cc0d903fe00540218c550286403420b915722b63ecc3c08dcd1ec1050e03880d903fe050c0218c55058a44ac897801500861d144388a871b9a31bc0b38f98858b050c0218c550756010c162840d14ce138c0218015110230fc44184350c0e16ac11e8713054617b463792011f390b1602181af148e0bdc2718a3d002a010c0d78607021616ac3899237056a0ac4734838d01c107fe06c804300e207fc8958043221e3d1c89c818d164a0b144cd9060858b010c1d582c483ff01c402180d918aa07fc8848a5f008640042718a3d25be3b241f980110c0e0c2c56041ff80e2010c06c8c5503fd102e9008f4883ff) (ReplayFast.packedGroup 6 0x6fe8068071037e401a140c005027e029c13689a5054602ec10c8a771e9509b645f8f9e837f182410d4107800a04fc378810682b302ec10c840a820f1a0433c867d07523e6c28c8f9c80c3018408385e903ea001409f80a702830f9c16080a8820f018408389cd000a04fc05388231dc9041e03089cd00c2001409f860500be209c7258ed9081e004c77084bb055613640f1828080c3001409f80a700c217a40328409100a2222032c805114d01860328005027e1bc4002813f014e018477240658c0a0ea433e8005027e48043788005027e3b8c030c21900c1013e02781bf05f601942a4408b804a38fc150812302e60caa032c06502b2029c036818b091604a408380250f0e2084045841c820f029c13687c3104208a4121803122ae456c0a083ad01ea041a136d111014e444c33e83ad1042090c1368f35148a36c475e426d84322ed20acc065014e07d40a48be3004a208419f83e906da096c2dc81c080cb0a543fe8295062a056405387c303ea0b8403280df06c609b415042e1814e1f0c07b82e082b30a5418a834302b2029c1bf41598abe01cc2f083e108de029c3e185f910aa017c75f8cc5199205643c24343814e1f0c1a18f3b0a423b021a1c0a70f86209c4eb4315852a183c0028a60852b442414a80a722260c54888867d06a60d0c150836385820c921a1c0df001e01940fa811304da0b3c195823f0686010a136ce3f04d90d4e0539113222219f44da8ebc862b019405381f502922f8c19f831501be09b2192cd0b228a45848a481cf0376380c12183f316cd0c6e1608b34862b3af402f8ebd03a2029c4c885df1d7a00140d7841103da218214ac0a722260a54888867d10463cd214acf350432029c889814917c60a8c1878a65104d09b6195811384da0dbc08941bf809e06fc17d89a905290c4e33f86811dad0c46053826b81ea09aa14ac295014e03d4135882311910a560538295201a402c77a867d10450a56053831110460a52188c0f30bcd0bee027827502d50ac6002895e8453009405e41bf845205440df81f5000a02840a482df17c6009415b92f70656255c372866c845323e402781f5000a05ac05381a082d700141538005245d039645b86f9214d013e0278229056205ac2e580e5014e0e7417d894c861301b423e85690aa50bee33e82e101e6208c77742e190463c0a0b5c0e5014e0ebc17d8a4502d6441c88289ef1d7105ae00283af05f6039407f8a4500e6029c0b582e1221a27bc75d42e1814e03cc7fa82e1020d0bee072800501fe018410c870885c319f44da416b81e63fca072c005035e2aac0b540db803a071407280da85630ac40b080a708a90aee7a1867d1e810ac613a85ad08a9035607f80f31f9219f47e5404f84520ebc00280d501420aec02782fb0562291417042b18b960014050804f05620bee0028419035e251a15dc44701ab08a406a83af057629140b580a7009e0b8668991d310460b6679b8ae71ddd0aee0b580a7009e001402f89ff01fd0ac600281af0906276a027c919009e27aa0b5c005143d035611480d50efa001407f81f507ce0b040b580a901e61fea0c2cb01224e19f4892416b800a03fc235800501e6455c8d28d130f223f2c7e183190db605ac2b28435042a1c9c5d18c2081ab001411480ff01aa029c0c288d51466029c07982a9800a1c447e04185814e0ac206ac00501fe07d41f382c1055226a415d8761030a011e02380d4857700140fa83e7058203fc23582ba855300140fa83e7058203fc15482bb800a06bc8a280f3064d0ac60028a2e85532c245854229845209e623c8a4e84eb1064002823d835e063a114c1e3037f001405081f503430b7c1f34191800a27020c2c21925ae0744079883480c3074c6768061196905fe5bd831102ea4ada0b1c3f30979005600a810f0c1608cc6048b02827708ac394898124e604ea087c1e70575038618381a681a715bc2b54085802209d203dc019016d015603d860d021608f423180550a7901ee11e899508b501e6012916880870194575402d8aae29c2002c043005a181c03c800506520c6c115855905420e1c17d847480f30ae403c85f118e6000c2b0407985721d3494e803918f6181c1708325063e01ec2cd813b00f2068442c407b96620c241b14005810a0014303870b021a01ec0c8802d15fa033c11c9267038219c491c80d1086a181c086804311d2236c1ef83f915d20ee423488292292034c15082c11665034e397872d0866199c0018285035103460e0867114ad00160028085840600b2002c02d000a181c3cd808500f6010c189408580f6021408581cf0b560ac415a823d005a181c3cd81af246e0e3433882852472191c21a810f01c229243e080d10c5e03dc154862f061e1cb42328a5b0cce49840698f6e821f00b411e8607021606bc2d592370ce2191c21a82850f820e340e782b1056a00543cd804301c2043c884912d1d9244ac7229000821f010c303862f037e284c13c8afb1f150216016807b0086001404280030002499c303879b15fa033c30381c1047219c491c86470ea208a493785a108ce04dc2ee852b02f2096c0614085810a292403d802d000a021406886070c5e2bf49338317038208e433881a92472295c0e782850b42199c39682a881a303d40c24085805a001403d8043010a44248968ec92256499480040858086))))) (q (q (q (ReplayFast.packedGroup 6 0x6bc19341f79a26474c07a80a72376064c12581f7021a3d9c7af861107ad028e02780e5015e028c411897501ea3bba051c975014e271405141eb855a39ea0eac3670621013e057804f01c90516202853c81470d9c14a404f8146013c5518005021a0fbc30880a7138a07d40e9814522263e2c18c8a5a828b00140d783ed19ea0f9c08a88a10b9e039c1f240a38c22029c4e283ab035e05144ba8ebd22ce07440514145938a013c1d5830b16e6150c2478611014e074c0718c79122a090c051c1d52375013e05181450c22029c4e283d503a607ac25988231f160fb402741eb814e07aa11ec611138a0eac1568ecc814705144e283d5014507ae76f824b039246ea051c1eb047a028c411423d9dbe028c3c541eb9cb612cc7344145938a184405383ab061605142028f35104607561568990828b051418583f3091e271430883d50146344c43d91e710de23ca051c1d1014e028c0e4c1d5036905164e2810d000a39e40a1c0f307dd0396057810d056202bc4e28005027e0eac308830b07e603940a1908d0bf224347e28c53055a428a0a1c0af000a04fc18583f30c2227141d584051d36076415690a312ca181490090a481cb18441d582ad000a27140a580e481b7122c12d8664815f036c3ce80ae81b7011c06d8143014e05144cc9122828b1a041ef4143800a424c340867f0cf6426484b909505be05243b3860f028a1b8a06dc047015e036c0538279028606ee0798fff0cfa3ff20a1d0570cfa416206dc0a703ea00140d08184815f011c002827501173f0407982a6808f02bc023879c809f289c3408142808f013c05780050116028402386bd037607ac06d8681074222fa06dc0db03d60e840e441eb800a02840f5868104a907ae03480dd0d82236a0e4c00501420eb47cf867d0bbe3e720ddc04f0116111405740db800a028403880db000a028415e80f5144e03740a4824b0a9e09b206dc005014201c400280a1075a291413681d1027a1f940dc82c1053a0a8c4428435025101960798e7c808f013c057808b008e1af403282810cfa1a0410c80d50f524864486878f07ee14ec3788dad07b20eec21f84411ec234d427040658d7a0a0434086f11dbd011e02380650fc2223406a80da836b09ac0e440db83a629bc19c82a881ab1fe43f086ce80cb01b43f9404781aa001405081f501b60f9c1608047043219040324047900a011a06dc2bd00e203d451381b514e5035606a8129086a122c00e8005014207d406d87ed03d60f9c16081bb04862df408b81a109a6011c26c82190fa1036e09484350316165403681f5121a0ef426c81eb072e134c1f381170a2a036a0f5c1f50525035600283b100361e1a057c0050116106411e408b81162924045804f015e07ac35e887b014e44bc80088271e8a04f476489cd1f32035419241eb811602bc027827f014e0adc60581eb0bbe05245f182a3061e299410a83b107ee074c29d86f1056610d42f68f98856f029c0f1897b200e19f4802427f814e1af4605827f1e8907ae0538a5f03c622220cac43d0995022e057808b0f39035643d91af0329022e02780af01160fdc0e9852903a60fdc06a80a70d7a180c1d88005035e403433e900b08c214ec37882d1086a10f47b08ef50566053c2f68215046e07ac481872319690ace00281af03da104447f408b809e02bc35e808b014e1bc429d83f703a610dc21d8a6f175e0eec07a81031f3e34d469891b70cfa1f6c8b08dad12860f62154c3f703a646dc31483bb05462f8213fc14917c60a8c13f408b814e07d41fb81d314de0eec08191b714121f6c16091611b5a140c04540d581aa0aa43ce407180e2105a154c00503ea029c149c1a1057909b654086810cf63b5206ac49b014e00140f189bd0ff502be0278005015e03547e18005035e251c07a909a81ab001406a816b00720ec4301874d09f204fc1d784eb09de281c07f86ad158e0acc15b8293113a117436840d582d6126c0b58603000a293c06a40af809e02bc0b54159883e0d6c85240af893600141d781af128e04fc0fa826d148a056407f82ef08d202bc0798fc71cda0aa47e44159800a0562136c0ff158e1b420acc1a108d5018647b8c00809f013c03080bb04da056214ac7c3222219f4889426d800a1bc409f41599f12001409f80a71f1e05647c58681104617e476d878f258611a41ec80dd15ad056610d8005027e029c7c7867d100a3e3205dc061009e02ec13689cd075a001409f89a5054609f430282810cfa1a040ac426d800a04fc4d28927014e07d400281610eae0f9c1608641042a1c3a083c805152902ee05d8107043700143ce813e837f46bc0a0c1d314c602a2083c005027e029c1368005027e029c340867d144e3e74304870a8177001409f80a703ea02ec0b081408177001409f80a702c2181452788a680c3013c0308005027e1bc453d8f5b000a26f2030c04f00c202ec4888005027e029c06c8ff91ffe1a043c540d981ea0f7a05dc0d9139a001409f80a7134a0a8c05d85e9020e449c4028b00820f19f433c8805224902ee1258dc7014e02ec10c8e57081e2a4206cc0d9020e3b742f48f93000a13fc09f4107800a04fc05388271f2d0366002813f014e2a5c4288a9480c3013c0308107139a06fc06c8f60837f03cc07a8f72820f001409f80a7020e0a0400b826d037e03d489786050435) (q (ReplayFast.packedGroup 6 0x183c08181a52015040e0028a350c1e040c08e862b049d04760538ace8207029c3ce867d050e179a072c005211e4394053827f223102be0029089014e441a030c09f03e6018405382450c22183c08185f7015e2fec11e81470c1e184412281f300c2029c081823d0bee02bc5fd81d3023a302c0ad89e714de2bdc07281b482b7040c30781f300c2029c2fb82450c2202bc5fd85e7047a0fdc08e867d02b63d244f380e4847b448433e9122820701840f9860f0c22091408e810304a2029c2fd823d05261f2c1364293a24618ac88d426d911e20c40e983f709a20eec314912d09b22fbc3ed8292847b074c05383810bf20fdc8cb911b250a38f2081c2950c1e184408e81f3048a018412880a7047a040c13f821909661d742988f9e82070fdc0e990f9020646dc1e687da8207380440386830546040c3f6826c82070fdc3c7890d1b5a0fd41ec8c5b077616bc24a84410206186a11ec0a7047a448a14ac61103e60914030814707bd094605382512242448c79e827f21d6019c09687ab089a446a128c1d3014e17ec1fb838104a23d2c13f862b1e62051c7a2425187ee074c1288069156a1f8496182ed032509461fb81d3014e315c033839f025a136441e8831111e106c3148293225a2fbc3ed4061848a07cc002860f0bfe04fc128814b00c20a544be414b800a052a14ac1f3000a091409f86112126429c14a815900da17443169080852b426c62c8a2884a3183c12281f3000a429409f861121263a6c25288290a6610d4094814b00c231646854245848a07cc00286110c1e184c128813f052a42140ac82b0852b0014014862f031d094612281f30c1e094407a8fe7014e09fc80942798bee011c5fd425183e60944122860f04f20a540358a49014e03dc7bb89a720d50a5609687ae84f307cc0a38251848a184430786b2848b184412281f3000a047430886130a0e09441fb899d24d220cc26c91af10de0a4c13c818f0072234a149d1b703a60a8c31486eb138d09e64ce883322fa0fdc0f980050c22184c09f82f104f208c40c783b3154109e600282788503029c13cc9d1027d09ae18e83230db90946283867f2435092e00286110c262aaa11ec27f0d7d08ee002907d014e43ba0f9c1f301ee03d43098fa8845b01bc4b1820d863a0c8c4f386dc83e7184c0c5d02f02cb03cc7ea415984ce13dc0c58820828f0fdc0378c94823b184430786130bfe05640f98147041a04740028165000a136c13584db014e08b47fe8fff0b0a09fc73a82c71fbd08b60e984db0ded04760028ffb201e40247e383f70a0e2674053878525c220f4808862d023a2c12106c0050c22183c10680f5223e44dc85180a7227209fc87b8067025a1eac57c912a841b138c00286110c1e17fc106813f01ea42942c28a451d35083607a8278828f184c307861102b207cc00285ff028e440c84691111fde443c05381d322261fc413f87db21c212941638ebc828f184469d860f0c2618440ac81f3145a17fc002850701ea3efc7f880a7028e39cc52280dd058e3d6c7ee819b0de107ce85f822d03e643148698fd521a20fdc5078829105a21cc44192750d9a073c155810b093907ce4fb80f504750566308860f0c26056400290bf03e608347ea8fd1047723347ec420d8c260564002823d0bf6184c307861102b207cc00290bf01ea431486986ed07ee283c414882d10e6220c31486cd039e0a8c0d3823b046a033c3bf829c83e7001411641598c220564125854882b307cc10680f504a2138c308860f0c260a040ac909307ee063c96f841902963162140c6110c1e09e213fc62d005109e615584e3114a1ddc890425181ea299a106c6110c1e09447fd900f20123f1c1fb8507133a029c3c292e10f1e4044316862b160a08340378af084a31844307825102cb3f148058ff903a61bb41fb862902ca223c15191e704db0c6c14e42518c22183c26d825104d7193c7e0425189b6184430781d304a21bdc7fe425183a6184412883f704b702ac7d7424b83e6183c1258fbf1fde3bbc2bf8d4f1aa63fcc7f880a703a6141c7fa82cb0546038c413829f053a18ac7ee8323063a0b3c7f6806f0db9092e07a88dc83e7184c0f9822d9f9e03d485e41f38c26183c30881f703e6184c30881f7217e08b411ec0f521a108b6307861301ea434c24e86770dda0aac5348a0e83ef27dc86241f39fae3f540a68fd8831704a4245818b04ce0bc439881f283d7288421841d581ea3f6a0e4d0c70072432a0dfc0f51cdd051638a82f109ee08b442e40e590fe4b9c18e847481c71a040df8a04814719e4841404f84b645e2014c0af0052043400280f713e500a6057810d009e00a407280af0f1618448ab80a7138a00147cf8f9906d20fba027c0e5014602ba014c0e5009e02bc014814501c5065607a8e7c828b0eac52281d50bf224341d5861106160fcc36180f500be07aa071c0af005203940278aa301460c2c1f985f9121a271402f8e7918a608f2051c0a7138a0d9c39b82bc805302bc072804f00521e7405380a28053039402780291a261e448e986cf015e0ce43cd4029815e2a2c057802901ca029c4e283d5039203543088769225e19f454340a3898e1a0433f80a301aa065448683bd01c610d470c40e386ce44d2051c9c506ce06d2027c0e5015e013c05180e3138a027a071c14501c6075407a81f7000a) (ReplayFast.packedGroup 6 0xc40868061055a104427e90bf1276232c5a741459016091c85940b59fa618bc7e640878c8a4162042c0050501007e1c5801f0361004e00980b5010e02140a2801f02f506c616781310242359408d417b82f609ac09882cf25460c8c34b417b842602b400f8131059e171a09cc26b015b0844109822f08e9021e056808702f62b2205ac139015a02d40e1817b81e6078209cc0ad002602d40e1806b027e07340bd8003027218ac11380f31c56001c0438fed0c0a205425d819b09da13a40e2851d0362135c2f78e2f0b7e0b0450482a3053e48a410581c10ce2199a113c6bd138a02b43e3422181ee070a0e6c0b5027218ac05681c301ee093a09cc139015a021c05a8941038504e605680b50272070e07f806100ed04e604380f7050e070c009806b00ce02d409f817b039a11c471580ad010e03cc00380030d7a078c0cd88111fea181440a840f2022404c25d86ed09da13a40ae81c50a3a17bc57f8139154d073604389928387021c07b8645138a0a1a0d9cf43138a3d2a0bdc17b010e28dc81a80ad01b105ee51b80ad0c56008404380d981e6306a05ac01300d6000c056822b0c0e228c6d080b50386156205ac0ad000a02d4009806b11460cfc30380030456368419181b2816b28dc0568087039a3a9a056c0ad089a004a056c0ad146e02d451d40ad946e02b405a818a815b004c05a8a37015a018c0818e80815b004c0568144816b02d40028145002603641e2817b013d03660098005028a04fc0378c970026001405a814501b205ec086825a81b305ec08680d882f71134031c06f01a6098c2f5817b05aa1a9c9648062816b0a940028145021a04fc009806f016a01847618c9704f63af205ac0050026051409f806f016a325c069806f04c61a9c50181f1889e13a41e540b5821a02d4743419b859e47620a2c013028a1bcc0098145022b01ac08a8158828b004c0a58267033607c40a28ef3010e18ac77d41f1810e004c0f8862b25ce39720f8c01325ce39620cdc14b033607860438c4e839b18ac756419b802601ac363814b05e208540248a37010e066c3158fed1fee00847e98fc30d7a03dc800419ba00e3f6c7e58ff51ffe10f4946414b937a01840798076828b00740a2800f01be0b3c09885d300b104561cb811506120b3c1b04115822a110c117833b0705045692382590721028600280a0810f004c4b58087022a004c11586071b42000c5594087810e0454009819b039a052c11586070ab2000c0d4825703e10736008822b0c0e15640d681c3856a11d20cdc3290025021e08a80130442021c0e1819b044d070e1668114810f004c08a80030386078404341c380260454110819b0ab20984009419b864229e208ac013050204520a5cc770dba0e343dd4115802604540a5414d829a272426a414d89aa135c4e7844a81f303e45cc411586522acc150829f05f2000c27b82f7146e1e5c0e687df15660ca40e6858900164894556879705420a7c17c82bf022a08bc34d87531c92196c32a827b0c9226ac47e414b946e055c081c0f31cdd037612484d4802703740a68013000a0284053813f0206424474c89c521361e6c247830b16e62dfc5cd83f3080e140c3e486c30aae20a41df85f3213d040e06e814d00260014053862f20fa27140a540dd829a004c032c0a7000a0f54050875f008d004e0a68005002603744e28065135a1af4648406581ba004c032814d02062b540798778820700140d784190d7a251a009c01301bb01941aa401380ca053400280dd0fd626b442b819b0c0a004c52788b9081e0d5c19788a481bb019406e89d91ce103763c6895080cb18b406e80651d210376317814d01ba008407989ae81bb0eb4316800501ba095413f8295052603cc1288f4b214e040c0948219055a10d40e1913884a300141289024852718b40028292852b18b400280f505273f2c77d810d025208647ff8435251909fe316825501ba09b6002813f04da03d413f426d800a04fc316826d04ff3d9c2598efa84db001409f862d01e60944832425584aa09b4079904f0f1a4192136cff50f1a4032128c9c50d7a41620a6ca3703e60534128425f84be134a128c62f049700840eac0f31fa505360f9862d0496053481a8e8103aa40a43c6902e83ab043481582e5205d05360f9824b029a12fc1289028829b18b40ea810d20560eb425f8061055a40c48e886af029a40ca125c0f704950946302806123a1092e0f9862d049609441368ead0f1a430a136c5d51125094610690bc849708740b281f305ca18b44fa421d821a1fa2106c06104f507fe81380f7216907ce4d89026810703dc6fb4061820603d403081f3000a184410e80a1010609d40ff827f1df612cc22781291ecd07fe081860f03fe07cc10e80610c2209d4081820d113201bc283812d107a054e92483dd07e611a40a94047800a3f0c7de862f008d08760f98103043a19fc07b823d014e00847dc862b0f3908f600282a6843b183c0ff8102841b08343088faf01ee040a106c0f5020506962fd8ca082b73f4408ec0f32055040e309818b023a092c081411d80c2040c0418005014218440e9811d1ff2403477a827f1fc601bc0ac8af11ec21e8c10e863f11b50476081806101060014050815b1e96047400280a121f612cc4b08f9e82b709fc161811d820601bc00280a100c2258c106833c8207))) (q (ReplayFast.packedGroup 6 0x113c34c87950522000428a855103e101f601b807d085e07ac23d85e30e4a021c08686050fc5021e020809e80fb0104227809e8083021c03e8037146e10bc2348129021a020c0888041027e038405588c70c5a2b4480640ab8156004a088c08700fa00dc51b8083021a04a4217846900260384002813f0222231c055c0f513c202aa088c087025200dc041807d146e038407cc62d04d903860d881ff01ea18b47ed407d946e021c094807d052214542188569085e11ec2438013006203bc00092c902f101f604384bf006e020c086812901c203e403e8a8881f3021c1488515085e11a407c801281c3021c1488515085e11a4009800501c203e69478aae81c3043410e408780260ec404180370062115c0438229004e294400d80db800a07cc066c62d012727d481a4087812604340418037151218b4043407d827e28dc009862d1f2e06cc82c807d219502ae875862d2245024e04980370106114c21a801300621b041fc8ae90fda0ee42348829086645841ed8503015601842bd85db0b7e170405986690cc2090c144863b02da00ac0d880cd036e074409f40ab802600dc21a8ae908d210cc1fc8083077220a48b083db0a06115c360888d089215bc27380ab0166036c30984d325921364275817900020384075866b111604fc00981db039903ae3fb866681c31364059803708ae020c00281cd039e06a431d82350cce2ea440f828a81b702cc8e840cd92ce2ea468f81a8816717ec35c40ab886611242b7803704ba02ac2fd86330cca201440040ab89ce15bc5278df30516134a049c3b1097e09140418453086a004c01b803101260fe457483b908d220a42198a530f4215ec2ed85bf0b8219a433082890c7618cc0b680010056259c5d481a9023e04fc09281db007d024e08680f70ef218b482c408380de020c16781388107020c0598092810702ac0418a370fae02e607b81648157004c01886f300de024c00087950166027a041c01300621bcc041813f00de16443d1844d021a1b044c480ab0dce3c12055c06f021a004c01886f30126020c09f85910d8202ac059c06f01a6098c056c51504a5024e041801300621bcc226810d00de37a40498383015a171c09a801b0c0a113c5a2847b121614b2049c0b31bd2004c01886f3089a020c05c847b019a0d74049811b0246151c33684e702920602066c0130062160205cc2051a1a2e8431d84a6816737a4041801300621134037820f0172006a041c01300621bcc0378607071e08ac107821104ca02cc04185c90b45020e08d812301064a7a059c22b0c0e004c01882991c66069a01bc96b006d020e18180e0806f28dc01b4075805633bc13481c105a6072a01bc0cd0142077c01b807503fe091c05983ad0142077c09484310d0a10bc296801300620434030827b0822066409f80610c0209ec156801300621a9404186491486104c19c8219217e057407c4083801a1cbc14f82a10bae044203ac037025203341d681df00c20ab405080130062000c03482370426066419c813f00ea10b423d80eb01b6349c0418247043242fc07c407580d20eb406681df04260ce457e8013006202840018237006e04a403082ad0ada10ac08c8649082619c413784fd217e05740ff866900ea217c0fd873112fd0466318872b0cc100de08c8429084e01b422b844f086a03340ef806101420eb40098213033218f43198339027e1ce4332830f0486020c10c81fd0ff200dc3d48ce71f05020e05080832169046622b80b3019a077c030824704f60eb4156810d002600c457e82130d4a45cc0068251082207b431985cd02f610cc33286610ae609bc39888eb07360a8437e8111822204642aa417b875a077c10986330c7a2bf422980a1084a14b439c8733063e197c14b81c1026a05ea059c0cd03be018413d8013006202cc22b801b04a30eb43038212816703340ef806104f6004c0188129085e1a14296819903da02cc32484130ca61cd412881350f8a165a128c0cd03be018413d80a102f502ce009803103be01842178431033207b409486850a5a0eb4300848704f60ab405087530c621cac17486630166207c128854702f50946000817902460bf43544247819a077c1d68061055a09ec27e41df8aea169426b84d5066e121c23d844b01b717d432440cd8142004c01880db00da01a40ef89c50baa2d04640851d0b4a136428a88eb08d228dc23d84c1082213d469b80cd13f6004c557821d843a40aa0efca3701b6000c0ef82378c0a004c018810d00c2082427d41df8142062c06781de8303018408681230236151c29581810c7623d20efc0db00da04fc034806d042a028400980f71ed640a44c78efe8107028404140db874e077c11a828f046e08541068247146e0284086806101b604fc6e0801304a23c9c4c78f8484a311b40094247946e0284009849d217a043423690c483bf0e9c05083ad03be4b0c13e8a3708d2043403082ad0316004c07b9029206240ac26d8aae83bf091c067cafd019e08e20e5c61304d2077c0e5424784820d044cf422f8eb6004a113c2a30fb21c1a066c03103da3d5c7758fcf064e03341ff896c8173181422780b91689084e030860083570c0c18381aa8417435431590cc83c342bc31690c2839b004c0f0862d1e5e07347c341e19e463e040e6c58d19960e620d8d0d50c5a42d20bdc3ad0026) (q (ReplayFast.packedGroup 6 0x39c46c85770139042e1d583ad0bfe0b8c3b886e90cd2198c0f784ac81d700bc2fe800f046633ec58140e7814a041c0178005075e28dc1d680eb002a039a075c5ff05c61dc437480eb0cd10296083802f000a0ebc51b80210bfa068c1d685ff12ee2c0c1bd837905c61ba408880eb0ac6248447d80a511c61a440854111875e0eb40a74107805e17f4933827081f317f401781a3146e25dc0f240ef86ee03bc717813313b903be1be8377254503a61d5800b075a003c07440eb8756002c1d6800f0a4e03a624985e5095e12a449f40e78ac60ebc1d490bf09fa248a060c3af00120eac00580c11c5e170c29540e18002371204cc001228901de00091ba805f00bc00f82cf01d60a72017c00b01320a8414f82d700ee00bc1084077875a17fc03b80f701d20eb42ff80e700ed026607483ad0bfe01dc04c80e101cf000401483af13190266005800f06460c740e080e704460262075c30306021ec2074c3ad0bfe03a403b40438692010a074c3af146e02e2070c3ad0bfe298205fc00900160dcc1ba80be81b705c487540d985e646cc097838503b9033600085f8818b181c60c40bd80020e8c31240b58002342a055c061041101f600085d080eb070417f82828097009c03a8a370042201403e80830096229a041c001043501f60008805146e0084002813f00ea009c20788a70f3901d603a8a37004101d60008027138a001409f807503a6041c3de40759622001435e813e809727148b289df02c216ec22a85130afa4bbc3a340418cfa004a01bc001061e0a7c15082a305821a54386858a804f28dc00380219ed603cc7ab40138002126a003c005014e04fa000c007006e00140e180f3006e0104315802700960084002813f0002004c4e28ff5024e3ffa020c027000e00dc0108005027e000400989c500823fb40938ff6808300dc0028007029500de51b8007049628dc010862b008227d401b4021804e0ebc0108001002600c417880b7045608c400d4041804e28dc0008013138a00840208fcf1fa23d5c2388ae9087a1e5c77540418042001c07980c502ad009e51b80410096062c020802103ea001c07b80f5004d010651b804100ea03dc01b4075800e01960028220808328dc003820b000a01040e1862b050d01060208007049d01060038a488043001c032802101e628dc03a8007135e010405a4075800e24f4032c62f0c5601d44e2808300fa02ac05980f300ca409a059c23b216102ae03e80830c5e001c0208fcc80fb18bc315800700f9020e03a86ab14d501f682180f310ad01d631788990c5e0dc2019c6fb0619009e7d48fab02ae01d419080328003000422f8459004e0834034ca150a2a097a025c007000a055c0798041814e00147e1862f010a3ef2013c605075248040208005009603cc013807d000e00140348013015618ac801900501063fda055c01320223ffc809808382560fec113407d875201f403082ac80fb001c22a40699f8618ac7e5404b800e070a020ca37000e306c0798037800e00843159034806709842ac40278c0a000422f84590666012c1e18517043d000601380010c0a0f4c0018ab30c0a0ea40008027117628dc00381c3006e01040198212808341cc317906c806f029c0204001804e22ec00381c3000203cc53f4001804e22ec51b8007038618141e9801707960e94000813f006e0362000c60507a6000400183cb09ee099c02482f10682044c06186dd09560b3c59792c6806f004c302802707a6000c2c8878f000e009c45d81c307960fcc07980f7006e093c4e284d3237e3fda01bc62b12ea40343a58ffe804f001c0348037004e0ea40038937037a0512034c1c3146e00dc013800701b100de1d4803700c2473a01bc4e90eca285413d8605004e19bc93f8647006e001c0c6815704f6184c2108040806f09ec3098007006e008480a862f0456409a01bc66f0c0a293c13d86130bba00dc3178069027e41b424084f704ce1ed43334069800e08ac020c0f3016900de00381d4804f06bc002827b004e029c0308033938a063c00280a7027e001c0ab862f01e627447de402784f6018430284f11cca13a427689c5002600c43378415038a16cc28e800102d2135a003c013006200dc0138003000e113c17a8a8f0b66043420a844f0bca17741a784ab0a6e05845124007821a28dc01b808301b600dc00380cd010607ca003c02700da04fc041800700660d5400981d1008203cc3bc8f6d07f201744f0813d0f461f9440e40418d7a3f7a019c02700d201b401b80f8800f027c500804111d6009c036813f008201a40038083006e004c018841103da38ac0cd813712ae046c16084a3045e0a8c10a829f06560e544bb834501d200cc32581f901c10106013806d000e176c4b94027810600dc0098031008201f40128129004e172c05e844f0322078203ec07d0156112407784e70a2a134c03e80ef0ade02ac22b844909ce145401b83310026043404380830082153427581790056078400287ad027e201412982c11be606e411780b301d61f9433591af10de0b6410c86f521b903be200807c8157004c01880370106010403e8087052214542178487015605e401581e1000a04fc0e88001086215a423d83ad01de134c12984eb0582128c0dc822f05461f9414f91af05d20b64425821901c32c1c1558fdc815701f49648290810f) (ReplayFast.packedGroup 6 0x1bc02c800d022a019c05080f31ffe19f44028ffc80cf0034096809c80b3003400289c5027e003400281152121014e238883d108e224441d808c807719e401d403380be0032005c067001500b6016900d00a63ffa016c6810cfa402c1b38ff8803b3d9c3408f60802b00cc090400d946e28ec0c589c502b601ec006816700410036006802d002a092c2388126801b01ec02c8043001a00741d786770196430203dc02d0062003400e80590086005424183fb01de05da02cc00d003a1a0c5c9800d005a00c400e89c5075e00541258a4f0c02430420883fb00b241bc0f6848300ea0854178802108e2029407d8b4d086a1404049407587f6064c3b587db235e21cc04a86b70c51016600e800d149e43040d180150496025c115809305e219f402c400d805a00c400a824b02c201ec03a84d509ae003424084910a21003626a826705e213dc03583af01921cb4012800d03120f240d2919481931ccc31c866680eb099c27b806b0aae1cc4064850301d211a403a40e982ba0f7203ac26705e201ac118807481931cc4269825f25da005c240807480f7055c02180930cf203343c78015049600b40b082f109ee0c3c133806b00620fec09b850309ae155c07482310eb221e403ac6670ab6247a016c015049600b40b08075003a3f3a03ac01504960074016816113f500b600e83af005a312c03d8ea2805b01d4737801d00ea3a8c0ab80431d260bc410a9233235e00b404a4075803a01ac3638896805b19e44e88092803b03fc01082f10462007404e91d3019a243407f802105e2085400a824b07ee36e40948eeb246627a4021401d821611a407f802105e2085400a824b07ee00b400e86ef23a63364094401d802a092c07f802105e20ebc1fb802d02f2316c41891d3046213dc1788341042a099c0358e5318960074061828d0daa48047298eeb1e223cb400e92330cfa01d4064417989ee0bc41a0826700d60054125843d046208940eb8e53149e007479680c90cee19f403ac36f0086024c3a68074825308c41158f1082170054097824a81ff00541258123002a092c2388129075e042c21e81e914fa0b1c08180fe8217042c0ce87d282ef078c8604115822a1bca0bac0091e59018e08a8062802b04ec51b818b045a005202dc4eb0d621514269401582ea28dc03783a70126010c33c805b06ca005415189e5027105d651b804302ea01bc1d380930cf208540bb84350892030426c84d309aa1454525417786ba3434037820f119e08420baca37028b051444b413b946e28ea083c43d108e20c48da8106808f0f540234113897e09e204bc1570275021e2ea8086802f005c04b40ab82ae02aa016c02d022500ee01d809482e704fc0ac907c82e329ac04340bd8cd602f20b6c159027d01560fb8157008601548388fd105561a8c26c8605149e0114864411f8b96092c0b690c702ae42ec301841900123a940f190c902e219f408f4171a18e279c30180090392432c275817515fa1d341e3823f0c9505b60048ea51fa20aac4d490bb09c625e2067c49d138a41c2047c3f70776136401c804318a63baa043c00702c2092a026c0190c0a061c31d8ae30359000e4e28fd102ae010c0a08fd90cee033c7ed8003049603e404780b5012a465c8d2887310e23ea43658565086a181413d86ed006e021c39e927f0cd6188c1f983fb009a39ba001c003019f033c2ea824a819f05047ec867702da27447e686050eca1df40348e6f08b219bc4da8647019e3eea0b6c15700421064021812b03c63f620b4c0f3126905863028a4f02ae010c010860502c204ac079903282c3293c0958fd8813319f404c415da30a02320abc5ad10a2058422a414f8cce21ac33241458baa000a0a0cb7b15ba078c1e4870a81d70fdc075400180020502071c00101c500a600080288177000405d40d58002035209ec0010f3904de0008838826b0004388413380022b1a097c00105dd04ae0008a8c825300044d94127800228fa091c0011089047e000886c8237000448b41198002285a054c0010151044e000919a8223000496f410f800205f202fc00100bd01160008044821700049264107800238f207dc00114e903e6000871881df00044b240eb80021e12074c0010e350246000809081cf00043c140df800220ba06cc0012305035e00091e88183000461f40bf8002467a052c001040d02760008d12812b000443d408f8002455a046c0010845021e000872680e700041004059953e0082028c00110b5010e50590308007113c3c681610c0a27142a581290006021a017c001147100560008c3c801f0004526400980122912005c00f001a00260078073006217f41d48009075e28dc017818d000a002c0f381ab1b22043c6c48059011a023c27e90bf060a23bc472891b120224942c7853f01f60362005c5fd005e068c00283af146e0ea4005800f006202740528015058a08cc58180eb008606b4196897706921bf427e90bf012a241c4878905124a01441ac827301ae2392052c09d0bfe029405f817706f20df40748668817f02741d783ab01de02fc04e80a50bfe0b5c15080f90cd102fe04e80a51c720b5c71740a581be05cc05f8e2f0182151c951409d8012002c04e80df1576010e01785fd001e08cc581804303590276083802f075e17f400583ad0bfe003c052810b002a08cc58181ad0692)))) (q (q (ReplayFast.packedGroup 6 0x7c57e827b057e070414f829d004e1b7c4a58006804f003c13d815709ae097c17484590cea49fa003c00f0c0a055c00f82bf053a0a7c57e81c10eca01a42ee84590cea190c17487b509ae045c0078605042e007c0e189c50136001c04387e8803f003c3b28605003212ec02d84e9003e03f440a89fc803f003c00c831724ce181425d84e9003e041422c866f079e0344255819e803f003c00f8019062e499c30284bb099e16dc11c80d10382055422c80f1009a0cdc14285c50ccd007e23f800f875e007c0de801f001e00861d780ca801f007c0108039075e48ac002800f004e010c0298059086a10f41258575029a069202cc04309c605a4060400f803e0014007804318f607a2007c039003e008400289c500a6047400f8005004200e4029868302d2008400f80050072014c00780f31d01014e4e28fd11cde01ec7ec40398406007a010c01f000a0ebc9158613112d007e00a8a370042006c010801f146e00e400a89c50052063c099907c8073007c010813f146e1c144e2907102660162010c021014e28dc4e280270aba00e481581c3126a286c0734039814e28dc01380430042007c00a89c5007219dc86490b70d420b941254039814e28dc010801f138a043c12580f31682136408883f71fa1009e4c088e7142a17740468024804328dc0538896803f00840538a37003e224c0444021803e28dc00a801a803f007c51b80210e0a00544e28027005202ca013c015027e27e40294021803e28dc4ea401f946e029c044855d0072010c00f84d71902134c2ab824b09b2009c4ac80a70cee04ac007802101e607a40048e6e804f029c12580d9087610dc38289c5097e375c6ed90c91e4e19dc08f80b5017e044401388a908e6142c37683fd1af9007e51b80a70a3a145400f85e500c6092c2ba85a680c728dc05380890a2a007c2ae8039008627140318f271e5a03e4486808e80c7140c0538a3700862714031800912b219dc066878f023e337408140638a06029c51b8043138a009c4e484d50aae037c8648677012a12dc7e8401f814e28dc01c83af0492041406e851d038a112c576859f0e6606943b780630c02075c00486d9003e08fc28f40398072260427589b70bba0234045824a811b00e4275874d075e0ab42ba88eb0349022e20c80248113070c3908efe80c7465469b87590ece28dc03189c50086022486490791d5643041fb8687001d02264e28677012a022404590bb0f6e3a92045c677016a21cc04589691d45022e33b80b51152039c94886c8811327147499071001e41ba031c705002a029c03180292105018e4e28089015e018c5724089802a02240149084811300544e28677019a1e3c4868029115641f203dc677001d01d633c804280b7057c1a68cd280b3092c4fc8092809f06a406281cf017900960ab81e313ce0094305922d18f6071c27982b905ae0a7c02d804f096220642ce83450f6a07140e086730472034491387b91c66199a027ce230a3a278a012c157146e0094027814b1f9d013e0ab8025002a00a40a58fdc804b28dc4e28025009e00a40a58fd0809f00544e2814b1fbd00960128015009e014e0a58046809f1af4012c025002a28dc0a58fcc804b28dc0f180290496070c0148a3713aa00a451b860300a6009435086ef002604bc8e980f308d207a47ec804f001219f47378fdb09322bf43a682a309620a0a029c04b08e204ba00dd06f005241ea00ac053009627a400a800d00361064033401580a6012c035801500f6003402c80a70036106400281af05e2085404486c71cf605fc1938075201d022604680151fe1014e03d80590036003402991d323ce022c1e08b34802b006c02c807b012e048c025806b012a46bc0669197001a001420c81c300be023405383af03c602dc0798099117a11a4012806b0d06003405382f104ce13dc10a869f18fe030c1918193032e053c04486dd039e0a8c2ad82cf0262005204cce7d0d8e3fd204bc6770cf20034002801b0832070c02c80a703c603cc809408d801a01ec35e805880f7006c20c81e3001a016405389c500f6055c0c28095235e0164000800c80f701644e2801b001a01ec151829d05820a7c046829b059e0c740e080a703a6025c38a82bb0fce041a04bc05901520032046c00d014e441488381d3013101ee02c800d00f6287404a408b80b246dc006407b938a01640068005003610640e180a7037501660068005138a016400d84190115018e09a908e80b302340318059001a006c0028419038604fc4e883af00f61b5490080f31f7e3f2c77487fb133502360068005027e099c27b89d100f6025c333808d0c42135a04bc4f7064601ac1338c7f05e20a3c0e082830daa18e417f408d8cce19942e2860f1bdd01ee006801b000a10640e1813f13a211a42f7850301e603a42b28fca80c700340028b6f027d01660068005027e01ac3638157003610640e180f31f8e39b40f181350e75006e02c80d300de0034002844d0272098c03186a703e2006c6f482cf015901660068005035e251c0068059000a070c079800d014e401c33c813c80b30164801800d00cf00140a54059801a04f40338157001a029c02c86bd2219019e0f1815700b2003433e86bd221501660068005138a01640a58ff680b301644b1806f001a02844e281151c5a019c03d90590cfa482c82b407b938a) (q (ReplayFast.packedGroup 6 0xc007800d000a27b2001c001001a00141ea83f9004a000c0b6813f2136099c03082f1003611a43328027087a2862013c031076200140d7863b082207b40ec8b4a803700040068005000604fc178802502da426c1fc82311e3610f406b4003804e00941fc800d03a2006c4f08ae100a22ba4419883d0b0e1e7c8d791e7007e015c0c981b90a720bac34483350005006e0068027004a006c1fc802f0772161c05a87db00ae1a240e883e3007e1e8c3cf87ed106623840dc83db06be0b9c362852f0b5e00aa00dc46907f200340128027005e0ee421a8d0d0b0e12540e891610f4245241ed8451007e00f447081b90a0614bc2d7812504ee0b0401a8183087a006a01ac001256234d2017c1d107f220a4418890d22c21e848a491d3019a0f6c01f81b900ae064c344852f0b5e042417586c5066a143440b82ae804f00941fc800d004e22c40e881111252206c41485af0f42452401f88e1037214d4175835f0d8a00ae28682c90f9e2192013c001004a0034002813f04ce2864000800d000a04fc0308267004a05b484d83f9087a0edc06b882908d221cc332866b111500961fc8025022200941fc84c924d1009626383f909860382010c89900020dc200fc0010419006651b813d002b005407a80010315005e1b3800e802310f44068118801f0004008800f0052036a008c0010022003400281f5002e05cc1104017801a005c008808501c63ffa00bc0f5002300041ef4007800e004409d4007800200440038017000200240068019146e434c12590b51e5242f421e801f093a086406a87a9121a02041de81011fa9007e00090bd038e010c33b90bf0181006600083a9003218341094019946e0d2c00081648023001c00280290032052c00840198032001c00f80210002019c73c4021800201ac00286c702963fba00fc00100360214002801f22423b0c89180090cfa3cf44cd81c2803f006c00f8001010a27a415e401f800a052c0008e790002002477a80cd121a134200dc001049d00660038064802f28dc754400f8002003c51b90c4801f28dc4fb4007946e005c003800f00323aac01481151d69006620c818f003200a40e9800100360454759401b8cfe02748e980770486064c10a9247101d00667528ea300023aa433f80cd0f1e141c0a9400f8002001c51b806d001e006475280eb1d510066000806d146e001c0078029022a3abc0758eb2801f00047638ecf1d560284189807c800f000451b8419002e063c0308151022a0064007800721a600a487c4007800228dc20c8017031e054400c811500c2003c00d83f7003e3f6400390b709ba0eec48680d4803f00a40508113005e3f9a00dd0c9005243b2007c001001e00a40508bfb0279003e00083ad003643147ea800f179a180200dc0eb13ed006608a801b0002007c01480192179007e00081150032438200dc0e52181006633f809d23a6479c6e0802903a621f40c98243042a491c4a8401781da000400281bf1d51005600080b91f51004e00281c2802322640008fe2801f0fdc07c890d18a5000e15784e50f322022000ca3700060004012400782ea3aaa000c007000200a40018017002a1f54013800f002607a4008844900320d9406a878f0036007c1ca8675051a0cac93f829f1c3a134c28183dd07b611a40b1401f803609041a080b080370e2430e4019941a48b2009c0030c060044224866f0c8d004600188e709ce135c24f894e801f255400188f111ce139a001c00300760084001c003000e00040148a37110d000e51b8019003e004c00080030052001c00a80930086430479288270036004404a809d001e21c43c88215006e01ca00cc013000600040148019112d009e1c58393065630aa00cc94b00324b243364019800e005416d802b1c7e0fa41504003946e18140138019006a12ec26c80010052000c1518043000200a407980452065009e0138041000200a400b800701260054413803901e60d2a020c01f000200a40f4401f804e00040148017003e28dc12581231352012a00fc027002600040148017002a0ebc00f804b001228dc1258ea3136a01e400d401f800200a400b8123003d009e0098a37000200a40a240138026005a00fca370495000651b801f002e0ebc1fb80010bbe009a01dc007002a0682000c01f0002005400b80070126010485b401f803e00540008a37215d009e013811a803f11fc00f860502ae000400a804320da006401a84bb054613640a08045216d007e23f801f02ae000400380150126010c7e68ea103b600ea013c001000e005445982dd00ea024a00fc18d02ae000400380150f1a0f9c0e180f305b63f32000c01f012a46bc0008015000a271413a8fbd01e608f200fc005002e001c00a801f004e2b3435e80a3210d009e0038015003e0504459401f800a06bc00b8015138a055c045818f0d7a254200bc017138a00540148fdf138a005400b802915e5005e51b89c502b5003e303804e800f003c302801f097e085c0e183b1002a271451b8007002e41f405d80ce802f03cc01c4007946e011c007860504f6007c013800718560c3c1cd8599042e0054026817100a6181422c80170482191a029c00f0eca01a2026c0a7001e055c3828015138a010c0598fd100aa02447934047801e1d9433780688073011c7dd40279a560c7c3a9834715a61cd2003c00f02ae) (ReplayFast.packedGroup 4 0x8400889e90002008400680850006264402f800100420034001800500124232008c1150041002607b800a800f001c0008021022a01ac3638003001a00240338fee801303d4004400b8042004c0064009804201ac36380030c29001e0108115001a00140e1800101ee236a001c0210006009c003800102d60032003c0270036001c00780091492004407a80f70046002c7734009801e008c005800d010a001400481c3000200b403f4009801a00140a14007804e006c0068085000a0f5400e8009000e05241518017038603cc01282f10f1220fa00ec00d010a001400b81c3003a0004143401d801a00ac00b800503860074000867d049900760008017049e0004030802b001a00140e1801d08e21594074850302dd0076000800d010a03cc00e402b827a0032013c00d000a045409f810d028e003a00dc01b001a021401386810329009e00088da8037000446d800d010600040ac801780020034002806114c1000e010801700060034158801a802f000400b800d010a006c37f80328007000c086800e8037000c007810d0006003c1b3801a804b0004800900d0f663bd200dc0250002003400d80a7057a017a012c001001a006c0e880a70d06005c02f805d18161e8c48683ff073235c46dc803f0b0e0f8c3ff81b4802f000c00b401b8002))) (q (ReplayFast.packedGroup 2 0x444c7c583510015002600884190011004600880f50002007c00880f300064122008c0110006007c7f640118002008400680850006007c4c8809d004201bc0068005000e04b409f40078042001c00880ab000200340428013002e03cc063813c802f0004006808500e2017a009c001001a04540b54011800e) (q (ReplayFast.packedGroup 1 0x340038085000a012409f8a2b01e601c400c4007800e02ac001c0030002027a003c001000e0084006800f010a000c00f89910022106406691970012) (ReplayFast.packedGroup 0 0x1146e0052000c02900060084003800d021a00140e180010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38586 : (runProg 6 (evenMask 217) (s38586,get4 s38586 0) p38586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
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
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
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
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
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
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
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
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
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
  have good : Claims4 f s38586 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R Z7265 u74 74),(R u65 Z19 65)⟩,⟨(R (R Z1067 u5 5) u17 17),Z4937,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1845,Z5720,Z1845,Z1845⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6467,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3771,Z7505,(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z5137,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2013 119),Z5851,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2910 49),(R Z6780 u77 77),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u9 Z466 9),Z4288,Z7687,(R u9 Z466 9)⟩,⟨(R u96 Z1450 96),Z5290,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2188 u74 74),Z6074,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3103 u116 116),(R Z6934 u77 77),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4803,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1628 32),Z5413,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2347 u77 77),(R Z6302 u77 77),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7095,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z7408 u77 77),(R u65 Z117 65)⟩,⟨Z1122,Z5011,Z1122,Z1122⟩,⟨(R (R Z1896 u5 5) u33 33),Z5752,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u52 Z2648 52),Z6570,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z300,Z3847,Z7545,Z300⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5160,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2045 48),Z5872,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2988,Z6806,Z2988,Z2988⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4632,Z7780,(R u75 (R Z562 u73 73) 75)⟩,⟨Z1501,Z5330,Z1501,Z1501⟩,⟨(R u75 Z2230 75),Z6122,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3121,Z6958,Z3121,Z3121⟩⟩,⟨⟨Z926,Z4839,Z926,Z926⟩,⟨(R u96 Z1655 96),Z5508,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R Z6340 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3352,Z7170,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3663,(R Z7432 u77 77),Z173⟩,⟨Z1142,Z5059,Z1142,Z1142⟩,⟨Z1942,Z5780,Z1942,Z1942⟩,⟨(R u118 Z2780 118),Z6648,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z348,Z3873,Z7595,Z348⟩,⟨Z1360,Z5198,Z1360,Z1360⟩,⟨Z2086,Z5978,Z2086,Z2086⟩,⟨Z3011,Z6847,Z3011,Z3011⟩⟩,⟨⟨(R u9 Z625 9),Z4749,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1547 96),Z5368,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),(R Z6178 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3165,Z7007,Z3165,Z3165⟩⟩,⟨⟨Z971,Z4870,Z971,Z971⟩,⟨Z1750,Z5564,Z1750,Z1750⟩,⟨(R u112 Z2431 112),Z6372,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R Z7206 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z192,Z3721,(R Z7471 u77 77),Z192⟩,⟨(R u119 Z1187 119),Z5087,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1968,Z5816,Z1968,Z1968⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6733 u77 77),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z382,Z4020,Z7645,Z382⟩,⟨(R u75 Z1403 75),Z5253,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2151,Z6028,Z2151,Z2151⟩,⟨(R Z3046 u121 121),Z6898,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z721 u77 77),Z4775,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1578 32),Z5394,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2313,(R Z6204 u74 74),Z2313,Z2313⟩,⟨Z3234,(R Z7046 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z1017,Z4905,Z1017,Z1017⟩,⟨Z1798,Z5665,Z1798,Z1798⟩,⟨(R u112 Z2476 112),Z6420,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,(R Z7230 u74 74),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R Z7275 u74 74),(R u65 Z27 65)⟩,⟨Z1076,Z4945,Z1076,Z1076⟩,⟨Z1857,Z5729,Z1857,Z1857⟩,⟨(R u113 Z2556 113),Z6486,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z285,Z3794,Z7522,Z285⟩,⟨(R u96 Z1236 96),Z5141,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2018,Z5857,Z2018,Z2018⟩,⟨Z2956,(R Z6785 u77 77),Z2956,Z2956⟩⟩,⟨⟨Z475,Z4404,Z7741,Z475⟩,⟨(R u96 Z1457 96),Z5301,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2206,Z6090,Z2206,Z2206⟩,⟨Z3107,(R Z6939 u77 77),Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4807,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5417,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),(R Z6312 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3318,Z7128,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7413 u77 77),(R u65 Z127 65)⟩,⟨Z1127,Z5017,Z1127,Z1127⟩,⟨Z1906,Z5765,Z1906,Z1906⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z6575,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩⟩,⟨⟨Z320,Z3852,Z7564,Z320⟩,⟨Z1326,Z5170,Z1326,Z1326⟩,⟨(R u112 Z2058 112),Z5907,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2992,Z6811,Z2992,Z2992⟩⟩,⟨⟨Z585,Z4704,Z7796,Z585⟩,⟨(R u89 Z1510 89),Z5337,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u75 Z2235 75),Z6134,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3131,Z6964,Z3131,Z3131⟩⟩,⟨⟨(R Z932 u81 81),Z4853,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5534,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R Z6346 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3378,(R (R Z7189 u74 74) u77 77),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z180,Z3672,(R Z7446 u77 77),Z180⟩,⟨Z1159,Z5068,Z1159,Z1159⟩,⟨(R u118 Z1953 118),Z5786,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6712,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z352,Z3877,Z7603,Z352⟩,⟨(R (R Z1383 u11 11) u25 25),Z5206,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u9 Z2099 9),Z5991,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z3020 u51 51),Z6856,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z634,Z4754,Z634,Z634⟩,⟨(R u96 Z1557 96),Z5372,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),(R Z6185 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3182 u54 54),Z7020,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z985 u81 81),Z4878,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1758,Z5575,Z1758,Z1758⟩,⟨(R u112 Z2436 112),Z6396,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3454,(R Z7213 u74 74),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3738,(R Z7487 u77 77),(R u65 Z227 65)⟩,⟨(R u119 Z1192 119),Z5093,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1977,Z5831,Z1977,Z1977⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6741,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z400,Z4124,Z7652,Z400⟩,⟨(R u32 Z1418 32),Z5266,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,(R Z6042 u77 77),Z2164,Z2164⟩,⟨(R Z3051 u121 121),(R Z6903 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z745 u11 11),Z4784,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1582 32),Z5400,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,(R Z6224 u74 74),Z2326,Z2326⟩,⟨Z3249,(R Z7068 u77 77),Z3249,Z3249⟩⟩,⟨⟨Z1036,Z4914,Z1036,Z1036⟩,⟨Z1812,Z5680,Z1812,Z1812⟩,⟨(R u112 Z2480 112),Z6440,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3501,(R Z7237 u74 74),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3579,(R Z7291 u74 74),(R u65 Z64 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z4969,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R Z1867 u116 116),Z5744,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6536,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z292,Z3823,Z7531,Z292⟩,⟨(R u96 Z1244 96),Z5147,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2023 119),Z5864,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2965,(R Z6792 u77 77),Z2965,Z2965⟩⟩,⟨⟨(R u75 Z546 75),Z4536,Z7752,(R u75 Z546 75)⟩,⟨Z1475,Z5305,Z1475,Z1475⟩,⟨Z2217,(R Z6102 u74 74),Z2217,Z2217⟩,⟨Z3112,Z6946,Z3112,Z3112⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4817,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5425,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),(R Z6320 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,Z7138,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z7420 u77 77),Z141⟩,⟨(R u118 Z1131 118),Z5035,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1922 u117 117),Z5772,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u118 Z2771 118),Z6598,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z328,Z3859,Z7569,Z328⟩,⟨(R u89 Z1335 89),Z5183,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2067 112),Z5960,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2996 u121 121),Z6821,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u75 Z599 75),Z4733,Z7815,(R u75 Z599 75)⟩,⟨(R u32 Z1522 32),Z5351,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z6141,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3147,Z6975,Z3147,Z3147⟩⟩,⟨⟨Z941,Z4859,Z941,Z941⟩,⟨Z1712,Z5540,Z1712,Z1712⟩,⟨(R u48 Z2407 48),Z6352,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,(R (R Z7194 u74 74) u77 77),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z184,Z3697,(R Z7453 u77 77),Z184⟩,⟨(R Z1173 u55 55),Z5074,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1957,Z5800,Z1957,Z1957⟩,⟨(R u119 Z2820 119),Z6717,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z357,Z3881,Z7615,Z357⟩,⟨(R u89 Z1390 89),Z5217,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R Z2130 u121 121),Z5998,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3030,Z6868,Z3030,Z3030⟩⟩,⟨⟨Z692,Z4761,Z692,Z692⟩,⟨(R u96 Z1561 96),Z5376,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),(R Z6194 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3192 118),Z7036,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z992,Z4883,Z992,Z992⟩,⟨Z1762,Z5581,Z1762,Z1762⟩,⟨(R u48 Z2461 48),Z6404,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3462,(R Z7218 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3760,Z7492,(R Z244 u77 77)⟩,⟨Z1201,Z5105,Z1201,Z1201⟩,⟨Z1990,Z5837,Z1990,Z1990⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6752 u74 74),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z405,Z4172,Z7660,Z405⟩,⟨(R u32 Z1426 32),Z5272,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2170,Z6050,Z2170,Z2170⟩,⟨(R u52 Z3061 52),(R Z6908 u74 74),(R u52 Z3061 52),(R u52 Z3061 52)⟩⟩,⟨⟨(R Z749 u11 11),Z4791,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1602 96),Z5404,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,(R Z6232 u74 74),Z2333,Z2333⟩,⟨(R u119 Z3255 119),(R Z7073 u77 77),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z1040 u116 116),Z4918,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1817,Z5692,Z1817,Z1817⟩,⟨(R u112 Z2484 112),Z6454,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3512,(R Z7254 u74 74),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3614,(R Z7401 u77 77),(R u65 Z71 65)⟩,⟨Z1101,Z5004,Z1101,Z1101⟩,⟨Z1871,Z5748,Z1871,Z1871⟩,⟨(R u113 Z2617 113),Z6544,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,Z3830,Z7538,Z296⟩,⟨(R u89 Z1281 89),Z5151,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2038 48),Z5868,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2984,Z6798,Z2984,Z2984⟩⟩,⟨⟨(R u75 Z558 75),Z4588,Z7768,(R u75 Z558 75)⟩,⟨Z1486,Z5312,Z1486,Z1486⟩,⟨Z2226,Z6114,Z2226,Z2226⟩,⟨Z3117,Z6951,Z3117,Z3117⟩⟩,⟨⟨Z920,Z4821,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5474,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6324 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z161,Z3647,(R Z7425 u77 77),Z161⟩,⟨Z1138,Z5052,Z1138,Z1138⟩,⟨Z1928,Z5776,Z1928,Z1928⟩,⟨(R u118 Z2775 118),Z6620,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z342,Z3866,Z7577,Z342⟩,⟨(R u89 Z1342 89),Z5189,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2074 112),(R Z5972 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3003,Z6839,Z3003,Z3003⟩⟩,⟨⟨(R u9 Z619 9),Z4743,Z7831,(R u9 Z619 9)⟩,⟨(R u32 Z1532 32),Z5361,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z6160,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z6999,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4864,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5548,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6364,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3403,(R (R Z7201 u74 74) u77 77),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z188,Z3713,(R Z7460 u77 77),Z188⟩,⟨(R u119 Z1181 119),Z5081,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u118 Z1962 118),Z5809,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2830 119),Z6723,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z377,Z3885,Z7631,Z377⟩,⟨(R u89 Z1399 89),Z5237,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨Z3034,(R Z6884 u74 74),Z3034,Z3034⟩⟩,⟨⟨Z697,Z4768,Z697,Z697⟩,⟨(R u32 Z1574 32),Z5380,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2301,(R Z6200 u74 74),Z2301,Z2301⟩,⟨Z3211,(R Z7041 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u52 Z999 52),Z4896,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5624,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6414,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3488,(R Z7225 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z263,Z3764,Z7499,Z263⟩,⟨(R u32 Z1210 32),Z5109,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,Z5847,Z2004,Z2004⟩,⟨(R u49 Z2898 49),(R Z6757 u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z4228,Z7671,(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u96 Z1440 96),Z5280,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2184 u74 74),Z6066,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3094,(R Z6915 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R Z774 u77 77),Z4796,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1606 96),Z5408,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2343 u77 77),(R Z6296 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7081 u77 77),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1046,Z4927,Z1046,Z1046⟩,⟨Z1822,Z5713,Z1822,Z1822⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6462,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3524,(R Z7258 u74 74),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3543,(R Z7269 u74 74),(R u65 Z20 65)⟩,⟨(R (R Z1068 u5 5) u17 17),Z4938,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1846,Z5724,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6468,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z276,Z3773,Z7509,Z276⟩,⟨(R u96 Z1229 96),Z5138,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2015 119),Z5852,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2946,(R Z6781 u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u9 Z469 9),Z4296,Z7734,(R u9 Z469 9)⟩,⟨(R u96 Z1451 96),Z5291,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2189,Z6075,Z2189,Z2189⟩,⟨(R Z3104 u116 116),(R Z6936 u77 77),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4804,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1629 32),Z5414,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,(R Z6303 u77 77),Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7097,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z7409 u77 77),(R u65 Z118 65)⟩,⟨Z1124,Z5012,Z1124,Z1124⟩,⟨(R (R Z1897 u5 5) u33 33),Z5759,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z6572,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩⟩,⟨⟨Z308,Z3848,Z7549,Z308⟩,⟨Z1307,Z5163,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z5879,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2989,Z6808,Z2989,Z2989⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4656,Z7781,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 Z1503 89),Z5333,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u75 Z2231 75),Z6124,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3124,Z6959,Z3124,Z3124⟩⟩,⟨⟨Z927,Z4850,Z927,Z927⟩,⟨(R u96 Z1656 96),Z5511,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6342 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3357,Z7171,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z177,Z3665,(R Z7433 u77 77),Z177⟩,⟨Z1148,Z5062,Z1148,Z1148⟩,⟨(R Z1948 u54 54),Z5783,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6652,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z349,Z3874,Z7596,Z349⟩,⟨Z1369,Z5201,Z1369,Z1369⟩,⟨(R u9 Z2087 9),Z5982,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z3012,Z6849,Z3012,Z3012⟩⟩,⟨⟨Z628,Z4751,Z628,Z628⟩,⟨(R u96 Z1548 96),Z5369,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),(R Z6180 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3179 u54 54),Z7008,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z972,Z4875,Z972,Z972⟩,⟨Z1751,Z5565,Z1751,Z1751⟩,⟨(R u112 Z2432 112),Z6374,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,(R Z7207 u74 74),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z193,Z3722,(R Z7472 u77 77),Z193⟩,⟨Z1188,Z5088,Z1188,Z1188⟩,⟨(R u118 Z1969 118),Z5826,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z6734,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z383,Z4032,Z7649,Z383⟩,⟨(R u75 Z1405 75),Z5260,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2156,Z6030,Z2156,Z2156⟩,⟨(R Z3047 u121 121),Z6899,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4776,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1579 32),Z5395,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2314,(R Z6206 u74 74),Z2314,Z2314⟩,⟨(R Z3235 u55 55),(R Z7050 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1018,Z4906,Z1018,Z1018⟩,⟨Z1799,Z5668,Z1799,Z1799⟩,⟨(R u112 Z2477 112),Z6422,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3496,(R Z7231 u74 74),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3572,(R Z7276 u74 74),(R u65 Z30 65)⟩,⟨Z1082,Z4948,Z1082,Z1082⟩,⟨Z1859,Z5731,Z1859,Z1859⟩,⟨(R u113 Z2557 113),Z6488,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z286,Z3797,Z7523,Z286⟩,⟨(R u96 Z1238 96),Z5142,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2019 119),Z5859,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2958,(R Z6786 u77 77),Z2958,Z2958⟩⟩,⟨⟨Z478,Z4488,Z7746,Z478⟩,⟨(R u96 Z1458 96),Z5302,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2211 u11 11),Z6092,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3108,(R Z6943 u77 77),Z3108,Z3108⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4812,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5420,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),(R Z6314 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3320,Z7130,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3635,(R Z7414 u77 77),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u118 Z1128 118),Z5019,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1912,Z5768,Z1912,Z1912⟩,⟨(R u49 Z2698 49),Z6576,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3854,Z7565,(R (R Z321 u3 3) u5 5)⟩,⟨Z1327,Z5176,Z1327,Z1327⟩,⟨(R u112 Z2061 112),Z5954,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2993 u121 121),Z6816,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z588 u11 11),Z4708,Z7800,(R Z588 u11 11)⟩,⟨(R Z1516 u77 77),Z5338,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨Z3134,Z6968,Z3134,Z3134⟩⟩,⟨⟨(R Z933 u81 81),Z4854,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6347 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3384,(R (R Z7190 u74 74) u77 77),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z181,Z3675,(R Z7450 u77 77),Z181⟩,⟨Z1160,Z5071,Z1160,Z1160⟩,⟨Z1954,Z5787,Z1954,Z1954⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6713,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z353,Z3878,Z7604,Z353⟩,⟨(R Z1385 u11 11),Z5208,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u9 Z2102 9),Z5992,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z3021 u51 51),Z6862,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R u9 Z637 9),Z4757,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1558 96),Z5373,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),(R Z6186 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3184 u54 54),Z7021,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z986 u81 81),Z4880,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1759,Z5576,Z1759,Z1759⟩,⟨(R u112 Z2437 112),Z6398,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3455,(R Z7214 u74 74),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3756,(R Z7488 u77 77),(R u65 Z232 65)⟩,⟨(R u119 Z1193 119),Z5095,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1978,Z5832,Z1978,Z1978⟩,⟨Z2840,(R (R Z6749 u74 74) u77 77),Z2840,Z2840⟩⟩,⟨⟨Z401,Z4152,Z7653,Z401⟩,⟨(R u32 Z1419 32),Z5267,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z6045,Z2165,Z2165⟩,⟨Z3052,(R Z6904 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u11 11),Z4785,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1599 96),Z5401,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,(R Z6226 u74 74),Z2327,Z2327⟩,⟨Z3250,(R Z7069 u77 77),Z3250,Z3250⟩⟩,⟨⟨(R Z1037 u116 116),Z4915,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1813,Z5685,Z1813,Z1813⟩,⟨(R u112 Z2481 112),Z6442,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3503,(R Z7248 u74 74),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3589,(R Z7292 u74 74),(R u65 Z65 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z4971,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R Z1868 u116 116),Z5745,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6538,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z293,Z3826,Z7532,Z293⟩,⟨(R u96 Z1245 96),Z5148,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨(R Z2967 u50 50),Z6793,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u75 Z547 75),Z4552,Z7753,(R u75 Z547 75)⟩,⟨Z1480,Z5306,Z1480,Z1480⟩,⟨Z2218,(R Z6104 u74 74),Z2218,Z2218⟩,⟨Z3113,Z6947,Z3113,Z3113⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4818,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5455,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z6321 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,Z7142,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z158,Z3642,(R Z7421 u77 77),Z158⟩,⟨Z1133,Z5038,Z1133,Z1133⟩,⟨(R Z1923 u117 117),Z5773,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u118 Z2772 118),Z6600,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z336,Z3860,Z7570,Z336⟩,⟨(R u89 Z1337 89),Z5184,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2070 112),(R Z5962 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2997 u121 121),Z6822,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 Z600 75),Z4735,Z7816,(R u75 Z600 75)⟩,⟨(R u32 Z1523 32),Z5353,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6142,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z6992,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4860,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1723,Z5541,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z6354,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,(R (R Z7195 u74 74) u77 77),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z185,Z3703,(R Z7454 u77 77),Z185⟩,⟨Z1175,Z5075,Z1175,Z1175⟩,⟨(R u118 Z1958 118),Z5801,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2821 119),Z6718,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z359,Z3882,Z7616,Z359⟩,⟨(R u75 Z1394 75),Z5225,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6000,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3031,Z6881,Z3031,Z3031⟩⟩,⟨⟨Z693,Z4762,Z693,Z693⟩,⟨Z1570,Z5377,Z1570,Z1570⟩,⟨(R u112 Z2287 112),(R Z6195 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u118 Z3193 118),(R (R Z7038 u74 74) u77 77),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u52 Z993 52),Z4884,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1763,Z5583,Z1763,Z1763⟩,⟨(R u48 Z2462 48),Z6410,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3464,(R Z7219 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z7493,Z247⟩,⟨(R u32 Z1203 32),Z5106,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1992,Z5840,Z1992,Z1992⟩,⟨(R u119 Z2876 119),(R Z6754 u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4188,Z7664,(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1430 32),Z5274,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2176,Z6054,Z2176,Z2176⟩,⟨(R u52 Z3067 52),(R Z6909 u74 74),(R u52 Z3067 52),(R u52 Z3067 52)⟩⟩,⟨⟨(R u75 Z767 75),Z4792,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1603 96),Z5405,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,(R Z6293 u77 77),Z2335,Z2335⟩,⟨(R u119 Z3257 119),(R Z7075 u77 77),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R Z1041 u116 116),Z4919,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1818,Z5702,Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6456,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3517,(R Z7255 u74 74),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3615,(R Z7402 u77 77),(R Z87 u74 74)⟩,⟨Z1103,Z5007,Z1103,Z1103⟩,⟨Z1874,Z5749,Z1874,Z1874⟩,⟨(R u52 Z2645 52),Z6560,(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z297,Z3831,Z7539,Z297⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5153,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2039 48),Z5869,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2985,Z6799,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4596,Z7769,(R u75 (R Z559 u73 73) 75)⟩,⟨(R Z1489 u25 25),Z5313,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2227,Z6116,Z2227,Z2227⟩,⟨Z3118,Z6952,Z3118,Z3118⟩⟩,⟨⟨Z923,Z4824,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5483,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z6337 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z7155,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3649,(R Z7426 u77 77),(R (R Z163 u2 2) u3 3)⟩,⟨(R u118 Z1139 118),Z5053,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1929,Z5777,Z1929,Z1929⟩,⟨(R u118 Z2776 118),Z6624,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z345,Z3868,Z7588,Z345⟩,⟨Z1348,Z5192,Z1348,Z1348⟩,⟨(R u112 Z2076 112),Z5974,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,Z6840,Z3005,Z3005⟩⟩,⟨⟨Z621,Z4744,Z7832,Z621⟩,⟨(R u32 Z1533 32),Z5362,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z6164,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7000,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4865,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5551,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6366,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,(R Z7202 u74 74),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z189,Z3715,(R Z7461 u77 77),Z189⟩,⟨(R u119 Z1184 119),Z5082,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1963,Z5810,Z1963,Z1963⟩,⟨(R u119 Z2831 119),Z6724,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z378,Z3886,Z7632,Z378⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5242,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2144,Z6022,Z2144,Z2144⟩,⟨Z3035,Z6891,Z3035,Z3035⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4769,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u32 Z1575 32),Z5381,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2303,(R Z6201 u74 74),Z2303,Z2303⟩,⟨Z3224,(R Z7043 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u52 Z1005 52),Z4897,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5635,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2473 112),Z6415,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3489,(R Z7226 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z267,Z3765,Z7502,Z267⟩,⟨(R u32 Z1215 32),Z5113,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2006 119),Z5848,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u49 Z2901 49),(R Z6761 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u9 Z460 9),Z4236,Z7672,(R u9 Z460 9)⟩,⟨(R u96 Z1444 96),Z5287,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2185 u74 74),Z6068,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3099 u116 116),(R Z6916 u74 74),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z777,Z4797,Z777,Z777⟩,⟨(R u96 Z1607 96),Z5409,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2344 u77 77),(R Z6298 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7092,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1057,Z4929,Z1057,Z1057⟩,⟨(R u52 Z1828 52),Z5714,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2506 113),Z6464,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,(R Z7262 u74 74),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R Z7270 u74 74),(R u65 Z23 65)⟩,⟨Z1070,Z4939,Z1070,Z1070⟩,⟨Z1848,Z5727,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6482,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z277,Z3774,Z7510,Z277⟩,⟨(R u96 Z1232 96),Z5139,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2016,Z5853,Z2016,Z2016⟩,⟨Z2947,(R Z6783 u77 77),Z2947,Z2947⟩⟩,⟨⟨Z471,Z4344,Z7739,Z471⟩,⟨(R u96 Z1452 96),Z5293,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2197,Z6076,Z2197,Z2197⟩,⟨Z3105,(R Z6937 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4805,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1633 32),Z5415,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2352 48),(R Z6304 u77 77),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7098,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3620,(R Z7410 u77 77),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u118 Z1125 118),Z5014,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1899,Z5760,Z1899,Z1899⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z6573,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩⟩,⟨⟨Z309,Z3849,Z7550,Z309⟩,⟨Z1322,Z5167,Z1322,Z1322⟩,⟨(R u48 Z2048 48),(R Z5887 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2990,Z6809,Z2990,Z2990⟩⟩,⟨⟨Z565,Z4664,Z7794,Z565⟩,⟨(R u89 Z1505 89),Z5335,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u75 Z2233 75),Z6130,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3125,Z6961,Z3125,Z3125⟩⟩,⟨⟨(R Z930 u81 81),Z4851,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1657 96),Z5522,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z6344 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3359,Z7172,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z178,Z3668,(R Z7444 u77 77),Z178⟩,⟨Z1149,Z5063,Z1149,Z1149⟩,⟨(R Z1950 u54 54),Z5784,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6704,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z350,Z3875,Z7598,Z350⟩,⟨Z1378,Z5203,Z1378,Z1378⟩,⟨(R u9 Z2090 9),Z5989,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3015,Z6853,Z3015,Z3015⟩⟩,⟨⟨(R u9 Z630 9),Z4752,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1549 96),Z5370,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),(R Z6182 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3180 u54 54),Z7009,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z980,Z4876,Z980,Z980⟩,⟨Z1755,Z5570,Z1755,Z1755⟩,⟨(R u112 Z2433 112),Z6376,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,(R Z7208 u74 74),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3724,(R Z7473 u77 77),(R u65 Z221 65)⟩,⟨(R u119 Z1189 119),Z5091,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u118 Z1970 118),Z5827,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6738,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z386,Z4096,Z7650,Z386⟩,⟨(R u75 Z1406 75),Z5263,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2159,(R Z6034 u74 74),Z2159,Z2159⟩,⟨(R Z3048 u121 121),Z6900,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z724,Z4778,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5396,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2315,(R Z6208 u74 74),Z2315,Z2315⟩,⟨(R Z3236 u55 55),(R Z7051 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1027,Z4911,Z1027,Z1027⟩,⟨Z1801,Z5669,Z1801,Z1801⟩,⟨(R u112 Z2478 112),Z6424,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3498,(R Z7235 u74 74),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3575,(R Z7277 u74 74),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R Z1090 u81 81) u117 117),Z4952,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R Z1865 u116 116),Z5739,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2558 113),Z6492,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z287,Z3799,Z7524,Z287⟩,⟨(R u96 Z1241 96),Z5143,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2020 119),Z5862,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2959,(R Z6790 u77 77),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z544 75),Z4512,Z7747,(R u75 Z544 75)⟩,⟨Z1463,Z5303,Z1463,Z1463⟩,⟨(R Z2212 u11 11),Z6096,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3109,(R Z6944 u77 77),Z3109,Z3109⟩⟩,⟨⟨Z883,Z4815,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5422,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z6316 u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3322,Z7135,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3637,(R Z7415 u77 77),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1129,Z5030,Z1129,Z1129⟩,⟨(R Z1918 u117 117),Z5770,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u49 Z2699 49),Z6592,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3855,Z7566,(R (R Z323 u3 3) u5 5)⟩,⟨(R Z1329 u25 25),Z5177,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2064 112),Z5956,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2994 u121 121),Z6817,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z590 u11 11),Z4720,Z7801,(R Z590 u11 11)⟩,⟨Z1519,Z5342,Z1519,Z1519⟩,⟨Z2242,Z6138,Z2242,Z2242⟩,⟨Z3135,Z6969,Z3135,Z3135⟩⟩,⟨⟨(R Z934 u81 81),Z4857,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6348 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3385,(R (R Z7192 u74 74) u77 77),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z182,Z3677,(R Z7451 u77 77),Z182⟩,⟨Z1162,Z5072,Z1162,Z1162⟩,⟨Z1955,Z5788,Z1955,Z1955⟩,⟨(R u119 Z2818 119),(R Z6714 u74 74),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z354,Z3879,Z7605,Z354⟩,⟨(R u89 Z1388 89),Z5211,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2104 u33 33),Z5994,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z3023 u51 51),Z6866,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z676,Z4758,Z676,Z676⟩,⟨(R u96 Z1559 96),Z5374,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),(R Z6188 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u118 Z3189 118),Z7034,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z988 u81 81),Z4881,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1760,Z5578,Z1760,Z1760⟩,⟨(R u48 Z2456 48),Z6400,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3456,(R Z7215 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3758,Z7489,(R u65 Z233 65)⟩,⟨(R u119 Z1194 119),Z5101,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1984,Z5834,Z1984,Z1984⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6750 u74 74),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z403,Z4156,Z7658,Z403⟩,⟨(R u32 Z1420 32),Z5269,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z6046,Z2167,Z2167⟩,⟨(R u52 Z3054 52),(R Z6905 u74 74),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R Z747 u11 11),Z4789,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1600 96),Z5402,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,(R Z6228 u74 74),Z2329,Z2329⟩,⟨(R u119 Z3251 119),(R Z7070 u77 77),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z1038 u116 116),Z4916,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1814,Z5686,Z1814,Z1814⟩,⟨(R u112 Z2482 112),Z6444,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3505,(R Z7249 u74 74),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3595,(R Z7398 u77 77),(R u65 Z67 65)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨(R Z1869 u116 116),Z5746,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2615 113),Z6540,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z294,Z3827,Z7536,Z294⟩,⟨(R u96 Z1247 96),Z5149,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z5866,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2968 u50 50),Z6796,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u75 Z548 75),Z4560,Z7766,(R u75 Z548 75)⟩,⟨Z1481,Z5308,Z1481,Z1481⟩,⟨(R u75 Z2219 75),(R Z6110 u77 77),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3114,Z6949,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4819,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5459,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6322 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7143,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3644,(R Z7422 u77 77),Z159⟩,⟨(R u118 Z1134 118),Z5043,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R u118 Z2773 118),Z6604,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z340,Z3861,Z7571,Z340⟩,⟨(R u89 Z1338 89),Z5185,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2071 112),(R Z5964 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2999,Z6827,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z601 75),Z4737,Z7817,(R u75 Z601 75)⟩,⟨(R u32 Z1530 32),Z5359,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z6143,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6994,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4861,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5543,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6356,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3395,(R (R Z7199 u74 74) u77 77),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z186,Z3704,(R Z7458 u77 77),Z186⟩,⟨Z1177,Z5078,Z1177,Z1177⟩,⟨Z1959,Z5806,Z1959,Z1959⟩,⟨(R u119 Z2822 119),Z6721,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z374,Z3883,Z7617,Z374⟩,⟨(R u75 Z1396 75),Z5229,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6002,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3032,Z6882,Z3032,Z3032⟩⟩,⟨⟨Z694,Z4763,Z694,Z694⟩,⟨Z1572,Z5378,Z1572,Z1572⟩,⟨Z2292,(R Z6196 u74 74),Z2292,Z2292⟩,⟨(R u118 Z3202 118),(R Z7039 u74 74),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u52 Z996 52),Z4887,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u48 Z2465 48),Z6412,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3465,(R Z7220 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z261,Z3762,Z7494,Z261⟩,⟨(R u32 Z1206 32),Z5107,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1998 u55 55),Z5843,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u118 Z2882 118),(R Z6755 u74 74),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4216,Z7665,(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1431 32),Z5275,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2179,Z6062,Z2179,Z2179⟩,⟨Z3075,(R Z6910 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u75 Z768 75),Z4793,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1604 96),Z5406,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,(R Z6294 u77 77),Z2338,Z2338⟩,⟨Z3260,(R Z7079 u77 77),Z3260,Z3260⟩⟩,⟨⟨Z1042,Z4921,Z1042,Z1042⟩,⟨Z1820,Z5704,Z1820,Z1820⟩,⟨(R u112 Z2487 112),Z6458,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3519,(R Z7256 u74 74),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3616,(R Z7403 u77 77),(R u65 Z115 65)⟩,⟨(R Z1119 u54 54),Z5008,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5750,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u52 Z2646 52),Z6564,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z298,Z3842,Z7543,Z298⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5155,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),Z5870,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2986,Z6803,Z2986,Z2986⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4604,Z7775,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u89 Z1497 89),Z5318,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u75 Z2228 75),Z6118,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3119,Z6956,Z3119,Z3119⟩⟩,⟨⟨Z924,Z4825,Z924,Z924⟩,⟨(R u96 Z1653 96),Z5499,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z6338 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,Z7156,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3651,(R Z7427 u77 77),(R (R Z164 u2 2) u3 3)⟩,⟨(R u118 Z1140 118),Z5056,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1931,Z5778,Z1931,Z1931⟩,⟨(R u118 Z2777 118),Z6628,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z346,Z3869,Z7590,Z346⟩,⟨Z1351,Z5193,Z1351,Z1351⟩,⟨Z2079,Z5976,Z2079,Z2079⟩,⟨Z3006,Z6841,Z3006,Z3006⟩⟩,⟨⟨Z622,Z4745,Z7852,Z622⟩,⟨(R u32 Z1535 32),Z5363,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z6168,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,Z7002,Z3158,Z3158⟩⟩,⟨⟨Z967,Z4868,Z967,Z967⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5561,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2429 112),Z6368,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,(R Z7203 u74 74),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z190,Z3716,(R Z7465 u77 77),Z190⟩,⟨Z1185,Z5085,Z1185,Z1185⟩,⟨(R u118 Z1966 118),Z5813,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2832 119),Z6730,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z379,Z3996,Z7643,Z379⟩,⟨(R u89 Z1401 89),Z5248,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2145,Z6024,Z2145,Z2145⟩,⟨Z3044,Z6892,Z3044,Z3044⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4770,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u32 Z1576 32),Z5390,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2309,(R Z6202 u74 74),Z2309,Z2309⟩,⟨(R Z3232 u55 55),(R Z7044 u74 74),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z1010,Z4900,Z1010,Z1010⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5649,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6416,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3491,(R Z7228 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3767,Z7503,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5117,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨(R u49 Z2904 49),(R Z6763 u74 74),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z463 9),Z4248,Z7685,(R u9 Z463 9)⟩,⟨(R u96 Z1445 96),Z5288,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2186 u74 74),Z6070,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3100 u116 116),(R Z6932 u77 77),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4799,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z5410,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2345 u77 77),(R Z6300 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7093,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4931,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u52 Z1832 52),Z5715,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2509 113),Z6465,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3528,(R Z7263 u74 74),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R Z7271 u74 74),(R u65 Z24 65)⟩,⟨Z1071,Z4942,Z1071,Z1071⟩,⟨Z1853,Z5728,Z1853,Z1853⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6484,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z283,Z3793,Z7511,Z283⟩,⟨(R u96 Z1235 96),Z5140,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2017 119),Z5854,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2950,(R Z6784 u77 77),Z2950,Z2950⟩⟩,⟨⟨Z472,Z4396,Z7740,Z472⟩,⟨(R u96 Z1456 96),Z5298,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z6089,Z2203,Z2203⟩,⟨Z3106,(R Z6938 u77 77),Z3106,Z3106⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4806,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5416,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),(R Z6310 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7106,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7411 u77 77),(R u65 Z126 65)⟩,⟨Z1126,Z5016,Z1126,Z1126⟩,⟨Z1901,Z5764,Z1901,Z1901⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z6574,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩⟩,⟨⟨Z310,Z3850,Z7551,Z310⟩,⟨Z1323,Z5169,Z1323,Z1323⟩,⟨(R u48 Z2050 48),(R Z5895 u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2991,Z6810,Z2991,Z2991⟩⟩,⟨⟨Z579,Z4672,Z7795,Z579⟩,⟨Z1507,Z5336,Z1507,Z1507⟩,⟨(R u75 Z2234 75),Z6132,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3130,Z6962,Z3130,Z3130⟩⟩,⟨⟨(R Z931 u81 81),Z4852,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1658 96),Z5525,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6345 u77 77),Z2401,Z2401⟩,⟨Z3373,(R (R Z7188 u74 74) u77 77),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z179,Z3670,(R Z7445 u77 77),Z179⟩,⟨Z1154,Z5065,Z1154,Z1154⟩,⟨Z1951,Z5785,Z1951,Z1951⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6708,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z351,Z3876,Z7602,Z351⟩,⟨(R (R Z1381 u11 11) u25 25),Z5205,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u9 Z2093 9),Z5990,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3018,Z6854,Z3018,Z3018⟩⟩,⟨⟨(R u9 Z631 9),Z4753,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1556 96),Z5371,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),(R Z6184 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3181,Z7019,Z3181,Z3181⟩⟩,⟨⟨(R Z983 u81 81),Z4877,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1756,Z5571,Z1756,Z1756⟩,⟨(R u112 Z2434 112),Z6392,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,(R Z7212 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3733,(R Z7486 u77 77),(R u65 Z226 65)⟩,⟨(R u119 Z1190 119),Z5092,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z1972,Z5830,Z1972,Z1972⟩,⟨(R u119 (R Z2837 u117 117) 119),Z6739,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z391,Z4104,Z7651,Z391⟩,⟨(R u32 Z1414 32),Z5265,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,(R Z6036 u74 74),Z2162,Z2162⟩,⟨(R Z3049 u121 121),(R (R Z6902 u74 74) u77 77),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z738,Z4779,Z738,Z738⟩,⟨(R u32 Z1581 32),Z5398,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2318,(R Z6222 u74 74),Z2318,Z2318⟩,⟨(R u119 Z3248 119),(R Z7052 u74 74),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1029,Z4913,Z1029,Z1029⟩,⟨Z1810,Z5671,Z1810,Z1810⟩,⟨(R u112 Z2479 112),Z6438,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3500,(R Z7236 u74 74),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3578,(R Z7290 u74 74),(R u65 Z62 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z4960,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1866,Z5743,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6534,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z289,Z3800,Z7529,Z289⟩,⟨(R u96 Z1242 96),Z5146,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2022 119),Z5863,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2962,(R Z6791 u77 77),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z545 75),Z4528,Z7751,(R u75 Z545 75)⟩,⟨Z1466,Z5304,Z1466,Z1466⟩,⟨(R Z2214 u11 11),Z6098,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3111,(R Z6945 u77 77),Z3111,Z3111⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4816,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1646 96),Z5424,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),(R Z6318 u77 77),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,Z7136,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7416 u77 77),(R u65 Z130 65)⟩,⟨(R u118 Z1130 118),Z5032,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1920 u117 117),Z5771,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u49 Z2700 49),Z6596,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3857,Z7568,(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1330 u25 25),Z5182,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2065 112),Z5958,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2995 u121 121),Z6820,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z591,Z4732,Z7802,Z591⟩,⟨(R u32 Z1521 32),Z5345,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6140,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3141,Z6970,Z3141,Z3141⟩⟩,⟨⟨Z936,Z4858,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5539,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),Z6350,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3388,(R (R Z7193 u74 74) u77 77),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z183,Z3684,(R Z7452 u77 77),Z183⟩,⟨Z1165,Z5073,Z1165,Z1165⟩,⟨(R u118 Z1956 118),Z5791,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 Z2819 119),(R Z6716 u77 77),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z356,Z3880,Z7611,Z356⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5213,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2110,Z5996,Z2110,Z2110⟩,⟨(R Z3025 u51 51),Z6867,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z678,Z4760,Z678,Z678⟩,⟨(R u96 Z1560 96),Z5375,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),(R Z6193 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3190,Z7035,Z3190,Z3190⟩⟩,⟨⟨Z989,Z4882,Z989,Z989⟩,⟨Z1761,Z5580,Z1761,Z1761⟩,⟨(R u48 Z2457 48),Z6402,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3460,(R Z7217 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3759,Z7491,(R u65 Z239 65)⟩,⟨Z1195,Z5104,Z1195,Z1195⟩,⟨Z1988,Z5836,Z1988,Z1988⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6751 u74 74),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z404,Z4164,Z7659,Z404⟩,⟨(R u32 Z1425 32),Z5270,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z6048,Z2168,Z2168⟩,⟨(R u52 Z3060 52),(R Z6907 u74 74),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨Z748,Z4790,Z748,Z748⟩,⟨(R u96 Z1601 96),Z5403,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,(R Z6230 u74 74),Z2332,Z2332⟩,⟨(R u119 Z3252 119),(R Z7072 u77 77),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z1039 u116 116),Z4917,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1815,Z5690,Z1815,Z1815⟩,⟨(R u112 Z2483 112),Z6448,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3506,(R Z7250 u74 74),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7399 u77 77),(R u65 Z68 65)⟩,⟨Z1100,Z5002,Z1100,Z1100⟩,⟨(R Z1870 u116 116),Z5747,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2616 113),Z6542,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z295,Z3829,Z7537,Z295⟩,⟨Z1250,Z5150,Z1250,Z1250⟩,⟨(R u48 Z2035 48),Z5867,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2970 u50 50),Z6797,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 Z557 75),Z4576,Z7767,(R u75 Z557 75)⟩,⟨Z1482,Z5309,Z1482,Z1482⟩,⟨(R u75 Z2224 75),(R Z6112 u77 77),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3115,Z6950,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4820,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5464,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z6323 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,Z7144,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z160,Z3645,(R Z7424 u77 77),Z160⟩,⟨(R u118 Z1137 118),Z5049,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1925,Z5775,Z1925,Z1925⟩,⟨(R u118 Z2774 118),Z6618,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z341,Z3863,Z7576,Z341⟩,⟨(R u89 Z1340 89),Z5186,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2073 112),(R Z5970 u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3002,Z6828,Z3002,Z3002⟩⟩,⟨⟨(R Z617 u74 74),Z4741,Z7830,(R Z617 u74 74)⟩,⟨(R u32 Z1531 32),Z5360,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z6144,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3155 u117 117),Z6998,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4863,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5547,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2410 48),Z6362,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,(R (R Z7200 u74 74) u77 77),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z187,Z3710,(R Z7459 u77 77),Z187⟩,⟨(R u119 Z1178 119),Z5080,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u118 Z1960 118),Z5807,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2823 119),Z6722,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z375,Z3884,Z7630,Z375⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5230,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6018,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3033,Z6883,Z3033,Z3033⟩⟩,⟨⟨Z695,Z4767,Z695,Z695⟩,⟨(R u32 Z1573 32),Z5379,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,(R Z6198 u74 74),Z2295,Z2295⟩,⟨Z3207,(R Z7040 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u52 Z998 52),Z4888,(R u52 Z998 52),(R u52 Z998 52)⟩,⟨Z1770,Z5610,Z1770,Z1770⟩,⟨(R u48 Z2471 48),Z6413,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3467,(R Z7224 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z262,Z3763,Z7498,Z262⟩,⟨(R u32 Z1209 32),Z5108,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2002 u55 55),Z5844,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u49 Z2895 49),(R Z6756 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4220,Z7670,(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1432 32),Z5277,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z6064,Z2183,Z2183⟩,⟨Z3081,(R Z6914 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R u75 Z769 75),Z4794,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1605 96),Z5407,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,(R Z6295 u77 77),Z2342,Z2342⟩,⟨Z3264,(R Z7080 u77 77),Z3264,Z3264⟩⟩,⟨⟨Z1044,Z4923,Z1044,Z1044⟩,⟨(R u52 Z1821 52),Z5706,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u49 Z2499 49),Z6460,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3521,(R Z7257 u74 74),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3617,(R Z7404 u77 77),(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z1121 u54 54),Z5009,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5751,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u52 Z2647 52),Z6568,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z299,Z3843,Z7544,Z299⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5158,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z5871,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2987,Z6804,Z2987,Z2987⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4620,Z7779,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1499 89),Z5322,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2229,Z6120,Z2229,Z2229⟩,⟨Z3120,Z6957,Z3120,Z3120⟩⟩,⟨⟨Z925,Z4828,Z925,Z925⟩,⟨(R u96 Z1654 96),Z5505,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z6339 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3351,Z7157,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3661,(R Z7431 u77 77),(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 Z1141 118),Z5058,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1937,Z5779,Z1937,Z1937⟩,⟨(R u118 Z2779 118),Z6644,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z347,Z3870,Z7594,Z347⟩,⟨(R Z1359 u74 74),Z5194,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2083,Z5977,Z2083,Z2083⟩,⟨Z3009,Z6846,Z3009,Z3009⟩⟩,⟨⟨(R u9 Z624 9),Z4746,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1546 96),Z5366,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),(R (R Z6174 u74 74) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3164,Z7006,Z3164,Z3164⟩⟩,⟨⟨Z968,Z4869,Z968,Z968⟩,⟨Z1749,Z5562,Z1749,Z1749⟩,⟨(R u112 Z2430 112),Z6370,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,(R Z7205 u74 74),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z191,Z3719,(R Z7466 u77 77),Z191⟩,⟨Z1186,Z5086,Z1186,Z1186⟩,⟨(R u118 Z1967 118),Z5815,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 Z2833 119),(R Z6731 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z380,Z4012,Z7644,Z380⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5251,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2146,Z6026,Z2146,Z2146⟩,⟨Z3045,Z6894,Z3045,Z3045⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4774,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u32 Z1577 32),Z5393,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2312,(R Z6203 u74 74),Z2312,Z2312⟩,⟨(R Z3233 u55 55),(R Z7045 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z1016,Z4903,Z1016,Z1016⟩,⟨Z1796,Z5652,Z1796,Z1796⟩,⟨(R u112 Z2475 112),Z6418,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3493,(R Z7229 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3769,Z7504,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5136,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2009 119),Z5850,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2907 49),(R Z6779 u77 77),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u9 Z465 9),Z4276,Z7686,(R u9 Z465 9)⟩,⟨(R u96 Z1446 96),Z5289,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2187 u74 74),Z6073,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3101,(R Z6933 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4802,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1627 32),Z5411,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2346 u77 77),(R Z6301 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7094,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4932,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u52 Z1834 52),Z5716,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2513 113),Z6466,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R Z7264 u74 74),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38586 ok38586)
