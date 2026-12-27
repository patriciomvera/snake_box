import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s20300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098955284019249160) (lf 57349) (lf 57349)) (node (lf 12416622771) (lf 8781541985277836836906) (lf 12416622771) (lf 12416622771)) (lf 17114587343) (lf 3441021)) (node (node (lf 81000834017446539126980612) (lf 1098956383799328780) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12819325087) (lf 1144045712696787118) (lf 9372026940224896368670)) (node (node (lf 84023517546404981246148614) (lf 7748380186566983991310) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1053962173263995074) (lf 9298289549712696230074) (lf 725157614459142152)) (node (node (lf 1342104577746755594) (lf 909835981346619414) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 16443449557) (lf 3244331) (lf 909818394999078950))) (node (node (node (lf 4764803079) (lf 801715503818260488) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 1108019660161204266) (lf 135801968418983) (lf 135801968418983)) (lf 9445732885817342951584) (lf 9371729694952907980816)) (node (node (lf 43433863536651) (lf 7748380185467472363532) (lf 43433863536651) (lf 43433863536651)) (lf 1548449) (lf 16846315699) (lf 9371846805035894243374)) (node (node (lf 1810589) (lf 8781451897892126474254) (lf 1810589) (lf 1810589)) (lf 61028197556239) (lf 9445881518900173848766) (lf 891801246301208588)) (node (node (lf 12684992653) (lf 1126030756914511894) (lf 12684992653) (lf 12684992653)) (lf 1108004270019068102) (lf 3211591) (lf 1157536166317735978))) (node (node (node (lf 22541666230281) (lf 7305676339897124077576) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622837) (lf 9224443991430813040690) (lf 16711622837) (lf 16711622837)) (lf 1925291) (lf 7600842268271616311320)) (node (node (lf 97316511015053) (lf 9076599801972504543244) (lf 97316511015053) (lf 97316511015053)) (lf 630789) (lf 1684415537923153974) (lf 9371846809433940754486)) (node (node (lf 12148121769) (lf 9076743918260092289038) (lf 12148121769) (lf 12148121769)) (lf 8781650092566125297862) (lf 3350935) (lf 801729253887852558)) (node (node (lf 105015105872015) (lf 1098976176753754150) (lf 105015105872015) (lf 105015105872015)) (lf 67626072694859) (lf 3391835) (lf 1157562555134066738))) (node (node (node (lf 900803498022609030) (lf 9224281838754483224584) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16845856939) (lf 9224317903835385970762) (lf 16845856939) (lf 16845856939)) (lf 138554170245292) (lf 7527172387765978988572)) (node (node (lf 14228553880) (lf 1108019658147938316) (lf 14228553880) (lf 14228553880)) (lf 5436416071) (lf 16712130745) (lf 9371873840927309676616)) (node (node (lf 100066833784966) (lf 1125991174495322134) (lf 100066833784966) (lf 100066833784966)) (lf 1728595) (lf 3211543) (lf 93469293232150)) (node (node (lf 11879686289) (lf 9224317884044176670758) (lf 11879686289) (lf 11879686289)) (lf 8389369885) (lf 3211639) (lf 1157560358258262098)))) (node (node (node (node (lf 155655) (lf 6124958618387998687240) (lf 155655) (lf 155655)) (node (lf 16443187381) (lf 7748542331546732412970) (lf 16443187381) (lf 16443187381)) (lf 1827033) (lf 1144021519950659638)) (node (node (lf 112160656195725) (lf 765688905285681164) (lf 112160656195725) (lf 112160656195725)) (lf 17114325175) (lf 1974511) (lf 9372080988917983051816)) (node (node (lf 10330573028833030774792) (lf 9224119712466432475150) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 14027432139) (lf 16980549821) (lf 765700456466169864)) (node (node (lf 128654538801323) (lf 1126008766681628694) (lf 128654538801323) (lf 128654538801323)) (lf 65426781003847) (lf 3195187) (lf 1071947981584711718))) (node (node (node (lf 2617434119) (lf 1071931485487022088) (lf 2617434119) (lf 2617434119)) (node (lf 1107989974287311026) (lf 8781541989675883348018) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 16242262210) (lf 7527172381168909221904)) (node (node (lf 87420906365063) (lf 6567806579146423091212) (lf 87420906365063) (lf 87420906365063)) (lf 2105529) (lf 136905641074869) (lf 9150548926545760272430)) (node (node (lf 10551960982613844549646) (lf 7453376396575170412558) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 114912858300615) (lf 2105599) (lf 1071945231396356108)) (node (node (lf 25841409253391) (lf 6567806593440074252326) (lf 25841409253391) (lf 25841409253391)) (lf 8120901717) (lf 3342663) (lf 1157555957527330858))) (node (node (node (lf 79790579942186610048679940) (lf 1098971776693911560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1531963) (lf 1098989373040967750) (lf 1531963) (lf 1531963)) (lf 16846250187) (lf 8855256894083166552088)) (node (node (lf 7674638256168252850312) (lf 1098987170125365260) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1468216364308684806) (lf 136905775308983) (lf 8855364996966898057270)) (node (node (lf 1474732) (lf 9224443971639603740686) (lf 1474732) (lf 1474732)) (lf 7583965263) (lf 3547567) (lf 1157536164438687758)) (node (node (lf 7010555477762724118670) (lf 7748524314949199642662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 122610245066955) (lf 3514795) (lf 141303620354118))) (node (node (node (lf 2885787659) (lf 1099009160089813000) (lf 2885787659) (lf 2885787659)) (node (lf 8389107765) (lf 1126034060818202698) (lf 8389107765) (lf 8389107765)) (lf 62129856700463) (lf 7527055295275178770462)) (node (node (lf 47830433718291) (lf 801718802353143822) (lf 47830433718291) (lf 47830433718291)) (lf 13490512009) (lf 69827377979483) (lf 9371909873022863589454)) (node (node (lf 12416524455) (lf 945849385739436054) (lf 12416524455) (lf 12416524455)) (lf 133605092925651) (lf 3473689) (lf 111061479538710)) (node (node (lf 32439284441139) (lf 1108019659892768806) (lf 32439284441139) (lf 32439284441139)) (lf 14832853149) (lf 3309943) (lf 1157562559160598638)))) (node (node (node (node (lf 1589382) (lf 7453124191697502322696) (lf 1589382) (lf 1589382)) (node (lf 2007221) (lf 9224281857446180896810) (lf 2007221) (lf 2007221)) (lf 1810649) (lf 7526956208386795044880)) (node (node (lf 1171471) (lf 945832893064855564) (lf 1171471) (lf 1171471)) (lf 466993) (lf 16577896691) (lf 9150404811357684154414)) (node (node (lf 14631026844) (lf 7748398200965493506062) (lf 14631026844) (lf 14631026844)) (lf 13758980237) (lf 115457138711704186097745982) (lf 1107974028146950152)) (node (node (lf 26941055131661) (lf 1107996566926999574) (lf 26941055131661) (lf 26941055131661)) (lf 119311441748167) (lf 3326259) (lf 141303620091942))) (node (node (node (lf 11208302727) (lf 6272640657369000624136) (lf 11208302727) (lf 11208302727)) (node (lf 8120639541) (lf 1098989371698790450) (lf 8120639541) (lf 8120639541)) (lf 16644964552) (lf 9372080975723843518480)) (node (node (lf 927828394321764486) (lf 8781415867995595816972) (lf 927828394321764486) (lf 927828394321764486)) (lf 9445588753034933305504) (lf 1135041812513849524) (lf 9298239972726016966702)) (node (node (lf 270367) (lf 9076689875064563744782) (lf 270367) (lf 270367)) (lf 122609439695047) (lf 3162371) (lf 1107974028415385612)) (node (node (lf 131403519221931) (lf 8781415882289246978086) (lf 131403519221931) (lf 131403519221931)) (lf 16711885015) (lf 3260747) (lf 1157562554597195818))) (node (node (node (lf 92918464454791) (lf 1098976174740488200) (lf 92918464454791) (lf 92918464454791)) (node (lf 12685107371) (lf 1099009164250562630) (lf 12685107371) (lf 12685107371)) (lf 16980467885) (lf 9372080980121890029592)) (node (node (lf 5570453523) (lf 1098989369148653580) (lf 5570453523) (lf 5570453523)) (lf 113812943986823) (lf 1144050661371592886) (lf 9371909859828724056118)) (node (node (lf 1324083581899038726) (lf 765703198936973334) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 14027448521) (lf 3178765) (lf 134151224279054)) (node (node (lf 8781505959783715618958) (lf 7748542329347709157414) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 16846151899) (lf 3285391) (lf 1157555959674814538))) (node (node (node (lf 5033517067) (lf 639588114377064460) (lf 5033517067) (lf 5033517067)) (node (lf 12685058221) (lf 1126034061355073618) (lf 12685058221) (lf 12685058221)) (lf 132507192090831) (lf 9371729702649489375262)) (node (node (lf 30238247673863) (lf 1071934784021905422) (lf 30238247673863) (lf 30238247673863)) (lf 12175256455500821782538) (lf 1702429936633724986) (lf 9372062995410194464846)) (node (node (lf 12416524455) (lf 1125993373518610454) (lf 12416524455) (lf 12416524455)) (lf 1089990970819895490) (lf 3490079) (lf 17248976918)) (node (node (lf 102816619602099) (lf 7453286339975785627690) (lf 102816619602099) (lf 102816619602099)) (lf 6376087583) (lf 3473785) (lf 630578716099051528)))) (node (node (node (node (lf 1105927) (lf 9076437670186895654920) (lf 1105927) (lf 1105927)) (node (lf 65424633258023) (lf 9224317886243199926314) (lf 65424633258023) (lf 65424633258023)) (lf 2105561) (lf 7600770206279531741200)) (node (node (lf 25840603766799) (lf 6272640659568023879692) (lf 25840603766799) (lf 25840603766799)) (lf 1564849) (lf 16846348531) (lf 9297996778346138517550)) (node (node (lf 1286173) (lf 9224137726864941989902) (lf 1286173) (lf 1286173)) (lf 1695823) (lf 140204578693311) (lf 88520081457164)) (node (node (lf 12684992683) (lf 1108000964973576214) (lf 12684992683) (lf 12684992683)) (lf 135804116164807) (lf 3522881) (lf 801734202965245994))) (node (node (node (lf 13356032135) (lf 8781397851398063046664) (lf 13356032135) (lf 13356032135)) (node (lf 12416639145) (lf 9076743938051301589042) (lf 12416639145) (lf 12416639145)) (lf 136355549610152) (lf 7526983234382605828120)) (node (node (lf 1187857) (lf 7305712370893166362636) (lf 1187857) (lf 1187857)) (lf 630857) (lf 69827109511223) (lf 9372080992216517935150)) (node (node (lf 1319071) (lf 9076707889463073259534) (lf 1319071) (lf 1319071)) (lf 122609439694991) (lf 3260675) (lf 747686058359308302)) (node (node (lf 96218744414351) (lf 7305712385186817523750) (lf 96218744414351) (lf 96218744414351)) (lf 16711885001) (lf 3227987) (lf 1157555958064201778))) (node (node (node (lf 110512261111943) (lf 1098987169856929800) (lf 110512261111943) (lf 110512261111943)) (node (lf 138001528610987) (lf 9224480031222948347974) (lf 138001528610987) (lf 138001528610987)) (lf 16980222125) (lf 7600842270470639566876)) (node (node (lf 14295670941) (lf 1098993767195230220) (lf 14295670941) (lf 14295670941)) (lf 927851487757353094) (lf 13872528070710259286072) (lf 8043708259921224646714)) (node (node (lf 96218610196615) (lf 945847186716147734) (lf 96218610196615) (lf 96218610196615)) (lf 14027432081) (lf 3211535) (lf 1125988427059118094)) (node (node (lf 11879702697) (lf 9224281855247157641254) (lf 11879702697) (lf 11879702697)) (lf 16846119115) (lf 3441009) (lf 1157555960211685458))) (node (node (node (lf 42333143932939) (lf 7305550241306580729868) (lf 42333143932939) (lf 42333143932939)) (node (lf 4228341791) (lf 1126035163148402806) (lf 4228341791) (lf 4228341791)) (lf 1144046262788374734) (lf 7600977379558972555294)) (node (node (lf 47832446984211) (lf 6272640660667535507470) (lf 47832446984211) (lf 47832446984211)) (lf 120410416455883) (lf 138005018534075) (lf 9372063014101892137072)) (node (node (lf 1515689) (lf 1071954575231434774) (lf 1515689) (lf 1515689)) (lf 6241820755) (lf 3260711) (lf 1157518573862993958)) (node (node (lf 133053390684339) (lf 9076599818465178959914) (lf 133053390684339) (lf 133053390684339)) (lf 17114587355) (lf 3244411) (lf 7305541231908302716936))))) (node (node (node (node (node (lf 90117) (lf 9076428662987640897544) (lf 90117) (lf 90117)) (node (lf 1482931) (lf 1098987172138631210) (lf 1482931) (lf 1482931)) (lf 14966972575) (lf 3506557)) (node (node (lf 81000834017453136196747268) (lf 9076437672385918910476) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 17114325179) (lf 1974385) (lf 9372080983420424912926)) (node (node (lf 84023517546408279781031942) (lf 8781397854696597929998) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1053962173398212802) (lf 9372076526007534436538) (lf 1157503178686709768)) (node (node (lf 1342104577880973322) (lf 945864778902454294) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 16443482325) (lf 3260715) (lf 1157536166049300518))) (node (node (node (lf 1543626759) (lf 891787497707847688) (lf 1543626759) (lf 1543626759)) (node (lf 135802505322663) (lf 1126034058670719018) (lf 135802505322663) (lf 135802505322663)) (lf 1990891) (lf 7527091316375616405520)) (node (node (lf 43433863667727) (lf 1098969577939058700) (lf 43433863667727) (lf 43433863667727)) (lf 2105533) (lf 16309182643) (lf 8043708253324154880046)) (node (node (lf 14832345229) (lf 1098976175143141390) (lf 14832345229) (lf 14832345229)) (lf 52232104501263) (lf 2105473) (lf 909815644810723340)) (node (node (lf 1548461) (lf 135256305745942) (lf 1548461) (lf 1548461)) (lf 1108007568621101254) (lf 3227975) (lf 945849391041364010))) (node (node (node (lf 40133852274697) (lf 7453250292487068925960) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524441) (lf 1108019660698075186) (lf 12416524441) (lf 12416524441)) (lf 16846282987) (lf 9371729699350954491928)) (node (node (lf 114908697059469) (lf 9224173754562449391628) (lf 114908697059469) (lf 114908697059469)) (lf 696325) (lf 1684412239320891446) (lf 7896125297933001785398)) (node (node (lf 12081004712) (lf 9224317870850037137422) (lf 12081004712) (lf 12081004712)) (lf 8191291231262545068174) (lf 3416479) (lf 1157522970298957838)) (node (node (lf 131404458746023) (lf 9076599816266155704358) (lf 131404458746023) (lf 131404458746023)) (lf 12765696389844770185290) (lf 3490139) (lf 909835987185123398))) (node (node (node (lf 900812294115631238) (lf 1098993766926794760) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 9224227824150620029098) (lf 1099009164518998090) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1957999) (lf 9372026939125384740892)) (node (node (lf 14228553884) (lf 1126034056657453068) (lf 14228553884) (lf 14228553884)) (lf 4899528713) (lf 16712114393) (lf 9371927884122838220872)) (node (node (lf 100067236438150) (lf 801734195516096534) (lf 100067236438150) (lf 100067236438150)) (lf 1522263958689046546) (lf 3277079) (lf 97867339808790)) (node (node (lf 11879653521) (lf 1099009162103078950) (lf 11879653521) (lf 11879653521)) (lf 14832853205) (lf 3228023) (lf 1157562557281550418)))) (node (node (node (node (lf 155659) (lf 6272532570977943535624) (lf 155659) (lf 155659)) (node (lf 16443187381) (lf 8781559999676346351658) (lf 16443187381) (lf 16443187381)) (lf 1827025) (lf 963880284506996808)) (node (node (lf 112161729937549) (lf 801717702841516044) (lf 112161729937549) (lf 112161729937549)) (lf 12819226783) (lf 16175194321) (lf 7600878309163263246382)) (node (node (lf 14563877001) (lf 6567806580245934718990) (lf 14563877001) (lf 14563877001)) (lf 114912724082829) (lf 9445872513900345000124) (lf 801729253485199368)) (node (node (lf 128655344107691) (lf 945866977925742614) (lf 128655344107691) (lf 128655344107691)) (lf 47834326425623) (lf 3227955) (lf 1157555957258895398))) (node (node (node (lf 4764917767) (lf 134149545574408) (lf 4764917767) (lf 4764917767)) (node (lf 1107986675685277862) (lf 1098987172675502130) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 16712081609) (lf 7896125277042280857616)) (node (node (lf 113809185431687) (lf 7305676342096147333132) (lf 113809185431687) (lf 113809185431687)) (lf 1450145) (lf 1135043461982863572) (lf 9371909855430677545006)) (node (node (lf 12819095695) (lf 7748524301755060109326) (lf 12819095695) (lf 12819095695)) (lf 114912858300559) (lf 2105597) (lf 1157555955514064908)) (node (node (lf 61026049810471) (lf 7305676356389798494246) (lf 61026049810471) (lf 61026049810471)) (lf 8120901657) (lf 3162443) (lf 141303620124714))) (node (node (node (lf 79791760605864921497911300) (lf 7305712368694143107080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 67624193450027) (lf 8781596043866528170054) (lf 67624193450027) (lf 67624193450027)) (lf 16846250155) (lf 9371765728147973521432)) (node (node (lf 7674638256168252833928) (lf 9076689873965052117004) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1468220762355195910) (lf 1144050661371822294) (lf 9150512902146787754038)) (node (node (lf 1368103) (lf 1108019658282156046) (lf 1368103) (lf 1368103)) (lf 7583965257) (lf 3178761) (lf 945844441963970574)) (node (node (lf 8781505959783715651750) (lf 1098987171870195750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14967070931) (lf 3539297) (lf 1107994370789785670))) (node (node (node (lf 5033271307) (lf 1108019657879502856) (lf 5033271307) (lf 5033271307)) (node (lf 8389107741) (lf 9224480033421971603530) (lf 8389107741) (lf 8389107741)) (lf 69826438094895) (lf 7600842271570151194654)) (node (node (lf 17044108140551) (lf 891790796242731022) (lf 17044108140551) (lf 17044108140551)) (lf 972891882211819656) (lf 69827377979451) (lf 9298140911126400680014)) (node (node (lf 11342766217) (lf 1071950177184858134) (lf 11342766217) (lf 11342766217)) (lf 133605361361107) (lf 3490073) (lf 115459526115350)) (node (node (lf 1378131176279400466) (lf 1126034058402283558) (lf 1378131176279400466) (lf 1378131176279400466)) (lf 14832804045) (lf 3342711) (lf 141304023384186)))) (node (node (node (node (lf 872488965) (lf 7748272096877392019464) (lf 872488965) (lf 872488965)) (node (lf 1499191) (lf 8781596028473365381162) (lf 1499191) (lf 1499191)) (lf 2105565) (lf 7895891089861657165840)) (node (node (lf 17043571204107) (lf 134149814009868) (lf 17043571204107) (lf 17043571204107)) (lf 96718788214909369626001440) (lf 16846332147) (lf 9297978763947629002798)) (node (node (lf 119859250970780) (lf 8781415869095107444750) (lf 119859250970780) (lf 119859250970780)) (lf 14027432077) (lf 140204578889967) (lf 1157562552315494408)) (node (node (lf 11879686315) (lf 1126010965704917014) (lf 11879686315) (lf 11879686315)) (lf 135804250415315) (lf 3424565) (lf 1107976778603741222))) (node (node (node (lf 13355786375) (lf 6567788562548890320904) (lf 13355786375) (lf 13355786375)) (node (lf 8120639529) (lf 9224281861844227407922) (lf 8120639529) (lf 8120639529)) (lf 16644964520) (lf 6715317487938654404632)) (node (node (lf 927837190414786694) (lf 1098971776962347020) (lf 927837190414786694) (lf 927837190414786694)) (lf 1630403) (lf 1135043461982617780) (lf 9372026949020989390894)) (node (node (lf 270365) (lf 7748542316153569624078) (lf 270365) (lf 270365)) (lf 131405532717255) (lf 3195139) (lf 1157562552583929868)) (node (node (lf 97318524477583) (lf 1098971778707177510) (lf 97318524477583) (lf 97318524477583)) (lf 14564384921) (lf 3293515) (lf 891810593559330866))) (node (node (node (lf 110510650499207) (lf 9224173752363426136072) (lf 110510650499207) (lf 110510650499207)) (node (lf 138001394393259) (lf 9076870049835984470086) (lf 138001394393259) (lf 138001394393259)) (lf 15772262573) (lf 6715326497336932417564)) (node (node (lf 12147990681) (lf 9076707888363561631756) (lf 12147990681) (lf 12147990681)) (lf 118210990497927) (lf 1144050111280234678) (lf 9372026953419035902006)) (node (node (lf 1324087979945549830) (lf 801731996492808214) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 14027448465) (lf 3244301) (lf 141303619895310)) (node (node (lf 8781505959233624260750) (lf 8781559997477323096102) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 138003407855819) (lf 3309935) (lf 1107996569813041226))) (node (node (node (lf 1155085) (lf 6124958620587021942796) (lf 1155085) (lf 1155085)) (node (lf 16980091061) (lf 9224480037820018114642) (lf 16980091061) (lf 16980091061)) (lf 140203907735727) (lf 7527091324072197799966)) (node (node (lf 47832447000599) (lf 134149948227598) (lf 47832447000599) (lf 47832447000599)) (lf 1486230763086635018) (lf 140204713140467) (lf 9372081009808703979598)) (node (node (lf 11879653513) (lf 891810587452260374) (lf 11879653513) (lf 11879653513)) (lf 1089990970954113218) (lf 3162407) (lf 135250735710230)) (node (node (lf 133603213615283) (lf 7748434245155675324458) (lf 133603213615283) (lf 133603213615283)) (lf 8523603999) (lf 3506553) (lf 6124949611188743929864)))) (node (node (node (node (lf 1006706695) (lf 9224011622776840503304) (lf 1006706695) (lf 1006706695)) (node (lf 65424633258007) (lf 1099009162371514410) (lf 65424633258007) (lf 65424633258007)) (lf 1777825) (lf 7895918111459421437968)) (node (node (lf 43432789811215) (lf 6567788564747913576460) (lf 43432789811215) (lf 43432789811215)) (lf 1564833) (lf 16577880275) (lf 9371783754641110941742)) (node (node (lf 1279072875734892573) (lf 7305712371992677990414) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 61028331806735) (lf 140204310388927) (lf 747686058225090572)) (node (node (lf 11611234445) (lf 1126015363751493654) (lf 11611234445) (lf 11611234445)) (lf 9076798002144061571270) (lf 3178821) (lf 1157522972178006058))) (node (node (node (lf 891803995215036551) (lf 1098969577670623240) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 16711622839) (lf 9224317890641246437426) (lf 16711622839) (lf 16711622839)) (lf 1958123) (lf 7895918115857467949080)) (node (node (lf 9346855575561) (lf 7453286323483111211020) (lf 9346855575561) (lf 9346855575561)) (lf 696393) (lf 66528440148023) (lf 9371765743541136310324)) (node (node (lf 1319069) (lf 9224281842053018107918) (lf 1319069) (lf 1319069)) (lf 131405532717199) (lf 3293443) (lf 1157516373229092878)) (node (node (lf 131403384971431) (lf 7453286337776762372134) (lf 131403384971431) (lf 131403384971431)) (lf 14564270233) (lf 3277139) (lf 141303620190258))) (node (node (node (lf 110512261177481) (lf 9224263824355973709832) (lf 110512261177481) (lf 110512261177481)) (node (lf 16845889723) (lf 8781596046065551425610) (lf 16845889723) (lf 16845889723)) (lf 138554573144268) (lf 9371729701549977747484)) (node (node (lf 12080873624) (lf 9076743917160580661260) (lf 12080873624) (lf 12080873624)) (lf 963880284776317062) (lf 1693423836756377656) (lf 9298086856935755857978)) (node (node (lf 100617059360903) (lf 1071947978161569814) (lf 100617059360903) (lf 100617059360903)) (lf 16174948553) (lf 3244303) (lf 1157562552718147598)) (node (node (lf 11879702673) (lf 8781596026274342125606) (lf 11879702673) (lf 11879702673)) (lf 9224371956933029675210) (lf 3457393) (lf 134154512769106))) (node (node (node (lf 24740957921293) (lf 7453124193896525578252) (lf 24740957921293) (lf 24740957921293)) (lf 8523341855) (lf 1144046262788374702) (lf 7896125284738862252062)) (node (node (lf 30238650327047) (lf 6567788565847425204238) (lf 30238650327047) (lf 30238650327047)) (lf 129207314800843) (lf 9372081034555501134042) (lf 9372081028500401651824)) (node (node (lf 1384585) (lf 134152364376086) (lf 1384585) (lf 1384585)) (lf 14564368595) (lf 3309863) (lf 801732003941990438)) (node (node (lf 133053390700723) (lf 9224173771055123808298) (lf 133053390700723) (lf 133053390700723)) (lf 14967038159) (lf 3277179) (lf 7453115184498247565320))))) (node (node (node (node (node (lf 155653) (lf 9224002615577585745928) (lf 155653) (lf 155653)) (node (lf 16443154611) (lf 9076689890457726533674) (lf 16443154611) (lf 16443154611)) (lf 17114587295) (lf 3506559)) (node (node (lf 112711552868493) (lf 9224011624975863758860) (lf 112711552868493) (lf 112711552868493)) (lf 12819292335) (lf 13577380161132323012656) (lf 7896026211044618059816)) (node (node (lf 1253401) (lf 1098969578073276430) (lf 1253401) (lf 1253401)) (lf 1679437) (lf 1711438235534327868) (lf 88519813021704)) (node (node (lf 102816082665643) (lf 1071965570347876374) (lf 102816082665643) (lf 102816082665643)) (lf 1098999269854716114) (lf 3309867) (lf 945847192018108454))) (node (node (node (lf 2617368583) (lf 909801896485765128) (lf 2617368583) (lf 2617368583)) (node (lf 855785096552530086) (lf 7453376416366379712562) (lf 855785096552530086) (lf 855785096552530086)) (lf 1925315) (lf 7896026197850478526480)) (node (node (lf 81605370723237347941498886) (lf 9076545758776975998988) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1515697) (lf 9224480056519836713138) (lf 9298086850338686091310)) (node (node (lf 14832345229) (lf 9076599803072016171022) (lf 14832345229) (lf 14832345229)) (lf 61028197523471) (lf 1056895) (lf 945844441829752844)) (node (node (lf 1417357) (lf 137455329034262) (lf 1417357) (lf 1417357)) (lf 1108007568553951430) (lf 3260743) (lf 1157540564364312618))) (node (node (node (lf 40134926016521) (lf 7748398197666958622728) (lf 40134926016521) (lf 40134926016521)) (node (lf 16711622825) (lf 1126034059207589938) (lf 16711622825) (lf 16711622825)) (lf 16040943819) (lf 7527091320773662916632)) (node (node (lf 7674566190327676371080) (lf 7453376395475658784780) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1459212463857270788) (lf 1684415537855774774) (lf 9371864823832450269238)) (node (node (lf 1409192) (lf 1099009160492466190) (lf 1409192) (lf 1409192)) (lf 8781650092566125297806) (lf 3449251) (lf 891801246435426318)) (node (node (lf 131403384938639) (lf 9224173768856100552742) (lf 131403384938639) (lf 131403384938639)) (lf 14832853203) (lf 3318163) (lf 945864784204152902))) (node (node (node (lf 900812294652559497) (lf 9076743914961557405704) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094124085) (lf 9224444004624952574026) (lf 4094124085) (lf 4094124085)) (lf 69826572574799) (lf 7527046288075924013086)) (node (node (lf 17044108140563) (lf 747675606019391502) (lf 17044108140563) (lf 17044108140563)) (lf 14027399367) (lf 9445854497302812229816) (lf 9372026963314640552008)) (node (node (lf 1384489) (lf 891806189405683734) (lf 1384489) (lf 1384489)) (lf 1522266157712302098) (lf 3293463) (lf 141299189956630)) (node (node (lf 16174686353) (lf 9076870032243798425638) (lf 16174686353) (lf 16174686353)) (lf 14832853197) (lf 3252619) (lf 141303620681838)))) (node (node (node (node (lf 1161938600137375748) (lf 6567680476157833232392) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1548469) (lf 1098989371161919530) (lf 1548469) (lf 1548469)) (lf 2105567) (lf 1144046259834699888)) (node (node (lf 918828892453732493) (lf 891789696731103244) (lf 918828892453732493) (lf 918828892453732493)) (lf 17114325167) (lf 1974481) (lf 7896026214343152943150)) (node (node (lf 972878685320454280) (lf 7305676343195658960910) (lf 972878685320454280) (lf 972878685320454280)) (lf 14832738507) (lf 2089087) (lf 909815644542287880)) (node (node (lf 128655344124075) (lf 1071967769371164694) (lf 128655344124075) (lf 128655344124075)) (lf 65426781003799) (lf 3277107) (lf 134151558971425))) (node (node (node (lf 4765048839) (lf 1107960283042856968) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974287311014) (lf 7748542335944778924082) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16712081577) (lf 9371873810140984098832)) (node (node (lf 113810124955783) (lf 7453250294686092181516) (lf 113810124955783) (lf 113810124955783)) (lf 2105521) (lf 1135043461982863540) (lf 8855419035764380090414)) (node (node (lf 14966579343) (lf 8781541969884674048014) (lf 14966579343) (lf 14966579343)) (lf 131405666967751) (lf 2105593) (lf 134151224262668)) (node (node (lf 61026049810447) (lf 7453250308979743342630) (lf 61026049810447) (lf 61026049810447)) (lf 14564384981) (lf 3195211) (lf 1107978977626996778))) (node (node (node (lf 79791760605869319544422404) (lf 7453286321284087955464) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 67623924949035) (lf 1098993771087544390) (lf 67623924949035) (lf 67623924949035)) (lf 15772246187) (lf 7896134288639582126104)) (node (node (lf 3422740499) (lf 9224263826554996965388) (lf 3422740499) (lf 3422740499)) (lf 1468220762757849094) (lf 1144050661371822262) (lf 9371900852629469298742)) (node (node (lf 10846928735012546469894) (lf 1126034056791670798) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 7583965201) (lf 3211529) (lf 1071945231530573838)) (node (node (lf 8781442908838841073806) (lf 9076689888258703278118) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 138003676356811) (lf 3211631) (lf 945866983227408458))) (node (node (node (lf 2885804043) (lf 1126034056389017608) (lf 2885804043) (lf 2885804043)) (node (lf 12685107381) (lf 1099009165055869010) (lf 12685107381) (lf 12685107381)) (lf 1648379043718479918) (lf 7895990176750040891422)) (node (node (lf 30238650343447) (lf 909805195020648462) (lf 30238650343447) (lf 30238650343447)) (lf 1663051) (lf 68727731871803) (lf 9371927887421373104206)) (node (node (lf 1384615) (lf 134151827439638) (lf 1384615) (lf 1384615)) (lf 981902380739748034) (lf 3391773) (lf 141303216979990)) (node (node (lf 1378133375302656018) (lf 9224480013630762303526) (lf 1378133375302656018) (lf 1378133375302656018)) (lf 14832803997) (lf 3408249) (lf 1157562559697469558)))) (node (node (node (node (lf 73733) (lf 8781289765007005958152) (lf 73733) (lf 73733)) (node (lf 65424767508503) (lf 1098993769208496170) (lf 65424767508503) (lf 65424767508503)) (lf 1810593) (lf 7379400270195359711248)) (node (node (lf 25839664226315) (lf 1107962482066112524) (lf 25839664226315) (lf 25839664226315)) (lf 1564861) (lf 16443662547) (lf 9371765740242601426990)) (node (node (lf 14631256220) (lf 1098971777096564750) (lf 14631256220) (lf 14631256220)) (lf 14832738445) (lf 140204578889919) (lf 725157614727577612)) (node (node (lf 11611234445) (lf 1071972167417741334) (lf 11611234445) (lf 11611234445)) (lf 122609976631495) (lf 3506491) (lf 1157560355305472038))) (node (node (node (lf 11208351879) (lf 7453232278088559411208) (lf 11208351879) (lf 11208351879)) (node (lf 8120639513) (lf 8781596032871411892274) (lf 8120639513) (lf 8120639513)) (lf 16107765928) (lf 7526974227183351070744)) (node (node (lf 927837191354318991) (lf 9076563773175485513740) (lf 927837191354318991) (lf 927837191354318991)) (lf 1663171) (lf 2023543) (lf 9298276001523035996206)) (node (node (lf 270361) (lf 8781559984283183562766) (lf 270361) (lf 270361)) (lf 113813078204559) (lf 3219847) (lf 88520215674894)) (node (node (lf 131403519221927) (lf 9076563787469136674854) (lf 131403519221927) (lf 131403519221927)) (lf 14564368585) (lf 3342667) (lf 909824992068845618))) (node (node (node (lf 92919001325703) (lf 7453376393276635529224) (lf 92919001325703) (lf 92919001325703)) (node (lf 16845873339) (lf 1108019662040252486) (lf 16845873339) (lf 16845873339)) (lf 16980517037) (lf 7526983236581629083676)) (node (node (lf 14295474329) (lf 9224281840953506480140) (lf 14295474329) (lf 14295474329)) (lf 118211393151111) (lf 2039929) (lf 9372062982216054931510)) (node (node (lf 1324087980348203014) (lf 891803990382395414) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 14027432137) (lf 3293453) (lf 1107974028549603342)) (node (node (lf 7583703057) (lf 1098989370893484070) (lf 7583703057) (lf 7583703057)) (lf 14698569931) (lf 3342703) (lf 1157560357721391178))) (node (node (node (lf 15944059559947) (lf 6272532573176966791180) (lf 15944059559947) (lf 15944059559947)) (node (lf 16980091053) (lf 1108019664724607086) (lf 16980091053) (lf 16980091053)) (lf 140203773485263) (lf 7896026205547059920926)) (node (node (lf 30238650327059) (lf 1107963581577740302) (lf 30238650327059) (lf 30238650327059)) (lf 1486237360156401674) (lf 140204713140411) (lf 9372026971011221946454)) (node (node (lf 1450153) (lf 909824986230177814) (lf 1450153) (lf 1450153)) (lf 1744981) (lf 3211559) (lf 141303753916438)) (node (node (lf 102266796671155) (lf 8781451913285289263146) (lf 102266796671155) (lf 102266796671155)) (lf 14967070935) (lf 3187075) (lf 6272523563778688778248)))) (node (node (node (node (lf 1543577607) (lf 747672307484508168) (lf 1543577607) (lf 1543577607)) (node (lf 65424633159703) (lf 9076870034442821681194) (lf 65424633159703) (lf 65424633159703)) (lf 2105553) (lf 7600842263873569800208)) (node (node (lf 43433863553039) (lf 7305658327697637818380) (lf 43433863553039) (lf 43433863553039)) (lf 2105535) (lf 16577880243) (lf 7600959373956556062766)) (node (node (lf 10478164998020239958028) (lf 7453286324582622838798) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 61028197556295) (lf 9445881521099733975230) (lf 765700456734605324)) (node (node (lf 11879686285) (lf 134156391399446) (lf 11879686285) (lf 11879686285)) (lf 999917878962176198) (lf 3342661) (lf 891806195512819754))) (node (node (node (lf 1122313) (lf 9224119709167897591816) (lf 1122313) (lf 1122313)) (node (lf 12416622761) (lf 1099009162908385330) (lf 12416622761) (lf 12416622761)) (lf 2056427) (lf 7527046284777389129752)) (node (node (lf 82209907429036952849072136) (lf 7748434228663000907788) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 598021) (lf 69826975031351) (lf 9371783759039157452854)) (node (node (lf 1319065) (lf 8781596013080202592270) (lf 1319065) (lf 1319065)) (lf 131406606491847) (lf 3318163) (lf 765700456868823054)) (node (node (lf 131404458746027) (lf 7748434242956652068902) (lf 131404458746027) (lf 131404458746027)) (lf 16711884953) (lf 3293523) (lf 1107983375673507890))) (node (node (node (lf 110512261243017) (lf 7748542312855034740744) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550824107) (lf 1098993771355979850) (lf 12550824107) (lf 12550824107)) (lf 138554573144236) (lf 7896026204447548293148)) (node (node (lf 14228357272) (lf 9224317869750525509644) (lf 14228357272) (lf 14228357272)) (lf 963883583311200390) (lf 16712130805) (lf 9371873833230728282170)) (node (node (lf 100067236446375) (lf 134151558971414) (lf 100067236446375) (lf 100067236446375)) (lf 14027399313) (lf 3293455) (lf 91270269943830)) (node (node (lf 16174686383) (lf 1098993768940060710) (lf 16174686383) (lf 16174686383)) (lf 8389369941) (lf 3482023) (lf 141303620452434))) (node (node (node (lf 42333143965709) (lf 7748272099076415275020) (lf 42333143965709) (lf 42333143965709)) (lf 12819325111) (lf 1080995317913600174) (lf 7896134291938117009438)) (node (node (lf 47832447049751) (lf 7305658328797149446158) (lf 47832447049751) (lf 47832447049751)) (lf 981897982156300482) (lf 9372081034555501134010) (lf 9372081032898448162936)) (node (node (lf 1342104577880981547) (lf 1107983372787269654) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14832804051) (lf 3326247) (lf 1157522971909570598)) (node (node (lf 1482805) (lf 7453376411968333201450) (lf 1482805) (lf 1482805)) (lf 17114587351) (lf 3391869) (lf 7748263089678137262088))))) (node (node (node (node (node (lf 90119) (lf 639585915353808904) (lf 90119) (lf 90119)) (node (lf 1515701) (lf 9224263843047671382058) (lf 1515701) (lf 1515701)) (lf 106390194915959185433296928) (lf 927848737299611694)) (node (node (lf 94568470151309) (lf 747674506507763724) (lf 94568470151309) (lf 94568470151309)) (lf 12819292319) (lf 1657395039200477232) (lf 9371765736944066543656)) (node (node (lf 84628054252200188107210760) (lf 9076545759876487626766) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 5167996941) (lf 16980599029) (lf 747686057956655112)) (node (node (lf 1053944579064430763) (lf 134153706717206) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1761367) (lf 3326251) (lf 1157540564095877158))) (node (node (node (lf 4764852231) (lf 945830694041600008) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 7748524321546269409330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1990851) (lf 9371765723749927010320)) (node (node (lf 81605370723245044522893318) (lf 9224119711366920847372) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1515681) (lf 139104664576181) (lf 9371873826633658515502)) (node (node (lf 1302559) (lf 9224173755661961019406) (lf 1302559) (lf 1302559)) (lf 61029271330831) (lf 1056889) (lf 1157540562351046668)) (node (node (lf 1433647) (lf 1126035154961088534) (lf 1433647) (lf 1433647)) (lf 8120901719) (lf 3293511) (lf 1071950180607967274))) (node (node (node (lf 40134926082057) (lf 8781415865796572561416) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622809) (lf 8781560015069509140550) (lf 16711622809) (lf 16711622809)) (lf 16040943787) (lf 7896026202248525037592)) (node (node (lf 7674638256168252850316) (lf 8781541968785162420236) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1630279) (lf 140204444672243) (lf 7896134305132256542774)) (node (node (lf 1474728) (lf 9076870019049658892302) (lf 1474728) (lf 1474728)) (lf 8781650092566125265038) (lf 3514795) (lf 909815644944941070)) (node (node (lf 131404458745999) (lf 7453376409769309945894) (lf 131404458745999) (lf 131404458745999)) (lf 14832853195) (lf 3408225) (lf 1071965573770756166))) (node (node (node (lf 1006739467) (lf 9224317867551502254088) (lf 1006739467) (lf 1006739467)) (node (lf 4094124077) (lf 1108019662308687946) (lf 4094124077) (lf 4094124077)) (lf 69826572574767) (lf 6715398556030482104350)) (node (node (lf 30238247673875) (lf 765690004797308942) (lf 30238247673875) (lf 30238247673875)) (lf 14564270279) (lf 2056315) (lf 9150548944137946316878)) (node (node (lf 11879653543) (lf 909820588183601174) (lf 11879653543) (lf 11879653543)) (lf 1522266157846519826) (lf 3326231) (lf 108862456250390)) (node (node (lf 1466419) (lf 9224443984833743274022) (lf 1466419) (lf 1466419)) (lf 16980353243) (lf 3277175) (lf 1157560360137310318)))) (node (node (node (node (lf 1597575) (lf 7305550239107557474312) (lf 1597575) (lf 1597575)) (node (lf 16443220149) (lf 9076707904856236048426) (lf 16443220149) (lf 16443220149)) (lf 1826977) (lf 1144052856904466556)) (node (node (lf 112161730035853) (lf 909804095509020684) (lf 112161730035853) (lf 112161730035853)) (lf 17114325151) (lf 1974449) (lf 8043600166933097791534)) (node (node (lf 12483543196) (lf 7453250295785603809294) (lf 12483543196) (lf 12483543196)) (lf 121509793849485) (lf 69827243729007) (lf 141303619846152)) (node (node (lf 1417261) (lf 134153975185430) (lf 1417261) (lf 1417261)) (lf 65426780905495) (lf 3309875) (lf 134151559716902))) (node (node (node (lf 9597689991) (lf 1125974681820774408) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974220161190) (lf 8781560004074392862770) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16711753897) (lf 9372026932528314974224)) (node (node (lf 783713206245908614) (lf 7748398199865981878284) (lf 783713206245908614) (lf 783713206245908614)) (lf 2105505) (lf 1117027414004367540) (lf 9371927869829187059758)) (node (node (lf 999903581619609742) (lf 1098987170259582990) (lf 999903581619609742) (lf 999903581619609742)) (lf 131405666967695) (lf 2105585) (lf 141303619878924)) (node (node (lf 61026049777679) (lf 7748398214159633039398) (lf 61026049777679) (lf 61026049777679)) (lf 14564384969) (lf 3244363) (lf 1157560355573907498))) (node (node (node (lf 84122371432583) (lf 7748434226463977652232) (lf 84122371432583) (lf 84122371432583)) (node (lf 11585104751533025091626) (lf 9224317901636362715206) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 16175161517) (lf 9372026936926361485336)) (node (node (lf 5570224147) (lf 7748542315054057996300) (lf 5570224147) (lf 5570224147)) (lf 118211393167559) (lf 1117028513516011702) (lf 8855401025763917086774)) (node (node (lf 1324087980348211239) (lf 9224480000436622770190) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 14027448525) (lf 3326217) (lf 1157555955648282638)) (node (node (lf 8781505959783715651726) (lf 9224263840848648126502) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 14967070923) (lf 3244399) (lf 1071967772794011722))) (node (node (node (lf 5033287691) (lf 9224479997138087886856) (lf 5033287691) (lf 5033287691)) (node (lf 12685107373) (lf 1108019662845558866) (lf 12685107373) (lf 12685107373)) (lf 1648386740299874350) (lf 8855220868584682405918)) (node (node (lf 47830836387863) (lf 945833992576483342) (lf 47830836387863) (lf 47830836387863)) (lf 1486237360290627659) (lf 69827243499579) (lf 9372026966613175435342)) (node (node (lf 11879653543) (lf 1107978974740693014) (lf 11879653543) (lf 11879653543)) (lf 1089988771796639938) (lf 3490077) (lf 16375881750)) (node (node (lf 1378133375436873746) (lf 7305712387385840779306) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 16980353229) (lf 3424633) (lf 5239505895649074839560)))) (node (node (node (node (lf 106501) (lf 1098956383530893320) (lf 106501) (lf 106501)) (node (lf 30239992635415) (lf 9076743933653255077930) (lf 30239992635415) (lf 30239992635415)) (lf 1777873) (lf 7526983229984559317008)) (node (node (lf 43431850270731) (lf 1125976880844029964) (lf 43431850270731) (lf 43431850270731)) (lf 1564857) (lf 16443662515) (lf 8855274920576303972398)) (node (node (lf 14631256222) (lf 9076563774274997141518) (lf 14631256222) (lf 14631256222)) (lf 990906280989769868) (lf 140204578824383) (lf 1157503178955145228)) (node (node (lf 1417387) (lf 134154512121878) (lf 1417387) (lf 1417387)) (lf 135804653068499) (lf 3350935) (lf 1157562554328760358))) (node (node (node (lf 13355835527) (lf 7748380183268449107976) (lf 13355835527) (lf 13355835527)) (node (lf 12416639157) (lf 1098993769745367090) (lf 12416639157) (lf 12416639157)) (lf 16644636840) (lf 7895909108658213191704)) (node (node (lf 927837191354310790) (lf 9224137725765430362124) (lf 927837191354310790) (lf 927837191354310790)) (lf 1728707) (lf 69827109511255) (lf 9372062977818008420398)) (node (node (lf 270353) (lf 1098989369282871310) (lf 270353) (lf 270353)) (lf 131406606491851) (lf 3227907) (lf 141296773808142)) (node (node (lf 131403519221903) (lf 9224137740059081523238) (lf 131403519221903) (lf 131403519221903)) (lf 14564368537) (lf 3195219) (lf 945853789087875122))) (node (node (node (lf 110511187370119) (lf 7748524298456525225992) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819325099) (lf 1126034060549767238) (lf 12819325099) (lf 12819325099)) (lf 16174915757) (lf 7895918118056491204636)) (node (node (lf 14295670937) (lf 8781596011980690964492) (lf 14295670937) (lf 14295670937)) (lf 963883583378350274) (lf 13872528070710259286072) (lf 9372080996614564446262)) (node (node (lf 100617059377319) (lf 909818389160312854) (lf 100617059377319) (lf 100617059377319)) (lf 16174948557) (lf 3326221) (lf 1157560353694859278)) (node (node (lf 11879702701) (lf 9076707902657212792870) (lf 11879702701) (lf 11879702701)) (lf 16846119123) (lf 3408241) (lf 1126010968322555978))) (node (node (node (lf 42332338626571) (lf 6567680478356856487948) (lf 42332338626571) (lf 42332338626571)) (node (lf 16980091037) (lf 9224480053213180903534) (lf 16980091037) (lf 16980091037)) (lf 131407411798191) (lf 8855256897381701435422)) (node (node (lf 47830836371475) (lf 1125977980355657742) (lf 47830836371475) (lf 47830836371475)) (lf 1486237360290619402) (lf 140204578857179) (lf 9372081014206750490710)) (node (node (lf 12416524425) (lf 945853783786012694) (lf 12416524425) (lf 12416524425)) (lf 5973385299) (lf 3227943) (lf 765703206922960934)) (node (node (lf 133053122248883) (lf 1098976177022189610) (lf 133053122248883) (lf 133053122248883)) (lf 14967070927) (lf 3219847) (lf 6567671468958578475016)))) (node (node (node (node (lf 2617319431) (lf 765686706262425608) (lf 2617319431) (lf 2617319431)) (node (lf 105015642841255) (lf 9224443987032766529578) (lf 105015642841255) (lf 105015642841255)) (lf 1712289) (lf 8855220860888101011472)) (node (node (lf 25840603750411) (lf 7453232280287582666764) (lf 25840603750411) (lf 25840603750411)) (lf 1548473) (lf 16846315731) (lf 8855337970971087274030)) (node (node (lf 1286285) (lf 7748434229762512535566) (lf 1286285) (lf 1286285)) (lf 43435743043599) (lf 9445881521099197104318) (lf 801729253753634828)) (node (node (lf 1450157) (lf 1108016358136594454) (lf 1450157) (lf 1450157)) (lf 1108007568621101266) (lf 3162439) (lf 909820594022334506))) (node (node (node (lf 13745036271621) (lf 6567806576947399835656) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416622745) (lf 9076870038840868192306) (lf 12416622745) (lf 12416622745)) (lf 1925323) (lf 7527055291976643887128)) (node (node (lf 79724190736521) (lf 1098976175008923660) (lf 79724190736521) (lf 79724190736521)) (lf 696397) (lf 1684415537923154006) (lf 7896107283534492270646)) (node (node (lf 1319057) (lf 1098993767329447950) (lf 1319057) (lf 1319057)) (lf 131405532684431) (lf 3326211) (lf 1157518572252381198)) (node (node (lf 131403384971407) (lf 8781451911086266007590) (lf 131403384971407) (lf 131403384971407)) (lf 1794139) (lf 3342675) (lf 1157560356110778418))) (node (node (node (lf 756688309946753158) (lf 1098989368880218120) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16845856947) (lf 9076743951245441122378) (lf 16845856947) (lf 16845856947)) (lf 131957100478636) (lf 9371765730346996776988)) (node (node (lf 116560313417880) (lf 1099009160358248460) (lf 116560313417880) (lf 116560313417880)) (lf 1646665) (lf 16712130777) (lf 8855365006862502707272)) (node (node (lf 95668787273862) (lf 1107976775717404694) (lf 95668787273862) (lf 95668787273862)) (lf 16174948497) (lf 3490065) (lf 141298384551958)) (node (node (lf 11879686313) (lf 9076743931454231822374) (lf 11879686313) (lf 11879686313)) (lf 8389369933) (lf 3506545) (lf 1108000967859552338))) (node (node (node (lf 81000833945388945089052676) (lf 8781289767206029213708) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 12819325103) (lf 1144046262788145326) (lf 9371873817837565493278)) (node (node (lf 84023517438318590189256710) (lf 7453232281387094294542) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1053955576194228418) (lf 9372081034554964132026) (lf 725156514947497992)) (node (node (lf 1342097980676988938) (lf 1125997771565187094) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 16443416787) (lf 3195179) (lf 891803996489564198)) (node (node (lf 169328817668149) (lf 7748524317148222898218) (lf 169328817668149) (lf 169328817668149)) (lf 14967038111) (lf 3416479) (lf 8781280757807751200776))))))
set_option maxRecDepth 524288 in
private def p20300 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4261598428818f14bc294860d0266031c069c0330021031e294852f0c1a0044294852d0a5e1be408d8663018e034c3278135026600f429183ab021212d420c840d05520a74018822d0746189a063c133023a0abc294852f083a1034156829d046a00bc0188033018e1d4c1d384d7025e18bc340809b01321bbc35981c9068609741ea8116846b14a429785f283ff10f427f4133823a07fc099872e83ff14a4297811b0cc6183406983dd002214a4297864f083a0ab4157811d019610e431741338a5214bc20e82ad055e0474065862f0e1e02ec3a985290a5e04cc3068235002104ce294852f083a0ab4157811d019618bc0ff860d0e1e1cbc05d8753152a0f7208dc52b0a5214bc37d826b07c204cc08d856f0a8e180c29585290a5e1412325c41d08260c5a282c6fb04d60f8429185048c4f1bd425d805c8bdb1104559456d887611e22a1c43b08f5136e2978529055a0a740ac81c903a2111c23c44398a5e14a4296840d055e0a7401b812f0d02150c21886f5161a03bc377809b0e6d0476294852f0a561bec08e83e10c4d08d620c8037005e2c6c300411d8a5214b429786f90872193c11a83ab0a46136c294852f0872193c09a80730a561bec08e85ec8a8714bc294841d055e0ab416a803305a61bbc06486e50c5e010c04d8702823b150c2b6811d0c4f047c33145f38c1a00422b5c1ad0f1510e615682a905460a74582852f0a52183429684390021135e3e487710a5e14a420c840d0fba0e741c586f4821308d426b81090be617242b545fd806a004208ec26b02390e9e3dd879105520a743b88225074d10e602b8055087117be26285890bc317dc2f045d98a5a14a426645d785520a7411240d58af22a8c0f540d38a5a14ac06a80d30965164e296852b0a521bf425d86f683ff08440ff4545855a0aa4151829d00622c12243c7bf154a1e521eec52f0a5a107420c83a985d610c21d3c21700b90d2e1088148852314bc296816d086509a61138231843201720ffc52f0a5a14ac256842308b5035e028801080bb14a429686d50a561064209840d0b2601741d383a907561b44366864b070a035c2568491073d0176294852d0daa14bc369852b0dae148c20e82af055a07fc32f813307c209ac5948505052208cc11a85fd0c061a1c32585430a8e175c2b78487023a0d2c1a680730d82189c02e80ca83ff14bc29581ff08b61174294852d0daa1b4c291823109b617b42f785f30a8615142a385fd0bb215ac134864b026a042401e86bd0c4e07541a6848684d314ac29486d70a46035406986cd0d760f741348504846308d4118864b01a61aea594c26b07c2136c28285ed0bfe17f235ec41d055e0ab435e46c58a5e14b421946bd810a032a304c4a308511806296852f0861164e0ff85290c120a8c14e83df0852128c24f86bd03fe2aca1efc495085107fe294852d0daa14ac36b852316521aec0a482690462114c0ff86c50b260f7c2a286010a092ca6595843d088214a4151829d16512cae2118b1e9653080c35ec2630d7a2c9e3f587ab049a1eea590c06f05e52a6624b8a98955f03445574ac3964214bc295843b08b517d61b385bb801a16ec2e885388ae7012c2b9854b8bea152a2bec57d15860b2a592c21715512c8e1e08364964314bc295845b08461f9458fc52d0a5608442564b1d8a52100421042dd85660b7258dc35505d52c66249842896230d445884b178b420b2a58ac40d081e0ac2589c3eb062d2c4658682ea961f1344266842709360044169839c961b0acc1688010961712740fc45cb849a07ba2a4c5490b952c262048342960f0b4401d45618bee1582230c43d08c12c1609e8af108320ac2581c49908512c0621e84288f371e6c3cc82b095ff1ddc3bc82b095fb081c57dc169028d2aee55d856095f317442c14af7876e2bc257ac20301b52a5e1798a9703012bce09e83bb02192bc609e810c8ab315642fb85ac8a8315040a84575957615d2577c5af0b712bb62ad85a295d72af41b34ae9888e10a22adc5e50ab52b9e15a844d060514d62d085350b5a0bca572c44308512b8e28984d285af0acc16b4ae18b7217e62f285f895bf06540434add893a10a256dca9715352b660bf8ad7953a15fa56ac5790ac717442b14ad3835606bc39f4ad1883a0abc1568085018d169e2e285a6959f0bdc54b81828a8315f41b385410b7d2b3603681a903052b2e01780b08b0f15042c34ac98b0a14f6006853b8a7a14ea547ca8f05912b1e2a0857c958b15f41668ac38a8216a2554caa902a92b060b28152957f0d9c1668abd8b422aee2fb85b68b5f17942d74ab9843207ba55bc4a108512ace297852b15651b2623584670d9116f62e285bc956b17442dd4ab3832e1172558c02d02a52abe1b381ef155b16f42e2858e955700940d78154955315d429a858903dd2a9e2c485f7005215d40a94aa5842e1dd22a8c5f50aa12a8e2e8858c95430bd454fc00d0b5e179429b405380a6032254eca8102a11ade25e86b6953701c417a46f189761bc253ec07114f92a66296852b040a12b254bc5850b6717142d94a95806e0042549c2f715230b34547ca870b59166e2fa859a951b14b4294839909952a2e0178010951316140c14a878bee16822c0c5e50b012a160aa8a838afe2a062fb857494ff0c741664a7d863a0bda53dc02d02a91e1e3ec81ab0f0d) (ReplayFast.packedGroup 6 0x3442a44a918a862a422a3c54314fe084c3c885471523125c3f2464b8a5614bc211845d034a0bb4297852b0846192c22d46a1835a06ac39d469f887e0c4417f42358a5e14a411a80c70d3e11943504a8d80d205fa53fc52f0a5a107420c843108661f760bd82ea8f9301a412685488a8714bc29485428f7712842cb47918072058a3bec49f07ae0dc23bcc4db05911dd616f843483b702dc05881db01951dc605c80808ecb0c74179475b80122a123a1c145028e063c0fe822e8e5f020c2ab85b48de30344378472795920602392c3d700b1165e10181f88b2b165c2ca470f87ae1b6a37ec21b019a07ba343c18f0d0d1bee15b80108df308440a346f784e2075c15846f58e4e1c9415846f3959205fa378c21903d51bbe0fe81468ddb173c2bc46eb85c62032374c02902a51b36067838d043a1b32373c16d02bd1b9610281f68dc305e4104c209028d1b7e08c80828d831b042da46dd95460ea22c6c23b09c908be0c0858d03d908ae117829704551b6e24f83728db30304043462d8c5a0d9a36bc039023914d618e853514fd1b5601082ca8247044409d812308411b4e2ae85848da3034436845bb8b760d8a368c0cf12e51b3601481028d97087401481548d83161c0bf46bd835a05fa35dc21d02a91ae606789528d6f047c08746b3877e0bda355c1a9004a0552354ca8502fd1a7621a8431048a1a461d884e48d1b09240874689835205fa343c16502891a0e013831f15220bca340c53d0b1e07aa33fc5b505e5198e12a86628ceb082457d466f86b20322331c25b0561197e1de80e08ca308340a4464f82ce057a318c02b059518be1c3831905b918b65778a9a8c4f007429e461f838a057a2ffc1a702fd17de00d80bb002614dc2a680808bcb07f40c781488bbb110c2e4c2b31631171e2ef82ca89b31364299446b804e11aa2e2c11f0229170e28684be88d70c7c166434988d60d222e0c02b0bb9015612180548a23149428845978b92170a2b8c5c90ae114fe2cb853e8b23165c2c845678b2e159a2abc5970aad153e2cb854e8acb17142b245558b8a15522a9c5ff0b8115362f285528a6317dc2a644078b8e101a006c531001914fe29f800c8a6714cc0064129826204a22ccc3551625032e09f80ca818b04fc06240c9827e032217fc2b505fd04be09c812e86df0adc1b7436d856e0db216dc2b305b50b6615982d886e30adc1b84373856e0dca181c2b506050bf615a82fc86030ad418045218a521482272c52d09c9147e294851e8a3b14a428e450b8a56142a0eac13f03a915260f7858d03010a4e14984070a921662307c1ef0306163657c858c817f02fc045460d86ea0efc1b241d387120f040e9800700120bdc301caef06cd074e1c483c103a6002c55f41d387120f0454941cd839a0a640e9460189360adc21444b7896e031c0f240f3805a03ca2fdc0d106c517ce0dc8035016d135e22584d68be30adc26bc49f085112de25b852d0a52135a29cc4410336062a1d4c53900190e9e1d380530a5614a41d445e7817602922efca870b1115762e2855c8bbb0e3c16645db8cea026c31244bd8cfe026431644b78a5a14a425b86f100b912de25b84bd0d9512163ea87ed090a1eba29bc537001917461ea83028b9f17442f345cd8ba217ea2d0c621013619c226bc4d70dd115ae2b581a9035e1ea22b5c56b0ef1164e543857e8adf189404c8674846308c43ad42358a5e14a411a45698bca173a2afca9f05ed151e3c587b9042e1db22a2c1550a77003429d857a875700b41d545238a1e17942e7846e8a0b069c55444d78d8e12e4373448789ae1d7c243821b0ef913fe2788ae106cd08c614e82a9044e1d3c39d87570e86143c11844ed859a136e00685a10bee14ca26cc5f7162d135e2438219043a1d9225dc219155109a63d782ad053a0aa41518aff04d21e6a242c0710a5614a435386a509d611a62748ace8873143c23743e1871e086c36341e58a5a14a40f283e1097212dc34643e18a5214b40f2805d09761aaa1eec5f70b990eae562815480a713bc276805287530e9c37684eb0dd50e9e29585290db21b7427486da86bf01c454b434d8a52014c35784ed0d350d26232861f013619ba157cadb0301031e2358469018d09ae10180e2846b1a7437084670dbd08ce23682f30b66174a0f2c6910d6e1aa2086ca8302f9015602a810c83ab0d7c0f280c8826f0d541f2842082670ebc1fd83510841041e21d848080b3125415b837f06e1014e029852f0a5a107420c8059005e00dc1d440f38afa054a029c05300b102f624d8a8c80b314ac294860f0021014e30080bd05a203cc05e823508c60b4406385290a56014c318834d03aa04dc29686fd0a460abc20c840d053a00f402c8057025e1a24328868304660eac24285db0bba17c42b484d9020e12d409940f3883a106417540bd8a5614a437980bd01e6014c318852f055e106420682a9053a043409786510d06026c381874f008211fc26d8688817b03cc06383490a5214ac029863103aa04dc29182af081a0a7401e812f0d06026c24280bd0bbe17242af4053855e1074156805281e714ac29480c70a5a106420682ad053a118c23486b903a215140ad80390ca21b5c58780f2846b107420682d1068d04ce07783a30ded03ce1d1852b0a52164c07986f6823b0acc008411b892210a2079c0f30ee9)) (q (ReplayFast.packedGroup 6 0x1a860b684368d1f00d4347469b8e0a1a6609f813d00621a6212ec13902760974087469982d6017a34bc13f02721a3a349c13b027a2bd2347c1b9015d19de1a583848cc701b429f463b8cc61d04033863a8cc7002c003813f027204ec33b80af016a00dc18c876315be1ecc38f806b0f6a04441df83d50cc61eda345c185021d19de0c28671827204ec087466387162afa326c263021d18ee0cd871e813704fc09c813d0c9a184c04d863a8caf117422f82730ca70fbc285464b804200b441a4649875a190e1fd84208c6f0f4c18045ed894207da2c6c217019a14ec0a944c9899216322f1c4431631176622784288baf062413f818a8b9b12242d0828d08f11686244847c8adf0f941f583708ad7023c04481e10191151e1be854381c6037411f8af08a5f122422f405380a61bda091c053024514b60298662826f014c09b413380a604ca210c05308410ac602982b08a5702b40884529804e0b22288c3bf06320c0a275c68702f913a613d8510897b195c07686368973194c0778632896f0f5c0884487889609840c54485842e00a45544469871e0874079446788960792232c24d0c1d107601c81608833047c047441380da0292206c11f01c50e9e01786fa869300c4008433f87aa0c02167c6d3014d0ab618f8027151e2c82154c19502890a8e10c83aa852305ac0a240538a5e14b420e8419086610c43ee85ed0522014a14ec071159d07c603881f084d3098429c423582ca1bba0fdc43b085107c636082f280a7014c2978529055a0a740e581c908760cfc23c414f887e0ad4214411d887e0cd4063c3d90605014e029843f029e042453f40bd835e00940a84053829e29fc159805300bb1104214405b8882066c0c4405380a629fc159814f085210f458f87ea80a729fc36b805b0a86014c2b5874f0e5629fa029c54300b61f443d48071029e29fc02e87e7017a014c0c1857f15021db414886cb0f1502f62a1805b14fe053c3d4805d017a2b0c18285290fa201c42738413081a0aa414e86af05ea0f6c2d885cd09e2092412687b903f60b3c11640bd8a86016c3d485430fa201c40a78a7f00ba047405e85430fce14b429582a9053a031a08ec7e70a5a14ac154829d09d2031e35a84b90d260a4411640bd89d62b0c0c183050b0a16cc17a405d8fa214b429480bd09961f643b68387019e0f0431683051585016e2738a7f0a8614bc295841d0826103414e805b0a1e047401b8039068a0e9c09786a100ba11941a486b10eae13a405e83db0d590176273852b0826103424286a5017a13a41ed86a280b709a40a78a7f0a860a8c11a805b006e1bea02dc0bd053a092420e840d068a04bc02d81f10f2201741d380c70e761d5c10e8736874f0acc20e82ad01a6032202dc40d053a04bc20e82ad055207dc109822d0072057c16c82dd070e0e9c063805b0191031e29480c70b421a9a063c529018e12f21d3c52d0a561cfc3ab874900e213142f18581030612b438b4235853a053c53f85430a5a14a420e8419081a0ab415483a7023a00dc0198039068a04bc57880c9045a1a8426586a70ce2190c31082d3013608d40218702874f10340a7852d0a521064266839f029e14b429484cd14fe1e441598543152a104c273840d07b614a420e83450d4212dc35787d507821f82151c269029e07ec53f82b305460d3601c8010859f29fc01c86fa85470a8c154829d04590a8e15182690a86139c0a78a7f0a5a14a4209840d017a132c11083db070e0d3406381ab0f0e0e9c3c1875f07820b3c067862d05721b8a151c26915321eaa134c4e708d20a8c389826885470a7415182a9055a11a43cd87a109ce053c53f852d0a5614a405e85d909961e9410983870782034455783670b7e16440f581fd08cd11a627382a3053a098c2a384870a5615bc3df87d5049a01c42eb869708d21a622ebc1ab05221e52243c4870adf053c154829d0bb20a441124547896a143c243c2910bae192a233c4ad164d0da6182823180e20bca0f2c2610319053e2a3852f0a56108c22e845b14fe150c20e8419081a0aa414e811d006e00cc01c8ad1025e2bc40a7849f017a128c1148487046201741a481e506d21a2c1a282f905aa0db21b4c05d08320aa40198af1006e103414e812f007214bc0d786c908ce1d7c16a86490d9d0796251829d055208a4243805d093e14bc1b4836b03ca15bc0d784670ebe192632480ef0ced079602e852b0d261a3c0f284e90fd9053e2098419029e0e1453f811d055200cc578852f0a56108c22e80e102821b1208ec11d14fd1a5e29785290d2e1a6a2fbc0670bed1a8615682a905460a7456986a115fd1c5e3d581ad0ea51c4e3d8850f0f5d1a5e2328696829f14bc295842308ba116c20e8413081a0a8c14e8493092e12540a7831707b6066c13185c4829f124424a84970926151c53f82a9053a053c3f087e30a1e047401c822d0c97121c02e414f8a5614bc211845b0622124424b84930a8e11740c78a7f029e084c3c88486829f053c3df87c10a1e0a442eb805c829f034432587330d8a0a440bd80170bda05943cb87130f6206ac00f80690a76053a325c64b049a15243e4806d0e2e1cae01b811c8c9717b43d7850f04d30a4413445478a5e14ac211845d031e116c53f82b30a86192c3e883110e56151c54887b90fca17b458c84950f521fa43ec824d00d2) (q (ReplayFast.packedGroup 6 0x103c1cd800b000e010c1b385b7150e2a0402287930e621dcc04d8154808b04fc09e8007059619743828045008e184a32ec13f000e1aec38d870701360114312454185360a9c11683610836103c1cd813f02761c843e587670efe0e3410e865c80870d8420d840f0736002c00380430f961d9c3bf838d0a81010e14d82a7045a04fc00580070be60d9c2db8a870ac22a040a8871b0eba1c1c04d82cb0c4a010c08045f387120e2c3b94097856a046c21483bf0082127424c8097027e04ec56f82ef827604e4150829b0c99025e24c849d027204ec150829b05de025c32644bd80d2019c39e42ef8d621cb40338750812f12741b0841b081e04e409d800b097a17cc3148661073a025c033873507160d9c2df85910d16026e09f8139027604f417740978cc21c5438c83610836103c09f8139027a002c1c5839d06ce026c2df85910d2e186c07680970cf91a5e09c813b00161a2e34681ee8cc31c840338744897b127409f81390276002c00384bd0e421dfc3d980670e8a02d40d3810f0ece092459244bd893a0d8420d840f027e04e409d813d097a1c6c3bd810f073a1d74124838b05de2aba25ec49d027204ec25e868d093a18a433080a10e6a18661c58217155d028609f8139013e028404a86188cc31274314800b000e2aa410b871900ce1cd2314c71f00ce1d0225ec3610836103c09f8139027604f400580b5034e043c1ce87af0ede0e2c1b385b7150229ec177c4bd00ea186a113c5a70591023609f8139159501061138041011a113415a87b90fb6089c020808d089a0ad408d4077827e04ec03b862900ea1982113c2ef011a010409f81390c76019c34586b10d1e0f543e2825d0f6e1f7c153829b0f0a089c10c86968d6304fc09c8037066a02c234bc7df0836103c09f813b058e0e6c3b5838f0cbb189403a865c8d170f543a546858bb61b1a177c0410d620236020808d00d20bbc31dc2a705420aac14d83d50de90bbe09f813b06220222046c04107aa1e8a020c041011a07960f2807100de1cf20f2c79f00da1d1a046c041027e04ec046874700ce2b7c391408d808201ac03787910e290106153813f027204ec15082ab0536002c1df804105de023422381bf031a02bc05a8189049200d401b83190112079403587210e321c6c37a825d0c76085c0f785890f7e2a1c2e0873083cb04fc09c80af031a09243e681e504ba1ec2046c04105de103c09f81390276107c0058007011a0d0405a85f3034e1a1409c813b00d6043c12e87ae811b0104177813f027204ec0058007006e02bc34b81a70e1201ac046871b0e32043c12e82490f55023609f813902761a2c04642ef827e04ec044827a8083010417787a900e21bec3d147a98df61f3213dc7a904f50bbe09f8139008202c418c80af034e0c141df86970e120bbc3c8c13f02762b7a177c06b000e1c6c38c82ef04ba16b438f8a81042e0552384c1a7027204ec00580070d0b1e043b4810f04ba092459287b480830c1409c813b021e1f0402084b70f9a01c43d14041849200dc0178035081e04fc09c813b0542105414d83bf07b6098c2518685016a069c3c8807104f6021c3e8870905360aac15382a115fe1e743b0841b081e04fc09e87ad045a0e8c1c7821d00811e4609f813b000e1e7c3c087a9010e063c0be87d10afe1f4c540879102a91a16251841b081e0a9c09f813b053604f43ea879f0e1a1f0c3b487a9010e1f443e9822d07461e441c7804183ee191c312814100821a123ebc4dd09591f5618c8305027e04ec03882ef04f61d843ce85ad010e2a1c2e087ad0fa3114c3df47c1827604e40878249006e00d4207813f083e105400583bf04ba09841ed87b100d61ebc05a831906820bbc22385b103121efc551863b0f8207bc3e882170efd1ebe124813f0276069c0c280870f5d1f46207841f00160c641a082ef088e16b42d88a87154607bc3df87c1042e17043c947c18eba2ae43b947bf801e1ee624d84288f630a6c1538035044a00dc09f81390016001c3c087c30ed21f5c3da8217155207bc0d385890b1602d454385f906320b342e084f1070e1f4c286849b09a51ebe00580070e321c6c3d5cb250e3d1ea603880690e4509ee38e806b0f3d04a61f9827b02511ac609f83110d611e9636e81ee80cb04fc09e81650082019437f461586ea07f406f4077827e04ec03b80790c291e860d281488f37080c0a3479785c611a23cac2e900660b6230dc61b01da184a3c8c781043a1da21d2c027063e13b211bc237028d0e861d2840907411e2e202812e8f0f0ed41d682da8f07068c0cf82b0833b06740d082b08edb0cd417f461f806a187a3b1c54b00951d7e1c583628eaf0d4c3a9c3f7068d1d3e18881a501151d260b580310dce051c148873f82c20a1411b80528e7705b412081468baf06542eb473782f6065c0a245d78312062c2eb86ee8e271004144851c8d830fd436046ef832a0aa4377871302911c5e0c58189028a0524381826d0e2d1c4e13687128e67111c0c4471784fe1c4e0ec82b08e07052411e81448def05dc0a346ef832a0aa411e81488dc702ec02546d382da0512367c03905b91b261e083668d8b0f4c36d46c1875e04da35ac32105ed094e0cc825303151ac60cd808a8d5f08e413746ad831a09bc0c446a785ee156405346a5850204ba351c44d031509be0ef826f0561) (ReplayFast.packedGroup 6 0x86c4ef4595955a0ea2127c3c30b2a093a277c4ef09891b0616c86c105b91dfe036877e956f275422289e2956716dc2df8a810b221ba4557c2350de1027e04f853e85270de41bb8292955b158c08145d78e72175c4394aa588920c0a0ddc1ad03752a66038806f11f12a5e037806b10e51db6248876c8fdb06ac29e857b0b0a1fb2549c44916051db626e84ae8d831ac419a86c10ed92a3e1088a8f06952a460ca834a951f051c0c7816515b129fe0d587ed82fe1a1c0a847eb89ba132a0c6c44b031912862508ae48fd3112455b473f8dce05b40a3873f02891f9e10e81528fcb13ec3f1c2830a411e463c885d68fc3083c0a447dd8ade0aba3edc029042e15123bfc0250efd1f665648acc862b085c340431386260c523eac3d90c0517fe0c785fe8fa70f6418047d180d222ea3bfc53d0efd1bce0d686f28a0b062412485048f9b0a140e447c183562aa23dfc0230cc5184e10d8612825f102409747b1849a060a3d7c1bf00b5136e01584db0c611eae54782f28a2716d43b245038a26140a237c46f09a51ea63188abd0e091e56033853c81ab03540a9478b804200ac41540df870a037a3aac0210ea91dfe2c284ba88df1434237477395aa1b323afc38b15d618c23acc38905951d5601588208ea3008417182c88bdf086c2f74749804200ac4134731805206ac3794631871618c21cec2b1162a106c1ce4315862a1082337c11f01b9023e043866f011d1c7e11f83b315e11c6609d813f010d150601585408e2f08840ae4709955a0d8a187c315024b0494047430b86160c3a36ac2e30da9190e181809b0c851c1e09e813b01b51c16067875e8c6f0f8c1f583008a2303841e9c10500990b36166851106cd017e1e9863700be0c0a174c03305d20b6a278c50d09e11bd603881808ddf09240d3818c861f0c3c21046c18d820c0a36dc0db15ee038a363c3330f290e9603783a4837701b40dd458d8052163235dc27f0ddd1a0e0378682846f08e411b42af80e20aba357c4431605061e2208186837300d40dc46a789460dca050c443014101d60cb80748b4310ec2d045cd88761732129c44b04a518de22486368d2f1264571468b805a05422cbc4a30b2d174615b85d080ab04f402a4079851e01e2344c28f0f15132634c874887630ec42644685894607e233ec48908650eae19281af075519b614c82a5044919861c782ca8cbb0f9c28541d783ae072232dc1a50289147e1fc851e89eb13d415084150a16103c14d851f0a3a12440fd4187832e061a089c1390276044a324c0230abd18ce28e847b8876122423d462989360e641b946218676010230dc33b0605184e28784c48c0710fc18883008adf063c1a54541819a14f227fc17b028913a626e843289a3180c17a44bd864206b40f843f387e613a225dc06d0d1112e61fa839c837306e40af4405835a11b20f0c1e101950ede1db838487bf16fc1b3434d805a14fa167c021059909f619081af0d4d097616d835105b906ee167818281370c041a78302812f10f424985070a01025615b83de811b006c190855e80f3101428e4077856a17441ea842306e501d6220871680c309f40a486af028d017e1a7849f0ade127c36d864906e101062228302800f105409d8139081e01041b0800707b6011413d8261021d011e0b68434808b04fc09d8043834a021a003c07500860be418c80410016001c1df84ff008a011c55f838b0e31011e03a804306760be418c8041081e0a6c0058007077e0f6428f8abf08360d84163840f073a0a9c09f8139053604f41c585f3008e1a3c12e822509a201dc0178061085e017a03bc2c70836107c175870505c601da022c41f081e010c03a82c7068e01041df808d04ba18a416383610836103c09f8139027604f4087824900f21c541ce871907161864557861b0e36011404a81bb0cd901e609d8139021e0924046825d0c52019c16383610836103c1ce87350716026c5574075856a01d403c8097069a198217dc16d02c1025e09f81390d621a3c04b407980860be427f407580860be417d813f027612f43b680750e72019c044871a80eb010c17c82fb0eda0aac14d833303a20104153813f027204ec09e83bf09fe023412e818d0c52092411284bb0e2a1cd410b8aaf0a8212e4077807900ea185a2a0c13b027a191403c86328977019c25d8728897b010c17c84bd09ff04fc09d8088897b1dfc02182f900820a9c09f813902760a6c09e83bf012e1c8412e87b3021e09241128767042e2abc25c807900ea188a25dc00b000e019c0d78aa9042e1c62050c51308f1025e3ce80690e41010e21f8042812704fc09c82ab053602d405880350395023625e871d00da1c52023c71900d21d82021c0970d3e010a022c13f027204f404980fd0c35010e020813f02720efc02286b1011a02d405881a7006a010a022c04106c2106c20782a7027e04e414d804500ce01b4398871d04ba1c7c1cf82290e320e3410d8684808b0114020840f027204ec14d83bf0e2a1d54034873d07b2097428e87590e82043c12480470016001c05081bb09761ce2050c2ab053607443a6850f09fe0e1c1c486cf0e89011e09f813b09021d34287865b00ea1882022c041081e0a6c00583bf034e028438a875500d21cf41ec818d0a3a1d6412484810e9a143c27f838d0e69010e2a085f305360a9c11683610836)))) (q (q (ReplayFast.packedGroup 6 0x5240a281fd02ca03520dac3e307f210820b7c1b502de05720d8c1bd036112062518370877718dc1dd4473840a050a226c5ad07430f7421c42d987420e7c1d782d883bb128c0fb415b80c207e20acc4dd092200d40ad8159099a13a4239828d03ba073a0f5c1eb0b122a1c33043f182da113c0a143df81120d4c055856a87770eb432143678cbe12ba1a3c06b060e0bd216ac26305020442168c06715e909960d5890a849f06a40d789f4814f156c2f3405582f61e6a019c43f0066015415a87a9002e033c16185fb05a100ce0678b050066093c02a86c10666005400b8217019e00a436387f50fde06a40638aa9049a2012019c0cf160a033c02a8003002e005401980a70f521fe2053c0cf00aa000c00b801500660ad412782170052004401780a704ca1f040d587a9119a2aa43e983d9018e09241a7811708060d1a132c0cf0052231c43f838b059a2b1c35540a7915622c443a838b075500ce3608aa7160a085c01482b504ca004401987f50fde1f040d586ab100a2aa42bd83d9018e09242ae81170632049c053426581a61ffa02ac0cf00aa1c142bd858f1671053606786f080ab10fc067805504f1040e0a6818f02ca050a02ac0550206099406782b500d20b54168c36702360b421b3cb0511950b462828a5484cb033c13c86c10666085c0678029056a01b41818265077e031c168824d09d607bc0d3858b090217e427842d1929e046c4a641038206015406782d105aa01a413c42d586c212d41d0814b03ce08ac1c68217019e0bb42fd8ab306ea0afc1b385670d860efc2f58b31098608441a584d508b212ca168c0cf00aa040c10b8029056a294c2a281ab00d201b45548155126209242bd85790b7a2a8c0f581fd019e0ad40088b5f06ca0efc5b1830282070154081814b03ce12d4115838d042e033c15a80110bf62acc15d8367077e0c0c16882d50d7d040e06782b50d82040c3ed854503522da2081c0cf00d201b458288830236220202ac0550206093c067814b056a2d74501838d002208440a38ab302f60d9c30d803a8207093c067810304cb0e3419980cf06060efc559836682070ad4360810307e2113408d8b051169040e48a811b122d027e08f808e80ab085c0f3836102960ad404f824f16ba280c25a838d04560e840088211028e17ec1ba82bb01c21afc1dd8054813f1b041278217019e00a417682b5013e0f7c55581af0af615e455487db0aca16f455185cf00ce07ac0fe8265089a13bc1c68613020513be08d8b28889b2c1445943df842e033c48a811b1232245c287838d098a17ac3848566813f085c06780291226286c08d8b19160a287450f88b1071a0f7c04f80670bd613bc56943f180ce09e62c682350629040e067810306f20d8a127c217019e00a40cb844c8207033c081836704f20fc41274b69928a046c4a342cd8b5216fc166427d80de09f23f4c2b50fd1017e224805e89af0adc26b4b67856a2a521efc0d1071a027c1ef4b65867606fc2d04b63815a045a5b0c06712292d7e1ba8b5f023610344654b5f86ea10344644b5d940a046c501413785ce04da498c92f023624c25adc0a7077e0924093811696b30efc08b4b51835625122b3c2170052159c2c8810182022d440f54b57856a0042553c217032e0524553814495270ad4549448583521212282c11b160a23220d8c1b1056113ee28384fa889b113428286a296ab124402e4b5382da196a582c21716092d460fe810501c12d3e0d38b4d86321682069c2b301a50c5601483149697003c39f4b4984222d1e0bd81468d830cd401b86c0968b0ad42fe446d88da1dd2230c50708c12d0e10c86aa968312242184b3f8a0e117259ecabd05951dd60168a8715020b243ba868a89ef0c0c27b84788963124c25847d388921f4a063c449018d2cb60cb84868e130dd42fd46f18f5200ac1c58b2d0b7516de28384ac83d30e2438483630b6e16fc540859103d21bc230dc3bf0c352cee26182df09aa10da59cc21703d607a40f74ab9805a06ac27541e983fa07a40a3816515611c261c48709157113ae08681fd03da16242c58a810b0213ac0a8410d828e05240b2818f021a054259bc44113592cd6220843f13f92cce03588aa9663292430188c88e0b169c2de863105761c1204fc567158e027a597c33b0b411ea616182bd0f512cb615d84da9657111408d47d789221f5a594c7a111692c9e21f811a964b124426e84aa94a7294408d8a52963f05ec32d42518a0e116a0ccc441033209440c54b1b834a0d2a1e3c43f078d2aee55d8362962f125c2144b15840a1e82589c50503151dd60b28774961f093446e4b0d835224f2582c7a10cb62a9e0fe8165154e07aa57dca77092629d257cc45f08db120c2364af7887a2c6257ac53b15551f9628387e5012d2bae5408aaa8963141c258491992322c6448a4ae384322aaa570c067111117ee1c685fb1567085c5594adf849a1bf256dc197069521ee034887a95b303240ba865a8a8b00a410b81ab0a892b561f3845a8c4f00543134ad38052085c3d2445188a212c20c1c1ad03050f1e194833108420c341e383008f8300a410b87c095a301c412687a48f8309343e04acf8782093414e40bf834a02fa565c07105ed1f66012824d00da1f62564c01b107902361e0806f01192b0e32b8148957f15ec0a9409f8d96027c3664aad842e) (q (ReplayFast.packedGroup 6 0x1bf43ef8b5500c901ee09c813b012601ec02285fb0e5901ee1778671054e04fc09c813b053604f400b830701f6039c1098229013a18d431c861100f618f40c280b1013218fa04ec13f0272005c18380fb0d1e09ec04e80e501d603c204ec13f0272005c18380fb0d1e0bb4338827b081e04ec20f86170caa01ec33281850cd202c4011809d068603c40748637073219ea078c7a5044902c609f81390d1e09ec09d8741019a07bc2c785b301620bd2073c13f05de04e400b830701f61a3c09d813d01ce0c5411280f10a7a163c0f681fd01b503c613d8139027a03c2112c27b059e1d042da80230a7d03ee153829b044a039c07d827b0ef60b3c0148a9e862b039c13d8139027a19cc32280eb0a6e16bc167c31505e9039e13d8139027a039c33980e50c89039e13d8139027a03d4073863881f709ec09c813d019a0b3c18a82f50b6a14fc078c0f101f618e218ac139027602c2167c27b019a04e409e81ef0ce619142c780eb0a790a8618c855e814f029c29b427b8bf61dba0ebc1390276075c0884221827204ec1ea811082fb0ad415b8636809705f402541f194f600b42be409d8132027433c407d80fa2b320ebc3d905dd071626a86a082470c743d540b1877e0442050c6dd03d9019620d8415070a04ec09e80dc807f019435f81c50d7e103c20f83430162019401f816d03ae05841108123091202820ebc03f001e02c43578693024502c635f8065007e103c20f82ab05360d0405881cf03e2003c0b6871703ae2c0409141f185560a6c207841f0d7e0d0405881cf03e102c6032813f027200d405841e589322c020ebc49b09321b0a01fc065007e00d4153829b0d26075a01fc693007d072e19081ad087100fe03282a7053608a401f811380720bea01fc29b054e08a409181e500ca063c20d840f083e0aac1a183a304f6069c0e784430be2044c01f869b0e6a1da43b0876b063e05fc2f98593059d00fe0f280650d3200ac01f87b50e161d043de87b7063e0e3c067801509d900fe0f280650d32063c01f87110f5a05fc2c280150a8100fe066802b0d3204fc09c813d04360e3c1f081cb0c8e18942ed8533007e1c02089c41b081e0e8c14d82a70452079409f81390f661d143e5879d0f861d9c3e280cd04360e342ed811284f70a6c153822900ca097e0b6815c83e31b9c03241d784520bea0e5c699150e178426184d503ae1c0401081ca83af009c0e5c2cb05be1a82089c54902fe09242c281130b661aca0bec5310a6503be24d81fa81db12ec03eca830d55019635f80ef00ca063c03e869302461d743bd80cd054e0a6c1128777027204ec15082ab0c9a0e7434b8793043603b2091c64d0d8501f635f807d0ece1e74077818f027204ec34987b3019a085c076c68d0a9101f6032807d001e10ec21484f90946193203ec07d01da019409f8139027602bc05881a7063211dc08883bf027204ec0878249053a1d8409182b70c121932091c249077e097c3d186190f3103be003812304f503b603e813f027204ec3c080ed034e02bc01780930e1a1da4153813b0d261b6c3da81fd019a005418a40ed8d7e1f0c3c087690f3e03b42bf8a8114f6085c34987b481db063c0bf818f000e044c124817c8127001c088407d8d7e103c20f83430536075c2d080658d7e063c20782a7027e04ec150841f05560a6c1a081cb01260694032879f0f4e2bfc39e871d0c9e06bc32c861d00fa03ba032c1a5081e107c35f834101260794155829b0396063c09f813b01da07c403287c70f121d34394831f0352159a032c1f105560a6c0e5813f0276193c03287390e2a06ac2b3c65900fa1872032c2ab0536072c09f813b027a197c0bf86590c8218742bf807d150e2a0438d87210d16019416f852881db103c20f8341027204f43e187810f9e1d1c19281af0c8219ac07680e50ed107c60f88745097a1f1a077c2ab0536072c207841f068203bc3cf40ed827204f43e187810e8e0c940d7877f0c8219ac2b380ed0ed11b1e10d87c88d87103c15084150536098c1ed81128d7f1a4c32682b309f3103c09c813b082a04441ed84f91601193609c813b05420a6c25b864c84bf103c20a825f07b5197e15382a105560a6c0d681af15fd193e18e83210e8918de207813902761054088810f04c20f6a30dc2b5069107ce09c813b0221037e20d813b082a04f424b81f30946037a2fdc2110e0d114e0d28415083e0c5c22984570c360ad42fd841b054e10a421984e5093615aa30dc6f90bf7050438345f9856a2a2a2f3c0cd062915ae20d813b082a04f438380dd04220e120e2c40f027e04e420f8035015e02c40e2834089f3103c09c813b082a0f6c27c810e8247106c2078139083e048a077c0ef0f8e1d1425e879c81df0a9c09c82a105560a6c09e81f10f4e2bfc39e8761064206bc341864101de19aa0f8c56b0e9a1ce40d5831d03e115ae18f84bd03e206a43c44567800600043544553892e1b92100c1690402051a0b1c55302c60a2c158426f828e09bc0a44565877e01622a9c16103b2058a0f1c16d028d032e0f180ca8a8b23fc481831d11f909ce139850a880f0c5c1f7845c8787101c2a983c28a0b122421a422d844a2c2c11644f1804a13bc55f415b892e08140ad44ef804a1e52185c38d06c5049638c842106160492266c1ab02a112ce0d9864e837b0344009877e81ab) (ReplayFast.packedGroup 6 0x147a1f3c509076b05e40ba80de836b0ed40da435b89ba13a421b835b05d509ce1f382728ac70a642b141eb805607aa1b3c38106cd191606687da85a30094168422580de089203dc40b00f5058621e816089b7033c26d4643819e1d7a320c4490211107e036841e8c7f0ad4595463d819a1f0213ec02504f9035e15a80d68c7700a43f3463989221faa31bc07102fd12ce01a84b288f30f9423c4635819a2ce20f4c0d103d113de22284f68c4f03345824573819a2b4a0b0c4930fc905660b0815902b9142610785090fad1466038855e86af00842b9868a818b0d74062435586ae0d521f9c50707f904a609483f28a03086410d895a86ab0d5421a42ab855614044e6838b13bd14061c6838f1391138e4bd8219134512c64cc821912ed12ae10e8a4288c301bc03689f087fb0a3413f84fc87eb0ff43f142598a020fe427e4125869e11e409284fa80a709fc029419388160c5a0c6c271087a064c06f825909fa0fd40c6415b8962056c0a086f887eb0a3402943d187ca0fd407d415b88c210f4283845d06ae124c255815b164a122427187e507ca03ea0adc43d0a0e117424984ab0962090424783d109f6025c28c815a8c4b0e6416b461d879603ea30cc3c506fa0db206ec0dd06dd039e06780e68743060c0d683a10afd185e24d83728c2b063c27f40d78cb6035c3a7453980420b8c18e8778827714e409d805a8c130dd407144278c2a0adc4ac82b312aa0ad44ab84270c12254c068861112ba1e840a48b470dc2221c09f881d00d60c1c01082e309b2048c1c382ab12b6146c3f5461584222572308c015002e207458f88868c13001c4ae4605805a106a2fdc1a90976009456b45f38072057a2f8c3d5067e0bf4211833106520dc41b9840f075a0fb407d441b899a2a0c20d45ef8432054a1d5c38f043a0eaa2f6c35507720baa2efc2b701dd176e0d581af11cd164e45188a10e4a229a2bec7bb040601842f64571804a202a27dc493087a13ea2b6c43f0ba11586015866081b7047c06d4093871a024a1ffc3ff0d490a9e19e82a686c7033c1c68abb0d9904d61f580fa82630e241b140ff819e04d4098802b071614cc2b080fe8ad7080c2b3c49d0ace07e61018b0a83ef07dc0fc8249042601f22b3c06103ed158e17a828b021d157610680de8a5308440f1431196a60c42257c21106fe1254257824701c10c4636b83110a52005400b81e30da607f4101818f0fee14b407588048a5b0014001822f849a08ba294c015002e1fc43fc800500061bc43fe4311802a005c5a98801002a005c5a98adb0fe9075621d869f062206943a7833b03aa117a281c175028913e624f82b715c9105e20b8b0889eb01bc35a448187320dcc1b782dd04ba0fdc1f1878701f511e61fb834f01f5112e1dc84e4827b07641528299089604f223bc0cf0a650406066856315460402229c1db0851060e0368182889b0c7c29444218b82177c37e440387fe100c03b441f8d7a0c942c98528883706ac546441586420c1c59044138aba104a207c1110d4a04521f0c319018d037638f80dc87bf047c1ef43c7823e021a1dec6a703e612021ddc5c1071e16942e7861284e71974139827701c50e7e190806f0c910e76146851c872f0864340435387f20f6a003c0070aa50d0612280de865b08c40388a9e862b12541bf836e848f091c1de8af080af015c579408586b20212189c3bd048e139217cc49b072e0dca17ac26d04fe037a177c4890ad90b4e03886a881970d4c06542cf8bde1bf2158c3b906a203ea094c6050ae204a2155c95512be0e244ac42a7865a03ea14dc0d103d909ee124850084df0a14029422980e201a444f42258642113417b42218932110c281415b84da037a003c00702b506c600381b083e7001c1dd41ef800e190a0dac00703690786003826e82c7001c0b14137800e04da0edc0071695075e003831283a3001c39f419d800e0f1a02fc00700bd05f6003819c827f001c3c14075800e01d2030c00700c104f600386ac8277001c35d4053800e014a09cc0070a5904ce0038132824b001c58e40fb800e108206fc007056102661e084d08127033c365857506c5021604281e080f704b40ed40658a7a163c37e4045863e2c8201fc3c105e9001e03d80070ce200fc15a80df0851001e003803f887e01ea003c06500f6088401f84530836103c09c813b083e044408781d7049204f400381250125001e022807b027204ec08782490222001c1df809d0131011602280fa827b01ec003822104f61ecc0a687b680cb01ec01f8453027204ec088810f03ae0be40c48065027a01ec35882b5007e114c155829b0d9e0744244845d09ea11e209ec07b056a0b4c008406580f6088415a841b081e0b5c1cf811b00c903ee01f8453002e005427f86fe80f700fc2298415083e1c6418b403f80f61f4c03d8139027600fc25b863681e307f4340403f80f600fc075c2b7093e2c0201fc03f00f6118403240e9871617d2073c38d0be9039629e8a8880f71a4c03d40b18632170203dc13902761a34177827b00f607cc003856b04421ed406680b10f022b4c00b80450e4502c613d80cd02fa001c1a4870d0c4e163c0f681fd0e0d027600c8b56813309ec067813b027a14fc29e85bf0b1e0d9430a81ec812709ec3db80cd02fa001c09f81390c76005c56987850d1e1d2c011853d0b1e))) (q (ReplayFast.packedGroup 6 0x2702062c0eb0dae01fc062813712a62584472895f12b60c8403a85d90e0d04de36b807f018a10ec354895c8243063c56140c58dae033447d89c3138a01d438380c5137e06b411283bf0d19031606986d7090223ec159843b03f612243548121018a0dac1e5813704e610c421a845d048e05040704121891210ec1f4845b0346142a03fc0eb0242018403f8952824301fc15981210936018447d81fb137e18a41df839e82430184069864d024201c429f85d500fe23ec4e289c30316072c4df418b88761aa403f89c08243034c326807f0566048429f85b50316128c02e81fb11f226c420a8899162a26ca0c5c9a9088202544e0407f8dae03ac03f80d30c9d01fe0c5807f0566066424d842912c2239421d824d0dc6256a0ccc07f0332062c29b85810a7e16d44b088e512be093456886470dc6060426a85008317034c03f81990c9e062a0ccc06f11c9062e1d48aa300fe254422081970332062c124825703da07f41da814280ff01fc069864f06d20e6431483bf079603e4330851886d301c432785370b0214fc2da836904362b44484864f09150da603889ed049a191c2f88181034e0da44f2448b80e22b44340883d03fa1e840a486ad114d01fe03f812180d601bc47c84410bad01fe06981e70242193c29f83a90a6e16d4551854d00ea23e441889b504361bf4340824903fa1e8444c80bb060e0d1c03f8115877e046408a44818822151a1f9c02907e503a606780e887db0a5c2b14395887e197a16bc49b090108e615b852e83ab10f459f40d781ae07520ecc1d904710a8600a853882430e64174864f0c2e0efc1e580f90d4a0a8431240f985ca0b9c1e240c581a620cc4a9822b05da048430c836d06f60a9c16b83ed113603142cc83070176188c07c862a82430e441ca840f024203ec172848b0d391a96352870792a203344d44705835a089237fc4f503060c840d68b5a8be3093403880cd0be22b4410d89068a8f04842a343ed823e044434482ee878b03ec1e2836d07da103a346c059138119261c3831482530e341a081290dfd18de00f88488c1b168431b83e88a43007c40943ff823e0f5c38784b707fe1712233c40d0c1a1712093c12716b10ede20683b701b508ce241823287e719243654231863e01bc24481a90eea15fc2d6817f0d1a08c2130c507092610f4130846704b213f41f9852087eb025c1fa84fa87e710f424983f28e03112c28246ff8ee618ea37bc321164115d629d863a889b2b8c4b742538b4e11320d8c5750c7504f62828b41027a091412980df0362145c23d46f1856607ea2e7c2b315ed170e2e785c28ddb0ad458c46e58ec6167a371c06d0be11b7610e838f0cb915c600f85708d9f007c40744f789120cec27b4353804a0d4a366c1bf0e65144e183806b0a251b0e0d586448d7f122422e46bd871a1b2235dc01d01cd1ad61e0855e8d67033c3df46b18046039a356c307031e17da31bc18f034e18da353c21b019a1a9a354c49502111a9e011868081d300ac074469b89361a6a289c34d0a251a9615b849b00b91a6e1cc851f0c5111b60d5831d08d90a6e0fe829a88db0f74236430b819e0c2a0e9c31d03a507be28781ee8d331684389847a8d272a7c1a3468f892a0172286c02d03560c74291815489ab069c1b4c18f06d113060d3816508f619f428684d50981148e29185768d1b0c143464473950217ba080c37502010806100813f08e51a360c783e88d170e2436a4685802614fa079c38b042e03ca284c1650f3513a610c86810a7a07f42bd814702ca17ba247c50907ce037c24784e8853f0a7c36d467b83fa078a030c20300c107ae10d80cd03d50c4e12f80530da50906189824101c119e60b286f88ce7009457a467182da1e6a0eec197162501860ee80610d0919ae10386f68c5f0ad459345c396820bbc26a85c28beb18bc2fa4135869e04d2334c219042e26421cdc37f0fae0e6a332c26d04c519760168ac51561190624d837103e6185a2f8c1ad01c9132e27d840102c10ce624d84cb036a185a195c32b067109d622f845b04ea1972186c30d035e06b44d6430d91fe06ac48742fd87aa0c3417e447d82ca1b8a1e8c42308f90c3619a85f08483090434841ef83560cca0cec1ef087e067417f41ef887e0c3418483d103dd176612683a08a5f12540fd44c7802e00543f844c5802e00543f74485950218ea1fcc30d061203ea1d8c24d019a1212199c21d06661b2a1a0c21d0c760cce37684c485b7140c06f416986661684177848902d20b6c1ce84f70c810b6e19982ef02d2111415a804105fe07ec09b84c7168105a619983f90081059e0b3816901bd083e10780de84770ec411d844b05b5077e0ef83408a5b05140a3818f03fa14b2270c06f0a7901f610c824d00f9109606883b387120b3217ac3d9022d08f61d983d0847308f417a415784720a140ab822c82e305c42708433084a108c2ec86d286d316841f4831906d10fa621d852e87bf0f7c008435380da06a454e8532853b0c840d6829c80f301e4087811707d20d4a330c31905ad197e04d865f06010ce619c80fa8cbf0c3407d465980e201b448e464f8c9e1936014864c8c9f193c472801f100d193e01280230c9d1956014802511d9193e00d881c8c9b008c00e88088c932a0423b446f842611ba323c0710f61037606e80e28a3f137431c84cf0512) (q (ReplayFast.packedGroup 6 0xacc0fb805d00ca03bc49c88ed123a243c102893b0dae06d447f863d12690816032805d01de24e424d82b3160103be032805d11da017403282b301de07de347893681df019402e891d0436033448780ef1276172c2c48a810bc207dc49a86d704ba23fa0fbc06500ba18f436b88fe81df13e402e8065096a24dc38783d707e9019615980ef040a01d40fb80ef00ca01740da899080cb07dc077806501d6017413c897483ef03bc15981f7040b128c0fd41f781de019407580d300ba0acc03a81f6836b1b5c0da82d683ef07dc102852f146108161d8852f141907de5088861146601b40d480150c8903be03a806500ba03bc19984a312ce07dc102898e866703bc02e897500ba019407580ef12ce0ccc03e89910d36263a199c05d132503be030805d01a603ac03280ef0666005419c84af14610ce603683b10d862992199c86107622132077ca0b108627c400a80cd042e0b4431388ac80cb1b5c02e895700c2017436b806513aa2cdc35440658dae017407589d9137603340698835002a006c1598065032a275c07789d284f309e403e8966862b005400b87fa85d306a403680f70c8906761c8819c84fb0f541de427982d2264a139c3d500b10996225843280cb0334126806d004601920cac24d0dc50176030805c82ab06a427540f7843203da02ec0eb00b903de0028001032a03b202ec0f707320ba407b805d04ca0e6418a815484cb126c1cc836f06f618a4159811f07960f1413283df01120d74312426589360e641b7837b03ad095e2a48195831e03520aac015002e200207bc0d301ee055402e8015100d055606980f700ba1b5c0aa8195002a20320cac6270989055600a880881ef01740aa80f701a6005441040f781a6055402e825701ee065400a882c832b00140008219032a03540c780ed002a207a12bc155098e01720aac0d3026e01740aa822b802a005c3fb415581a603dc02e81550c4e077600a80171009055607b862701ee01741d881548313005400b880282ab085c002800101aa00540cb8151802e1fd207cc01501f103de06980f7026e03e402e4137834a02f207cc01706221fca07bc01500b902f620c83c706b22b6203fc21901a90176030805d0566079402e80f7017a01fc0a582ed026e23ca02ec06101d6054407c80bd092a01fc07b88e911e223d447b821902960acc069805d0c9e239c2ed8a850c8d054605e80f711e503e605e80f70de2125447940f780c202f40a881dd017a05440aa892101ee126c1cc807f00520acc02e890b030e16cc31483bf07962b2c18c80f8830f15ec2c28a7e82ab062407b415181ee126c03f80290566085c066805d02a206640d280d482a3033413c807e81ef03ac03f814b045602f40a88155019a249c49289210a1e087403a81cd121606ac34a83330d1203dc333415580fe02f40a88029030e2494490821d02aa0776035807104ad0556159853d0af6248c0aa849500ba09920c3c627030e07742208198830f189c014853f0a6e163432285730bce16d42a68165034e09240fe81870286063c139887f110a18f443a427384920c1c08ac347022a020a0cac19501a9054615981fb092a01fc05e8151019a248a0a8c43b02a201ac03881dd04af242c09d887683bb00a410b862703ba06620a8c0290a7a0544014853d04ad054613e892481eb0acc0f240bd81d6018405e40c5888203d205ec07f02960bb405e8137018a25ec06280bd09360acc0a8805d134a25b41268629077e0a720a8c0c502a2267205ec151018a01fc139897d12fe25e419081af0872174c2ea85b3158e02f40b2865b082a222a139c151018a01fc13982e7892a02541a5821106fe1142139c99d134a09cc4d1424f889a25aa0a8c2b301de05420c4c49b0de10546159852f02a203144bd4151856614bc062807f1346269403e807512d903d60cb8188818b0b9c062807f02960bb40a88137049e18a41df80f51479093e01284e10ba601bc24d8399056601741278a3d064211bc33942e780fe01bc0e5c58d02ca051c0fe85e682a30314037807f05ce072c19c8025035e0cf433c8150867b15ec2d9856509e90ce60128adb049e2a3c4fa41cb80fe031417384ab004a01d412781550aee15a45228a43147a072c4fb42e780fe009403780cd09c215ec2f381fd042e19cc173810309d22872173c44103b90b963bf82258d0e0d4a062c2b301de0acc03f822500ea0b945218463092a0312172c1fb043a0094211849513ee06a4169812189120482153c207028d089603f82b3044a07ec03f8025019a13842bd8217092a0a9c3558a20820700940d481030efd0a9e01280cd09c209f62f4857b04b90896223806f044904de1cc869b026e18e2139c321035e148c57140f589ea09f42d680f515d503e607c862484bb087436584c10c75095e2bd8217005216340aa8165034e141433e847b0b420b9c272833d052e147209bc49b07320acc0da842905ba097409b41b589360acc214839905d218a41b783e3036a2c1c153847109be10c20dac62909360e641b782b315d2189417281b50672134c215866d0f9a11fa112c5730dde19120ccc06b00de01c443a418b8aba0522062c2b3018904de2008475068903160fd8a3e80ff018436b807f056603141cc849b085218a41b783bf06fe1a9421e81fb026e254c4b088e512b6093414e4137819a) (ReplayFast.packedGroup 6 0x76611a85ee839b007c34241af802e22aa059c0d70165058610c81b6824b06bc17c40b38d3e1d3c3ab8602816301a400b834c81270a9c0cc400f80ea003a029c0d106c9003e0bc805309260d2c37c821102f6024c21e850702b604fc256838107060ff42168af7040a003c04281250165024e02986f902f605941a5818f0422124c0bc80a3087a141c0ad81a5027e12b43eb837507020e0c1fe842d15ee081415a8305062e0494093840b02c20efc04982d106d612fc27685fb1259024e15a86f902ca024c15386f902ca0d2c0c785fb151e02c40f4850081270ad40a581cd033207643b282f11226284c50e809312d507662d685b115022a8c2f7863512dd02c64a382271271014e05881e10162110c0bc814b03b202c40bc814b024e014c16785cd050a105c1758417044212e434b42eb89ca19f45a0817b06a20baa0ecc2b5085212240ec847b00a60b3c14582f4859f04fc28181c88583252c1188a6683c305e40e38517027e05140a481750ab90766221851709e604fc22e41278912110c23d83630b42145c1a1834f024d071e0c5847a836f005c167405382f209fc0f081d900a605120c5c179038e06dc09f818a816302c41608a4d14a205cc5248033130d05ce0d58173130d0e7600f80150fd90b0650180b18a1611b41608a6d0296089c52e8229073a15ec2d38a6f132e02c40634227805a089a160c43d0582144c53180330a3a267a289c0d1005a01c453a81e905860aea160c0d1087a00b41ef82c10a2600cc28e87d511291476068802d04ba0eca160c02d058111b62858a930a3a29b40168a5d044f11b418e80710b5a0bcc0c382b9044d1476549850b0a3a147c038814d1339147e2858a9314c61476068802d07be0b04289c98f0c4e23421efc01700d21fb2160c46d063a01c42d683df05820bca285c513087a28540168a1b0a3a00cc285896e8a3b0344287851984322882289ca1514360344549850f042e25b2287c02d01aa06944598a0d002e144a0a8c01502a10b4648689ff1402281401280d1043203540d282d11155142e12e8424839b07344878a0b064a0c343034413817606a40c383210825089611281bc8773261c42c83b9119114060d58b0c89db01c40d5818702e614f444680131045137e0388069119d114603488d085b704fc16d4401933a114444943ad804a007c40843638b42100423d40a3804a0eb2049c3630146024a26ac9731172212c5148029019e004c3f643f7822e0fdc05a44bf930223145238029083511d61e08a7c8333066426a890e881f0f0454d43f9849a2ae21e1ca4f133611a453943b98026072a1d6c02d0d9d0ea62bd858f0c690e6e0c781650bf5082e249820a8453079c11443958922147a128c02b09bd012e009804a840b10f412841f7840a07da0f0c17903c10a9e036847484db00ac136417982f20a9a1bcc3ad07350dde10c87ab169e0672191c4490b910afe15f8b2285630cdc24484450cfa14141dc82b107f22b541ca42f980ce009c3a880bb07510b8615b84450f710b4600b82d085270be4207416f82de037a10ac215052506ee19081ba81ff01b41c480ff0d660b842f585250a4e12fa170c0cf0716009c2dd86b109b213b41bc837705c20c8c1e144f5800a00041bfc37f0eb113c60e9881089c3033c35e44df871e171c37e43e9863e009c1ef439f80d2242a14fc06d073d09de244843b07d2117432b865304ee0a7a26ac0671159134e08d8a1689830c9418f8a6289630c943a844a385c6218a245c021100d0f46013802110350e4e18c83d086b70e4c1ad447f8222100c207447580e221ea1f0c38d0c25012e00d80670176012a1a0c18f06810f361f080a6873f019c457436b819a03444c1426d80460074407426380d21c9a105c20b0b6d057e0ad838107060dac1e6839e81970c1c0358098816f098c136829e815f02dc05780cb02bd11c6010802b105d117e1c78b3b0ac109961328434824f04fc22f40e7871a165409380e688df2bbc1a341ef871a07ba232c01b0dc5029e00d80a687ef0fdc1ed44418036065202dc5690882016c0cd81a715f1116e183845180d6048a226c3d50c81029e03380a688730c7435a442b871e0192203c3070d050cce2ad8332854706ac151440587aa0dc41b983ad07460fec2b642bb8a7e16a41c48759057616ea1fac31d07bf01c43bc82b906590f5e01d8b56878b12740a743bd80d205321dac24d00c90cce2c085af06650ea657680a4814f004c053439f86562a921cec1ab14f50e661c781ee87230c94202437f957a04c21b5c43f06560fe417f43698172022a1aec5f50abd0d1603580710fe90d06244840707d10cf60cd83e88673069c1098464821f1b7c087433380e21bfa198c55901490bf6287838d06810bbe12681548203034410d838d00460ea408085ba85af005c3494155804a055212bc24d04ad05ce10b817281ef00945a180f70a750b4e5478a30859f009427882350d01095e10b802904ad09e637b80250b66061a12ec591158e2abc2f74229955a12c44ac407780ee283c038806b11690816038806b113107de11489ac80bb1cac02e41b58b420e74177419d80e20934323875b0c1d05ce066802901aa063c16940ef82e6051203bc07100d2234a032c50f059d017602e83d505fa019403b836d06620dec09a4065833a0176030806500ba))))) (q (q (q (ReplayFast.packedGroup 6 0x8445a380010696063c18a86f911aa28cc430806901a2007c0de839d09d224ec5328a6b07ce071e28d81c683e328244f880bd04222d1c42188ad002e1be40b281f1046a27f44b382e301e507c62c6896683630dd402941a184061e820abc11f05aa1712081c20d0342052205ec17902061e84106865b02ea037c0d284ff000202f4187811f025604441ed8409070a150a094c1a504f21e8205ec4ff0179040e0818259025223641018149031e051c0b2856b14de03dc49f872b132e293431d860508d20e3c36e857914da0b7c18c85c28253040c101814702ca15ac00081f10252238c47081b1112504a612c81f100e2040c1018149031e051c0b280010296005c18381290782103c15785ad0b5616d41248a810aa2161c0fa8081010612ec1098157046e08b405c81190dd20a1c13588f3022e0f8c1fb4129802e01c41018149031e051c0b2856b000203dc53c89a5019e1cc409441f191a209640818203028e05942b5801700d2299c4c7802903e1096650a81030406051c0b2856b000228345118a2112da06c60d884e083e3121423b41038002040c0f88a45145628dc51889f7117e0f040698071002e0d1c42885b5003e14fc067897a83e300040818a45146e28c44fb88bf078201c400b80e912f5040e000825903e2040c5388a5d11b2093403880170ae6265a081c00101a20a8c038810311c623241e080d31002007c00a835d0fb200dc44041038002005c1838103059e09341e0840f055e16c40c78aa305360522167c0010e56295a081c07101a20b3c4a689a509de085c2f3857b02050b3e03880d10fb2103c49785b501a6073440b42a381a200045248a6911a2005c3ec872b126d07c60008a0303e2034c31b4259800209641518a7114ba23641268227060e29b421d8231127e062c2d08319065e0d041af42a38002096406882a300e20b3c471825711250b3e000807101a2005c0588307039616d420789a4854703440168a6911a2093400b806907be1c9c531818f029209e621d84890cad0966016800103e3288c50a8a0d11660344183806b0782005c55040b38166035e5ab869f01561d3a000c00100be035a0b9c4e3042e12aa07fc1a916a1035e00080610002135c00084f901ae03fc000805d0e4a28ac000872500020174524817314a103fe0008725056e10f458180d701fe057e51e8227146103fe000870f070e03fc113807102be0e9c4ce8869002a072a0afc70f070e0ffc4a2840711bd03fe5318a6703560a8c10c81f1064a0b8c49b83a710bd035e000805d0e4a280c0008725056e10f458189f71436288410c850f019a25b2000c57d01fe000406b825913e5035e07f800102be035c5138169146a009413c8252804b009400f891f0bf2213a06bc075005a00040af80ff13e609e41298a3503c203fc000815f005a27cc13c8253146a035c48f81a9117a0b3c427866b056a1abc2248b1905a312240bd870108650b3e00b82e305f202ec18c835702ca051c0a282070b9a04fa13cc2b500da01a448f88bd0022031c1ec811f0a55057e07f800102be096656d8a3682bf03fc0008a2d13e601c40af8a2701a6213c00f8253146a177451b4253835608765478a3682bf03fc0008227146a07841138a350462247a07fc0750afa03fc000815f0e56173c0ec80f50b9e00544918a43035201b41f9897a83b3034c4284187802a0b94491415f81fe00042e789f681ff15f407f412781be04e409586b681ff000407f89ef14560d2c37c8211031e06940b2817b01ee22e4425891b003e078420d8a2881ff03fc000815f00e20534113812703c225e2093c17900e200b4176816104222a3c07b81a70356049c490416180e200b44918231147a09e40c382b904a5057e21e89f702f2124c1a586f90422141c0ad8af7033e05ec25687d7027220fc21789f904b20b8c1c483790c1503fe00080ff03c210f40b082b502be17e458189f7145628f4521885112f606ac1c482e3043a07c20b0ca2513e228bc518802d03560d2c54781a50fa103fe000816103b20ad40598af714560ad457b843d160603fa14fc505089619f207fc4e7124622fc521801701fe25ea110c32505f107660008161144a24740168461031306a4169416193e20ad457b89f68193034c32d869f0e9e05d419480c881ef051c1cd8148801f0094290400180ea003c1598a95001e0b3c2e7800101ed042614f88af036e03344b440f7942a24fc53782e9132d01fe00b80150ff9000603a800f01a6034407b872b021203d4000865b0b9e059403f8353102d01fe32d8165034a1cac068801f00fe0d4c4a5400181a603440008015034a173c03f886a82131cac06980d10ae203d40d285cf0a32035207bc00f05662a54167800f04420bb411a80d301a2058407b843d01a60424012801f0b92205a084c1cb01a2139c29e857b021217744d181d9072d042629e818709d22bec08440f7831203dc262416185da08d4068843d0b92288448a816111650b3e07a800e8443088400742a792ce01b447642358e56024a110c22101a61cac09b410383fa040a110c221023a2a4c03a80d30296193c0b480d10066131c11a824f849e01b40348870849f2b8447342358a7a15ec11a8187133e2d0c4784235849e239a110c07501a6034418a80f50e5619a432a80930a7a1a042bd81fd1582051a0f4c17d0289) (ReplayFast.packedGroup 6 0x212202ac05d14a2286c07f894510d2237c26082f88067003c02e80a3012600cc42f8a4902960c344688221126d00ce505893503522a3c531402980ba0f5a007c075001d007e016802912e5003e03c800f00aa2d9c00f8203006501560078055001e007c003879b0ad6059452684a3132e11a453740338066001c07b893e8067007c00780071429007e03c800f003e2d9c0b480070406000401980f7129a23cc4a281ef0ace252a019c007143625b4000800714461e6c2b5816505fa288200fc07f001e01e400f8033000e261c0008a570ad629540f7811514a101fe03c82b5001e007c00880190066001c101879b029205940c7843f0166045403f80cf07160b3456380b1099a237a03fc89308362672019c00f000e01e400f8a030bf215ac0038849144225b42848796803f003c03c8055003d009648a8a1b14420eac4b6401f82960f5a007c03300f2007c0b4800f13e6009403f8b67123d01fe51a806d04a5003e0198079003e01fc0698b6702d21404000800f0212084407b810d049a250a084cb67030d01fe03c801f00662d9c4888a150c5e048450b82190211007e03c801f0bf200cc0a989f300f2009403f891e82a7007c03c85f902a6007c5a480330002061e49f8a710762265a0a9c01f1692061a079c0cd042e06da00fc03300f2007c513884f12ee28dc37c81650f2e18bc51c407f80da06a410e401f806601e400081bd01e601fc527885713060dac126863d003e13ac52581a7165d01fe03c800103b20d2c37c8211031e0594059807f005a052c0d581f10c7e08a40a985770af2160455181f510ce0b8c1e141f5849a172c0058180835706ac20d8b0f021907c646b80d71329076603c800114e2093408a81d9019a265a0eccab914d903ce0de8033001e03cc495806d03522a3c52640f3806606f403c800101e60d2c37c8211031e0594059800f01ee21f44a180690836093449e81810c7e15fc239894081e706f403c80b3006624fc019807910c6076400080f7040e03ca0ecc1a911b2088453641bd806601e415a89ff108a0b8c4b48a150df210fc0b2846909a5061e0198a1481e712242228657028203cc09f40bd802e00543fc4033830e02f437c8079006605ec10887a10df205941a5818f042208ac31780f703b20ad4008801916ce10fc0f881f5022a06f20fac0cf07160b3456380b10c7623020f8c2b500220064445841b022a25e20ecc14b0c9e23a443b8925019e01a42ba4033817a1be40bd8079030e02f410887a10066034437c81650696063c15a8001098e0d4c31781f116ce004400c843f03b2034428e84e900d222320ecc9a703b222520f8c14b0c9e093c27488f483b309341314187817a1be40b2834b031e01e40c38963019e05ec0d2862f107e22a44fc81c70f2e242c5b389ee838f17dc15c804a830f1be41a5807901a200cc0bd843f034a18bc40f815112de007c274825d049e109436089648243032405940d780d2072a05ec07901ae02f409085f9007a25ec491806d03b20534515412180f2035c2fc80bd0002034401989a505de23ca06bc0bd00f204844bd8851030e01b4034892301ae22fa0c3c0cf029a061c5b38a2a837b22e403484d4824302f403c812100f205560598b670191048601980d1056a04840088019112604541ef899c82430344000843f02420934471886d129a0774112412182aa1314440881700d2007c1ce87270242251205ec0bd13ed04560c58b2e81e70ac42e640bd80f200cc4b64079817a001c05e834b034a01e40de80bd0df205941a5818f0422045403885fb01e622f448f83070e56289c0168605151e28d45a381a7109e0b8c5a687aa81e702f403c8115037a03cc1a5818f00e209340c0857f15021be40b285fb042205e45a3807f03e21ff443e801f027e17bc26688db038e235a0f8c211168e05e41a5818f00e206042c28555060e06c208ac079017a06f4457806b0df205944f980170b1a25a2079c00100f206f405e86f902ca286446e8a3b00e2005c2c6899a81d30c1c397834680f306f40798071017a08445a386f902ca0d2c0c785fb00f20f0408a822b03e221dc39588b901d2222a0f8cb4704560f040388179039b0c1c1a385ab0aa206c604181190db504561e08071049a034415781810b0a16f415f4079817a1be40b281bd01e60d2c0c7807104222d1c0bc8001022a230c429801f08362a3c52081a708f604fc141851b00f1045600080bd04222d1c0ee81bd01e601c40e5882f112e0c1c068834b031e01c400f81cd0e4e00342da82490aa20452079c0bd04222d1c0de81f1078203cc454822b107e01ac1a3801f0b6a14fc067896281e706f405e8211168e07c437c8165036201ac11a834511560b8c0798888836308445a383c102a203440fa87f5003e14fc27485bf036222d20fac3470b6a14fc0e6834d0ae21cac42041b183621db20f8c6f902ca000445b89fb03ba01ac2c68970837b02f41a5818f000207c40de88cf145a2984034824d030215fc54086f902ca0d2c0c78211168e217400f841b0bde296c52f849109ba0f9c1b38b41162217320dec1f1017a1be40b2834b031e08445a38315037a17ec0fa88bb109a2474034872b144a0b8c26d897483eb0c540b2818f049a03440fa872b041a1c9c03487fb118a0b8c079888e841b00b400f885483eb024c1d68726837b)) (q (ReplayFast.packedGroup 6 0x24240ad8375039624040f888fb01a2019447f80a101da20244398a97098a0b8c0b9801e83eb020c2e789088107019404188fe83e3001c0ec406583b2019400388fa80cb079c032408383b2072c48083c103e221cc54b8017060e0d1c2d585b10aa22ad4108834b031e001c04188fb0232182402941f196360762032c43f03b20ad408d890700ca04c65a481d880cb23ec4048131058e054c03281d8826300540e5890101a223f40b9868b05c6167c2d2854b156a076437c8211026205941ba851080cb072c48082b5071a07c447e81690646240c4848065076a092447c81970d4507c6163803b002107be0348013003a01f20f4c06b05ad07660f781d90dae24ba0ecc1e9127e000448281d902da196c48a8881077a23ca0f7c001120907a6479802b000224140b684c90cb6205c188888105c6076448a806903d21de426c838f1296126c2ef814f128a0c7449b41e9800224140b680cd0f36248a0ecc1970da50756081815683970b9c48240d7968e13fc0fe818f01ad06f6136848b11d506e6084890c836f01744de4173804205ca0d5c5dd138d06a60368a991359067611f8243028d066e00b88a6827b12240ad820503aa04f40cd859883330b8431083c9001d063622984990319059e0b3813f0ca10636229816d0926062633e873b053d061e09f84fe818b00044ab816d099220941718187111e06244b381b911da08840d380c4831300044ab84c9104a0b8c0c3888f031223b40c5c03503a106260d68220830f00044ab816d055205140e88967031e00d420f88ec82ef2cf4364417586c618ca020c337079e01020b9c01b11f9058615d82bd058613d20afc0270cc5054e0a98951032e0d2c4ae415392aa054c4ab895d01a6057c191896082bf20740b4895b00ba256430880d1049a11945b388e482a718444aa895d02a6173c4b0415380e2034c02e895901a21cac327807c82a30c7417180210f55052e03686f282670c043a982fe824b126428384dd0fae082c0c68486824701bc0118a9f0ded048624d8370822b008441d410d95922422028c05101150426038806d125103fe08f83d508fd03ee1ea811f052500961ad8024818702a4061861d022103de0fd882881e710ec35f85ff0b4102ce03886b50a7e14f418c85b50b0a1834182803e814701c4051409789f60a0c04b40a181660282077c6f10876129c35f40ed8dc205f40f4814902ea083a06ec4430a0e069435f40d780e208ba050c13f0fc2028206ac375058902ce0bb820881631bec0288086814701a446240a181be04fc077407d849a01e605085e50e4d01565b088b28067111404a402d878211bc5914029860e048a012c495072a0dca00fc3070a7e1674162400f867606d2001c2e303d50006007806100062c7c00187370002000c00783a700ba007c48d89ef01ee0844515401f8006003c1d3801f0126000401682e700fa05844fb401f801e000402e82731456000c0078273074e000421f85d1089a25ec0bd82b1124628f41d58a428003000439b80028003000458f800280030094007805d00020b9c4648987002e035a000c00f00060e9c00782e7004a007c0018093000200b400785df01fe05ec27f8601031e113c0bf84350afe160c16f8a81154618d40194025804a2c6c012862712d90096012800f00ba0b9c50140258006003c1d3800f05ce007c0cc802d12da22cc06683a9002e14f200fc00f00ba02cc001800f0bf209cc00f800f00ba009400185f9121a22ac03380f312c900960078273004a000c2fc801f803e0006001866b000213fc168818f02e603b44a288f30c7a2532012c0030cd617e400f82d10049007e21f8601001d000e03a800f095e01740018a2b00f2003c25780030002007c0d2827700a9007e03c800f095e0174001801f00520adc4fb8851146222fc171822700e20c1c51e87ab03f6062c244839280ff10fc30040798052003c2578003000210fc08a860113ee291451e897b0732290a02ac15f13ed000e03a81790052003c02e8001095e000c0818157023e0f541e586db00aa18040b98627130e00044b689a5131e268c0d2850d04ee267202ac11f0902108c06e837b01f6030c1e3808902820d52001c00f056e00a42408011003212bc02e80550c0205cc03f80790002028c0668003019a02c40e5807108a102c642488b3141a2884171806b071e1362051c82b112625b44d2898f05c601ac183819d0f562d3c200407f801e180415b8011003205e402e83d50ba20cfc18c832b06f60db41c38691026610dc218816508ae197406a80cd130d015600782b700220064257805d087e015403cca49140601c41dc4055800201e406680550007000c0ee825702a101e641582e3006501560668217087601e402a850f143501e60008a0d14d20fe4531405580e2072a019c893131e10ec1838400805301d409b800f095e052c014803300aa024c007805d014601f451580790462248a03cc079107d01f64f8818912390156007805d00020154501805d14ae24bc2ef807d14a9015602a800f000201fc4248231102d01fe049805d01460b8c03c8231129a22042ef82c1060e0dda03cc2e3122a22cc18382ac80ab00040078a0d0bbe0b04534807d126d00ce0a5800f0052003c2578093001e0174051803300aa01e45018859125e104c4644079863a089c48a88b3024a) (q (ReplayFast.packedGroup 6 0x7c00d804112ba04044f44081801203ea020c02f001e00244e580d3107600544e08075136601c403e81aa801300bc4e0800f00a2277400489e300ea26cc020808113d6035c08a80b28103003c03a89b300820fa400f800903c2278a020c017002a228c58f883a805f01044e5857d13d6003c02889dd005e032c1c4856b13d100be2be8009005e278a020c57d001e00244f18041060e00ba020c57d13d601044f4805113ba003c03a89b300e202641c6895c80830acc00489e3093a07ea007c00f13d600244f1804b02d2272c15a8ab700a2277403a89b308521abc25089e91382034402084f7003d0106036802702c1003e00489e3009605a44e582b5156e01444ee8075136602044e08add13d2003c41d85f9003e01b401380e502c1003e02889dd0012278c0258169139602044e082b5156e2b744f4838909ce005417180210daa167c2a58041036a003c09482b1003e11f4451408180ea26cc126805113ba034400489e3009605a44e58081107600540108155114601a403c408180a227740688075136617e400f806d02e5014602e89cb0102014441d82e3002a01d44d9807112ba00ac00489e301ce14fc2d485610bbe27a2040c95d00ba272c00489e300ea26cc0258ab704fa1744170805f13820c644f489eb049a1082028c3a7003e257402e89cb0012278c2ef89e9071e1a0c18283071146196c0d280510df500be09488a2801301d44d98009005e012c04089cb02aa228c034805f13ba05344ae408180ea26cc004802f0096047400f81ad00ba2774069883b0fd203244e088a301a20f32017c075136601c4017883b010205444e5872b01490206017883b002a029418283071146196c0d2808b02ca02e439589cb063a0b8c01086e50ea100be052802f060a0c1c05f88a2805f034c4e5831d014a00bc03a89b300e20bcc2d5855102f613fc58f818f1146005c04080b900c60b7c014802b12b90296052883b014e2c7c45140a7814a20ec00f807513660c1c30a84bc814b007c1908075136606b4038801b014e272c11084b105c6054445185a3083e0c142ad818f06d20292053c01f001203d44f4801500ba277403a89b300e215f44e0810112b9002605389dd13d60024025895d01fa01744e583d5087e1804181827d13d20c6421089c0801301d44d98071014e277402e89cb0012007c0c182a1074e20ea0c1c0a713ba2574073c0cd00c22702053c9eb014e012c004801f01ce27a40e980fa81cf27ac053804b0012007c07380fb8e56272a073c075136611d418e85ad0ad62a1c4e0875101a2035c41d40a78012007c03a89b3056a029c4ae8a8b0e5620ec4e5801505c6136c321856b00d20efc0ea88a2814f27a4004801f01ca0ad44f58075136625741c683b50e562a2c4e089cb10761e2c0d088a3002601a415d4009814e00244ee80e5819e2572004c05d13960c94053800913d601d44d980fd030615fc54383dd09620b241c8883b05be120c0bd8434814f01d44d981ad00da02444f580a713ba01744e58027064a039c02580fd01ca0e8400b89e901f6228a07ec0751366092412685971381039e03a89b300ba272c01383f5002e228c0d0833312ba27042d1858b049a172c23580fd0375029e03a89b3035a27ac053804b06420f045678705053a27044f4824903f1029e4f580a7107601d44d981551146005c27f818f0296009c06989ca814f01d44d981ad00da1e3c3c6801b002a052c29f86e3032a099c2df8249049627040aa83c5114627a44ae80a70322039c1858327063608520d5c0f513d5012e0d5889f009627520d5cb1b13a906a600c814b003d012e00b8adb035627445a488350352271c00389bb0e56012a0d5c2e713a906a60d489d513b220d400a864b15b60d2c00389ad031e26ec12680d10e4e2c6c0fb41a993aa06a40d5872513a106ae2a7883505c60054325857d1376034429f8adb0df208440fb816507a6036a0d4c5a9106a06a44e882e30c62255a0d4c5a9106a0b8c3258649059505ce0bd87428097007c0d489ad003600f406886f9069605cc0b2807d031e227c02589d902960b8c0d589d282e720d400f801b01a200545488211135a06a433180790b7e0924233415989ba133c144863881bb14a40ec409d8aa605b410f820080cb076433a8065010701d40b6848f04460562032c1d915b62d4c06e808300ca13240f881730396027404184c900ca03740f88173039610fc0e784c501a214fc0f7807d0766253a0f7c2bb122d073e041806501ba07c40b9893d128624444a0824d085623ba0e5c4c50396073c49e887d1026059c49941cf81a2073c49d807d121d073e06881cf10360a844a441cf81a201f421c8912839700841e88815102613c440c41738992203448f887700261bac26d88e881bb076406e8173000e0e7c43b417382aa2c5432c890a81bb01940b681e70016132432d8145028e063c0fe824f01ba0b8c0f580cd129e245c0f7888282cf0c1c0a8415d8be610740a28147046e09ba076c41d0be60a140e7819f0289037640d8819101a202c36387ee8107020c05081c302da0574111869881432bf409f81670289020e21d818c80cb076c57b81d880a7124c229401f83b207d4041890902b60dd40e5890103e223ec03288ff003e025c1df80530b7216bc1a3887304d2037447c85451595007e0fa88fd0106) (ReplayFast.packedGroup 6 0x1a456d89b68017002421d809513c2002c02582b50c7e05540b48b1713da229c4e789c501a22d2441e802102c2019c034801f16ca26da005c00913c201e421d8009002a002c4e782b3010a046c58b89c500060344453830700b600744b0405b80e20bb429e832d0b0a0c64079860d036a0fbc0c9400b85da002c00181f7029a2582014c00b136e01c41718021005201164538b1b0011002e00589e700b601aa005c2c705da111c022805b13ce0b8c010800b114e0c1c156801f032e1b32005c00b063e1ebc00f400b80161eac182833c80b7002c171802102a20c7401483050ea2229c02d85a280d7021c4f382a100d604ec4534087858e0bb4223804480f32d2441e4045939e1e44453819b008a00ac4b04045809601ac183853f0b6a1d9402282f313ce01e400f4085936e065c1a5800880f306fc5a64077818a2632032c15312a5015e0de8091004e09b400d882280a70a5c15281c902e900e658d89ca806f000401b8009087a000401c80370dda021201bc0790072034401b82c7087a2d4c04784c9165a076c0c68b191606014c03b886b14ce0a8453a405380a6217c50688d1004201a40b0405387120c441b083a50bfa019201cc037058e15f421e803916a6023c26481db031a2c64021ca3d117e28c4428806b02cd00e6000857d087a00e415a83d9018e2c0c04489c080730004004857d000200e44d4813d024a098201cc57d000201e402586b90afa0004001889b002e00dc1f488fb007207844df4039800215f4001889b060e01ac00b8037063a0a8433f88330aae015a01bc001087a00dc02185c9001100de00080530afa10f45a98b2d02da076c0c68b03163200dc063808f066a03b201bc8bf14620c1c035816d099228ac51e8039022617cc076823b034e00dc2198319046501e6000857d087a01e4029808708a603ac2498a3680f303ac03c82c7165a00042be843d137a27cc264818d16a6023c26f884f146a22f40b38a2c80f30b1c596843d011613240b681db08a603ac0c68b0316a6124c04781e315fa02840fe85fd0da609943a480dd0126115403c83bf012e026418882e30d4e209a04cc2e310c9025e04b80cd03d6297c16b88da812f262c4ca80291121023e0b684c90fa6020422b81448117000421e8085056a017c1ec80c716062774044c5e30995021e000857d0086014c0db40438afa010c4dc40858006021459681f70096021c00f8053004e005c0458307008a16d4044853e8117014c3878387080d022606680d112b1021e0428b2d03ee012c02982c7087a021c1b080d1060e0024249850706961be410881a3095a077c12d809709fa0efc28a82ab09a1021e0298307002e021c0f089db0eca16ac2a8805702a220da02bc66b09fe061c02b818f0256043a043c725001102162738593165a07dc029814d110d01ee0048b4901f100de01b805d00f60b6416e405380a61b5c1598af70011014e0298042810305b402385ed0865014e369808115fa014c0b681db03ca099422b87d3149101e612d81ff051e045a029c43d00a601e2040c43d00a501e636980a104b62bf40cb81a50092063c264816d03b603ac0f281e303a209940fe801906d61154188853d0d021614109825f034e0a340bf81ff140a27fc4b28841077e1aea021c04300062272021c0eb1392034400484e700f2010c02540798a0e124c4e4843d060e2b6c37c8211069626ac256819f034609140ef8139012e13f41df8515055618b202bc25504b60b6a028cafd04c9013e14a828702c501260388b3280870ad44e784491632272a002c2b50006004444e8019002e01a400289cf0fd21f4c1ec844913720344004834b092601e422c827a800b000c44e8069002e0ad40088019000a01064dc800f800e0022002c0d100f9000e08f800f00820444095800302fa081c0ce80da800701042e2811f001e0444095813b163e068405b82550006106436c834b000a037c10383b680832c7c001811f008210240d2804908310106020800f008603040aa8b1f00060f9404283db02061c0c0934043823e010a024c0050cee150a020c1a50831003e58f8136800b10441f585428007068408f86fb0006017c1ea80ff0b8a04441d38281016e02b45734003823e1bec001837d06f600140618089001e04b40eb400f823e1bec001837d06f600140618089010e0e9c0d086b7096e044423c80b5030a09fc05b4005800a047c0d280b10289001602882b7069202840d28299013d000e09d840d03fa19bc11f81050efa1bec00c805d0342047c02783c708322c7c02080b9060a0d6435b8111047a09243328283077e0dbc14c83ed0936023c0008145006a02ac0258165020e000c0388a9b0b5a16c42988aa3000a26e44198151137d00160f68005019a01240074003935626a44a889b5000620c2027c40d0cde08fc37d804f048e050402b843680a31bec02e803a809f1df40d0840d04e2055c1e5866f0df6047c027810b03ae0222020c11f078e2c7c054808f15e20a64097402f8566034c020802f106205a400989b116ce10fc00f8067003614fc2f580090c5e0c8c58b89b5136e26a41f089508083033c4a8402f80ba26bc02580d3106200241a5818f060e001c4d480d10bee1cac00f400f903a109c545400980a2277407280751366003c038805113ba00bc4e080091396034c41d80150102)))) (q (q (ReplayFast.packedGroup 6 0x1444208003115600ac0228001135602744f780d10df20d2c5a28165031e071c06e4005805600040028529008900ae006804505da014415a800100ea27244ff809d0056289a022c00d149a015c0228a2b01a2055403a8a03119200dc034808f14ad00ae2fe802a80af00044e54045800219c44e5402b80ae011406e815500da00dc04781dd00550116006804480af00341b5405189920004025800d099201d44d58045800a2722019c17b0df2002200dc01b00f900c601a84b315fa037c02b8045015d00760238037003a10fc03581328057074401a801903c608440fe81e700ea00c4028803300562432028c0750d0214f4109858500a6280a023c25f038605ba01dc00d019a033c4de403380da019c0324031801a0dac3688a26805701a443c4029800226fa013c311002a20c2011c16d08a61b4c2278264801b0184173800d004601745154025800201ea011c00d004600a41738a3d02da12242ef80508047000403c802309921d52011c46300ba008c21f807f02da025457e8265168a051422b848d0265008e01182e71461008e5a9802305ce22fa011c31d004a01c4231801708b60c1c16f85350cfe0e1c2ab8027006205ac0118290804f010c24a80950d42011c1b784a907e1009603a8001135227dc24a8239099205b40a789f5107e196c4f882e30042116c454402380c6063c3b8401d88ae0202006c02916a600340488028801b00a400e805f0076009c01580330a662a1c01184c902da03ac02d8077001a177c11c8188801b01d402e800d004a283a006c5370b5e00342cd8075060e07a43b283bf108e287409082e301a9016e01480eb003a05b4264805f0076009c01580330a662a1c2a085e90b0a008c029807d0426117c02d860102e2088c09f807280b729ac43783070542016c53b405f804e007401985410b0a00a4037803300fe017c0a740778a8217a41c7821b0ac2130c16f81c480bf00ec00e8027005614cc5438423092a01d42e883190b822882019c02300ba01dc03f8405084612542e8831900be019c034801d0052009c03a80dd033200cc51083bb143500960128a0c80ef01d401482b70bfa024a011c0230052132425780751165008e013801d004615042c2802900df05b4029821300dd01ce078814280df0074013802b007603c40a3405384be17fc369402380520adc0368011006a037200ec029056e17f402e805300de00a443c84c900ba014c03a806f115601b40138023003a00a401d805f119a0c4403e406f82aa0076014801d00ba0adc03785fd021101be03a805d056e27f42fe806f0371007600e807500ba00a40298b5311550076029802900ba000c03983110ff2009c00e80530076017403e8037119901ce264802880cb000c45540578366070406f405381d6017403a80530076009c02b8065121a01cc02e807513fa06bc1838123140208e45014065831600a202bc2ed00ba01d4029806500ae2812032c07500ba12d420284951405015e59a844c80a701a4014803b011e00a402e805314b2017430081710106295a029c05d00d200a4013803b0436132442d801d002619ec340403380ea01a41398a228053000403c40278112009c0148089004e01d44b38053007600cc153808f132613e403b403380a60224013816d0c3e01da013c08b00ca037401d802700ca0c4404b805302be16a4036805d0116015c01984b1032a017c4174033804e01941888053012e017404580570076016404c82e309b20e1c36289a50066268204cc2b7105e127c07b409780ea09cc4b6408b968a019613980010011014e02e80891302261c02980331309014e01b81e700020194013805d10460054044898100ea259401d8989049a11945a288ea804f0224013808b00a608e44c740538bf20b8403a803309920b4427c805281170004264895a804f009c03a800109922542013c1e7004e00042648064804f009c00084c90c21009e01d83a70262009c30a814a8113022426480750116025c4b5823912d9025e0458097011200ec0388059013203ac4d04099847213e44d2408b812e0224045803b013201c41fa808f01d611c204cc075056e207c150806f0bfa239a04bc089012313241884089800201d44a88611011600ec004823912b602241fa408f82da14b402c408b80ba022c07589888117079c000806500ba01d44b2808b062205ac296408b83ce0004032805d00ea2594038803b00b301f400c82fb06721b9a01dc0cd00760b9c02e8986807700ec066805905ce263a02cc0cd006e0b9c02c82b70bfa000c03a86d301ba063c18f89a512da224c126830706bd016606682e70002257201dc43f019a0f5402c800100ba11342e8803b03e60fec12083a3075e1a844ae403b867e17441ea861906da0dec09a832b0806044406c8149028e115c37d805d0076186c040403b82f600ea044c0190df5021e06886b8810b00dc005407985ce0022035c309091a09d404d404f85660d2c0088b67031e06a2022c297009d00f6248815880530004025400b801201e4022806b0096002c4f3808500e200f4014801f021a105405d81ad06420cc2014c06b0096002c4f380290e56273a035c2b5087e10a40048015007a002c4f38495092e27844e280d100d6273c0428b67003e04342b7814a80d7002424a89e1092e2714068862f13da0554453802102c2) (q (ReplayFast.packedGroup 4 0xb441882e300421be41088165002a0dd40708105009a152c3b6859f0d1626d200ac02b000200b410886f9002e0054068800f000a004c418802105c60dfc4da83e70fae18bc01e850700960e1c0bb800a805b14a4015c0270002004c0078005002e212400482e303a21b4c0d2803512da015426d40278002004c0134015800200aa009c001099200ca007c6d700020024000800f002622640698831002a005c4d480d10e56007c159802d009606943d080ef15ee26c4046800a805b000400981551131004e0008012801f0004007402b801e26a200bc00d142a00340008529135d004e0068075005e26ba002c005005a23240168005000214a444e4005802619c400980050071004e0028001008100160008013006e002c0008013000a012c00b8009060e00ac1e0824d0fb9004e00b81e70992004a00bc00d149a003400085291391004e01b803901a2005c009802b000a00b4051852900b2295a01cc5291455005e425800d10ae0344002802b005a028c00b885903b6016457b885a805b00045a98038805701d4501800d00ea00144fe89ff000226ac015837502b6281c37c821106962c6c07183c102d6063c02488ab017a0464074402b801a01d44ff8001135602744f780d1000a27f40b681db15ee196c503802d1155001603a800505da) (ReplayFast.packedGroup 3 0x1bd200bc00100650056000800916360092008c017000200240aa843f004a00540008009000e00040048005056a046c00d800d001e0ad400f80050002004400c82ab059a164429f80691136229456f8886803f0004043401b801e003400089df0df2001c0bd89bd106e0934171825112b1005621f82b5000205a436080d3162e007c00d80150041006e0078001087e1b0400f806d056a2c5c0698169004e00a441c80d10035009e0078001087e0ad458b8087009d0086006800f137a20dc22089da802f00040424015801a000401d89588027003c03885850b6616f415f803e801f01d400b800f000a004c00080270056))) (q (ReplayFast.packedGroup 2 0x129401140078142132414a803080030044007800d002a000402580710012005c0098b1b069608440bc80071142063c4de8307006e002c12681810b0a15540d840138002012c00c8037001e0344000804b001609340094019801e01c4000803700160f040038b1b069608440bc889b031e0732009c0130ade) (q (ReplayFast.packedGroup 1 0xa5457e80370006001c06e806d02da078c36986f902ba0014004822300a6097c1898047003a161414585b3022e0efc02184c10a820bdc4c74009801a) (ReplayFast.packedGroup 0 0x10992003c18886710142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20300 : (runProg 6 (evenMask 217) (s20300,get4 s20300 0) p20300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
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
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6439 := (m.poolC false [18, 57] [63] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h77 h82 h98 h115 h116 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s20300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6728 u58 58),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1335 82),Z7656,(R u82 Z1335 82),(R u82 Z1335 82)⟩,(R u112 Z2435 112),Z3876⟩,⟨⟨Z270,(R Z6898 u58 58),Z270,Z270⟩,(R u96 Z1601 96),(R Z2839 u115 115),Z5309⟩,⟨⟨Z536,Z7100,Z536,Z536⟩,(R Z1922 u69 69),Z3156,Z5958⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z7362 u75 75),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R u74 Z2178 74),Z3521,Z6418⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6768 u75 75),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1401,(R Z7685 u58 58),Z1401,Z1401⟩,(R u112 Z2487 112),Z4825⟩,⟨⟨Z316,Z6964,Z316,Z316⟩,(R u96 Z1650 96),(R u113 Z2937 113),Z5550⟩,⟨⟨(R u77 (R u74 Z704 74) 77),Z7124,(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,Z1993,Z3262,Z6066⟩,⟨⟨(R u82 Z1138 82),(R Z7394 u75 75),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R Z2239 u75 75),Z3644,Z6464⟩⟩,⟨⟨⟨Z158,Z6820,Z158,Z158⟩,⟨(R u96 Z1452 96),Z7729,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u118 (R u113 Z2714 113) 118),Z4971⟩,⟨⟨Z382,Z6990,Z382,Z382⟩,(R u50 (R u34 Z1731 34) 50),(R (R Z3021 u51 51) u57 57),Z5671⟩,⟨⟨(R u82 Z920 82),Z7156,(R u82 Z920 82),(R u82 Z920 82)⟩,Z2024,Z3328,Z6126⟩,⟨⟨Z1191,(R Z7585 u58 58),Z1191,Z1191⟩,Z2312,Z3735,Z6532⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6862,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u77 Z1512 77),Z7802,(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u118 (R Z2785 u114 114) 118),Z5148⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z7034 u58 58),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u34 Z1819 34),(R u116 Z3087 116),Z5767⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z7331 u75 75),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,Z2083,Z3424,(R Z6246 u75 75)⟩,⟨⟨(R u96 Z1241 96),Z7617,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2364 48),Z3852,Z6648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z6735,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1348 82),Z7660,(R u82 Z1348 82),(R u82 Z1348 82)⟩,(R u112 Z2473 112),Z4512⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z6920 u75 75),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1605 96),(R u118 (R u116 Z2867 116) 118),Z5417⟩,⟨⟨(R Z591 u10 10),Z7106,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u118 Z1953 118),(R u118 Z3202 118),Z5982⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7369 u75 75),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,Z2203,Z3555,Z6434⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6775 u75 75),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1409 u75 75),Z7701,(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4859⟩,⟨⟨Z331,Z6971,Z331,Z331⟩,(R u96 Z1654 96),Z2988,Z5574⟩,⟨⟨(R Z748 u13 13),Z7137,(R Z748 u13 13),(R Z748 u13 13)⟩,Z2004,(R u112 (R u96 Z3300 96) 112),Z6086⟩,⟨⟨Z1160,Z7567,Z1160,Z1160⟩,(R u48 Z2254 48),Z3651,Z6480⟩⟩,⟨⟨⟨Z162,(R Z6826 u58 58),Z162,Z162⟩,⟨Z1466,(R Z7773 u58 58),Z1466,Z1466⟩,(R u113 Z2724 113),Z4998⟩,⟨⟨Z404,(R Z7006 u58 58),Z404,Z404⟩,(R (R Z1788 u33 33) u51 51),Z3035,Z5683⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z7169,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,(R u48 Z2038 48),Z3339,Z6140⟩,⟨⟨Z1195,Z7598,Z1195,Z1195⟩,Z2332,Z3763,(R Z6592 u58 58)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6878 u58 58),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1532 32),(R Z7816 u58 58),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2797,Z5226⟩,⟨⟨Z516,(R Z7057 u75 75),Z516,Z516⟩,(R u116 Z1854 116),Z3108,Z5827⟩,⟨⟨(R u82 Z1017 82),(R Z7336 u75 75),(R u82 Z1017 82),(R u82 Z1017 82)⟩,Z2112,Z3436,(R Z6262 u75 75)⟩,⟨⟨Z1255,(R Z7630 u58 58),Z1255,Z1255⟩,(R u112 Z2378 112),Z3856,Z6700⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z6740,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R u82 (R u74 Z1353 74) 82),Z7666,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,(R u112 Z2477 112),Z4742⟩,⟨⟨Z300,(R Z6925 u75 75),Z300,Z300⟩,(R u32 Z1636 32),(R u113 Z2921 113),Z5529⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z7111,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,(R u118 Z1960 118),Z3235,Z6022⟩,⟨⟨Z1098,(R Z7375 u75 75),Z1098,Z1098⟩,Z2217,Z3561,(R Z6440 u58 58)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6806,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1426 32),(R Z7709 u58 58),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4903⟩,⟨⟨(R Z348 u69 69),Z6978,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1658 96),(R Z2997 u114 114),Z5582⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7143,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2014,Z3317,Z6094⟩,⟨⟨Z1178,Z7574,Z1178,Z1178⟩,(R u112 Z2274 112),Z3666,Z6492⟩⟩,⟨⟨⟨Z173,(R Z6836 u58 58),Z173,Z173⟩,⟨(R u77 Z1500 77),(R Z7791 u58 58),(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u118 Z2769 118),Z5056⟩,⟨⟨(R u1 Z426 1),(R Z7013 u58 58),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1798,(R Z3050 u115 115),Z5697⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z7320 u75 75),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,(R u112 Z2061 112),Z3372,(R Z6158 u58 58)⟩,⟨⟨Z1199,Z7605,Z1199,Z1199⟩,(R u77 Z2337 77),Z3823,Z6616⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z6885 u75 75),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1556 96),(R Z7831 u58 58),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2816,Z5234⟩,⟨⟨Z520,(R Z7064 u75 75),Z520,Z520⟩,(R Z1893 u33 33),(R (R Z3131 u53 53) u57 57),Z5836⟩,⟨⟨(R u116 Z1024 116),(R Z7342 u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R Z2134 u73 73),Z3465,(R (R Z6284 u58 58) u75 75)⟩,⟨⟨Z1281,Z7635,Z1281,Z1281⟩,(R u48 Z2405 48),Z3862,(R Z6715 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z88,Z6746,Z88,Z88⟩,⟨Z1375,Z7672,Z1375,Z1375⟩,(R u112 Z2482 112),Z4776⟩,⟨⟨Z308,Z6959,Z308,Z308⟩,(R u96 Z1645 96),(R u113 Z2930 113),Z5540⟩,⟨⟨Z671,Z7117,Z671,Z671⟩,Z1977,Z3253,(R Z6038 u75 75)⟩,⟨⟨(R u118 Z1130 118),(R Z7381 u75 75),(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2229,Z3619,Z6450⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6814,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1444 96),Z7716,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u116 (R Z2680 u114 114) 116),Z4928⟩,⟨⟨Z353,Z6983,Z353,Z353⟩,(R u50 (R u34 Z1724 34) 50),Z3006,Z5586⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7150,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2018,Z3323,Z6118⟩,⟨⟨Z1186,Z7579,Z1186,Z1186⟩,(R u112 Z2285 112),Z3701,Z6520⟩⟩,⟨⟨⟨Z177,(R Z6853 u58 58),Z177,Z177⟩,⟨Z1507,Z7796,Z1507,Z1507⟩,(R u118 Z2780 118),Z5107⟩,⟨⟨(R u74 Z504 74),(R Z7019 u58 58),(R u74 Z504 74),(R u74 Z504 74)⟩,(R Z1814 u115 115),(R Z3077 u52 52),Z5727⟩,⟨⟨Z968,(R Z7325 u75 75),Z968,Z968⟩,(R u112 Z2071 112),Z3384,Z6166⟩,⟨⟨(R u96 Z1232 96),Z7611,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u77 Z2341 77),Z3828,Z6640⟩⟩,⟨⟨⟨Z256,Z6892,Z256,Z256⟩,⟨(R u32 Z1575 32),(R Z7852 u58 58),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2834 u115 115),Z5277⟩,⟨⟨Z528,Z7095,Z528,Z528⟩,Z1899,Z3150,Z5870⟩,⟨⟨(R u116 (R u82 Z1030 82) 116),(R Z7349 u75 75),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,(R u34 Z2141 34),Z3503,Z6404⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z7641,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u112 Z2430 112),Z3869,Z6722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6729,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u82 (R u74 Z1341 74) 82),(R Z7657 u58 58),(R u82 (R u74 Z1341 74) 82),(R u82 (R u74 Z1341 74) 82)⟩,(R u112 Z2436 112),Z3878⟩,⟨⟨Z272,Z6899,Z272,Z272⟩,(R u96 Z1602 96),Z2840,Z5312⟩,⟨⟨Z538,Z7103,Z538,Z538⟩,(R Z1923 u69 69),Z3157,Z5960⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7363 u75 75),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R u74 Z2181 74),Z3522,Z6420⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z6770 u75 75),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1404,(R Z7686 u58 58),Z1404,Z1404⟩,(R u113 Z2515 113),Z4840⟩,⟨⟨Z320,(R Z6968 u58 58),Z320,Z320⟩,(R u96 Z1651 96),(R u113 Z2939 113),Z5561⟩,⟨⟨(R u77 Z706 77),(R Z7125 u58 58),(R u77 Z706 77),(R u77 Z706 77)⟩,Z1995,Z3264,Z6070⟩,⟨⟨(R u118 (R u82 Z1139 82) 118),(R (R Z7395 u58 58) u75 75),(R u118 (R u82 Z1139 82) 118),(R u118 (R u82 Z1139 82) 118)⟩,(R Z2240 u75 75),Z3645,Z6466⟩⟩,⟨⟨⟨Z159,Z6821,Z159,Z159⟩,⟨(R u96 Z1456 96),(R Z7730 u58 58),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u113 Z2718 113),Z4978⟩,⟨⟨Z383,Z6991,Z383,Z383⟩,(R u50 (R u34 Z1732 34) 50),(R (R Z3023 u51 51) u57 57),Z5674⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z7157,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,Z2025,Z3331,Z6128⟩,⟨⟨Z1192,Z7586,Z1192,Z1192⟩,(R Z2319 u13 13),Z3739,Z6570⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z6866 u58 58),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1514,(R Z7812 u58 58),Z1514,Z1514⟩,Z2787,Z5189⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z7035 u58 58),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u34 Z1822 34),(R u116 Z3092 116),Z5782⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z7332 u75 75),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,(R (R Z2107 u33 33) u57 57),Z3427,(R Z6250 u75 75)⟩,⟨⟨(R u96 Z1244 96),(R Z7627 u58 58),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2375 112),Z3853,Z6652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6736,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u74 Z1349 74),Z7663,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u112 Z2474 112),Z4568⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z6921 u75 75),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1606 96),(R u116 Z2872 116),Z5524⟩,⟨⟨(R u74 Z606 74),Z7107,(R u74 Z606 74),(R u74 Z606 74)⟩,Z1954,Z3207,Z5986⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z7370 u75 75),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z2204,Z3557,Z6436⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6776 u58 58) u75 75),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1410 u75 75),(R Z7702 u58 58),(R Z1410 u75 75),(R Z1410 u75 75)⟩,(R u116 Z2671 116),Z4870⟩,⟨⟨Z333,Z6973,Z333,Z333⟩,(R u96 Z1655 96),(R Z2993 u114 114),Z5576⟩,⟨⟨(R u77 Z764 77),Z7138,(R u77 Z764 77),(R u77 Z764 77)⟩,Z2007,(R u112 (R u96 Z3306 96) 112),Z6088⟩,⟨⟨Z1161,Z7569,Z1161,Z1161⟩,(R u48 Z2261 48),Z3661,(R Z6484 u58 58)⟩⟩,⟨⟨⟨Z164,Z6830,Z164,Z164⟩,⟨Z1481,Z7778,Z1481,Z1481⟩,(R u113 Z2725 113),Z5001⟩,⟨⟨Z405,Z7007,Z405,Z405⟩,(R (R Z1789 u33 33) u51 51),(R Z3046 u115 115),Z5684⟩,⟨⟨Z936,(R Z7170 u58 58),Z936,Z936⟩,(R u48 Z2047 48),Z3351,Z6142⟩,⟨⟨Z1196,(R Z7602 u58 58),Z1196,Z1196⟩,(R u77 Z2334 77),Z3764,Z6594⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6881 u58 58),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1535 32),Z7817,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2807,Z5227⟩,⟨⟨Z517,(R Z7059 u75 75),Z517,Z517⟩,(R Z1866 u98 98),Z3109,Z5830⟩,⟨⟨(R u82 Z1018 82),(R Z7339 u75 75),(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z2115,Z3437,(R Z6266 u75 75)⟩,⟨⟨(R (R Z1278 u17 17) u57 57),(R Z7631 u58 58),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,(R u112 Z2385 112),Z3857,(R Z6708 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6741,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1360,Z7669,Z1360,Z1360⟩,(R u112 Z2479 112),Z4745⟩,⟨⟨Z302,(R (R Z6929 u58 58) u75 75),Z302,Z302⟩,(R u32 Z1642 32),(R u113 Z2924 113),Z5530⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z7114,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,(R u118 Z1966 118),Z3248,Z6028⟩,⟨⟨(R u118 Z1125 118),(R Z7376 u75 75),(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z2218,Z3566,Z6442⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6807,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u32 Z1431 32),Z7711,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4909⟩,⟨⟨(R Z349 u69 69),(R Z6979 u58 58),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2998 u114 114),Z5583⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7145,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2015,Z3319,Z6100⟩,⟨⟨Z1180,(R Z7575 u58 58),Z1180,Z1180⟩,(R u112 Z2275 112),Z3668,Z6498⟩⟩,⟨⟨⟨Z174,Z6838,Z174,Z174⟩,⟨Z1501,Z7792,Z1501,Z1501⟩,(R u118 Z2770 118),Z5061⟩,⟨⟨(R u74 Z497 74),Z7014,(R u74 Z497 74),(R u74 Z497 74)⟩,Z1800,(R Z3051 u115 115),Z5704⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7321 u75 75),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,(R u112 Z2065 112),Z3375,(R Z6160 u58 58)⟩,⟨⟨Z1200,Z7608,Z1200,Z1200⟩,Z2338,Z3824,Z6622⟩⟩,⟨⟨⟨Z247,Z6888,Z247,Z247⟩,⟨(R u96 Z1558 96),Z7832,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2822,Z5249⟩,⟨⟨Z522,(R (R Z7065 u58 58) u75 75),Z522,Z522⟩,(R (R Z1894 u33 33) u53 53),Z3132,Z5837⟩,⟨⟨(R u82 Z1027 82),(R Z7344 u75 75),(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R Z2135 u73 73),Z3498,(R Z6286 u75 75)⟩,⟨⟨Z1287,Z7636,Z1287,Z1287⟩,(R u48 Z2411 48),Z3863,Z6718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z6747,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1376,(R Z7682 u58 58),Z1376,Z1376⟩,(R u112 Z2483 112),Z4778⟩,⟨⟨Z309,Z6960,Z309,Z309⟩,(R u96 Z1646 96),(R u113 Z2933 113),Z5541⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z7119,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,Z1987,Z3255,Z6050⟩,⟨⟨(R u118 Z1131 118),(R Z7382 u75 75),(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2236,Z3632,Z6452⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z6815 u58 58),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u96 Z1446 96),Z7717,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u118 (R u113 Z2708 113) 118),Z4931⟩,⟨⟨Z354,Z6984,Z354,Z354⟩,(R u50 (R u34 Z1726 34) 50),Z3009,Z5597⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7151,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2019,Z3325,Z6120⟩,⟨⟨Z1187,Z7580,Z1187,Z1187⟩,(R u112 Z2286 112),Z3703,(R Z6524 u58 58)⟩⟩,⟨⟨⟨Z186,Z6855,Z186,Z186⟩,⟨(R u77 Z1508 77),Z7799,(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u118 (R Z2781 u114 114) 118),Z5114⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z7020,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R Z1815 u115 115),(R (R Z3078 u52 52) u58 58),Z5730⟩,⟨⟨Z979,(R Z7328 u75 75),Z979,Z979⟩,(R u112 Z2073 112),Z3385,Z6168⟩,⟨⟨(R u96 Z1235 96),Z7614,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2342,Z3829,(R Z6642 u58 58)⟩⟩,⟨⟨⟨Z261,Z6893,Z261,Z261⟩,(R u32 Z1582 32),(R Z2835 u115 115),Z5279⟩,⟨⟨Z529,Z7096,Z529,Z529⟩,Z1911,Z3152,Z5871⟩,⟨⟨(R u116 (R u82 Z1031 82) 116),(R (R Z7350 u58 58) u75 75),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,(R u74 Z2166 74),Z3505,Z6406⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z7642,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u112 Z2432 112),Z3870,Z6723⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6730,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1342 82),Z7658,(R u82 Z1342 82),(R u82 Z1342 82)⟩,(R u112 Z2437 112),Z3885⟩,⟨⟨Z289,Z6900,Z289,Z289⟩,(R u96 Z1603 96),(R Z2865 u52 52),Z5357⟩,⟨⟨Z565,(R Z7104 u58 58),Z565,Z565⟩,Z1924,(R (R Z3184 u54 54) u58 58),(R Z5966 u75 75)⟩,⟨⟨Z1070,(R Z7366 u75 75),Z1070,Z1070⟩,(R Z2183 u98 98),Z3524,Z6422⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6771 u75 75),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1407 u75 75),Z7697,(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u113 Z2516 113),Z4843⟩,⟨⟨Z323,Z6969,Z323,Z323⟩,(R u96 Z1652 96),Z2942,Z5564⟩,⟨⟨(R u74 Z715 74),Z7126,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1996,(R u48 (R u32 Z3274 32) 48),Z6074⟩,⟨⟨(R u118 (R u82 Z1140 82) 118),(R (R Z7396 u58 58) u75 75),(R u118 (R u82 Z1140 82) 118),(R u118 (R u82 Z1140 82) 118)⟩,(R Z2241 u75 75),Z3647,Z6468⟩⟩,⟨⟨⟨Z160,Z6822,Z160,Z160⟩,⟨(R u96 Z1457 96),(R Z7731 u58 58),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u113 Z2719 113),Z4993⟩,⟨⟨Z401,Z7001,Z401,Z401⟩,(R u34 (R Z1734 u33 33) 34),(R (R Z3025 u51 51) u57 57),Z5679⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R Z7167 u58 58),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,Z2027,Z3333,Z6134⟩,⟨⟨Z1193,Z7587,Z1193,Z1193⟩,(R u77 Z2328 77),Z3756,Z6574⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6867,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1520 32),Z7814,(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2795,Z5213⟩,⟨⟨Z513,(R Z7055 u75 75),Z513,Z513⟩,(R u116 Z1850 116),Z3101,Z5785⟩,⟨⟨Z989,(R Z7334 u75 75),Z989,Z989⟩,(R (R Z2108 u33 33) u57 57),Z3428,(R Z6252 u75 75)⟩,⟨⟨(R u96 Z1247 96),Z7628,(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2376 112),Z3854,(R Z6692 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6737,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z7664 u58 58),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,(R u112 Z2475 112),Z4720⟩,⟨⟨(R Z297 u69 69),(R Z6923 u75 75),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1607 96),(R u118 (R u116 Z2878 116) 118),Z5526⟩,⟨⟨(R Z616 u75 75),Z7109,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u118 Z1958 118),Z3211,Z5998⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z7373 u75 75),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z2205,Z3559,(R Z6437 u58 58)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6777 u75 75),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1411 u75 75),Z7705,(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u116 Z2672 116),Z4882⟩,⟨⟨Z344,Z6974,Z344,Z344⟩,(R u96 Z1656 96),(R Z2994 u114 114),Z5577⟩,⟨⟨(R u77 Z765 77),Z7141,(R u77 Z765 77),(R u77 Z765 77)⟩,Z2009,(R u112 (R u96 Z3309 96) 112),(R Z6090 u58 58)⟩,⟨⟨Z1164,Z7570,Z1164,Z1164⟩,(R u112 Z2269 112),Z3663,Z6486⟩⟩,⟨⟨⟨Z165,Z6831,Z165,Z165⟩,⟨Z1484,(R Z7779 u58 58),Z1484,Z1484⟩,(R u113 Z2726 113),Z5030⟩,⟨⟨(R u1 Z420 1),Z7008,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1791 u33 33) u51 51),(R Z3047 u115 115),Z5692⟩,⟨⟨(R Z957 u17 17),(R Z7171 u58 58),(R Z957 u17 17),(R Z957 u17 17)⟩,(R u48 Z2050 48),Z3352,Z6154⟩,⟨⟨Z1197,Z7603,Z1197,Z1197⟩,Z2335,Z3820,Z6602⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6882 u58 58),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u96 Z1546 96),(R Z7827 u58 58),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R Z2810 u51 51) u53 53),Z5229⟩,⟨⟨Z518,(R Z7060 u75 75),Z518,Z518⟩,Z1871,Z3115,Z5831⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),(R (R Z7340 u58 58) u75 75),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,(R Z2131 u73 73),Z3452,(R Z6280 u75 75)⟩,⟨⟨(R (R Z1279 u17 17) u57 57),Z7632,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,(R u112 Z2387 112),Z3859,Z6712⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z6744,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1370,(R Z7670 u58 58),Z1370,Z1370⟩,(R u112 Z2480 112),Z4758⟩,⟨⟨Z303,(R Z6930 u75 75),Z303,Z303⟩,(R u96 Z1643 96),(R u113 Z2927 113),Z5531⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R Z7115 u58 58),(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,(R u118 Z1970 118),Z3250,Z6030⟩,⟨⟨(R u82 Z1127 82),(R Z7379 u75 75),(R u82 Z1127 82),(R u82 Z1127 82)⟩,Z2226,Z3595,Z6444⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1432 32),Z7714,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4912⟩,⟨⟨(R Z350 u69 69),Z6980,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u113 (R u65 Z1704 65) 113),Z2999,Z5584⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7148,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2016,Z3320,(R Z6106 u75 75)⟩,⟨⟨Z1181,Z7576,Z1181,Z1181⟩,(R u112 Z2279 112),Z3670,Z6502⟩⟩,⟨⟨⟨Z175,Z6848,Z175,Z175⟩,⟨(R u77 Z1502 77),(R Z7794 u58 58),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u118 Z2775 118),Z5064⟩,⟨⟨(R u74 Z498 74),Z7015,(R u74 Z498 74),(R u74 Z498 74)⟩,Z1809,Z3052,Z5706⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z7323 u75 75),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R u112 Z2067 112),Z3378,Z6162⟩,⟨⟨(R u32 Z1221 32),(R Z7609 u58 58),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u77 Z2339 77),Z3825,Z6624⟩⟩,⟨⟨⟨Z249,Z6889,Z249,Z249⟩,⟨(R u96 Z1560 96),(R Z7849 u58 58),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2827,Z5252⟩,⟨⟨Z524,(R Z7066 u75 75),Z524,Z524⟩,(R (R Z1896 u33 33) u53 53),Z3135,Z5859⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),(R Z7345 u75 75),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,Z2136,Z3500,(R Z6288 u75 75)⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z7639,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u112 Z2428 112),Z3866,Z6719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6766 u75 75),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1380,Z7683,Z1380,Z1380⟩,(R u112 Z2484 112),Z4818⟩,⟨⟨Z310,Z6962,Z310,Z310⟩,(R u96 Z1647 96),(R u113 Z2934 113),Z5543⟩,⟨⟨(R Z697 u10 10),Z7120,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1989,Z3260,Z6054⟩,⟨⟨(R u82 Z1133 82),(R (R Z7392 u58 58) u75 75),(R u82 Z1133 82),(R u82 Z1133 82)⟩,(R Z2237 u75 75),Z3641,Z6458⟩⟩,⟨⟨⟨Z141,Z6817,Z141,Z141⟩,⟨(R u96 Z1450 96),(R Z7727 u58 58),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u118 (R u113 Z2712 113) 118),Z4957⟩,⟨⟨Z378,Z6985,Z378,Z378⟩,(R u50 (R u34 Z1728 34) 50),Z3018,Z5662⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7154,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2020,Z3326,Z6122⟩,⟨⟨Z1189,Z7581,Z1189,Z1189⟩,(R u112 Z2287 112),Z3704,Z6526⟩⟩,⟨⟨⟨Z187,Z6856,Z187,Z187⟩,⟨(R u77 Z1509 77),(R Z7800 u58 58),(R u77 Z1509 77),(R u77 Z1509 77)⟩,(R u118 (R Z2782 u114 114) 118),Z5132⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z7021,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R Z1817 u115 115),(R u116 Z3080 116),Z5731⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7329 u58 58) u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u112 Z2074 112),Z3388,(R Z6242 u75 75)⟩,⟨⟨(R u96 Z1236 96),(R Z7615 u58 58),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2360 48),Z3830,(R Z6644 u58 58)⟩⟩,⟨⟨⟨Z262,Z6894,Z262,Z262⟩,(R u96 Z1599 96),(R Z2836 u115 115),Z5286⟩,⟨⟨Z531,Z7098,Z531,Z531⟩,(R Z1919 u69 69),Z3153,Z5872⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z7351 u75 75),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,(R u74 Z2169 74),Z3506,Z6408⟩,⟨⟨Z1307,Z7652,Z1307,Z1307⟩,(R u112 Z2433 112),Z3874,Z6724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6732 u75 75),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 (R u74 Z1347 74) 82),Z7659,(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,(R u48 Z2471 48),Z4392⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R Z6919 u75 75),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1604 96),(R (R Z2866 u52 52) u54 54),Z5362⟩,⟨⟨Z590,Z7105,Z590,Z590⟩,(R u34 Z1931 34),(R u118 Z3189 118),Z5978⟩,⟨⟨(R Z1090 u81 81),(R (R Z7367 u58 58) u75 75),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z2189,Z3525,Z6424⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6772 u75 75),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,Z7698,Z1408,Z1408⟩,(R u113 Z2518 113),Z4848⟩,⟨⟨Z326,Z6970,Z326,Z326⟩,(R u96 Z1653 96),Z2979,Z5565⟩,⟨⟨Z724,Z7127,Z724,Z724⟩,Z1997,(R u48 (R u32 Z3283 32) 48),Z6076⟩,⟨⟨Z1148,(R Z7397 u75 75),Z1148,Z1148⟩,(R u48 Z2248 48),Z3649,Z6478⟩⟩,⟨⟨⟨Z161,Z6825,Z161,Z161⟩,⟨(R u96 Z1458 96),Z7772,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u113 Z2720 113),Z4996⟩,⟨⟨Z403,Z7005,Z403,Z403⟩,Z1765,Z3026,Z5681⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z7168,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,Z2028,Z3337,Z6138⟩,⟨⟨Z1194,Z7597,Z1194,Z1194⟩,(R u77 Z2330 77),Z3759,Z6586⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1521 32),(R Z7815 u58 58),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2796,Z5223⟩,⟨⟨Z515,(R Z7056 u75 75),Z515,Z515⟩,(R u116 Z1852 116),Z3105,Z5825⟩,⟨⟨(R u82 Z1016 82),(R Z7335 u75 75),(R u82 Z1016 82),(R u82 Z1016 82)⟩,(R (R Z2109 u33 33) u57 57),Z3430,(R Z6258 u75 75)⟩,⟨⟨Z1254,Z7629,Z1254,Z1254⟩,(R u112 Z2377 112),Z3855,Z6696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1351 82),Z7665,(R u82 Z1351 82),(R u82 Z1351 82)⟩,(R u112 Z2476 112),Z4732⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z6924 u75 75),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1608 96),(R u118 (R u116 Z2879 116) 118),Z5527⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z7110,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,Z1959,Z3222,(R Z6020 u58 58)⟩,⟨⟨Z1095,(R (R Z7374 u58 58) u75 75),Z1095,Z1095⟩,Z2209,Z3560,(R Z6439 u58 58)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6778 u75 75),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1412 u75 75),Z7708,(R Z1412 u75 75),(R Z1412 u75 75)⟩,(R u116 Z2674 116),Z4900⟩,⟨⟨(R Z347 u69 69),Z6975,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1657 96),(R Z2996 u114 114),Z5580⟩,⟨⟨(R Z775 u75 75),(R Z7142 u58 58),(R Z775 u75 75),(R Z775 u75 75)⟩,Z2013,(R u112 (R u96 Z3310 96) 112),(R Z6092 u58 58)⟩,⟨⟨Z1167,Z7571,Z1167,Z1167⟩,(R u112 Z2273 112),Z3665,Z6488⟩⟩,⟨⟨⟨Z172,Z6832,Z172,Z172⟩,⟨(R Z1490 u13 13),Z7781,(R Z1490 u13 13),(R Z1490 u13 13)⟩,(R u118 Z2764 118),Z5053⟩,⟨⟨(R u1 Z421 1),Z7009,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1796,(R Z3049 u115 115),Z5694⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z7172,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u112 Z2058 112),Z3359,Z6156⟩,⟨⟨Z1198,Z7604,Z1198,Z1198⟩,(R u77 Z2336 77),Z3821,Z6614⟩⟩,⟨⟨⟨(R u1 Z207 1),Z6883,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1547 96),(R Z7830 u58 58),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R Z2813 u51 51) u53 53),Z5231⟩,⟨⟨Z519,(R Z7061 u75 75),Z519,Z519⟩,(R (R Z1892 u33 33) u53 53),Z3121,Z5834⟩,⟨⟨(R u116 Z1022 116),(R Z7341 u75 75),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R Z2133 u73 73),Z3456,(R (R Z6282 u58 58) u75 75)⟩,⟨⟨(R (R Z1280 u17 17) u57 57),Z7634,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,(R u112 Z2388 112),Z3860,Z6713⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6745 u58 58),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1374,Z7671,Z1374,Z1374⟩,(R u112 Z2481 112),Z4775⟩,⟨⟨Z304,(R Z6931 u75 75),Z304,Z304⟩,(R u96 Z1644 96),(R u113 Z2928 113),Z5538⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z7116,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,(R Z1972 u98 98),Z3252,Z6032⟩,⟨⟨(R u118 (R u82 Z1128 82) 118),(R (R Z7380 u58 58) u75 75),(R u118 (R u82 Z1128 82) 118),(R u118 (R u82 Z1128 82) 118)⟩,Z2227,Z3613,Z6448⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1440 96),(R Z7715 u58 58),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4915⟩,⟨⟨(R Z352 u69 69),Z6981,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u113 (R u65 Z1705 65) 113),Z3005,Z5585⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7149 u58 58),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2017,Z3321,(R Z6108 u75 75)⟩,⟨⟨Z1184,Z7577,Z1184,Z1184⟩,(R u112 Z2281 112),Z3699,Z6506⟩⟩,⟨⟨⟨Z176,Z6849,Z176,Z176⟩,⟨(R u77 Z1506 77),(R Z7795 u58 58),(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u118 Z2776 118),Z5067⟩,⟨⟨(R u74 Z501 74),Z7018,(R u74 Z501 74),(R u74 Z501 74)⟩,(R Z1812 u115 115),(R Z3075 u58 58),Z5707⟩,⟨⟨Z967,(R Z7324 u75 75),Z967,Z967⟩,(R u112 Z2070 112),Z3380,Z6164⟩,⟨⟨(R u96 Z1229 96),Z7610,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u77 Z2340 77),Z3827,Z6626⟩⟩,⟨⟨⟨Z251,Z6890,Z251,Z251⟩,⟨(R u96 Z1561 96),Z7851,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2829,Z5254⟩,⟨⟨Z525,(R Z7067 u75 75),Z525,Z525⟩,(R (R Z1897 u33 33) u53 53),Z3143,Z5862⟩,⟨⟨(R u82 Z1029 82),(R Z7346 u75 75),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u34 Z2138 34),Z3501,Z6402⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7640 u58 58),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u112 Z2429 112),Z3868,Z6720⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6767 u75 75),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1397,Z7684,Z1397,Z1397⟩,(R u112 Z2485 112),Z4822⟩,⟨⟨Z314,Z6963,Z314,Z314⟩,(R u96 Z1648 96),(R u113 Z2936 113),Z5547⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z7121,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,Z1990,Z3261,Z6058⟩,⟨⟨(R u118 (R u82 Z1134 82) 118),(R Z7393 u75 75),(R u118 (R u82 Z1134 82) 118),(R u118 (R u82 Z1134 82) 118)⟩,(R Z2238 u75 75),Z3642,Z6462⟩⟩,⟨⟨⟨Z152,Z6818,Z152,Z152⟩,⟨(R u96 Z1451 96),Z7728,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u118 (R u113 Z2713 113) 118),Z4970⟩,⟨⟨Z380,(R Z6989 u58 58),Z380,Z380⟩,(R u50 (R u34 Z1729 34) 50),(R (R Z3020 u51 51) u57 57),Z5666⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7155 u58 58),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2022,Z3327,Z6124⟩,⟨⟨Z1190,Z7584,Z1190,Z1190⟩,Z2295,Z3706,Z6528⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z6860 u58 58),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u77 Z1511 77),Z7801,(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u118 (R Z2783 u114 114) 118),Z5137⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R Z7031 u58 58),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,Z1818,(R u116 Z3086 116),Z5764⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z7330 u75 75),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R u112 Z2076 112),Z3397,(R Z6244 u75 75)⟩,⟨⟨(R u96 Z1238 96),Z7616,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2362 48),Z3831,Z6646⟩⟩,⟨⟨⟨Z269,Z6897,Z269,Z269⟩,(R u96 Z1600 96),(R Z2838 u115 115),Z5291⟩,⟨⟨Z534,Z7099,Z534,Z534⟩,(R Z1920 u69 69),Z3155,Z5954⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z7352 u75 75),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R u74 Z2172 74),Z3519,Z6414⟩,⟨⟨(R (R (R Z1333 u10 10) u18 18) u58 58),Z7653,(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,(R u112 Z2434 112),Z3875,Z6727⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20300 ok20300)
