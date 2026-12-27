import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s35135 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 7305676355290286866468) (lf 57349)) (node (lf 1417261) (lf 981886984287633466) (lf 1417261) (lf 1417261)) (node (lf 126457663258823) (lf 9371873840927309676616) (lf 126457663258823) (lf 126457663258823)) (node (lf 9445732885817342951584) (lf 909805199181824008) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 918828892453707914) (lf 3342675) (lf 9224281857446180896810) (lf 918828892453707914)) (node (lf 8855234388183685070992) (lf 6862900443329807499280) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131406606491847) (lf 738667307118895116) (lf 131406606491847) (lf 131406606491847)) (node (lf 140203773485263) (lf 9224317867551502254088) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252200188107194376) (lf 783715955024183312) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16577454263) (lf 9371873816738053865500) (lf 16577454263) (lf 16577454263)) (node (lf 1761367) (lf 747687700647411745) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 9076897039547911536652) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3557105701) (lf 810740302842593320) (lf 3557105701) (lf 3557105701)) (node (lf 12684992669) (lf 9150404811357684154414) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1107983372787269665) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186097745982) (lf 1126010967047487562) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4764803079) (lf 3457327) (lf 9002902910864219226148) (lf 4764803079)) (node (lf 12684992653) (lf 981896879892283468) (lf 12684992653) (lf 12684992653)) (node (lf 50033081294923) (lf 9372062994310682837068) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 9076464691784659927048) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090458612408332) (lf 3539297) (lf 9002902918560800620594) (lf 10035389090458612408332)) (node (lf 1482805) (lf 6346382606463792283672) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1071933685786066956) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161131920359472) (lf 945833996469288972) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12550660235) (lf 756694357796782104) (lf 12550660235) (lf 12550660235)) (node (lf 12416639129) (lf 7600869293167915466782) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1107975676944629796) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 801730903155294244) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1324083581899038726) (lf 837764099630121004) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12819325087) (lf 9371927869829187059758) (lf 12819325087) (lf 12819325087)) (node (lf 14832738461) (lf 1157540566511796298) (lf 14832738461) (lf 14832738461)) (node (lf 1056889) (lf 6125057704176870785044) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294652559497) (lf 3440961) (lf 9076897052742051069988) (lf 900812294652559497)) (node (lf 131403384971431) (lf 1135023665269669972) (lf 131403384971431) (lf 131403384971431)) (node (lf 12249052440094493458444) (lf 9372081013107238862932) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925291) (lf 7748380183268449107976) (lf 1925291) (lf 1925291))) (node (node (lf 5570207763) (lf 3309943) (lf 9002920943954426413126) (lf 5570207763)) (node (lf 103915996995749) (lf 8855148807692109463576) (lf 103915996995749) (lf 103915996995749)) (node (lf 50033618231379) (lf 97866065387570) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 9076464693983683182604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684861581) (lf 734173611149213724) (lf 12684861581) (lf 12684861581)) (node (lf 138001394393267) (lf 8043618178033072422952) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973286937) (lf 141298385092646) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 1098969578073915430) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 57727112241161) (lf 981880387217866798) (lf 57727112241161) (lf 57727112241161)) (node (lf 96718788214909369626001440) (lf 9150422830154240180278) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 134151224066152) (lf 14967070879) (lf 14967070879)) (node (lf 3416479) (lf 9076563777573532024852) (lf 3416479) (lf 3416479)))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 9076870032243798425638) (lf 24740957921293)) (node (lf 3288703017) (lf 1144052854756982908) (lf 3288703017) (lf 3288703017)) (node (lf 52232104534087) (lf 738665108095639560) (lf 52232104534087) (lf 52232104534087)) (node (lf 138554170245292) (lf 9076599799773481287688) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 116560313385109) (lf 3441021) (lf 1108016358136594536) (lf 116560313385109)) (node (lf 9002857885867424645268) (lf 7379409283991684235292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 141303619895412) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 7453286323483111211020) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270367) (lf 774708756708950046) (lf 270367) (lf 270367)) (node (lf 4094124077) (lf 9150666016837537234984) (lf 4094124077) (lf 4094124077)) (node (lf 12765696389844770185290) (lf 93467146256426) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2072701) (lf 1071954577379409970) (lf 2072701) (lf 2072701))) (node (node (lf 828755251310133384) (lf 1144013272338382900) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9445588753034933305504) (lf 9371846811632964010042) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 663585) (lf 6124949611188743929864) (lf 663585) (lf 663585)) (node (lf 3473689) (lf 1107966880113295380) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155655) (lf 3408169) (lf 9076563786369625047076) (lf 155655)) (node (lf 97318390292645) (lf 1144016570873266234) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259986953) (lf 9371909869724328706120) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 1098956383531728904) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431691) (lf 3424599) (lf 9224317886243199926314) (lf 113809185431691)) (node (lf 1378133375436881971) (lf 9297870661063897497616) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125297862) (lf 765700456734605324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 1125974681821446152) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416393353) (lf 900809545336029200) (lf 12416393353) (lf 12416393353)) (node (lf 3825655861) (lf 9372080982320913285148) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 801730904430362660) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805995245751) (lf 765693310043242516) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3557072901) (lf 918826693899681832) (lf 3557072901) (lf 3557072901)) (node (lf 4228341815) (lf 8855337970971087274030) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 909835987185123398) (lf 6241820701) (lf 6241820701)) (node (lf 140204578889919) (lf 1108000966584483922) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 909817291662245924) (lf 40133852274697)) (node (lf 61026184060971) (lf 1144026466477916236) (lf 61026184060971) (lf 61026184060971)) (node (lf 1486237360290619402) (lf 9298122896727891165262) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7584161865) (lf 6567779555349635563528) (lf 7584161865) (lf 7584161865))) (node (node (lf 114908697059469) (lf 3309935) (lf 8781560004074392862770) (lf 114908697059469)) (node (lf 33538661834789) (lf 7526974227183351070744) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 81373390184468) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 1107963583054921740) (lf 16174948529) (lf 16174948529))) (node (node (lf 102265185861770) (lf 819744752580083736) (lf 102265185861770) (lf 102265185861770)) (node (lf 16711622837) (lf 9372026940224896368670) (lf 16711622837) (lf 16711622837)) (node (lf 14967038151) (lf 1157562554194542628) (lf 14967038151) (lf 14967038151)) (node (lf 113643749955258445145505848) (lf 90169483788324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 127005338443943) (lf 954857689941966892) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114325175) (lf 9372062977818008420398) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 1157560357721391178) (lf 6376087631) (lf 6376087631)) (node (lf 2105593) (lf 7748371182666264117268) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033517067) (lf 3547567) (lf 7305712385186817523750) (lf 5033517067)) (node (lf 131403384938639) (lf 1117010366271782998) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 9298239996915272777818) (lf 1679563) (lf 1679563)) (node (lf 16846250187) (lf 9076545756577952743432) (lf 16846250187) (lf 16846250187))) (node (node (lf 29139004497941) (lf 3473785) (lf 9224317901636362715206) (lf 29139004497941)) (node (lf 134702322573461) (lf 7379454317788934766616) (lf 134702322573461) (lf 134702322573461)) (node (lf 1522266157846519826) (lf 111061480095818) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 68727597867061) (lf 7748371178268217606156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 157236471267359) (lf 810737553593761820) (lf 157236471267359) (lf 157236471267359)) (node (lf 105015911276715) (lf 9150485872852442087464) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885015) (lf 1157559255793827878) (lf 16711885015) (lf 16711885015)) (node (lf 1702429936633724986) (lf 891806194237751338) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 89464347826477860678582280) (lf 1144009973803499566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1564833) (lf 9371864823832450269238) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 141303753916520) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 7748434233061047418900) (lf 3547567) (lf 3547567)))) (node (node (node (lf 42334217805837) (lf 3375437) (lf 7453286339975785627690) (lf 42334217805837)) (node (lf 7583703081) (lf 6346364587667236257808) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300615) (lf 945844441561317384) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 891787499989942280) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14429905049) (lf 3359103) (lf 14429905049) (lf 14429905049)) (node (lf 11437512784544570728498) (lf 9150296715071022415900) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 119311307530389) (lf 738671705165406228) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041812513849524) (lf 9076599801972504543244) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1319071) (lf 900809546275553310) (lf 1319071) (lf 1319071)) (node (lf 4094074909) (lf 9371765739143089799212) (lf 4094074909) (lf 4094074909)) (node (lf 14967070931) (lf 1157560355573907498) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025498824769596) (lf 909835985910054982) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 32438747504683) (lf 954863187500105782) (lf 32438747504683) (lf 32438747504683)) (node (lf 1736904) (lf 9298086856935755857978) (lf 1736904) (lf 1736904)) (node (lf 1827025) (lf 7748263089678137262088) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 9224470996535902896148) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1327242) (lf 3162411) (lf 7748434241857140441124) (lf 1327242)) (node (lf 12684992683) (lf 963880282359513160) (lf 12684992683) (lf 12684992683)) (node (lf 14564270279) (lf 9371927884122838220872) (lf 14564270279) (lf 14564270279)) (node (lf 958569) (lf 6124985639985762959368) (lf 958569) (lf 958569))) (node (node (lf 113810124955787) (lf 3440987) (lf 9224443987032766529578) (lf 113810124955787)) (node (lf 102816619602099) (lf 9371765723749927010320) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125265038) (lf 891789696731193356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762365821102) (lf 9224479997138087886856) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119309428007061) (lf 963859940119330832) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825639465) (lf 7379454321087469649950) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 945846092506480676) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968363734) (lf 945837295138390036) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 94569275629730) (lf 981877088682983464) (lf 94569275629730) (lf 94569275629730)) (node (lf 4228309039) (lf 9150512897748741242926) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 141300532576326) (lf 14832853205) (lf 14832853205)) (node (lf 140204310257855) (lf 135249460641896) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 9002956954059747770404) (lf 92919001391241)) (node (lf 11142328850567662002218) (lf 1080977171206242382) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 129207314800843) (lf 9371927887421373104206) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047028777) (lf 738665112659066888) (lf 7047028777) (lf 7047028777))) (node (node (lf 97316510998665) (lf 3457393) (lf 1071954575231877170) (lf 97316510998665)) (node (lf 64324987412517) (lf 9371648634557661675544) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 90170759168036) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 6272559594774731063308) (lf 16443662547) (lf 16443662547))) (node (node (lf 119859250970762) (lf 927831143637172248) (lf 119859250970762) (lf 119859250970762)) (node (lf 9150418326558640242840) (lf 6715398561528040243240) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1777753) (lf 1157522971909570598) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 1125990076326559780) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1035927981128999074) (lf 1144008874291871788) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 516157) (lf 9371864822732938641460) (lf 516157) (lf 516157)) (node (lf 8523604055) (lf 1157555960211685458) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 9076536755975767752724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624254603) (lf 3293511) (lf 9076599816266155704358) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1117012565295038554) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432077) (lf 9372081016405773746266) (lf 14027432077) (lf 14027432077)) (node (lf 15772262573) (lf 765686710423339016) (lf 15772262573) (lf 15772262573))) (node (node (lf 46732801122309) (lf 3219847) (lf 945866979402203210) (lf 46732801122309)) (node (lf 103915996881045) (lf 9371873814539030609944) (lf 103915996881045) (lf 103915996881045)) (node (lf 119861130461395) (lf 10805690472) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727329169461) (lf 9002758782482003574796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1564831) (lf 954852741669879836) (lf 1564831) (lf 1564831)) (node (lf 16845889723) (lf 9150512894450206359592) (lf 16845889723) (lf 16845889723)) (node (lf 14564368537) (lf 1157522972178006058) (lf 14564368537) (lf 14564368537)) (node (lf 139105067032763) (lf 1071950179332898858) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 92919941079177) (lf 918833290969448500) (lf 92919941079177) (lf 92919941079177)) (node (lf 1548449) (lf 9298140897932261146678) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 1157562559160598638) (lf 778333) (lf 778333)) (node (lf 3408145) (lf 9002902902068126203924) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112711552835723) (lf 3359055) (lf 9002812842170206535722) (lf 112711552835723)) (node (lf 11879702673) (lf 8043465042451602014224) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 1098966828892192776) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 8781559980984648679432) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 117659959279768) (lf 3473791) (lf 117659959279768) (lf 117659959279768)) (node (lf 16577405111) (lf 9371702679952213475356) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319253) (lf 945844442366623764) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827109511223) (lf 9002920912068589207564) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351843) (lf 963859941058854942) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 9372080991117006307372) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 1157536166854606898) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598973) (lf 1098987170259959878) (lf 16980598973) (lf 16980598973))) (node (node (lf 1342104577880973322) (lf 1116992774085738550) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 47834057990151) (lf 9371927876426256826426) (lf 47834057990151) (lf 47834057990151)) (node (lf 1810641) (lf 9076428662987640897544) (lf 1810641) (lf 1810641)) (node (lf 3408159) (lf 7305658340891777351716) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1409392645) (lf 3309867) (lf 9076599815166644076580) (lf 1409392645)) (node (lf 11879686285) (lf 1135017068199903304) (lf 11879686285) (lf 11879686285)) (node (lf 14027399305) (lf 9372062992111659581512) (lf 14027399305) (lf 14027399305)) (node (lf 16577847527) (lf 7748299118475156291592) (lf 16577847527) (lf 16577847527))) (node (node (lf 927837190414786698) (lf 3440993) (lf 7453376416366379712562) (lf 927837190414786698)) (node (lf 837769598330101922) (lf 9372026932528314974224) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 5436465225) (lf 945844441829752844) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161132323209296) (lf 765690011374141452) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14698143901) (lf 1134996725959720976) (lf 14698143901) (lf 14698143901)) (node (lf 8120639529) (lf 9297915704756752678942) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 1098968476816801825) (lf 16577667287) (lf 16577667287)) (node (lf 9372063017957162926262) (lf 1107966881724022804) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724216359) (lf 1144006675268616232) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341871) (lf 9298113871936450363438) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1157559257941311558) (lf 14832804045) (lf 14832804045)) (node (lf 9445881518900173848766) (lf 1126030758256787566) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 92369178460297) (lf 3522875) (lf 1107975676206317604) (lf 92369178460297)) (node (lf 131403519221927) (lf 963886879429279828) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053962173398212746) (lf 9372062995410194464846) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66527500509225) (lf 9224110701968642834440) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252850316) (lf 3211639) (lf 9003083062545895768114) (lf 7674638256168252850316)) (node (lf 93091568025198314593222676) (lf 6641539518842936737816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 93468018163745) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 7748299120674179547148) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020239958028) (lf 1080953530968047640) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11585104751533025091634) (lf 9297942731852075089960) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973401625) (lf 1157536166049300518) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410315055288) (lf 909818393724010534) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 31338833174565) (lf 900815593925050414) (lf 31338833174565) (lf 31338833174565)) (node (lf 499745) (lf 9372026952319524274228) (lf 499745) (lf 499745)) (node (lf 8523603999) (lf 1157560358258262098) (lf 8523603999) (lf 8523603999)) (node (lf 3293443) (lf 7453250299084138692628) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1400971) (lf 3457353) (lf 9076743931454231822374) (lf 1400971)) (node (lf 3288719405) (lf 1135039058432458864) (lf 3288719405) (lf 3288719405)) (node (lf 1679501) (lf 17247830049) (lf 1679501) (lf 1679501)) (node (lf 16980222125) (lf 7748434226463977652232) (lf 16980222125) (lf 16980222125))) (node (node (lf 117110136316053) (lf 3342715) (lf 9224444004624952574026) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 9372080980121890029592) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 130851414220910) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 7748398199865981878284) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14966841503) (lf 1116982328255512604) (lf 14966841503) (lf 14966841503)) (node (lf 16845856939) (lf 9371909852132142661672) (lf 16845856939) (lf 16845856939)) (node (lf 9150562459341049888920) (lf 1157536166317735978) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034555501134010) (lf 891810592284262450) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 101716168319113) (lf 981883685752750132) (lf 101716168319113) (lf 101716168319113)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 778273) (lf 1157562559697469558) (lf 778273) (lf 778273)) (node (lf 3522833) (lf 9002956945263654748180) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112711552966797) (lf 3195219) (lf 9002902914162754109482) (lf 112711552966797)) (node (lf 16174686381) (lf 6198817656675055681552) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 78074721083404) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058031) (lf 945830695518486536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10330428900450345582600) (lf 734172510832263184) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 135801968418983) (lf 9371783744745506291740) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443482325) (lf 1098966829697499156) (lf 16443482325) (lf 16443482325)) (node (lf 1684412239320891446) (lf 1098955282677825548) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1351717) (lf 1134996726899245086) (lf 1351717) (lf 1351717)) (node (lf 16980091067) (lf 9371756733043346669614) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675210) (lf 141299190399026) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243729007) (lf 111060204716106) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8633913991695816810658) (lf 918836589504331834) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1468220762757849094) (lf 9298276008120105762874) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2105561) (lf 747675612596191240) (lf 2105561) (lf 2105561)) (node (lf 3522847) (lf 9002758795676143108132) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 7748398213060121411620) (lf 90117)) (node (lf 33538124898341) (lf 1080966176089964602) (lf 33538124898341) (lf 33538124898341)) (node (lf 126458200129735) (lf 8043744296414825070664) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925351) (lf 945833996200853512) (lf 1925351) (lf 1925351))) (node (node (lf 918828892453732493) (lf 3391829) (lf 945849387216158762) (lf 918828892453732493)) (node (lf 1466419) (lf 7822131135164449013776) (lf 1466419) (lf 1466419)) (node (lf 122609439662223) (lf 738678858970333196) (lf 122609439662223) (lf 122609439662223)) (node (lf 131407411798191) (lf 1071931485487693832) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 10268876937) (lf 810737552788455440) (lf 10268876937) (lf 10268876937)) (node (lf 16577388711) (lf 9298113862040845713436) (lf 16577388711) (lf 16577388711)) (node (lf 48934106587207) (lf 1157516374705487908) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204444672183) (lf 9224470992137856385036) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 2751766533) (lf 819747502097350696) (lf 2751766533) (lf 2751766533)) (node (lf 16980091053) (lf 9297978763947629002798) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 1157560356110778418) (lf 6241869853) (lf 6241869853)) (node (lf 115457138711701987074490430) (lf 115458251227218) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 9076689887159191650340) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 1080976071694614604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 50033081278475) (lf 9372081008709192351820) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 9224038644374604775432) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090458612408328) (lf 3424613) (lf 9076689894855773044786) (lf 10035389090458612408328)) (node (lf 31339638579237) (lf 6420169582758764707864) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 1157559254048997388) (lf 5436448785) (lf 5436448785)) (node (lf 16175194321) (lf 78074721665036) (lf 16175194321) (lf 16175194321))) (node (node (lf 14698143883) (lf 774708756306296856) (lf 14698143883) (lf 14698143883)) (node (lf 16711622839) (lf 7896017198347805163550) (lf 16711622839) (lf 16711622839)) (node (lf 14430134471) (lf 1157560355171254308) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445950943320) (lf 891802895702868004) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1324087979945549830) (lf 900814494413422636) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 17114325179) (lf 9150666020136072118318) (lf 17114325179) (lf 17114325179)) (node (lf 16980353181) (lf 141300801011786) (lf 16980353181) (lf 16980353181)) (node (lf 1056881) (lf 6272631656766815633428) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1138699) (lf 3473729) (lf 9224471005331995918372) (lf 1138699)) (node (lf 131404458746027) (lf 1144030864524427348) (lf 131404458746027) (lf 131404458746027)) (node (lf 1495245659191222284) (lf 9150666042126304673878) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16846282987) (lf 747672311913824264) (lf 16846282987) (lf 16846282987))) (node (node (lf 5570453523) (lf 3408249) (lf 945864780378947654) (lf 5570453523)) (node (lf 134702859460787) (lf 9150296712871999160344) (lf 134702859460787) (lf 134702859460787)) (node (lf 1522266157846528083) (lf 141299190710322) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2007157) (lf 9224038646573628030988) (lf 2007157) (lf 2007157))) (node (node (lf 14832345229) (lf 756694358065217564) (lf 14832345229) (lf 14832345229)) (node (lf 12685107371) (lf 9297996775047603634216) (lf 12685107371) (lf 12685107371)) (node (lf 8120901657) (lf 1071947981584711718) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 1107976777328672806) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 26940786647049) (lf 1080959579020197934) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564861) (lf 9297996782744185028662) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 141303619682408) (lf 14967038159) (lf 14967038159)) (node (lf 3449251) (lf 9224137730163476873236) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42333143965709) (lf 3260747) (lf 9076897053841562697766) (lf 42333143965709)) (node (lf 3288702993) (lf 5756068777307456864272) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556295) (lf 747672307484598280) (lf 61028197556295) (lf 61028197556295)) (node (lf 138554572898476) (lf 9224173752363426136072) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 116560313417877) (lf 3473789) (lf 1126030756914511976) (lf 116560313417877)) (node (lf 1499191) (lf 7600770212876601507868) (lf 1499191) (lf 1499191)) (node (lf 12544308438262711230484) (lf 135250735906934) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1135043461982863572) (lf 7748434228663000907788) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 270365) (lf 783715955963707422) (lf 270365) (lf 270365)) (node (lf 4094124061) (lf 9372026945722454507560) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 141298653528106) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619420) (lf 1098976175143682098) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 828759099802173576) (lf 900819991971561526) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14295867593) (lf 9371864826031473524794) (lf 14295867593) (lf 14295867593)) (node (lf 106390194915959185433296928) (lf 6272523563778688778248) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490073) (lf 1125981278891212820) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3424553) (lf 9224137738959569895460) (lf 155659)) (node (lf 11879686315) (lf 918844286085726280) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877768) (lf 8855419050058031251528) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1925283) (lf 1107963582786486280) (lf 1925283) (lf 1925283))) (node (node (lf 96217938927759) (lf 3473751) (lf 1071950177185366058) (lf 96217938927759)) (node (lf 1378131176279400466) (lf 9371702673355143708688) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8191291231262545068174) (lf 1157518572118163468) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762366017742) (lf 9003083039456151584776) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14563877001) (lf 918823943845543952) (lf 14563877001) (lf 14563877001)) (node (lf 3825655849) (lf 6346436652957855711262) (lf 3825655849) (lf 3825655849)) (node (lf 12617996333166656897094) (lf 891802890870751265) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204310323383) (lf 801722107062272020) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773132750418941878276) (lf 927833893154439208) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4228341807) (lf 9371846805035894243374) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 1157536168196784198) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824415) (lf 1126015365093998674) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 40134926016521) (lf 3326259) (lf 9002920925262728740900) (lf 40134926016521)) (node (lf 34637770743847) (lf 954876381639639118) (lf 34637770743847) (lf 34637770743847)) (node (lf 120410416455883) (lf 9371909873022863589454) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161833) (lf 7305649318299359805448) (lf 7584161833) (lf 7584161833))) (node (node (lf 97316511015049) (lf 3375473) (lf 9076707909254282559538) (lf 97316511015049)) (node (lf 33538661834773) (lf 7600761203478323494936) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448525) (lf 88520619311124) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731607728) (lf 1125977981564436492) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 119857371906186) (lf 837759151089598488) (lf 119857371906186) (lf 119857371906186)) (node (lf 12416524441) (lf 9372080983420424912926) (lf 12416524441) (lf 12416524441)) (node (lf 16577716439) (lf 765703206922960934) (lf 16577716439) (lf 16577716439)) (node (lf 113643749955257345633878072) (lf 1071946880798015524) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 127005875314855) (lf 963864889196724268) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819226783) (lf 9372080992216517935150) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 1157562556744679498) (lf 8523604059) (lf 8523604059)) (node (lf 2105585) (lf 738671709728833556) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9597722763) (lf 3211591) (lf 7748434242956652068902) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 1135024764781297750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13758980237) (lf 9372026973210245202010) (lf 13758980237) (lf 13758980237)) (node (lf 16846250155) (lf 9224119709167897591816) (lf 16846250155) (lf 16846250155))) (node (node (lf 46731190542357) (lf 3506553) (lf 1071965570348154950) (lf 46731190542357)) (node (lf 101716973625493) (lf 9371702677753190219800) (lf 101716973625493) (lf 101716973625493)) (node (lf 120410953392339) (lf 141300801323082) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121131061) (lf 9076536751577721241612) (lf 8121131061) (lf 8121131061))) (node (node (lf 1288081174635479071) (lf 900809546141335580) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 12819325107) (lf 9371846801737359360040) (lf 12819325107) (lf 12819325107)) (node (lf 14564384921) (lf 1157560355305472038) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140443) (lf 909820592747266090) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 89464347826477860678565896) (lf 819754099167117364) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 2105535) (lf 8855364996966898057270) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 141304022384744) (lf 14966972575) (lf 14966972575)) (node (lf 3383707) (lf 801722104512135188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 86321394720907) (lf 3391821) (lf 7748434245155675324458) (lf 86321394720907)) (node (lf 7583703057) (lf 6420151563962208682000) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967755) (lf 74773770280968) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 9002902895471056437256) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14429905055) (lf 3383707) (lf 14429905055) (lf 14429905055)) (node (lf 101717107957927) (lf 9371657643955939688476) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804051) (lf 747686058761961492) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982617780) (lf 891789699013197836) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1319069) (lf 918823944785068062) (lf 1319069) (lf 1319069)) (node (lf 8389107765) (lf 8855364991469339918380) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356811) (lf 1157562554597195818) (lf 138003676356811) (lf 138003676356811)) (node (lf 16980599029) (lf 945864782929084486) (lf 16980599029) (lf 16980599029))) (node (node (lf 1342104577880981547) (lf 963870386754863158) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1736908) (lf 9371873833230728282170) (lf 1736908) (lf 1736908)) (node (lf 2105567) (lf 630578721601978376) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 9224480003735157653524) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 872488965) (lf 3195179) (lf 801730900605157412) (lf 872488965)) (node (lf 11611234445) (lf 981894680869027912) (lf 11611234445) (lf 11611234445)) (node (lf 13490512009) (lf 9298239987019668127816) (lf 13490512009) (lf 13490512009)) (node (lf 860197) (lf 6567707497755597504520) (lf 860197) (lf 860197))) (node (node (lf 113811198697611) (lf 3318163) (lf 9076897056040585953322) (lf 113811198697611)) (node (lf 133602945179827) (lf 9371846788543219826704) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092016033906830) (lf 891801246301208588) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762097385646) (lf 666610819571810316) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7969822190145161560200) (lf 981874338628845584) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825639449) (lf 7600815249972386922526) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 1157540563961659428) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957968363702) (lf 81373390766100) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 98967322140834) (lf 1080956280485314600) (lf 98967322140834) (lf 98967322140834)) (node (lf 4228309023) (lf 9298086850338686091310) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1071965573770756166) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099734106334) (lf 137448483930216) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 110511187435657) (lf 3359035) (lf 9076743930354720194596) (lf 110511187435657)) (node (lf 97318524510375) (lf 1117005968225271886) (lf 97318524510375) (lf 97318524510375)) (node (lf 1053962173398221003) (lf 9150666037728258162766) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642313) (lf 8781388844198808289288) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114910844559497) (lf 3482023) (lf 1098976173398753330) (lf 114910844559497)) (node (lf 64324987412501) (lf 6198817661073102192664) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027432137) (lf 90169483993124) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 6567707499954620760076) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 954852741401444376) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 7600842277067709333544) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 891803996489564198) (lf 5973401685) (lf 5973401685)) (node (lf 136905641107641) (lf 765703205647892518) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1035927981531652258) (lf 810743601377476654) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 516153) (lf 8855364995867386429492) (lf 516153) (lf 516153)) (node (lf 6376054815) (lf 1098993768604794962) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 9224110708565712601108) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1171595) (lf 3342663) (lf 891803992664358950) (lf 1171595)) (node (lf 8781505959783715618958) (lf 1135026963804553306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027432077) (lf 9372063014101892137072) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 9002776794681489833992) (lf 16980517069) (lf 16980517069))) (node (node (lf 83418980840614172431630340) (lf 3244411) (lf 9076743951245441122378) (lf 83418980840614172431630340)) (node (lf 134702859460773) (lf 9371900836136794882072) (lf 134702859460773) (lf 134702859460773)) (node (lf 133055269994707) (lf 17248141416) (lf 133055269994707) (lf 133055269994707)) (node (lf 7852433461) (lf 6567806579146423091212) (lf 7852433461) (lf 7852433461))) (node (node (lf 1826975) (lf 963859940924637212) (lf 1826975) (lf 1826975)) (node (lf 12550824107) (lf 9371873823335123632168) (lf 12550824107) (lf 12550824107)) (node (lf 16711885001) (lf 891806195512819754) (lf 16711885001) (lf 16711885001)) (node (lf 140204578791611) (lf 1098971777097170986) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 97318121824393) (lf 927840490224205876) (lf 97318121824393) (lf 97318121824393)) (node (lf 2105533) (lf 9371927874227233570870) (lf 2105533) (lf 2105533)) (node (lf 778329) (lf 1108019657409740916) (lf 778329) (lf 778329)) (node (lf 3440913) (lf 909808495569223700) (lf 3440913) (lf 3440913)))) (node (node (node (lf 95118293082253) (lf 3408207) (lf 9076599818465178959914) (lf 95118293082253)) (node (lf 16174686383) (lf 9297843639466133225488) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967695) (lf 1157559253780561928) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 9002920909869565952008) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14362787992) (lf 3506559) (lf 14362787992) (lf 14362787992)) (node (lf 105015642841255) (lf 7600842270470639566876) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443449557) (lf 1157540562887917588) (lf 16443449557) (lf 16443449557)) (node (lf 66528440148023) (lf 945832894541742092) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1368227) (lf 981874339568369694) (lf 1368227) (lf 1368227)) (node (lf 12685107381) (lf 7822230230848925761582) (lf 12685107381) (lf 12685107381)) (node (lf 14698569931) (lf 945853789087875122) (lf 14698569931) (lf 14698569931)) (node (lf 16980549853) (lf 1107994369514717254) (lf 16980549853) (lf 16980549853))) (node (node (lf 102816082665643) (lf 1135007172595253302) (lf 102816082665643) (lf 102816082665643)) (node (lf 1468220762757857351) (lf 9150666026733141884986) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 9224002615577585745928) (lf 2105565) (lf 2105565)) (node (lf 3440927) (lf 7748380198661611896868) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 2483134469) (lf 3326251) (lf 9224173767756588924964) (lf 2483134469)) (node (lf 103915460010125) (lf 1144024267454660680) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270217) (lf 9372081006510169096264) (lf 14564270217) (lf 14564270217)) (node (lf 16040911047) (lf 666607518621007880) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837191354318991) (lf 3473761) (lf 7748524321546269409330) (lf 927837191354318991)) (node (lf 1089971177462849698) (lf 9372062961325334003728) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 7583965263) (lf 1157540562351046668) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323209264) (lf 801718808393170956) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 12550643851) (lf 1144003925214478352) (lf 12550643851) (lf 12550643851)) (node (lf 8120639513) (lf 6641611579735509680158) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 1098968479837356068) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372058511608756486326) (lf 1125981280233537556) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 25841275035655) (lf 783720904101576748) (lf 25841275035655) (lf 25841275035655)) (node (lf 8523341855) (lf 8855419035764380090414) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1157560357452955718) (lf 16980353237) (lf 16980353237)) (node (lf 2105473) (lf 1108019658282156148) (lf 2105473) (lf 2105473)))) (node (node (node (lf 109961364504713) (lf 3350935) (lf 1125990074984235044) (lf 109961364504713)) (node (lf 131403519221903) (lf 981901277938794580) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 9372081009808703979598) (lf 1679437) (lf 1679437)) (node (lf 1958123) (lf 6567788562548890320904) (lf 1958123) (lf 1958123))) (node (node (lf 7674638256168252850312) (lf 3228023) (lf 9076870038840868192306) (lf 7674638256168252850312)) (node (lf 101716973740197) (lf 6862900447727854010392) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 93469294051370) (lf 14027399313) (lf 14027399313)) (node (lf 16846315731) (lf 666609717644263436) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736230924) (lf 1116982327987077144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11585104751533025091626) (lf 9371729708147047514152) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901717) (lf 945847192018108454) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410180837560) (lf 945847190743040038) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 22542605918217) (lf 927837191689322542) (lf 22542605918217) (lf 22542605918217)) (node (lf 466993) (lf 9372062981116543303732) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1157562557281550418) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 7748398204264028389396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1663115) (lf 3490121) (lf 1071947978162110502) (lf 1663115)) (node (lf 3288719401) (lf 1144046257687216240) (lf 3288719401) (lf 3288719401)) (node (lf 14832738445) (lf 1157502079175065608) (lf 14832738445) (lf 14832738445)) (node (lf 138554573144268) (lf 801715507442368520) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 117110136348821) (lf 3375485) (lf 9076897073632771997770) (lf 117110136348821)) (node (lf 9002857885867424759956) (lf 6198817663272125448220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369429) (lf 141303217242222) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104933028053) (lf 765688909446594572) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14966579343) (lf 1134996726765027356) (lf 14966579343) (lf 14966579343)) (node (lf 9224227824150620029098) (lf 8855419032465845207080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 945849391041364010) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 909824990793777202) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6789194545579406164104) (lf 1080962877555081268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 639588122027458568) (lf 761945) (lf 761945)) (node (lf 3178773) (lf 9076743921558627172372) (lf 3178773) (lf 3178773)))) (node (node (node (lf 774704907479523466) (lf 3227987) (lf 9224263843047671382058) (lf 774704907479523466)) (node (lf 11879653521) (lf 6346391609265000529936) (lf 11879653521) (lf 11879653521)) (node (lf 131406606491851) (lf 88520216641548) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 8781596009781667708936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330573015638421438472) (lf 734173610343907344) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16577388723) (lf 9371846795140289593372) (lf 16577388723) (lf 16577388723)) (node (lf 14832803989) (lf 1157559254585868308) (lf 14832803989) (lf 14832803989)) (node (lf 1684415537855774774) (lf 1107962482066784268) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 29140078370853) (lf 1144003926154002462) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685058221) (lf 7379517380278345973806) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1157555958064201778) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747998) (lf 1071967771518943306) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8633859947400709554314) (lf 927843788759089210) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118211393167559) (lf 9372062984415078187066) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 765690011105705992) (lf 1777825) (lf 1777825)) (node (lf 3178789) (lf 9076545771971115532324) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 765702103586127908) (lf 155653)) (node (lf 24741897609229) (lf 1116994973108994106) (lf 24741897609229) (lf 24741897609229)) (node (lf 126458200178887) (lf 8855401035659521736776) (lf 126458200178887) (lf 126458200178887)) (node (lf 1990887) (lf 78074453229576) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3359063) (lf 9002956957358282653738) (lf 87420906365067)) (node (lf 32439284441139) (lf 7895918111459421437968) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405532684431) (lf 1157515273583230988) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 1098953083654569992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12416393365) (lf 819744752043212816) (lf 12416393365) (lf 12416393365)) (node (lf 9076653869361651925158) (lf 9372026939125384740892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470535) (lf 765702099425329185) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905775308983) (lf 738671712278970388) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3557138469) (lf 837761900606865448) (lf 3557138469) (lf 3557138469)) (node (lf 16980091037) (lf 9371783754641110941742) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1157562555134066738) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889967) (lf 1071972169565454418) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1122313) (lf 3227955) (lf 9224263839749136498724) (lf 1122313)) (node (lf 1433647) (lf 1117004868713644108) (lf 1433647) (lf 1433647)) (node (lf 1486230763086635018) (lf 8043744299713359953998) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1108016365720617126) (lf 6125057697579801018376) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 82209907429036952849055752) (lf 3211631) (lf 7748542335944778924082) (lf 82209907429036952849055752)) (node (lf 31339638579221) (lf 6862891440528599253016) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965257) (lf 1157560353560641548) (lf 7583965257) (lf 7583965257)) (node (lf 16175194289) (lf 1071934786035892236) (lf 16175194289) (lf 16175194289))) (node (node (lf 14698373279) (lf 783715955561054232) (lf 14698373279) (lf 14698373279)) (node (lf 12416622761) (lf 8855256897381701435422) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 1125990074983677985) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445950943288) (lf 909817294212382756) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1324087980348203014) (lf 918828892922937388) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819292335) (lf 9372026949020989390894) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1157555959674814538) (lf 1826911) (lf 1826911)) (node (lf 2105599) (lf 6567779561946705330196) (lf 2105599) (lf 2105599)))) (node (node (node (lf 2885787659) (lf 3506497) (lf 7305676356389798494246) (lf 2885787659)) (node (lf 131403384971407) (lf 981902377450422358) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432139) (lf 9372026971011221946454) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 8781397851398063046664) (lf 16040943819) (lf 16040943819))) (node (node (lf 1220629) (lf 3424633) (lf 9002956972751445442630) (lf 1220629)) (node (lf 99517816152213) (lf 9297870665461944008728) (lf 99517816152213) (lf 99517816152213)) (node (lf 1522263958689046546) (lf 108862456840262) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 8389599349) (lf 7305649320498383061004) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615890572) (lf 774708756574732316) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138001394393259) (lf 9371783751342576058408) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384981) (lf 1157555957258895398) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 1125991175838187558) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 57727112224777) (lf 1116988376039227438) (lf 57727112224777) (lf 57727112224777)) (node (lf 1564857) (lf 9371783759039157452854) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 135247849914401) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 7305712375291212873748) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42334217707533) (lf 3293515) (lf 9224471006431507546150) (lf 42334217707533)) (node (lf 7583703085) (lf 5829855753602429288464) (lf 7583703085) (lf 7583703085)) (node (lf 12322920488879407095882) (lf 1157533965012746248) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999))) (node (node (lf 12282224793) (lf 3506557) (lf 1126035154961088616) (lf 12282224793)) (node (lf 34638307680295) (lf 7895918118056491204636) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368595) (lf 141303754113142) (lf 14564368595) (lf 14564368595)) (node (lf 1135043461982863540) (lf 801717706465624076) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 270361) (lf 810737553727979550) (lf 270361) (lf 270361)) (node (lf 8389107771) (lf 9372062974519473537064) (lf 8389107771) (lf 8389107771)) (node (lf 16846135515) (lf 1157555957527330858) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 1107983374398439474) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828759099802157192) (lf 918834390481076278) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14228750536) (lf 8043708259921224646714) (lf 14228750536) (lf 14228750536)) (node (lf 1827037) (lf 6567671468958578475016) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 9003083046053221351444) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1161938600137375748) (lf 3506473) (lf 7305712384087305895972) (lf 1161938600137375748)) (node (lf 103915460059301) (lf 927851485340483656) (lf 103915460059301) (lf 103915460059301)) (node (lf 12101532535098593320968) (lf 9150566955237920948296) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1990819) (lf 1125977981296001032) (lf 1990819) (lf 1990819))) (node (node (lf 113810124972175) (lf 3359067) (lf 1107978974741200938) (lf 113810124972175)) (node (lf 1378133375302656018) (lf 7600842263873569800208) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8781587041621250719886) (lf 801729253753634828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762366017710) (lf 9224443968341068857352) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14564139161) (lf 927831143100301328) (lf 14564139161) (lf 14564139161)) (node (lf 3825655833) (lf 6420223629252828135454) (lf 3825655833) (lf 3825655833)) (node (lf 12618104422856315822162) (lf 1157533966891794468) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310192311) (lf 891794099609845780) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 954855490918711336) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 7896134300734210031662) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 945864784204152902) (lf 6241755165) (lf 6241755165)) (node (lf 140204578824383) (lf 130851414065256) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 9076707901557701165092) (lf 40134926082057)) (node (lf 61026049810471) (lf 963883580894396494) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813212455051) (lf 8855419053356566134862) (lf 113813212455051) (lf 113813212455051)) (node (lf 8121032777) (lf 7453223270889304653832) (lf 8121032777) (lf 8121032777))) (node (node (lf 114908697059465) (lf 3408241) (lf 945853785262669874) (lf 114908697059465)) (node (lf 64325524299827) (lf 7895909108658213191704) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448521) (lf 81373390970900) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 6051198665889813790732) (lf 16577896691) (lf 16577896691))) (node (node (lf 119859250970780) (lf 900809545872900120) (lf 119859250970780) (lf 119859250970780)) (node (lf 16711622825) (lf 6420241649148895789096) (lf 16711622825) (lf 16711622825)) (node (lf 16577650887) (lf 1157518573862993958) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554777) (lf 1098968478562287652) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 819750800968704162) (lf 1080958479508570156) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 17114325167) (lf 9371765743541136310324) (lf 17114325167) (lf 17114325167)) (node (lf 6376087583) (lf 115459526295634) (lf 6376087583) (lf 6376087583)) (node (lf 3162371) (lf 8781388850795878055956) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155211) (lf 3227975) (lf 801732000116785190) (lf 1155211)) (node (lf 8781505959783715651750) (lf 1144031964036055126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980237) (lf 9298276025712291807322) (lf 13758980237) (lf 13758980237)) (node (lf 15772246187) (lf 6567806576947399835656) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 3539321) (lf 1126008766681907270) (lf 46732801155093)) (node (lf 134702591025317) (lf 9371765728147973521432) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605092925651) (lf 115459526606930) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528305913909) (lf 6272640659568023879692) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1288081174635479071) (lf 918823944650850332) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 138001528610995) (lf 9371864816135868874792) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 1157562554328760358) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140411) (lf 945849389766295594) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 97318121824421) (lf 837768497676632116) (lf 97318121824421) (lf 97318121824421)) (node (lf 1548473) (lf 9371900852629469298742) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 1157559260625666158) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 9224173758960495902740) (lf 3178761) (lf 3178761)))) (node (node (node (lf 95117487743115) (lf 3457357) (lf 801734199140040746) (lf 95117487743115)) (node (lf 11879702701) (lf 6641512492847125954576) (lf 11879702701) (lf 11879702701)) (node (lf 114912858300559) (lf 141296371826696) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 9224263824355973709832) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12215107736) (lf 3408255) (lf 12215107736) (lf 12215107736)) (node (lf 12416639155) (lf 6346436651858344083484) (lf 12416639155) (lf 12416639155)) (node (lf 16443416787) (lf 1157533965818052628) (lf 16443416787) (lf 16443416787)) (node (lf 2023543) (lf 9002902897670079692812) (lf 2023543) (lf 2023543))) (node (node (lf 1319065) (lf 927831144039825438) (lf 1319065) (lf 1319065)) (node (lf 4094009373) (lf 9371873825534146887724) (lf 4094009373) (lf 4094009373)) (node (lf 14967070923) (lf 891810593559330866) (lf 14967070923) (lf 14967070923)) (node (lf 139105067245757) (lf 108861181460550) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1342097980676988938) (lf 981884785264377910) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1630279) (lf 8855419042361449857082) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 8781280757807751200776) (lf 1826977) (lf 1826977)) (node (lf 3522845) (lf 6272640672762163413028) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1409359877) (lf 3244331) (lf 8781451909986754379812) (lf 1409359877)) (node (lf 97318390243469) (lf 1080973872671359048) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 9372026963314640552008) (lf 114912455614601) (lf 114912455614601)) (node (lf 958501) (lf 7305577260705321746440) (lf 958501) (lf 958501))) (node (node (lf 783713206245908618) (lf 3375457) (lf 9224471008630530801706) (lf 783713206245908618)) (node (lf 133603213615283) (lf 9371873810140984098832) (lf 133603213615283) (lf 133603213615283)) (node (lf 1712209) (lf 909815644810723340) (lf 1712209) (lf 1712209)) (node (lf 9372022478413690945710) (lf 738668413609869324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671595659) (lf 1080953530431176720) (lf 10671595659) (lf 10671595659)) (node (lf 8120639541) (lf 7895963155152276619294) (lf 8120639541) (lf 8120639541)) (node (lf 14564384979) (lf 141298250874916) (lf 14564384979) (lf 14564384979)) (node (lf 9372063017957968232630) (lf 1071938084704993300) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 98967590576290) (lf 1116985077504344104) (lf 98967590576290) (lf 98967590576290)) (node (lf 8523341879) (lf 9371873826633658515502) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 1157555959406379078) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099733975230) (lf 1099009160492515438) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261177481) (lf 3391803) (lf 9224317882944665042980) (lf 110512261177481)) (node (lf 131403519221931) (lf 1135020366734786638) (lf 131403519221931) (lf 131403519221931)) (node (lf 1053955576194228362) (lf 9298239990318203011150) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 66528037642281) (lf 9002749773083725561864) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6493974569610265067656) (lf 3506545) (lf 1107983372787712050) (lf 6493974569610265067656)) (node (lf 64324987297813) (lf 6346391613663047041048) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 91270270795814) (lf 16174948557) (lf 16174948557)) (node (lf 16846348531) (lf 7305577262904345001996) (lf 16846348531) (lf 16846348531))) (node (node (lf 10478164982626875768844) (lf 963859940656201752) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 33539064487979) (lf 8043564134837543878696) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401673) (lf 1157533967026012198) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315284696) (lf 801732002666922022) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1384489) (lf 819750800632234030) (lf 1384489) (lf 1384489)) (node (lf 516129) (lf 9371873829932193398836) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 1157559258746617938) (lf 8523604047) (lf 8523604047)) (node (lf 3252619) (lf 747678908983590932) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11476787339) (lf 3375433) (lf 9002902911963730853926) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 1144034163059310682) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810637) (lf 9372081028500401651824) (lf 1810637) (lf 1810637)) (node (lf 16980517037) (lf 9224137723566407106568) (lf 16980517037) (lf 16980517037))) (node (node (lf 99516339658901) (lf 3277179) (lf 1071967769371410506) (lf 99516339658901)) (node (lf 134702322458773) (lf 9372026936926361485336) (lf 134702322458773) (lf 134702322458773)) (node (lf 133055538430163) (lf 130851414065185) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104933028083) (lf 7305676342096147333132) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12819095695) (lf 981874339434151964) (lf 12819095695) (lf 12819095695)) (node (lf 138001260109995) (lf 9371900844932887904296) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564270233) (lf 1157533967294447658) (lf 14564270233) (lf 14564270233)) (node (lf 140204578660539) (lf 1107978976351928362) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101716168335497) (lf 954862087988478004) (lf 101716168335497) (lf 101716168335497)) (node (lf 1515697) (lf 9298239977124063477814) (lf 1515697) (lf 1515697)) (node (lf 778321) (lf 1157560360539963508) (lf 778321) (lf 778321)) (node (lf 3457297) (lf 8781559987581718446100) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112710479126669) (lf 3440975) (lf 9224173771055123808298) (lf 112710479126669)) (node (lf 11879686313) (lf 5829873768000938803216) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 1157560353292206088) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735783) (lf 9076707886164538376200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14362787998) (lf 3539327) (lf 14362787998) (lf 14362787998)) (node (lf 12819292339) (lf 9371729701549977747484) (lf 12819292339) (lf 12819292339)) (node (lf 14564368533) (lf 88520618999828) (lf 14564368533) (lf 14564368533)) (node (lf 69826975031351) (lf 9076743917160580661260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1400995) (lf 1080953531370700830) (lf 1400995) (lf 1400995)) (node (lf 12685107373) (lf 9150395804158429397038) (lf 12685107373) (lf 12685107373)) (node (lf 16846119123) (lf 1157540564901183538) (lf 16846119123) (lf 16846119123)) (node (lf 9445872513900345000124) (lf 1126008768024232006) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 96218878664843) (lf 1144014371850010678) (lf 96218878664843) (lf 96218878664843)) (node (lf 1468216364308684806) (lf 9298239979323086733370) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1810593) (lf 666610819303374856) (lf 1810593) (lf 1810593)) (node (lf 3473695) (lf 747687705076613156) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 2483200005) (lf 3391789) (lf 7748524313849688014884) (lf 2483200005)) (node (lf 12684992677) (lf 954875282128011340) (lf 12684992677) (lf 12684992677)) (node (lf 972891882211819656) (lf 9298113888429124780108) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911015) (lf 8781316786604770230280) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354310794) (lf 3490145) (lf 891810589734125618) (lf 927837191354310794)) (node (lf 1089973376486105250) (lf 9372080975723843518480) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 5436465169) (lf 141296640262156) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323012656) (lf 891790800940744716) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14698127499) (lf 734172511369134104) (lf 14698127499) (lf 14698127499)) (node (lf 12416639157) (lf 6862999530218191224862) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 1157559255659610148) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 747687707626749988) (lf 2039929) (lf 2039929))) (node (node (lf 30239321546759) (lf 810742501865848876) (lf 30239321546759) (lf 30239321546759)) (node (lf 12819325111) (lf 9150566940944269787182) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1157562556476244038) (lf 14832803997) (lf 14832803997)) (node (lf 1056895) (lf 1126034056791670900) (lf 1056895) (lf 1056895)))) (node (node (node (lf 109962438246537) (lf 3375425) (lf 9003083054849314373668) (lf 109962438246537)) (node (lf 105015105904807) (lf 1080980469741125716) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535388921869) (lf 9372026969911710318676) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056427) (lf 7305658325498614562824) (lf 2056427) (lf 2056427))) (node (node (lf 7674638256168252833928) (lf 3252619) (lf 9076897060438632464434) (lf 7674638256168252833928)) (node (lf 101716973740181) (lf 7379409281792660979736) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 141298653839402) (lf 16174948497) (lf 16174948497)) (node (lf 16846315699) (lf 8781316788803793485836) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312397) (lf 1134996726496591896) (lf 10537312397) (lf 10537312397)) (node (lf 103916399648939) (lf 7379508369780556333096) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 1157540564095877158) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 91268995416102) (lf 2056315) (lf 2056315))) (node (node (lf 57727112241189) (lf 954858789453594670) (lf 57727112241189) (lf 57727112241189)) (node (lf 466977) (lf 9372080995515052818484) (lf 466977) (lf 466977)) (node (lf 14967070927) (lf 130849266532385) (lf 14967070927) (lf 14967070927)) (node (lf 3326211) (lf 765693307493105684) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13624500363) (lf 3539273) (lf 1098969576328986662) (lf 13624500363)) (node (lf 3288719377) (lf 1135043456478969976) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 88520216608776) (lf 1695823) (lf 1695823)) (node (lf 138554573144236) (lf 8781451894593591590920) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 98966516727957) (lf 3391869) (lf 1108000964973756498) (lf 98966516727957)) (node (lf 9002839869819446395028) (lf 6346391615862070296604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51132995624981) (lf 134151224279156) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028021) (lf 8781415867995595816972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14966841503) (lf 1144003926019784732) (lf 14966841503) (lf 14966841503)) (node (lf 1548349) (lf 9298140890235679752232) (lf 1548349) (lf 1548349)) (node (lf 67626072694859) (lf 1157540564364312618) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 945853787812806706) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828759099802173604) (lf 1116991674574110772) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 2105521) (lf 8043681238323460374586) (lf 2105521) (lf 2105521)) (node (lf 761889) (lf 5460866824533992112136) (lf 761889) (lf 761889)) (node (lf 3408153) (lf 1071938082557460500) (lf 3408153) (lf 3408153)))) (node (node (node (lf 918820095555379338) (lf 3277139) (lf 909820590197129258) (lf 918820095555379338)) (node (lf 16174686377) (lf 6420178585559972954128) (lf 16174686377) (lf 16174686377)) (node (lf 122609439694991) (lf 141296774774796) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 9002956938666584981512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10330573028833030774804) (lf 756694357259911184) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819292327) (lf 7822338307344378200092) (lf 12819292327) (lf 12819292327)) (node (lf 16443416725) (lf 1157560354097512468) (lf 16443416725) (lf 16443416725)) (node (lf 136905775538359) (lf 1125976880844701708) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3020234789) (lf 774711505823563816) (lf 3020234789) (lf 3020234789)) (node (lf 12685058205) (lf 7600878309163263246382) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1098976176418750514) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634747966) (lf 1098989369283215434) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8633913990596238000266) (lf 954865386523361338) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 127007486189767) (lf 8855365006862502707272) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 801718808124735496) (lf 2105553) (lf 2105553)) (node (lf 3309861) (lf 9224119724561060380708) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 9002776810074652622884) (lf 90119)) (node (lf 11068316686594672459788) (lf 1135009371618508858) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 1071934785767456776) (lf 1892515) (lf 1892515))) (node (node (lf 96216999387275) (lf 3408215) (lf 9076743933653255077930) (lf 96216999387275)) (node (lf 32439150206995) (lf 8043492064049366286352) (lf 32439150206995) (lf 32439150206995)) (node (lf 131406606491791) (lf 1157516373094875148) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407143362735) (lf 1107960283043528712) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14563877013) (lf 837759150552727568) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 9372062967922403770396) (lf 1515577) (lf 1515577)) (node (lf 65427317907539) (lf 801730896981164065) (lf 65427317907539) (lf 65427317907539)) (node (lf 140204310421687) (lf 747678911533727764) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3020201989) (lf 900812295390167080) (lf 3020201989) (lf 3020201989)) (node (lf 1564735) (lf 7600959373956556062766) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 909835981346619425) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889951) (lf 1098993767329726546) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 7748542328248197529636) (lf 22541666230281)) (node (lf 26941189349415) (lf 1135019267223158860) (lf 26941189349415) (lf 26941189349415)) (node (lf 1486237360156401674) (lf 8855401038958056620110) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8121098345) (lf 6272631650169745866760) (lf 8121098345) (lf 8121098345))) (node (node (lf 79724190736521) (lf 3285391) (lf 909824988243640370) (lf 79724190736521)) (node (lf 64325255864371) (lf 7379400274593406222360) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 1157562552583929868) (lf 5436416017) (lf 5436416017)) (node (lf 132507191877809) (lf 1098956383800164364) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698373259) (lf 810737553325326360) (lf 14698373259) (lf 14698373259)) (node (lf 12416622745) (lf 9297996769550045495326) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 1125990077601628196) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955258445950812216) (lf 945846091231412260) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 100617059377319) (lf 927836092177694764) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 9298276001523035996206) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 1157559258209747018) (lf 6376087639) (lf 6376087639)) (node (lf 2105597) (lf 7305649324896429572116) (lf 2105597) (lf 2105597)))) (node (node (node (lf 5033271307) (lf 3522881) (lf 765703203097755686) (lf 5033271307)) (node (lf 131404458746023) (lf 1080981569252753494) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738507) (lf 9372081014206750490710) (lf 14832738507) (lf 14832738507)) (node (lf 16040943787) (lf 9002758780282980319240) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944596496403) (lf 3449251) (lf 9076743949046417866822) (lf 15944596496403)) (node (lf 134702322573477) (lf 6346436649659320827928) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157712302098) (lf 141300532887622) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 68727597867093) (lf 7453223273088327909388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 157234323783711) (lf 783715955829489692) (lf 157234323783711) (lf 157234323783711)) (node (lf 16845873339) (lf 7600959370658021179432) (lf 16845873339) (lf 16845873339)) (node (lf 14564384969) (lf 1098969579348983846) (lf 14564384969) (lf 14564384969)) (node (lf 1702428837122097210) (lf 801734201690177578) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 89462576903014139050622984) (lf 1135002774548742190) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1564849) (lf 9371846809433940754486) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 135248588226664) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 7453286327881157722132) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217674757) (lf 3342667) (lf 7305712387385840779306) (lf 42334217674757)) (node (lf 3288670225) (lf 6198790635077291409424) (lf 3288670225) (lf 3288670225)) (node (lf 12322920488879407095878) (lf 1157536164036034568) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826572574799) (lf 7748524298456525225992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14429708441) (lf 3539325) (lf 9224480056511715786868) (lf 14429708441)) (node (lf 65424633258023) (lf 8855148809891132719132) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771155) (lf 141304022548602) (lf 134704738771155) (lf 134704738771155)) (node (lf 1117027414004367540) (lf 8781451896792614846476) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 270353) (lf 837759151492251678) (lf 270353) (lf 270353)) (node (lf 4094074925) (lf 9372080988917983051816) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356819) (lf 1157559256062263338) (lf 138003676356819) (lf 138003676356819)) (node (lf 14020102025499227422780) (lf 1125997772907954226) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1400875) (lf 927841589735833654) (lf 1400875) (lf 1400875)) (node (lf 1671368) (lf 8855364999165921312826) (lf 1671368) (lf 1671368)) (node (lf 1827033) (lf 7305541231908302716936) (lf 1827033) (lf 1827033)) (node (lf 3391773) (lf 9076897043945958047764) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3522857) (lf 7453286336677250744356) (lf 1335435)) (node (lf 11611234469) (lf 954873083104755784) (lf 11611234469) (lf 11611234469)) (node (lf 14027399367) (lf 9298140907827865796680) (lf 14027399367) (lf 14027399367)) (node (lf 133056612319394) (lf 6051198663690790535176) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 113811198713999) (lf 3391835) (lf 1125993373519118378) (lf 113811198713999)) (node (lf 1378133375436873746) (lf 9371729694952907980816) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 8781650092566125297806) (lf 1157522970164740108) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 9224470989938833129480) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307280490633) (lf 954852740864573456) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639543) (lf 6862945487022662680606) (lf 8120639543) (lf 8120639543)) (node (lf 12618104422856315822150) (lf 1157536165915082788) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 135805189939383) (lf 909808498119360532) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 810742502202319010) (lf 963862690173468712) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8523341883) (lf 8855364992568851546158) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 108862456528966) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388959) (lf 134149948997736) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 79791760605869319544422404) (lf 3424565) (lf 945846088681275428) (lf 79791760605869319544422404)) (node (lf 61027123585067) (lf 981897979403911246) (lf 61027123585067) (lf 61027123585067)) (node (lf 129207314784459) (lf 9298140911126400680014) (lf 129207314784459) (lf 129207314784459)) (node (lf 8121032745) (lf 7748371176069194350600) (lf 8121032745) (lf 8121032745))) (node (node (lf 114910844559503) (lf 3441009) (lf 9002956961756329164850) (lf 114910844559503)) (node (lf 29140480991253) (lf 8043483061248158040088) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948559) (lf 141297177444372) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 6124985642184786214924) (lf 16846332147) (lf 16846332147))) (node (node (lf 119859250954378) (lf 918823944382414872) (lf 119859250954378) (lf 119859250954378)) (node (lf 16711622809) (lf 8043555127638289121320) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 801732003941990438) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 1107975677817045028) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1035923583082487970) (lf 1116987276527599660) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 17114325151) (lf 9371846808334429126708) (lf 17114325151) (lf 17114325151)) (node (lf 6376054863) (lf 141301337882706) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 9002749779680795328532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11476770955) (lf 3260743) (lf 9002812839971183280166) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1080983768276009050) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712333) (lf 9372063002007264231514) (lf 1712333) (lf 1712333)) (node (lf 16980517099) (lf 7305676339897124077576) (lf 16980517099) (lf 16980517099))) (node (node (lf 46732801187861) (lf 3187075) (lf 9003083073541012045894) (lf 46732801187861)) (node (lf 134702591025301) (lf 9371846792941266337816) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089990970954121427) (lf 141301338194002) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8389566517) (lf 747674510937079820) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302671) (lf 927831143905607708) (lf 1302671) (lf 1302671)) (node (lf 138001528610987) (lf 8855364989270316662824) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885013) (lf 801734202965245994) (lf 16711885013) (lf 16711885013)) (node (lf 139105067229371) (lf 93468018671658) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 101716168335525) (lf 900818892459933748) (lf 101716168335525) (lf 101716168335525)) (node (lf 1548465) (lf 8855419040162426601526) (lf 1548465) (lf 1548465)) (node (lf 9371950412022486253726) (lf 1157560360137310318) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3211529) (lf 7748524305053594992660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112709673787531) (lf 3490125) (lf 8781451913285289263146) (lf 112709673787531)) (node (lf 11879702697) (lf 6862873421732043227152) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967751) (lf 1157555955245629448) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 909801898499457032) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 14362591384) (lf 3441023) (lf 14362591384) (lf 14362591384)) (node (lf 12416639143) (lf 7379454319987958022172) (lf 12416639143) (lf 12416639143)) (node (lf 14295916693) (lf 1157536164841340948) (lf 14295916693) (lf 14295916693)) (node (lf 69827109511255) (lf 909804097522712588) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319057) (lf 954852741804097566) (lf 1319057) (lf 1319057)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 16846151899) (lf 909824992068845618) (lf 16846151899) (lf 16846151899)) (node (lf 16980599005) (lf 1071965572495687750) (lf 16980599005) (lf 16980599005))) (node (node (lf 1342104577746755594) (lf 1080963977066709046) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 47834058006599) (lf 9150566947541339553850) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 9002641686692668473352) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 6567788577942053109796) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 2483101701) (lf 3260715) (lf 9002812838871671652388) (lf 2483101701)) (node (lf 11879686309) (lf 1117002669690388552) (lf 11879686309) (lf 11879686309)) (node (lf 119310502125705) (lf 9298276015816687157320) (lf 119310502125705) (lf 119310502125705)) (node (lf 195720855224356) (lf 7453151213295266594824) (lf 195720855224356) (lf 195720855224356))) (node (node (lf 927828394321764490) (lf 3408225) (lf 9224480015829785559082) (lf 927828394321764490)) (node (lf 133603213631667) (lf 9371909838938003128336) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 1157536164304470028) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 747675612864626700) (lf 1974385) (lf 1974385))) (node (node (lf 12550660253) (lf 1116982327450206224) (lf 12550660253) (lf 12550660253)) (node (lf 3825541145) (lf 8043537107742221467678) (lf 3825541145) (lf 3825541145)) (node (lf 14564384967) (lf 1157555957124677668) (lf 14564384967) (lf 14564384967)) (node (lf 9150697582724241866934) (lf 1098959682469265428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1368103) (lf 1134999476013858856) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 9150539919346505515054) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1098987171535028294) (lf 14832853149) (lf 14832853149)) (node (lf 9445881521099197104318) (lf 1108016359747272814) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 110512261243017) (lf 3506491) (lf 1071946878650482724) (lf 110512261243017)) (node (lf 97318524477583) (lf 1144027565989544014) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053962173263995018) (lf 9372026966613175435342) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 62129453998121) (lf 9076536749378697986056) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674566190327676371080) (lf 3539313) (lf 1125997771565629490) (lf 7674566190327676371080)) (node (lf 93089501971846011145191444) (lf 6420178589958019465240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 141298385403942) (lf 14027432081) (lf 14027432081)) (node (lf 16577880275) (lf 7453151215494289850380) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020239958036) (lf 981874339165716504) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 67623924949035) (lf 9150368779262130241576) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901719) (lf 909818394999078950) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 891803995214495782) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 26940786663461) (lf 837765199141748782) (lf 26940786663461) (lf 26940786663461)) (node (lf 1056831) (lf 9371927873127721943092) (lf 1056831) (lf 1056831)) (node (lf 6375989279) (lf 1108000967859552338) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 6567806583544469602324) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13624270987) (lf 3424585) (lf 9224263840848648126502) (lf 13624270987)) (node (lf 1450033) (lf 1117024659922944112) (lf 1450033) (lf 1450033)) (node (lf 14832738445) (lf 9372081032898448162936) (lf 14832738445) (lf 14832738445)) (node (lf 16174915757) (lf 7305712368694143107080) (lf 16174915757) (lf 16174915757))) (node (node (lf 117108525703317) (lf 3309947) (lf 1107996566927245386) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 9372062965723380514840) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055538446547) (lf 130852689395822) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664576213) (lf 7453250294686092181516) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14966579343) (lf 1080953531236483100) (lf 14966579343) (lf 14966579343)) (node (lf 16845856947) (lf 8855401018067335692328) (lf 16845856947) (lf 16845856947)) (node (lf 16711884953) (lf 909820594022334506) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501134042) (lf 1125993374861443114) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 97318121808009) (lf 963869287243235380) (lf 97318121808009) (lf 97318121808009)) (node (lf 1515681) (lf 9372026953419035902006) (lf 1515681) (lf 1515681)) (node (lf 1056863) (lf 1157562559563251828) (lf 1056863) (lf 1056863)) (node (lf 3490065) (lf 945837292588253204) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112711552868493) (lf 3457359) (lf 891806191687614506) (lf 112711552868493)) (node (lf 11879686289) (lf 9371648630159615164432) (lf 11879686289) (lf 11879686289)) (node (lf 131405532717255) (lf 1157562552315494408) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 9224281838754483224584) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 734170311808974864) (lf 1253401) (lf 1253401)) (node (lf 12282388647) (lf 9371765730346996776988) (lf 12282388647) (lf 12282388647)) (node (lf 134704738771093) (lf 141297177133076) (lf 134704738771093) (lf 134704738771093)) (node (lf 1684415537923153974) (lf 1071933684510949388) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1466531) (lf 1116982328389730334) (lf 1466531) (lf 1466531)) (node (lf 12685107357) (lf 9297969756748374245422) (lf 12685107357) (lf 12685107357)) (node (lf 16846119115) (lf 97867340251186) (lf 16846119115) (lf 16846119115)) (node (lf 2089087) (lf 945866981952340042) (lf 2089087) (lf 2089087))) (node (node (lf 129205167038635) (lf 900822190994817082) (lf 129205167038635) (lf 129205167038635)) (node (lf 1468220762355195910) (lf 9372026955618059157562) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1777873) (lf 738668413341433864) (lf 1777873) (lf 1777873)) (node (lf 3490079) (lf 8781397866791225835556) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 2617319431) (lf 3506477) (lf 891802893152731172) (lf 2617319431)) (node (lf 11611185293) (lf 963882481382768716) (lf 11611185293) (lf 11611185293)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 9002677715489687502856) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187857) (lf 3514795) (lf 8781541989675883348018) (lf 1187857)) (node (lf 1089973376620322978) (lf 5829873772398985314328) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436448841) (lf 1071933684510367756) (lf 5436448841) (lf 5436448841)) (node (lf 111225898279995991730552880) (lf 909805199450259468) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14698373277) (lf 734173610880778264) (lf 14698373277) (lf 14698373277)) (node (lf 12416639145) (lf 7379508364282998194206) (lf 12416639145) (lf 12416639145)) (node (lf 14967038163) (lf 1107975676205760545) (lf 14967038163) (lf 14967038163)) (node (lf 66528440393833) (lf 765702106136264740) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1324087980348211239) (lf 819749701120606252) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 12819325103) (lf 9298140893534214635566) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 945866983227408458) (lf 16980353229) (lf 16980353229)) (node (lf 1056893) (lf 1126035156303298678) (lf 1056893) (lf 1056893)))) (node (node (node (lf 109962438312073) (lf 3408193) (lf 9076870031144286797860) (lf 109962438312073)) (node (lf 96218744414351) (lf 1117009266760155220) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132458688525) (lf 9372062998708729348180) (lf 51132458688525) (lf 51132458688525)) (node (lf 1925323) (lf 7453232278088559411208) (lf 1925323) (lf 1925323))) (node (node (lf 3422724115) (lf 3277175) (lf 909835983359918150) (lf 3422724115)) (node (lf 134702591025331) (lf 7600770210677578252312) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 97867340562482) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 9002677717688710758412) (lf 16309182643) (lf 16309182643))) (node (node (lf 12684861589) (lf 1144003925751349272) (lf 12684861589) (lf 12684861589)) (node (lf 12685107379) (lf 9371765736944066543656) (lf 12685107379) (lf 12685107379)) (node (lf 8120901705) (lf 91266444738593) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 1071947980309643302) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 57727649128487) (lf 963865988708352046) (lf 57727649128487) (lf 57727649128487)) (node (lf 401441) (lf 8043618185729653817398) (lf 401441) (lf 401441)) (node (lf 17114587355) (lf 141303216980072) (lf 17114587355) (lf 17114587355)) (node (lf 3350935) (lf 9002776801278559600660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3195211) (lf 1107976775717945382) (lf 1155085)) (node (lf 7583703087) (lf 1144050655733727352) (lf 7583703087) (lf 7583703087)) (node (lf 44535523139655) (lf 1157506477221642248) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957100478636) (lf 9002812823478508863496) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 116558702772373) (lf 3416479) (lf 1126015363751673938) (lf 116558702772373)) (node (lf 9002857884217955877012) (lf 6420178592157042720796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135158293) (lf 134149949104244) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641074869) (lf 7305712370893166362636) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1318945) (lf 756694358199435294) (lf 1318945) (lf 1318945)) (node (lf 4094124085) (lf 9371927866530652176424) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185298) (lf 93465468026913) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9372076526007534436538) (lf 97866065182770) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 792726454291169416) (lf 1135006073083625524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 2105505) (lf 9298059835337991585850) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 6051162634893771505672) (lf 729121) (lf 729121)) (node (lf 3424537) (lf 1098959680724336660) (lf 3424537) (lf 3424537)))) (node (node (node (lf 918828891648401546) (lf 3293523) (lf 9002920928561263624234) (lf 918828891648401546)) (node (lf 16174686353) (lf 6641539514444890226704) (lf 16174686353) (lf 16174686353)) (node (lf 131405532717199) (lf 666609719321985036) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 9076743914961557405704) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10330573028833030774792) (lf 774708755769425936) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 135802505322663) (lf 9298077833243826683932) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 1157562553120800788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672231) (lf 9224443970540092112908) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 29139809902597) (lf 783718705078321192) (lf 29139809902597) (lf 29139809902597)) (node (lf 16980091061) (lf 8855256906177794457646) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1157559256599134258) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186634616894) (lf 1107996568537972810) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8633913991695749628042) (lf 963872585778118714) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117661570236615) (lf 9150512912042392404040) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 891790800672309256) (lf 1712289) (lf 1712289)) (node (lf 3211559) (lf 6567806592340562624548) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p35135 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x180c320863b105e2f1415c8635167e07740d9910b04a10ae641782b90c7a18fc3d486090f4e1a4c37184ed1b46372c3d285f30bd615e46d7855d17a52f163d486090f4e190431e82b9105e1a4c371863f0f4a2f643d58bd70be617ac1ee83d30446198c1f184ed178e15e43198bd316d3372c6d1855d1b5d20be3d287a917b21e9c5ed86c5105e1eac3d39214905f20bc15c863d0c8218243d287a917b21eac5eb87a717b61e6c2f983df07a6051457b858f06e21da446e87c1115a484c88c86e3243a0f8c3318bc9031a128459f82690c6a1a82417c6090f4a1ea45ec87a717b62eb437286c924250ae63d287a917b21e9c5ed89f50f3603145b48179178a2eb40ca86c906d60c5432882b9179220bc2c587c311c21da25e2cb69241a18f432087a50f522f643d58bd70f4e2f6c1e983cb058a0d6c5e292170d8e2f3490e83e30cc6063459f8635243548763d283cb07a60d6c5e287a917b21eac5eb8bc70c66486e6bc8d63066e372a906c6090f521e9c16a86e496d3486c30487a90f4e2da427e86e296d319045b480c50f4a1ea45ec87a717b617f41ef83dd07b21b1c3648bcd175a036406d8acd15ee059418d85430b1e0dc409b87e70f821f740808025241a486e3d289f52433013400852179bae359c19b8d7ea42b087c67dc4590cc51a4e3d287a917b21e9c5ed89f507b20f4c1708bad0d92347467d82af053635fa348c6930c061a42909c7a513ea482a5b4cd6719461e941ee83d316d23472908c58f06e204dc3f587c711ca1da2907c0590021482e9058010a41b02f4548802703ca2cfa5b4c223040a2da2905c05319c148260bb86bd06ae0a7a88cc6b32231481e19b912b818644aa902c053026147e68fc92038f561e9c31d865aa4030d6c09851ff899221f6006887d114e1eda8fec127002147ee30c868aa29b0d5c09448cf902a21ea3e6c8cf0f99201e403914d07ed47e63d587a70cb6182c8fa51f78a4610128faccdb23e7014c00851f18aba131a8f7c7ab0f4e190432d51ed8f4a172430051eb84ea46528f4c7a10a6e169c2f151e7a35a04ea08dc11b00214796026807ea3c712ac1f351ab8bc646ac27151e18bc61dfc4168894a3ab05ac2cb91d491d323a447588daa3bf05ac1bb839d07c1477627e80e0a3b7035c1f450ed87aa0f1487651d98d5e183a8ebc84b07ed47562de8600a3a7153427f51cd895a47328e8c54d07d5473e2f585ed07c147362de91cb23721c642a68600a39716442c983eaa39310ac24551c7907e0f028dcc4ad237218028e2c55507d1470e2aa91c18aa20fa28d1d1a3078146fe0b98010a37b05c40b981daa3771ab438951b98822122a38cc42b07d51c5638a86050e3146de026807aa36b1ad438851b3866e0a3a8d8c7c9114146be3e188c4a35b178c3f388df112d207646f881c856f0e2415b51ab912e46a646f8882913b1f1c44e85e2a34f0dbc40f486f8bce122a40fc58b040e110c40f889f10dd46961e08783234720f4416c8eb11d10ade1af8309050a0f0415b882d11be20fa8d0c5530e71467e31e8660a33b13f416c519b8c7a197a8ccc27506f60634641cc8519060f828cbc27506f606341114d279a4e34a41f05195831a07928c9c6b50c1d4646325860ea31f06341bd82d8a31b188c307518b86f609d41f051898c7a183a8c3cd511a9e0f82696cd2b1a5a0f828c2c1710596073c0c95183914e205a8c0c43b084d45fe16280dca2fb450c43d48d79126235a8bdc61b0c1d45e6326860ea2ef193421c51758c32183a3d8c84b0f62217c21251738f0a186438d517182ee192c8b8483391d620ca8b8c35503fd45be321860e8f071e743c1516d91be1f9a8b5c7a30d3e45a61e088b11166210a469c87b117b22f446951678d72183a442c8eb110921c64758870a22f445c88d5165902607b28b1c2d50329458630c8716a2bf1eac3d387a5187619a461a515d845a32f2892c6b72249452e8a583f490a3224c428515b8852456688b81f0a2af10741f44c438f561ea462147bf8f7e206a8aac6111b69454e40c87bb801a1ee63dd87b8a21f443c1fa51518f7e201a8a7c80707f245363df88528fff1ffc0d2514b90a2224c4024861880e0f9a3dac8250f6a218421451498992451e8a283f8988718dc31c8c42a28b212c4688878a28722f4430514185ce0a3a896c7ab0f4e44b289fc44b07d544ce3d587a722651f6e46787da979719b43348bcaa27b189c5eb513b85ce14248955139851a44a42635137912621fa89ac8a710f944ce107865ca263008c0d1512f845a07b2896c4490cb544ae264828f225321fc4498828a24f373c2318d9aa24b1ea43d291238a4a1c423ffc7ff0f62208c14747fb919e1fea278c7a90f4e13c43715121914e209a88fc00d10c222f43d9511d814e012c04c511b8092109a879c04921e544663d487a7058e1b9288bc819222b224c4324b378f561ea43d28b6516c219a459b511388c6444621483f9221f441442f45218f521e942908710a21b17f42f58523080a03d424780910021442e305910980960042883c81903e14416468884a902b22f440a5103804643f2880c60921ff148c26b50fd834a43ee40990f991a21ffa87bc46307f143d63d587a504821a32879c463085143c601181a4a1df0f741e590ed82e605d412550eb894a09a431b869ea1d30f741ec81a703b9) (ReplayFast.packedGroup 6 0x2ca415c83930fe2058c0a352658fe21f743d287ab02c61ea4629925d15aa49942e98537188a039c0748b2905720e4c0a65267806200cc90a52658f4a1eac3d48c530fba497456a83150f4e3154364879b11861c9c3f8816324c6311407380e916520ae41c98146a4c71fc43d287ab02c61ea462992618de60ae40728b290b66052292fc4fd0dd5497618a81630a86032407e525b8f521e9431082f90d721c4a92cd1090175495e27e80dea3771ea43d291ba97931ea43d38bc8a4a7231c3ef484190820f02926c1650202029490dc7df118e1f4a8d6cc3d01b62ee28cec7a70f4a1eac62a87a918a61b1c3648c3d01b22ee26cdc7ab0f4a296c90c483191d620c2632d1ad02712d664658b53913e1f8a5a5c25f0d412a5e02b801083531eac3d487a50bfa17e42f583df07ba0f6420e83e70892116405e81a918a6306454d872116ca078c54b8b4b18ca2d4c637863b0c3a22c4245868a96a71ea43d285fd0bd6199492b848918712d2e3d487a514be10248f98cc6952f1ea43d28a5f23e6334a390c637233906a62fe85f9083a0fa427783e708b2112492687ab0f4e17ac1ee83d90352122c244863b0cba22c40f1921507b20f7445881e30bfa0f7c05e85f9083a1eac3d28c6d1b861b243908c1515262d2c5d78bd301b22b3a458c7ab0f4a1874124868c8e431eac3d283dd07a61c8430c868d0126091411187c582e20042390cdaf1b221e942fc85eb0a5e37242848720835317f41ee83df0bf210741f38459017a0fa427787ab0f4a17ac1ec81a90c761a2c30c861d0a5e078c90a8d9118da36bc6e4850918121c8654b802b16b106a692685fd0bf210741f483dd07be0f9c22c80bd24a611243d587a90f4e1e941ec8b5303ca078c92a9259182a2a4c0b3826b0e4219ac5c581a9034e22c42318d990d921c7c5d787c51b3522c63d587a90f4e1e946d386c90e3e2ebc6d487c5831a486c38947218f4a1eac60a849b0f3637346ca8da50d3a1b24390846111622ebc3e280db11362bec2c785e2a4b31eac3d2863315324964204925718dd49663d587a51b32319436480291772036456a52578812118c63352559b22368c2318dbea4a71eac3d28c01186e2a543198c6d1b8600a43648ad101b22ed25a9c5fd0bf210743d292151b2231b46d18dbf08c630045a9802b1529176e3648315243a176c395525186e204ea927c7ab0f4a128424b8c36a43b1b2490e524d8bfa17e427e9156a4971eac3d487a70dc6486e304865ca42b1eac3d292150c66486a90ac7ab0f4a485460a519587ba0f648ca4bd38c6a2f4a924c7ab0f4e1972923c7df118e2262922c7c50fa9490e455924191d61fba91fc1230021022604480108f97178c44a87cb0fde052a91ec4d907d522e646888b8a47704540765239822a03ba91bc1d1032548d606187a90f4e1e9435687110e261b9428082e3054248ce2629129051548ae3d487a5245548c63d487a50c3e1c4a917c175002148b63d487a507b20f2c18286ad0c3e48ae2968710a453008c0d180c3244f200c890828aa44b040c07952238f521e9c30686e4a43f1574903521b8c722d8a0c9c1710325485631a8b4aa33b00ac636510b81b61b8a87ac7ab0f521e946298ad516c6305431c802d18d930861ad8128983f13f41f54be386061c525eccda70aba375a5ebc3d907a6467416b4bd3804e31b25e6c5fd07be0f740418081009602ea5e3c64721e92f162fe83df07ba00d405e4bb185ca45aa5a6c30505ce0ae2548c7a90f4a30843d58c1f0f4e0f741e983cb0cc62a445d88bc50cb647bc31e8223232e44645a6835b0c6a486c5f14bc58f4e1e943d48c2118461b145d88a910f4e1eac33187a50f52308460f8859031a2d3431a8dc297631e9c3d28a290f5230846118bb1175a1b2490548598f4e1eac42c8662975b1eac3d487a70dca182432d4b3f8fce237c3ee4af78f8a22c2566c06d00212a463d28a29243121661ee83d323de088a407c72b081a1f1e46488b310b11f0e20383e88d271f2440743bb80b6004215cc2b90f4a1ea45ec87ab0f4e196c88587a70f4a1ea45ec8bdb178a03141dd86c70d922f345d680d901b62b3457b81650b1e0dc434987c10fce04da349c7a50f522f6418d81650fba03f21ddcbc5018a1a4c3d287a917b21eac5eb87a717b61e6c2fe83df07ba1f0c57b81630b1e0dc4909876907760c6418d88dd11ca2cfc56687c10f8e22b43f586a102761294254805f178e2a4401b80bc8f872f1406287ab0f4e0ae432d865d0d261e943d48bd917ae1e6c90a872b1186231446587c10f861f1c46e88af0fc6487c5668165020200945e98a91244309ac25486a0a43f1e9c3d28bdb0f36035c06a8bcd175a161c90ec36b0ed1485618d8315159a03545d64bc5978a1eac3d382b90cb619743d285f307be0f4c90a921d15ee01e40a2521d8d261e943d48bd90f562f5c3d38bdb0f3617e41ef83d90b1e0dc43b4921311ba0eec18c831b0f822cfc56688ad02261a8401b84a5178d48563d287a917b21e9c5ed85f90be61b0c36384ff1799484e1b8858f0e561da4906c8c3227b237c46e510b8a7614fc5e683e3178d2f4e2fe83df07ba01dc05e4bc58f4e1ea45e28bc98d6213b43714bc58f4a1ea45ec87a70d262f6c417c6c51b851a4e3d287a917b21eac89e42b98f4a1ea45ec87ab17ae27d41ee83d90796)) (q (ReplayFast.packedGroup 6 0x1e6c0198037153a2d9c13584a90c6a36bc6c88acf1b921c9435688c50dc6231c1f187d31846018c0524acf8f4e1e942fc85eb0dda14242978c4695631e9c3d28b0900e21b0c3d48c5702761e6c1ef85f907b20a8418a86eb15622b640898025101e306c1f18bac901f1294319853f101d2ac63d487a700e21e9462b813b0192189c67b407180e213f4925407189fa01c43d487a707ba0f4c37582d50446016454dc7a70f4a2a6a038c7a50f4e307c0388a9b94c20042390cb670e42306a549c163242104de3d487a7026e2a4c27e86e3153318340084a93826e0044545c17715152a3e29180ee95170f641e9817105ae488a53bc41307cd207e47287eb913e1faa3fcc6ad0c1d07de0ba81f70c1d1f263e487f88db345a435042b782761ea43d28bfb0c6a2d1209bc00f02761eac3d487a70f4a17f42f985eb07be0f741e983cb00b6014c02c80b91532051409b8a9109422eb442c8663232e196c90191190c06182431e848f04a20d6c0d7922d05721c4c15b816704d61b640318c87191e0b9c65246d982761ea43d387a5160e2c2457c8af116022bd41878365071218d4335916a856f04ec3d487a515362a2c54786350332350209bc3d30be60f7c02d8059153205142fe83dd00a602e4007813b0f561ea43d387a50bd60f2c5e48a7707c6207c32e82230db205e488c86e50c0a1abc201857906b604b407380eb0572334c15b863318ae2eec54d8b0715ae163c1b880c9061215040148136856f04ec3d2879b15262bec5678be1175e059c13580c9056d207e2fe85eb0c0618ec24784008db31b641ee83d30ca2088c8cb860f2232207c30f8623245a0ae45589215159735046e482e71af12ac609d87a90f4a306454d872116c929de2f98bc907a60f7c54c81450d861ea43d387a50bf217ac1ec83cb0dd6492c1f486e3232e104c35786b3022615e41ad8a771562315c61f8a9b16ca2b5c2c783710a7a032c0138317026d2ac61ef83d90bf2044c09d87a70f4a1e6c565854306362ac454e8ad515152b2e09d87a70f4a1e6c5698acb15b214ec18c8ad58c6a484a558c13b0f4e1e945e98b5f16aa2d9c5a28743019633fa53bc13b0f521e945838af114ee2f4c5584a998f521e9c1ee83d309fa1bac92582d504452376209803a8eb718f43ad413b91ba366c3d287ab02762c141e985f307be05143d387a924be1e943d5813b160a0f4c6cd85f307be051452d83dd01b60b5400880590446492a46ec8dd07a6366c2f983df0f4a1eac09d8b05028a1e9c62a87a918a61b1c36491ac91bb2b54670483f8f561e9c33147e7a3de465a09bc16302022cfc09b47c184461972216c3710b1e1d94906872682771e9c3d287ab18aa0dc42c781630f52314c3cd83d907a610b43e087e711ba04ec90e876917721b0c5b182e0827710b43e0886b0f4e1e943d58c550b1e366c52d85fd0bd60f7c1ee813b107e2dbc548865b240618fc2098489249e110c0318b2915312dbe3d587a50f4e31543d48c5306e210b43e088dd0b1e1e6c3b486c7187a0f8c41f4b63818a04da41fc42d0f8223743d387a50f5631542c787a918a61e6c5b1883f243a2ee25b1c13b1b361eac3d28a5b0bfa0f7c1ee803d165347cc05c483f8f4a1eac0c68b6f107e2b563d587a514b647ca41fc7a50f56366c2fe83df07ba02e454c806118f9207e0c6803c827710b43e087e70f4e1e943d58c550b1e058c6cd87a918a617f41ef83dd017a2a6440f8c3d15aa1b245dc813b24a201845b7818d1652305487a80d9107d2ca66cd87a50f5617f41ee83df017a2a643d38c550b1e058c21687c10fce04ec92880631522207c1f18c3c82771eac3d2881f187a17f41ee83df1b3602f454c886b0fce1e9c62a858f02760f8c54880630946110a56ac7ab0f4a10b43e088dd0f4e31541b8858f0f361da209dc7a50f560f7c1ec85f9018a044c56a80c9177217f41ee8d9b017a2a6460a90f5027606340308b6e9107058c09b483f8f4a1eac2fe83dd07be366c05e8a990bf20f640898c5f00522b5240fc7a50f56220c3d38c550b1e1ea462986c70a76138c3d587a50bf20f7c1ec80c50196207a09dc7a50f5617f41ee83df1b3602f454c87a718aa0dc42c781630bf20f6409d8c5b018a00a440fc11315a910b63d387a50f5631541b881631b361ea462985fd07be0f743ee9265177210b456a8543063603fc07e8025019602f461e8a99004e00a45b18c15107e05e40c68b6f00c2098c1f18a910946207a41fc3dd07b20792278c6b109e110b64618d9b0f4a1ea43d58c530f3617f41ef83dd24d2311429b842d153202f4933803116c60c649318728885b1e943d487ab18a649a462287f102c610b41d9830f0572039459485b3029910b646187a50f5649945dc87a918a649a462285370fe2058c3cd842d233a4984393442d907e058c3d387a50f5631541b8879b24d60f0444b8c4b07be0f642fc8113013e1e943d58a5b007a00443d287a90f56314c29b87a718aa163c0b1879b0bfa17ac5fb8b290b660e5c2f18ba5094612745488c37012610b4209848a97ef1eac3d280e505720e240908bf698970f7c1ec85f902261e943d487ab18a614dc44b87a718aa163c0b18a5b0f3600dc60a84a70bc647a42d98c4b247e2ca2935cd9b0f561e9452d826704c609745b18b6f174a465c0fa8010a4d31e943d580e701d2) (ReplayFast.packedGroup 6 0x3d240dc81b0e9220ec46c4be387f2212e006884b11a21eba5edc8d123ad2f4e3148b48969b35a41ee83cb07b20f4c6968b4d230d2d4602487a70f4a2e545c98b4f8e821cfc8ad4b47969e2d443198b46979b08b46a646718ef219c25c3c7ab0f522e445c78633170d2f0e6158669184d2efe0a7809c914b23444524acb87b20f2c1828acb05712ef63bc8b649777453c0d24bb99baa2f246dc4b6f96de375a5d7c6111b4e184c88c8d0e975714041fc4ba58f4e0ae45df873f17852e163a2874300e12d963d487a5027618ac3138b64824f049c303801096e32d9c6188741185d2dbe88c8d2696cf1e9c3d28be517d61cfc5f44b63979236ea5aac7a500e22e843a18b84968b18446e64b3f9b962cae3088dd6824f014c0934b298c22369a57cc2e30349049e093805b1995049e09386032491049e0268af90402016430187ab0f4e0f741e982230cb610ec02981269613445c0f74b078cda19ac09d412780b22c1c02187a90f4a0f741e5825119b6049c6738b09223610942ae8463199e331c5e486230c3e32dc67283df045a1de45d44b0980b22c1c0218865112620640f7833719864464669861119c12be602c841f15f12c1e0298cbc824f181430187a70f4a1d64093875695f3014c57c4b0588b2196a57cc6030bfa17ac57c861b09152bee5c38c010cd22ff257cc7ab0f4a0f741e586910d16187412546d78dae183a57ac7a304d218dc35048a984ee02e2337c66f084a44544544af18b7e1e6256cc5c50a5d2b5e87d81ea95ab12f413f80ba95a712ac8e44acf8966164c300469f8f461a7a566c4bb01712ac612f869c953b1b842cd8774828b05ac0a24a9b8d72135a462c3710ecd21562a385c3095a180241fc63b0d29127e24f8442900f058424b87ca8fdf19641f547df85620ad47e247d78bc6491c07e47d58d6a1d62392cdbf045a3502390c807034501c60388a9a8a4313fc1f4407180a601c21d9c61f0a4101c63f787a70f4a1ea462b813b00e218d45b383b307ba0f6439081e480e301c46e183b30c2a34521d9c7a70f4a1ea462b813b0fae0ecc3d387a507ba1f7c3d48c5702760f640f18b670c6a334a1d9c3b30f4e1e943ea80710f52315c39283fb107e039438a83de907f1e9c3d280710f52315c07a830307bd1c963ea86230f4a1e9c03887a918ae101429683df99c2334c38f8ce487671e9c3d28a610766004442a85fd07ba0f7c3ef80bb153a1f5456c8029004e306c5b388c515620fec39281a7247620fa558d239107f037c06e83e3232a20fa462c7a50f4e17f41ee83df0fbe02ec54e8855004e2d9c1ec81e290ab1f7c3ea807118e61e9c3d287a918ae04ec1ee83d918da18d438f8b6718ea078c2968be2901f190489947df8e421fba1d9c7d50f4e1e9453083df0bfa0f741d98a9d017602e420983e700de00421d9c7d50766104c3d387a50766009409d84a90faa0fb43d48c570f36306c319853f0816216c44f88b524411c8620987d487670ecc39045218d6e1482390c7a50f4e0f7c1ec85f902262b640bc813b0be60f4c0a28caf1612032c0648c41177a1f7c030806316e2308c0c683e30e411f7e3d387a50f52315c09d83d90796316c3ef802718362d9c1f19199107d1f562fe87d50bf210743f7c7a50f4e1ea462b87d702751f8e225805100f91f7e2a184a904d6059c3198029014a10343ecc7d9109221723eac7a70f4a1ea462b813b004a334c319863518362d9c4078037006a2b6454e81650636150c25487d50f4a1e9c09d87a918ae334c3198c1b0c6a2d9c01a8a9d006e2b64407802507be17cc1e9805f0fbe07443f786650fc603140a28b0900c203245b8818d17791f8e09d84a90f4e1e943d48c5715b2150c18d81650f3604043f1889f116a1a723efc05f02761e943d387a918ae334c3198c1b0c6a2d9c01a8a9d095200dc56c854306360594407802510aa04043ef88c70fa6028a42ac0710f4e1e941ef85f307b20f4c062814505c22c240648bbc901f04ec3d387a504d209ac5b3803515391fbe2fe85eb07ba0f2c24882530e491f5e60d863319a51c963d387a5187604ec5d5866b0f4a1eac3488cda8e4722d4283c89f0fad052e13584a9014101c61e980710be60f7c0a581450767013454d414b8f4a1e9c584816300e21b0c3d48c5702761e6c5e4872518361294319853f1b5e2314012880f081a0ecc187831b10aa216c5ed8ad911d6227c3f788cb01d203943918c471656141c0a548c582761e9c3d287a918ae18cc53083df0bfa17e41ee83d9022631b456c8029153a496405e47258f4a1e9c5588bbd161201c43d48c5714c204ec1ef85fd0bf20f643928113083a2b6409b88c5179a46545b38bd3159a2a72462cbc900e21ea43d387a50be617ac1f1844b18821b8c06586af19e633fc67785790aba3142392c7a70f4a1ea462b872506320c6c5b3803715b11c962098025179201c436187a70f4a1ea462b813b0f361c9456c854315a618d45b38035153a09ac25488c50e4e2b5461183e31882032c6798acf19d92b560b180630fab02943ea88b30fc203fa462c13b095209ac3d387a50f52315c2a18163118a232c463889f0fa61f8c052810100c6032c61183e318812b4e3d387a50f52315c3928ad90a8600940b186c30f361cac465889f0fc603fa392c413004a2f240b186c30f4e1e943d48c570276))) (q (q (ReplayFast.packedGroup 6 0x48aa93ac4ed07d149ce2ad850124dd159e0de8dea8ac7158c2b38600a4e313b41f5526f8d76135a896d12d099149b623187b121ed49ae20383e4a2fb10a48be84c6a4d31ddc37d52678c8647620a1c12b02d6050c300526589be1312931c87d098949861af8846a4bf1efc0f6525988260fa2928c40f0801493e43191350989491e23183f2919f233c0f6523b8fee0f02468c8a711a148e63fb8836a457008c1fb522390ee225a910c3e907ce15142cc8600a43b152439b5215820600fa909c30524230c84077520f880e13641f451ef8df218e40d151e98d7a05dc321917aa3cf156c21351d7836a06428d0d18b234147261f383eb080e13641fb914518a146ee3dd8829051546c600a87bc86830d0414e51ad8c3a190c0b991d8a3170d1c8c551a18d5e190c3af875d0f1a1db41f0519d859a073c0c9519985160334628518f896e02ea8c5c35107c1461e2ab80e085a30b440ca51838b460e140a25177866607ba461c8c3227a1d928b5c61d047207340d7445788ae0faa8afc2e3036544ee1719208a267140422e8404a25b45f488d5125849206ba891c54507d1444606184df056648ca87ac2f7241143ae321861b1561373e91e8c50900f0e5c4034d9b858e30a26aac171243130a635e83570539308e0f7828d17b70804150819497a7101c5e94b4b97b61eba558c17123b123ae026813d025d237e35e829e91a31bec26487770ab61d7a463c16323cd07de09381f6885b1e7c21648c58f3e484a2edc7a10bb522ce6208c289147310461148a18f462ac244fc1770021127e2c2849e91371e7c46248998f42487242dc7a3169506a60d4807090930c948c5472b8f421caa394c7a10e5104e60b18138826b058c09a477f8f3a1dfa3c0c79d0f011dee3ce877a8efb1e743be47278f421c9a052c167014902860b380a08d371e8c34d46998f461a62350c7a30d4104060b2810081f7059407d40fd82ca03f207cc16501f103fe0b280fe8ecb1e7c3b247698f3e1da23b1c79f0ec51d9e3cf87668d3b1e8c34e4839909220e23f6c8490fd920ee44f885a8fef227c3fb47bd90761ef2415c83b105521de459887690db22cc43648219166208230bc8c70c2d2226463888890af231c42b488f91be223a435c8df10d520d646f8834911b23ac44647cf91a21f3a30bc8a30c2d178e45085e2912f226c2f148959132178a422c8970bc5210e44a85e2878321141e047ad90860f02006c7ad00191ef63de800c8f5f1ebc006414982c205220a3c161028d028e0b380a2829b05840a64af5894a2bd2569c5bd15a52bc63d28af0953b1e9c54e4d418f524682454c16f11512b360b78acc8297059c0a54d3d8f46488269ac1272455340e192918e99ef2c1c8af40bd82de02f205bc16f016d02d60b780b4817705bc05d40b982de02e2679c127224907e60ba81f88d571eac3554cef8f4643aa089c16d022506b60b981ac835f05cc0d74ced8c7e44b239dc7a90e750a7e0bb829e836305cc0d841b382e606ca3ccc7a50f311ce63d487388e6f1ea439b47358f521cd20c8c1710321063e0b8818e832b05c40ca429b82ee0a6a14cc17705310a760bb829c83fb05d40fe41ff82ea07fa0fdc17503f51e5e3d287968f2b1e943ca47938f4a1e4a3bac7a70ee931160278c4495ab05bc56a4ce5824e46ea667c05d22ed330e6208d54978f18745e3480b918e202a657c28f104e07ba423c3c10bc646c4423483d907a0f02652c3c11092211a647c28f03e2209e8c18826990f053c04b4c7d8096029c03f4c73829e4812636c61b090a101262fc43b2479315e26c855b098d2efe0298bbe892714242ae8493000e00242148c55a2fa1322249c5090aba124c0059148892714242ae9110891b030c89d4255892617a4246424f849e0f1c12a4c5388c62d9a390c0230e41314606184c4989736a42848da098931adc8914c4780aa48ba618c1271861300635d860e91af1ea43d2813b187218cc60048658e92235c4324c4582ea190410981fc97872f0c5f64c3782ea30da3dbc7b7001930d602e922e96e303b438480ee8fab1e9c3d287d496cf2d9c5c28b7098631ae43d487a518612f9e09d87ab0f4e2f9a5b8c7a70f4a2dc25f3cbe70e8230d2621cd7b05ce373a620c175241d30fe30886132266347261ec6111afd30ee60d8dc8986f049c3074c3185f61c4a3d9c7b300192ffe225843497fb1c7c37c488b90ee22cc4454b478f562d1c5ff86390c6a2ff25ffc7ab0f5230cc31b8bfe985f07040d14b9597922d1245fcb7d0f521e945ca86f11721229e45388be9857184c68148d5914e2352599c7ab0f522ccc5c88635171d2d1e3d587a9168d30a66118d68984b352c69a85091a79308e6ae85091aa9306e3088dd4982b44643098d22981344645e8c6131a2d2d7e3d487a50276313c31a8b5e974b2e945c287a705722e943a08bd097db1eac3d3813b18921d045f64bd388760f9a5abc7a917a62d5a603c6111b312bee3d587a515f530163d387a5185230ac39f8c2498071e9c3d28c0918061cfc6034bf7a23e10a25e9c6270c562f4a5e1c62717dd1ee600687b910092eee0118bba971b1eac3d28bc317192fae10281ee96af1eac5ab4be985ee03d25abcb571886301259cc74911a6132259ac6331715224e3d387a516762ce439f8b3490ff224c43f84c897cb15cc26b48d9829e) (ReplayFast.packedGroup 6 0x4ec1ee83d916750a563d487a5117e2ea409d81a907ba0f6414a8b3b1b910a561ef87a90f4a22fc5d4813b0f4e1eac304865b03520f741ec8449052a2b2c59dc6350c662cec94d8b8a852b1e942f985eb0d661afc2bc8ba1052a2f646da42958f521e945d480710d921c7c5bc8dcb052a2d5245fcb3f07bf1e9c3d586090cb611241ec86bd07961ad418286af15a2183496487a907be35fc6ea8d491b860b9c5c0862716fd0f7e1ec83cb060a17f42f58b7d23e6123c45f83df25a92dee02c835903fd2cfe5bd86b3167e2b445bd86b90d661de461d4b7d8c2237225bdc1a9024e2dec9168b87080a1e9c3d586090cb6183496485fd0bd62e725bdcad103521eac3d487a7173e14b42918b9317022dfc5c18667171e2df41fd8b8d16f52e7e0d487a70f56182432d860d2592049c2fe85eb080a2e762248b9ba3e6123a5c9cad10f4e1eac304865b035217cc2f5852d0a462db45c88779171e11246d485790aba2e7a5c8cd4d1bb20b9c6c24b8f95a21e9c3d586090cb61ea42f985eb0ef21cfc22485791b922e743138b9a971b18cc6e54b878e12148c3604b738d922dca5b6cdb90ef236ea315c3dd07b20f4c1e5915d0c5634b25b5cd6b0ef235a25a8c35303fd2cce67f877919f92c164078d62960301146574afb9a8a0b8c3d487a5188614b438a4ad1a59220bc66d4a9587c61bac209919490b749040a6482f8c1a47ca317c55d225918ae1168cb6835333b42fe92c90bd6122462081270f561ea43d383dd07a61f040d48da31b1635646d2882f192e011442d865d0402088c54a822f1a7208b401181ed102643e40d0862f0c562e8a54acd8b1b4617f42fc8c67083a102457d485b99da31043e081a9259236946d185fd0bd6122442d92d315f5216e6768c410f8206a442d86511b460f8c9258b2890b733b462087c1035218246ac882f192e01149648da51b46362c2fe85eb0912049c3d587a90f4e1e94331820107ce101c42d81af1a7208b40118b3303da4b54409910521f20fdc0d285010de61c446d4485b8f561e9c3319197175a2ca2417d2c919da31043e081a90bfa17ac24485f908b20f9c20e911d19951f063d587a70c162c142ed41a9a59206a48fa479b95ee23c2114c41d07cd06a667685fd259217ac2448c410bf206a457d841d0452118c663911d00a600442edc7ab0f4e0f741e981710c161f02252c1270c7a476460342298bfa17e496485eb19da12240d48afb083a310409387ab0f4e0f741e984a5045218f432d865d08b2088c0b8860f0d761ad42978b8d116608b4612822f83a206ba114c4a50bfa4b242f58ced091231041148d6b1ac61ea43d2885b0276189c61c42298bfa4b242f58ced0912129467b85f903522bec20e802518821ea43d2822f045220bc01a80370bb6216c09d8c390f36189c88e8cd290b733dc3d586690e7e28c45f391fd185920be1168cf7024e1eac2f985eb035e1c946a6861116ca3524334873f179215e4616479b8f521e943cd85f307a604ec61c8a9515a2059c25480a30636150c3e9850724a60f040808371018a051458045db845a00943d283dd07a62dac6738d4d0cd244740e88ca7044634a41028b6c894b17f496485eb19da12243d587a9171e2e4431387a90bfa4b242f58ced09122e443d38b931376310409384a4835333b42fe92c90bd6122462081270f521e9c20392d908c606a45c389bb17262e44252cd6316a2372c31e91d9105d06a696c84630bfa4b242f58ced091231040938cf725ae358c39281af035204ec5d98c26835331046b18229045e316467b87a90f4a1e6c2fc83d9094a19a442d8c39116a22dc45688af0a7e20ec89e91af081a176c0128bb5035246540898b6d15a20dbc18d8ca4984f372c1e983cb02762f9c3bc835b24b637225b5c7ab07ba0f4c6b58c77045a339c6a6911d03a2329c1118d29040a2daa5d9c7a90f5630cc5188c41024e1e9c2fc85eb0c7a196c32e91d90c1e116435d86b5232e14bc5d98c270d921bbc6ea52d99b224b5e2fe92c90bd633b424492d2a5ab2c1c3d587a90f4a2e8c3338ba8a5a71eac3d486290c5a2e8c5838c32a5a318f45584bff8c7e2e260288bfe95f71eac3d28afb160e2e243338b8aa59f01140f652cd808a0cdc65752cb8042212a964c1270f561e9431d868ca58f18ec34552c58c7e10d2961c6890f314b061918738a57f02e405b827b007d4af6127825104de06c295dc0370656044a95cc41107d14ade35d857509a9212e42583f4a56b0e94959c32106094ac604e8097255f09c405e515f844a457a956c463084943f600490fca55717242444801845a200294ec0c325394aa68a981eea54f15d493752a582e2183a8ebc20123ad4a8e0298098a5430dec13683e09937186c2004c99993632641f0529f8d5e1b843ae5297836a4a5a94ec2e70515200606182e7033e20044018815224207b45ed828aa537104c0f152998a5e03ba1a0c6bd05820d0294bc19303220a8410088278516209c0f65295817e3ae2949c2a103254a461638192a4571424915528f818246c2946c4af080146c600f91b0a347468c3c05177832a0a741009176a5170c940f15289858e0a6a943c68f04fe0262942d25f10cd4a0e89087b6a50311bc928527f8eba1d641d48af0a4fb0c8c39b527b83de209c1465279a23649de21d83ea899f133c28083e9080e)) (q (ReplayFast.packedGroup 6 0x196c22685da8e3f01c431f8295186d01c614a812700e21c260ba86410c1d1bde3208213009e07ea315c993133219a44bf45ab9392199c4e142b980922d3a0d4c43b23f104de69e8723029501c614a812707b20f4c1e587c10c1e18f42d5835b00e21c2437682b90dee0c140d7871f0ef21c9409b8d670c5635fa09bc29503521eac3d487a70dc61b9409b8bd7031a33ea315c77902761ea43d2862a8e3f16ac1e587090dee0b8c15c8071052a049c3e0860f0c7a0f4c1ad92c90f521e9c3d285f30bd635946bd83370e3e2fec5fc873f17de2e542bc471f866e36943d285f30bd61c7c6e68bc90af236c42ae92070dde2fc237bc2b90e1201c40d48295024e1f04307863d07a60f2c2d5835b25921ea42f985eb03661bdc6b28afb1af62e9419b857917822f2438f8dcc8def1c2415c80710dda06a414a81270f82183c31e83d3079616ac1ad87a90f4a1de409d8b4d167608b4698862b8c4e0cdc5fd42b98e121bb403885ab052a049c3e0860f0c7a4b243d587a90f4e37446c28dab1ad6012431581b30c222e446a68dd7057208b437186e517922db45c08b7f17ae18d4400462b83520a5409387c10c1e18f42d58d851ad636ac9648dd100e20b8c3b187251bae2f246dd86f7018618aa392c61100e11bde6d58d6b1b0a0f4c1e5835b024e17f42f985eb0af236ec63980c3091e1bdc20285010e491d8e1e983cb06b6049c2f985eb08ba47dc673857918e51c260d48295024e1f04307863d0e1234d46ec46f78f521e9c41486f68e4b445489b86c118be1312315c0490f561e9c31547098e1235a42d58d83066e01c414a81270f82183c31e83d307960d6c39284bf0c222ee2392cda90f5217cc2f585791b7215745e1470983520a5469a46f78516184415086e5242d18ae6478caf051e2c1c10088290cc6445421d86c080e306a414a81270f82183c31e83d3079616ac1ad87a90f4a368c6bc8d631b9601c46e483b324621c446d782e30a02487a038c1a91af2372c19b92c91b7e0a5409387ab0f521e9c3d286ed0ef22b2c5fd81af00e2370c3b186e30dca10ec5eb818d0cc516ae0d48295024e1f04307863d25921ea43d285f30bd616ac0d987130c5636fc6d18d631b92372c3928779221a15e46d7855d174118ae09385ab03661ea43d282950e261f04307863d0dee18ac6b48d4b045a306c6a58dd90be617ac1ee83d9179244642bc87091a4518ae37b81a9024e16ac0d982950f82183c31e83dd07b218443158b3b0ef2375c6a691191a5207740de8b370de22cc2315c5ab0dee18443d481270f4a0a5438981a903661f04307863d0c561f9c4498d49223230aa449c22d1ace216688481368fcf2dac3bc8bcc8def4b2437b45ab83520a5469a85aa8e1307740de88928b574b242d58dbf0def30245a245ab8f821b142d580108d8b2ebc6d145ab85c606a414a81270f82183c31e85ab08ba4b54200841300e22a4436286f70c4e19441f1813b2496233a362cdc31b96334c3bc804b026d01c630886c51b92372c3bc80708b57010c17181a9052a049c3e0860f0c7a1eac3d388bf0876198c10087e70c2216ac3848dcb118222ec88a881508522e140f747e7835229dc1718295024e1f04307863d25921ea43d385fd0be617ac54886f71b86372c3728bc92232216414885792212123c5b346f78f561e9c33180430c262a546b38dd71a3a1de410f8b650dee1f9c45d881522ed2a5630987a90f4e1b9488c9195177a34a245fc043084a217c45c8709117e2a466ea8c151b9122fe1ee83d907a60f2c3b186130dee1de45b746f78276189c37b47639b86372c3bc8a9108b204da384c6111b92372c3bc80710d8a1bda14ac295153218440298cd28d83012421245ab8c2a18445828d14852b06a436086b30e1248b435686b10d5e0a5456887ab0f4e182432e865b2592112422c81370be617ac2bc8b6d0b5619a43d583dd07b22e443bc8d4b1b5208b40cc855d16d62d6c10781dc8b5719a41cc87ab0f4e17f42f58bd517962f3c24785ab0b021cfc3b188db248205340a78b248e13049c0d481af0f561e9c304865d0cb6183496487a908922a5409385fd0bd622fa360c60d24150f7e61f8d66852b1eac3d386090cba196c0d481270f521e9414a81b3035e1164360813b00e22ea409b83df1b861c2459a48cf8ef2375a360c6c10f4e1eac304865b035211240938295035e2b4432e82010c1a4b243d48b3f23b21ab454a8bc916da049c2fe85eb0802100c1f4848f0a02136427e80111666010c02a80c116d6233c2624b3f8f4e1eac304865b03521124093860d259217f42f58709117f2e6c20047098f4e1eac304865b0892369c22c8ca3008e06a40938295035e1974100843b07ba0f642098bc503ca203c6b381ed10324454212845d25463382360c12703520a540d781b30f561e9c304865d0cb61ea436186c10d721c24681840307c622fc5d38b770d9a2e6245fc8bf16a91b0636187a70f56182432d84490352049c14a81b325922cfc17b86c096ab2dcc5cb46c18c1a049c2fe85eb0d822e6c8fb4b3f8d861e9c3d58609024e0a540d7865d0d7a340c3d487a7167e2e9c3658b76967f1b143d486cf16e922fe36386d116e90f7e36186c916f20a4c68142958f4e1eac304865b035222fc1ef8295076606a43d285f30bd611242bc8ba116d22cee3d487a51752) (q (ReplayFast.packedGroup 6 0x334a338c5f300e20f741e588928c5f17cc03883dd079618bc46788928c5f33b403885fd0bd6024c24545f398820ae21d9c6711b910ae63e0801083ef080496741a9988206a467681f303ee2ca215bc1a70e2507de0d481f705720ecc3ea8071044a0f741e585f3117618bc38a82b7034e31cc125471585c635ac0248c8f018633cc6dd462f87661f540f981270f561ea43d387a50e261c5435b85010cb610ec59586111b6a359c061862e917706a40fb82b907661f5414181f30c22485a2f9c1a903ee0ae41d987d519da17cc2f58cf30af10ece14181f3024e1ea43d387a507a60f2c199835b0d6a1d5c38887130ab615d428082e32256455215cc1f70352049c1e983cb05720ecc1ad87e782ee459a278c04922b50ece0f9835718790ae60d481f300e20f741e582b9049a496c61e42b9835207dc3ea88bb09e233b403887a90f4a17cc2f588cf117e1f9c1d981a724b615e46ba87151ae215741fd82b8917f233c0d481f70faa22ec27881f319da01c409385fd0bd60f741ec848b0492077495286b9187922ee0388225024e1ea43d283dd0796361492d86b9049a35343f387110e26233c6ce850105c620be22e8bba89e31f5467681270f521e942f985eb056e31242bc43df80a646fa0fbc07107ba0f2c305863b118107ce6768071024e1ea43d387a507ba0f4c1e586ad19ca1c4437184d903e618ec31e824d034e496c1ad81f7056e361491a8b6283ef17cc2f584cb0af107ce3d487a70d5a1b8c26c86e519ca33b40388225024e1eac2f985eb09e2492432d843b186207cc0fb83df0ab615e43ea8333105e48d46b8804922b2446a417cced117e36821efc7a90f4e1ab437184d9024e1e941e983cb0eae0d6c15b8dbb246a36120fbc18d21d107ce3d487a70d5a1b8c26c81271aba48d46a841a980e21ea43d387a503ee22ec0d4863d105e0f7c35792490eb21d5c37186e5066607cc2ad84d905420d5c6a88a8b818644e21efc1f7035220bc31e861107bd20be02481e70c7a01c411287ab0f4e1e941ee83cb0cba196c100843b03da206488a86c1223611742ad88cf0eae20bc12841a983ee06a403882250f561e9c545863b119e1174924865b040210ec5488d6b1037012440d4a8b83522cac0d48a8b1ad62a4640786131a512a2e67681a9117617cc25f85eb0af201c41ee83d907a60f2c0f382510c26349c88c835b18e522ee0d488bb1b7618445e48dd6919f049c3d587a5258d22ee0fb88bb22aa22fe31e8071044a1eac3d387a50d5e492432d87590eae08040f9843b0ab6357488d8049250922ee31e81270d7613c495286110c263472278c12709e22a2c30748a38d5e1b92313c359188907de0d48ced1b5618f43d587a70cba196c22c81f7165117e60da929283530f4c1e5873d035217e40f3862706660d6c45d81e70f8201c411283dd079601240f886111032445445188bf240623068f98250917f049c21d86512236183c2ae86b30d7e36d2451c7ab0f4e198c32e88a308760f8c304911b0ab6157426a8db4917733b436248b38c76183a313c6110c4d206e94284248c4f33b40f38071044a049c3d587a70f4a184c4598da71baa012431387791b9a18ec345920308ba10ec212865d10ce080492f46278276189c40d48b38e7a33b42fe85f30bd62f244518579056e22cc0c69197232a343c22c8413240612246868c531a2d22ce3d487a7175a0f8c37548a38f561e9c33183e32495206e0f387c10e7a33b403881270f561ea43d285f30bd60f741e58bfb10360cdc2bc8bc91146093412580110c76024c34548a38c222d946bf81a70e7f1afc14f42b78e7e0ada449c05304a11f9e03881270f561e941ee83cb049a092c31d87e690b3049c3d587a507ba0f2c305817321de09343f3c4850d1517e662085f8856f0adc5c28b5e8e7f1eac3d487a70fce2e1439f8bf517f218d45a147e78f4e2fb43f3863516ba1d045a047e78f521e9c626874117dd17e639e8ced00e20f741e58d591ad218446b387e704a209346b2817316d621642fc481b8f521e946278b8517f517e639e85fd0bf217cc2f58cc309122f2423185790a5e228c60247e799da356409387ab0f4a18ec345845d0ec6330c5e484931ab91d8e3d2863b024e1eac345848519791c9609383dd079606c412642b98f4e1e945ee8c110e82303a0d4c7250c22184c15c84bf177206a45e48d1d101e359a0d4c6110c261f9c3b18071044a01248ac81a88573184430987e70ec61cf467685f30bd615e440d855d057236d240dc7ab0f5230343138c0a85731cf40388225024e1e9c3d283d30796344c407911906b635742008be117be117415c47638e7a33b43d387a50be617ac1e983cb1b4e1b146878bc9101e15e41ad8bdd17c21cfc5ef47258e7a33b42fc85f30bd618443b187e719da18443928071044a01240f88819222a06a438f8bb90aba10a23f3c7a90f4e1e943f38627182e1d0460c47e78f561e9c09d8741182506a63d587a70fce189c09d81a918251f9e3d487a70f4a305c60c81a98e7e1de40d4911a8ec7369c5e485790a5e300c6258d8a8e4b310439e85f90be617ac6b38bc90af214bc4598c028e3f33b46d481270f561e9422e92c7224d176e68b8d230ce234a214ac81b03e107de09387a70f4a0f741e986af15621d640fb822280e31c7c038863f052a049c3d587a70c1e) (ReplayFast.packedGroup 6 0x101c01d47e3984a1f8c61285731ab530ae66480491975309e0b7816b00f930960b4816b07a20f240218c27183630ac0248c251ab530ae0b4816b07a20f246cf8c258e3e04a41ad81772431306e6128c1a984f010c9174a8f82d205b45474c258092011464a4c1b9912011c6ab47e387ae0f441ed83c9008a15cc64c816f02d61f8a60cc883029a49043f24c1781fa494c4204c158b720e6c0a64c1386e21d92608c6b30535303e941828e8ea71d4c3cb4c0d85220b5a605c32103612ece2588bb298130c9418e81b0980f18241bd837f0cc1301610f81949807014c0a78c730252165c0a24bfb807200fc25d88a897f30c740c94bf5807e00e42a384bb07c12fce13584a90d3d2fc618d854317df03fc5f6d21b01452f9e1cb814c97c30c6c3934bdf88960f9a5eec54d0a8a100a10dc21d042e0b7a10ac21504360b7a5ecc3a90b8a1c343cc4bd78822100a54ec37f15392f5602b847908692f465c5928d0d552f3e89e88088cff09cc33f8b8b16892f3630e912497972e2c35584bd00791fbe3f786ea979318848c94bc78c8a11fc21a4bc585fa06ca5e1c27703212f0630e81d10c5e08bc8b58193048e06a40384bbd897602ea0d4c1a9064e064a0d4c039159a06a25dccf611eb2118c7ad4bb5841e197a5d9c271011e02e25d7c5bf0eaa1e525d6c5531753153c1f44ba78c9a0e941ce81f296ef0eb45bb4ba58b922e8e1d48794974316ec1f08b9f8a8e448a5cec8550b860fa42a283e0973719345c08ccf080210145b5c5bb16d52e661078660972f15748be4b958c8e07ea2d0c5a102892e4e2ce8144972306541928190971f07640c84b8d83b2064a5c5c4b90d552e1e1bf8b42970b07445c1c19106f6064a5a0c52d01e50836320820d079e06541bf8b409703017421a4b7f8aba13225bec4ab091d2dee2a4873a96f317243cb4b778b924b0a5bac32b01d92dce0ea81ac96df188c0d94b6d846609f40d74b6b8a8e224a5b3c62316cd1bf696086fd0c1d2d9e0d78b6703fd2da6223841107c12d9e0fd839d16cb0c7c5b04b638b96173434a42b78c9a0ada5b0c27506ea0b7a5afc4b908392d6e0b7816d16b50f760b4816d07b92d760b4816b06a604a25adc1d100712d5e0b5816d22fd2d5611f80949523187c5484b4f82d605b406f4b4d8d7e134a5a3c37f0ca62a741f5459f8cba197c1bf859f0ee919fe257867f04e61aaa5a2c62308012d0e3018b418cc22cfe32e8b3b896a1aaa59cc5450b860f8259bc6190f0a1c4259ac571086d2cce3dc81a296631a2c047868c96571c1493e4b298a921ce2592c32d0e752c1e1c48309238d2c162c7806915f704e440f876695a30c543648726959f17141d4870d0f292b2e22492c49563155c1978112953309fc05e4a958a8e15540794a918a5a101246bc5570e75233e35a9174918311641f348bf8b26166426a407180e24a8245dc071234122c60389220828701c40a1456380e2158a452c0712315224e0388ace90ab01c442a485980e24732424c07123a9211e0388848901f01c48ef460180e246e21f0c0710c010b7e03883e085bb0b7c1e682dc87e714241f9420b841607ea3ecc55b08ba10e23eac17522f107ae8eb81ea8f8316e41cd91e08f570e6c3c047a98b720e6c42347a785c6140488847a58d6a04ea3b1c82d0f011c9627f83ea8e3f15d40954715823e1d62362c60b0c1a19c63ab81250eb118c6053803a8c5b192c1ac81fc8c530fd42fecbd30d8117ce27783ea8bd7014c64345db8c962dea252c52d06090f7617b80ec87b3013c03f43d38fb2102a1e5d135098d0ece3bc8b388573016c2b98436856f01740fe41f380ba07fa0d4c1d1007d04ee0ba9190824f058c1b6806918c901c66208ced00e204ec6d58da3024e1abc594412780e233b409d8dab0c7a049c3e0860e82771cf467680711ab2368c0d487ab0f520f4c1e586c50c5a18a46b8835b066e2fca038c1f300e204ec3b182b683e707cc15b81a90f561ea41ee83d9101e2f1c0ee86310c5a18a45b041f3827607cc38a82b680e30adc31d813b03e6117403882250f561e9c90183b30cb90ade15b8071027621640f985fd19da17ac247809300210ade09d85fd03e633b42f58c47091d07ce0d48407024e100209dc2b902e60adc6c8813b094a367209dc2b71b220ae42f988cf1b2a31040d487ab0f52184431686291b3204ec61981f30ef21c7a15bc2b90be6233c0d4840719da0adc92a83ef08c6102463783e708b2176c3288bd10c5f07440c845db80e20f7462085f3119e06a420387ab0f4e0f4c32e822303a21c9401f80e916ad0ade03882250f561e9c31782b70cba196c1d9c2010876206a15bc1a9080e0adc32883e6856f18f4304862f00920ae42f988cf035201c411281270f561ea43d387a50cc610ec40d842510be229422c85db040a0adc0c881d1034e1c4c3388dbf0766372a338c4070812235c63b8c6f0ef231d22edc1a9080e32742ed8409168e32140e88c5a8bb7184c64e42b78c7a182446781a9080e01c411281270f521e9468a85db056e2d1a317c2b90be6233c62081a9080e01c41128d6307ce116421d8c8b008e3594314866e8be733b42fe85eb0912122c31d88b08573310403883dd0796093412588cf01260ae20fac55d222d06a603887ab0f4e17cc0d4864103ea19720d4c1a90c5e19c44678715890a))))) (q (q (q (ReplayFast.packedGroup 6 0xe9460482dea31f3024038518d8eae462e1d18798a2ff0b4c0ca47618ec20a8437447a58c3e1e928bec2b3204145e62968c6c8d130eb43448b78a2ef0ccc147517586e60b6a8b9c2b30515459e1718b6e8f8f1ca43e3840a88b7114c22d4483890611c41f051118aee10da5e6c0451dc109262428249179a459c88892a2a2cf12141248bcd254600d42005163874a092a5cdc47918662e6a6b3cd670349457638b83a916f1456e0e081a0a2b3137c263515586461cea887c33703e110968878424a28f219c9564bab88ba2eaa892d1250ecd44e601c8acd007d44ae677912983921a4c45b512785620abc7df512591b622342b0511da44e068a318c54d0aa218c288cd0f92261445e2bb8438a22309ec6eb510d83a22f32877d147098943a62ad912a9fdf146459b4dd98a120fda6ebc1af03660c7c0f24dd5a02607047f74dd186aa07f26e6c27105bd372e12081b288b7116c1f04dc98a0235426e1c27904fe01fa6dfc07b231e02026ddc2d906fa037a6d3c37d06f6369c1e7837d06f602ec03d4db986e60b623d4c1610f5136d61d2873e9b630bec9044dafa25213126d5c3a500e136a6293848e9b4f020425b807a9b4b0e7416f4da3882a00ea6d0c39d073e2dba6cfc103020a03a40d881b304de07926cec2ef16ea06c26ccc39f036536561d486949b1705b46c54d919ec20ac47ca4d8b82d603726c2c271017536066c08f17055e3d8a041c3750105360e0a082de84430eb43cb42198442086416f4d8185620ad47854d7f8a9600fa6bdc7850e2535e617b829a9aeb16442cc84369ae3153c39a4b3581ee00ba3f1c51509a51f661fc87d9099115c62b88b350fc610e26b5c353053935a629684029acf0ccc11281fe9acb2dac21c4d6384e6092a3d4c79d0f5132560b28c948db3059c36c47c182c21f02093c58d024d050e026814286c3059c1b041a983a206a25e0cb5b17812c1e1af8b0696d3103c5b44b6796ce2dba6aec4ab1a6134a61358d289a1f097c6874bf9863e2fe2217c449085d2c260248b0891a7014c46948cf8c86233a582c36f16092a4e3cf8a9283f319040fc4cfd8a8633f2665c4a91995304e2c78c1298df18fc6374d5b89fa0fa20f0c6bf09ad077e0f083d503bd30f63218c3c97c3150c5f04b358c922cd25aac05516a9356635a9172966f1ad459b4d57804606825a8c05916a1226e2c7889a80f30e0403c4c3380ae30ca6a8c623080930c61d78c309a9b188c2014b5d80b22d72592c5531649352e19788d6965715245954a99897a2a62316c0590c592ebe1d18bae83e719340f94d498aaa4aea6a2c6bf053934fe0b891629a73083c0ca4d35896202e2699c173231934c625683e69a5312a40508723199508e630e82390365349e09080ec9a47188418181b29a3f1ae417d829a9a3b1acc3734d178a7e18cc39445ef8eea17bc39d45958b2a1dd268ac26d0495036619380d905b5344e10f81909a1f19ac34f4d0d9eda3e342318f789a0709bc1d281a7049530361ea83cf181933fe301844507ce12b421a4cfd86361ca21b0c36104c6329236cc26b09521b6267dc6ad19b52d1e32a8b47032907e610781f899ef014421b4cf38a124722676c6530d15339e310860e99cb05a40b5812c907320e44734ce18c321fe266dc61911651c6623f871899a70f6c1e4824b0c3a0942665c26b0d39331e40f81389987193c3074cbd8c7e0144226843698ab31542134cb7a27a1d9a653c6c30e751eae2dc87aa99471c0439c4a9b80be0292418c6b9053e1c3454d42e9907a20c41744c9d912a3266444850c992f49143d64c95861a48ec0a647b188c60fa41f5840708761ec4923433f867e0a7219ec33d05392b860b1816702c229d40198ae099270c9c06c8c6b8aa2044a631cc9318d606f46314c938376071469f4c8b847e06ba644c59b070a035c0a24c879b020ac468f4c85807e02ea5c0c64d170101e603c85a098ef09dc05e4c7589e613e41f04c6f889210da633c0c323fd319601187bc98b7100c256840498b30dec16b48a9915212c425e869098a70e0c1368222989f1ad431e875e989b10dc2558438989718f4357876b0eb9312610f8c0508b2197c5a38660987f104c2014c3b86a60ada618c5cd0f292d962c983e909662e8259cc29d063a0a7a469c213188a05d422c811b01011ffe1ce819516ca064a3f1c4ab0d7622fc35d926f1672135238cc645087110c626388d30e8d10be56585bd086d10ae357864b0ed61d743ac813b075a1a145784007808617d40b581690bda1f8c25f80070af210ac60d8359025110ae021816b02de116403e43cb90c20fd2003c4310fc6156c217845d0e321364215800b000e0f9c20383f50796213a38cc719085d10c62188043237d10c6217842b008630c43ff805f18762d7421847ff82de05ac03e8c92886310bc218842b187e30c46b68cc502de05a40b5804302520ccc04a816902da002c00382250ffe310e17180ec986310bc215843117aa010c6218c3116ba12961eb8169079205b407684a501dd310e0b7816b008601f261fcd3317aa32d261ec78523f530ee6a98045192510be021842f089210d261cc2e301e110be0b7816b008619342178c3700fa30c261bc16f02d2025a618cc7b008a32ea612c16902da0c0c07647e38fc630946238c30986705bc0b48479012d30c62b98ccc985b) (ReplayFast.packedGroup 6 0x59448f811b2666063c0b0816503ce29ec5408ab502ce299448f815f157607a455b88e1063e2a0c55e8acd267e4812542c1450b4216741f54a83880e00fa540c381044529ee0b3816102ca063c532933304ee09c455a8ab703d22aec0b08165031e247c08d4967916a20ec206418f8206063a470c3a51b99063e9a0918314f64d040c788e102c216740a283cf07024cf402980b9260a12dc33148e194f600cc1f4483384ee088a0c7ca7b00664d040c7837d11c245c20c7c20114f600cc018934101d20c849998161004a063c4b3837710662c7c5918b1d03d22c6c5d98b2107fe2a024b3ca7b00664d040a288e18b4216741f248338402063c0b08377106625e458c8b27267e05ec6748a7d05660cdc68c8c4b1a4920ce1bb8201031e17741df83bd07720584171883312ce2c3c99f817b19d2320453e8019017e0acc0228d190ed2312c4708d25101646cc0e38c8f1052066c3dd483386ee0f0c100818f0bba0efc1de83b9076a07a453f876711b62384419880b06720a0c541817b19d234940e382b30c7a065c68c83050d5e1b943818758950705845888b0d162a2ecc1ff8b1315030fbc64882051a1529fe100818f02c20cdc3a18a7d02f6257c99f8b1694fb0ddc6838177067e182432e933f240a4c1253dd34106424ccc0b38161004a2a0c53e8a85079e0e041bb838506fa2a04544816102ce29fc53d83a511f6079c2ee83bf077a0ee499f91f3150e340c125874314f2065c0bd81c7179e1d9a99fc11d00212a161d2815f028a168497f82df0b4609b43314a83a6824ccc0b0816701d22a1447d85dd0772176408d8a8103d24cfc53d811d07022a1c0a2859d0b462a0c54484c10e86157c44688db0ecd4d06026933f06424d049a1814102be02c440782df074a0584999804d24324cec0f48962a68705844b09218a683059c0b0807311f6486299fc16702c223ec008533d92c2004299dc96700214ce60f48ab6a66f00e418f932ca41b48343955335863a2e32999cc4119714c1625e93049abf155c9604209841234160eb8190997332e468286131abd32e60b88cb8a6031acc1639300a65b0e0416f827526594cc62ce84fea65f113c1f3532d84ee00e2995c623045d32e68f98cb889ab0a440f084d501b64ca6075812ca2e30df40a24dd1808a00643d74da5863a36920d0c22d034136ae18e8dd11b5645c2993c185051947be45c90f9220a008c28482e723de48aa992c24717894c8e0818bfaa6430c0c0d8531f832a064415081b522394c76359829ca6234c446a28193032a0bb417a8b60a633192c3af4235848608d25b6c6470c3a2db4346530b84fa064226ac6bf09a92e663208b9885d70bac6ce931926154c6e5a1860e96fb16f45be531985da4c5e19380eca62b04a4989c3a7053d4c0e0e69302918b1b24462530986be4c22988c6bf05354c3e25e86aaa61b1ae414f530b8c0a0a6a984c31110794c1e17b81aca60b09fc05c530384120642980c7ff05394bfe1d2827305bd4bf62a98734a5f71abc37486e30aa60ca439c52f98a2e044c07652f78cbe196c97ac3830b361dd2965c40925954bce2c885450b760f82978c4b108014bbe371837f05ad4b7696e83e8a30f461c37352ed827a01f2975c7330aae03cc07792e9874e0c12973c6e50dc61c5c1be831d01b60b5a972c557065e1ce27f6c17302e23fb43099046a5c70d6c1d0812aa5c3003c09e812aa5bf17143af52dd87d62dac26a52db8b7a0f8296cc9cf13a60fbc4eb52d78252170409751cd85aa064a673c479222d06964028829239a069264ac3931929201e2db88068493186c12446d98f461b623e0c79d0f8119260b98ce68ae319242b841a987aa06a25b2cb6507d545ce05f91729b9718746e54dd18c963742687c49b1a1d10be31f842ea223016c888511780b6445a108c05904214b5630f8d68a5a705b40b580df19d54b2609e8128a58f0c9c16c52c58ada10e2961c2410c3a06ba5e4c173179108d611a82de9a671abc31e8d32a42f05d490b52bb8ed61d5a950c17123114a6e02a81fc97ab015c23c8bd4a33f1dac8cf52938ed61972166c2cd17194a3642788532242454494e8daf2281451601184c5228a0fda942c6af244144463249110a22f192488b527d8a122b5c2628879110243e44158daf253907ae011822d03d536be1508285032606d48984ad78a1236bc8a041eb95ae0a841468823104a43e440a81eb03412b5e0c98195036a080456b81a0a4df191467048d589b21d8689088d5051a1d843a34ce78d5a339a1a1c76b0cb508463208211068607f292fc27b0175496e2e28792a4ab18143b58c4b0eb22d0c1e38af0852b1de414a524b863e0c12924c3af0f3104ee357813aa46b00fc01d827b03b948c631e91d8a45b080432f518d8ed6463462552218ed61ba290dc22d1e9d1d3e3a78660985f007c61752178c821fe2905c20f0321480e0228e9e981f012419b8c0ea3f319b43a451f58aba0cdc2784885910a143a8f0c0490851477e2cf81949803190c6004bd588022f54202515da2ba1c42117cb5b045d475e0238e96a3ab1e0c8cac14d23271f2447a4d65845a1eec4028819232930ce324919297ab30cc23c8d6517a947361478225066607ca8dcc45d15214686116919583da475c0d0516f8d7a45ba8c8c50118d908be5c2822f03a218bc0d8819304da)) (q (ReplayFast.packedGroup 6 0x29c6938861119b9206e40d83db079209340b7816b14ca32d463d822d15e6018c546481b90363312350c61b22dd0a5e3508a6302d205b42528a710c362a0c35f80ed02e217b42fa861b22de2a0c2bc829719c92a0e31d92a494f70ccc5844a759b6618446d64a738bda0f442fa83c906b615e46724a7182de05a41ed83c9049a335c537c05301291a8635084a494db05a40b583d107921c7c61046a194d6014c53580430402298c5ab86650bda05a42ff816d091e32ec65a8cab045a07b44098819151e2a4407780ed117244dc6668ce30a020b8c06084c50df2136426f871d0d423372535c7c514c529a69528a6294cf17ec2ff841c94cb118c6624a6394c60f6c1e88223009a309a531c3db07a2259e22c822291d317b40b4816b0bea04ac09483590af1228e658861319a121d616a8d8a90bb078c94848578ab60ccc672481b99ae32d411684631035211627a84fb07c1044608880e08b47168c0a2483b865a203613a81e290171acc94448098b3213fa3cdc1cf0576064a3a1c5f108391c2e5d687388e0b18140d5829a8dfb19cc0d983ab05bd1a861638d1c8083075c5e180408d271afc1d093128ce706c413781b28bc318f493f45df8f322bc42e281e08bbb152c2a884d288cf09ec05e440b9e723cfc2318f3687a715142cd83e0877b0e941cf83c507860b8416b86b3053d0ed61bf8774839716d43ce826b0cce46920e4c79722c21e520e3c74d1861063e2d887410efe23a43b2415f8a7e00ac31c83d301450226210857f108a021644785608097057c0c7804b02c6059c0b08a75128202140438010810b058c0258161010a059c53a803115b6063c05680ab12822b8499985e10bbe0efc1de85d9004a2b7c0e58ae7076a21d40e381c90bba02220e4c9410816217434981c9045a119c04441c78642071c33986ab15ca2b8c332840d87de119a044c08915c50ed60b08163009600949998085031e2b840b38a75015a00c456d81cb15ce02ac2f085df077a46bc42b840d15c60ed43508aeb0dda1c0c57486390e51103642b816302c217842ef840d0ce7250431c8672876b215c8d7804b02c6058456f808502ce29d40188adb15c20c842f085df077a0ed42ec80250cda1a84376878311e221dc23383ef15ca071c382872915d11a862ee840b0c72357c57441cb82c6058456f85e10bbe0efc1de86370396072411686fc839718dc4a0880d101620ec457840b1a1e33bc1f68ae30cca19a457583a90b921e5c95587990e1630ca0c7c08500964ccc2f083bf02c6059c0b08025031e057c53a8ae100624c1456d8ae70c6e1d0c5718d3504ee2b740e5880b115e1a820e5c3bf077a072c1028c788e8718dc0b3816102c629d40f385e10bbe1d0c57583a90f36343c6778adf0cca09c4128479b916a20ec20585dd87de17723a1c6370bc2177c1df86670dfb259c34f46778bc20efc1da85d90cce1a7c3cd87808ce72ba435586770aae19cc37e45dd81d22b920e3c63915d21c14594418f82be012c0b08163128248620afc0e5010b012c042816302ca058454f80eb155a24740b38a630022057c550827700da02e469a8acd096e2aac1ff8aa715520fbc02d81231b0e1084557415f82ca058c025891d02c22a7c99980850022059c531818f0976071c05c827102bd071e0b181650096247490c418f82ca058c025891d02c22a7c99980850022079c01f8d0302bf2a8c0f48121154902160b18165009624740b38a6302c22a7c042801080d71dac451404b831e0e9c025837d02be0c7416f81c7022a238413b9333022e01ac54141c780d6063c1be816502ce4ccc08b83a702be0c7416f8ab3265a29aa025c06b031e17741df83bd077205940b3802514f62ad40cb8a6506ee0e14544804b14da29a45378a6714e605ec08c81c714e220243a18cb68097012c5328377150d2a260258a6506ee2ad453d806b031e4ccc0b28167034e2adc535404b94ca0ddc1e78a7b00d6063c99981e702ca012c6818a88809701ac0259138956b063c0a78ab4950f29ec035818f150e4cca55bc08514fd2ad653d806b031e4ccc0f3816514ca0f3c1bb91631513045453f4a65831e2a2453d806b074e4ccc0b2815f022e0b7c08a891f14ca09c4559c26f00712a2653d806b0096063c99983d5063e44e408b8039150f022c0428a8382ca29fe48f8a6594ca0042535ca6b14d207a45374a7b80d6012c0c783a72666079c0af838114f64cb253ec6030cb529ee1ea9335044522a60e48693119901ae072818e8097063c072816502ce01ac053804b11ee0042035c18f074e057c45480b11b064ccc0c788a9022e01ac0398165123e00448768a65924607a4492491f92560042454c18f074e4ccc0f3816502be059c99b803914d2340c53581e9022e29ba0c7c165031e0584454804d123e0042454c16702c205940c78a6514f629f455a827711522a0c55e8acd00a61f12454c16502c2063c53d8bf902ce299453e8ab504ee057c1c082df0752238455b891f006a2af48f9830101de4c1469a88a916522b0455f8ac30cd618cc6de4a7d82c205940c7891f2666079c53e811b15762a2499c4a7d8402064453dc16702c205940c78a65123e4ccc0f38a7b15022ad4543813f06ee0e141be8abb158a2ae40f48ab715122acc0bd8ce9267e29fc53e8d250566312c68c4a89a3e6340a543c18f02c2) (q (ReplayFast.packedGroup 6 0x25441780968127001c1ee8a8f07ee1afc1ed83c907f20934535817701261a0c343860e87f305a40b78a6e87ef001c1ee8a8f02d2156c0b68cc5196a008c077850109960fdc426914324f10fde3e183f6800f04ec00387a7197d001e09d87211ade026c6a7855b02d205b46b98a73000e05c40ca881b2236218c89a83f910ba0fa426c8a870985217631e85fb07ae05ac1e883db02da0f8c06f82db0d5e47643b586e31686186439c481b88760fe631e83f8800f1c84539813b1ade026c6a7813b1a1217ec1eb816f02d60f442fa91b7191a0814003843b0c7a0fac330876b05b2362c27f4007800e156c09d816f02d2446c43387bf03da08945378cbe8e4315cc2bb8a8287f319843b58d77052f18446be413b82760fe4390413b852e04ec54788748f4f014c536472182760a0c1eb8169079205b43d380ee852f04ec14b816d02d203b4077828307ae0f24292830507f32d6c451813b02da05a407680ef05060f5c1e4852507be0c1214bc13b052e2a3c5334297827605bc0b4816d07f2010c077803b0a02206c0298cab18ba1c8405f80150f7a214c14b83f6903705ac0b684ef01bd1f5622483e68f4f03b429283048e43008462e43f9850604ec9178a6c827704ec1fc8a748ca305bc0b4816d01da03bc01c82e30a02206a1fcc3f90faa1e9c328816902da03b4181816902da03b417180ef0a022a24021804d00b60164029885d0e424b4c5388cea90bb32d404d80c30046217462e83d707a20f6c1e4801700264c7c641485d8186319c3dd855b105245dc67247d5827619446128d4707f20fb42fd81690bfe05b43ea841d01da03bc17185010e411f561fc813b0ca2309437682831a8e17ec1eb816b07a20f6c0b6873b1b821f5463881e3081207045778ac91692150c18d872711962d4c92e80fd167a031416d47d582de05b401d470f88c61092328c3f907da194209dc3f907da1944356828302d205b407680ef0e1e04ec54188b90faa23a209dc13b02da05ac05f80c324ae33c209dc16902da03b4077870f05c630941fc816b10ba34ec531802318d204ec54888cf02e2003c688812b002e06ec00391190f5d2a460b4816f07b60f241268a6f199921760b4816d01da03bc387850105c61ab4544800f23110a5e14b8c5c8ca317ec2f6816902da4a621fcc3f905c6194442e816902da2a24543c50101dd19465438651050617ec2f6816902da003c45c80ed01de14bc387863d0ff12a1e328885d050605a40b684a501da03bc1718501150d2a260b4816b15112a1e141816902d62a1c544c12902560ccc8744a879a6622e2328c85d02d605b432880df14e3362c26c82a1018605a40b680ed01de0b8c28092328ca3194453882af0566346c0b891f319b929c642e80c302d205ac0b687a701da03bc1718501051620a489b84c90ab604ac0298cdc8f4f05a40b680ed0f4e03ba532d283051921760b4816d1b1a310c42e48b980b22a0a42ec16b02da217405f8cf101be13f453a485d90ba36dc0b4816b02da29946788d8b01de037c150850109fa0a2c45c8db294cb05b40b78a6510ba0a0c0b480ef0a0229c46998a8316aa3332541c16902d60f441e48a7306b6016c0944a719b6e36cc8b988b9904622e45fe8dac94cb0a0c2524a6382d205b407680ef05c60c0c280852d1a763634390c16f02da00e401d81b5080e1c82341c5ed02de05a42ff848b0d0602520c6c0190f79026e532818d14c629c4532809b031a18845318a870d6e2a0a543ca65013606343108a6314e61ae45414a7182e2233a532c09b031a29942f685ff091229ac1ed83c904a2348a535c16f02d2014c04b4a698d6a4a82532c18d10bb05a40b6852d01dd0636531817123e6063242bc0530255063604d83dd0319194667a861119f1133630e8a82831b32ec664816d02d203bc04d80ed05c6298c42e8cbf185617ec2f685f5099a29cc29786231a6606bc0c68d8b09fe140410083eb08763334061912d10ae32ba266c09b14c62d6c2fd85ff151e107493a85fb16b617fc547841d07d213bc1f4816d02d203bc07683d707a20b6c0c981ab02e213341f386510c1d21d62fd85ff083a363c1f484ed0c22365a42eccbb044a30ac10081ed19a60f6c1e48251197e298c0b4816d07f2340c077885d0326298c1eb83d105b62a0c35786b114e521762808819226e298c0b5816d10ea037c26c8c5114ea133454143f982d205b407642978812334204dc09b14c60f5c0b483c902da03b407783050a4a2dc438792a114e5026e04d8a63052e05b40b783f9007206342fd85ed02d205b40778d1f0a5d0fe6531829701362d5c2fd85ff0bea0fe427f915687f30f5c1ed885c81370fe404d481b87ae05bc1ed816d036a078c61687208137206c531809b0c320a5c0b885ed0bfe0f243ca91f31a2a122c66886910cae29c21fcc3570aea339204dca6b052e0804021816f02d217b42ff848907b60f24126809b198a335c65d8cc9196a299411683f922c9206e0b4816d01da05a453186bf150605b4077850105c629a414b8a6302e208042f6816f0bfe0f6c1e48489049a4a8c90c8651150e206c54481b503260a446728a8d89960faa544c8610e41206e2f685ff091234dc695881b1a852a1e2f685ff0912354c6c4881b1b2529a635f8a68905f089441743f9804605a40b6910521f20fe487885011871) (ReplayFast.packedGroup 6 0x1a545b185c515d92706306860b0c0e26ec2318f970d2a1e2c2e285bf1f3e135c4e0855d1f112be63068af8962b02fc157911c962705cc30581770c0e03bc57580f50d2a2c461908b0f87520c12586c17502e24024309908c961709bc1254afb8e96196a57cc54d0a8e134a579c60d0c16181c676875695e304e430384031936170c237c46f07c12bbe22c83ea95db05cc007860b02ee181c07780f515d60c8404e83051b2a3e5a575c17302ee03bc95a80f48a371834303851b080a16f426b47d1840a006c8a992ce8ecf05cc0b88025004e2baa251c4a30b1602843b3913d0fa12bae0ef898095c7033c066891c95bb297452086cd13bd2afe306817702e20b7419392ee957705c40b981de8fd7264c4ca8633130d1fa613a91bc8b3728cc1f78a168b23003c0bb817502ae04ac04e81290ade0e7c2bdc37906b504e63058add0b36166457581390cc10da627c8adc8273182c0078add1aea16742cd85990b222aec2f885e50af618341ba8ae30cb62b0c39e875700be01f40958aed157e04e44a7895b129a10842d4836b224904e65768add0b36166455d857b06d204e43f487eb10da239444d8a27146a108424b844095db2b742ce859b0b222aec2bd8a5312aa0dac57d4aeb801e2b742ce8591025d2ba62cd83ea903f207c4414adf8cf62de2560c1bd1f792aee56e8abb0c1616642cd859d0b222524560866106ea2b7a572c17102ea09d45724ae782e205d4572c3750445226618a88990d92483256fcadf15c7003c0bb817525c5119624b842108c92b860b9817504da093256fcabb13a2277c1b8857b0e7a0d1c582889b133a239456187eb00be04e256ec45507d52b6e061828c9577115455d4ac9801e05dc0ba837325c52b1e0078128940f281c50286c713f92b16030806313492aee55d83ea9587182c0b881750cb609e41114ac1801e04ba55fc08d0cf6123a55ec5a9092e022255dc5f10bca05dc0b888e9108a0b7255cc17702e20f3c1ea82d6956f05c40b981df12fa248c4d789a90c1a05dc4ce86e701c21b340668a9f1f5e07147ef4ab597ba4ae2559ce431d0e0b9c72d404b82e605c40258c631a0207046304729863218d43944aaf89de29ca26ac57524121354614452582e61adc181852501ea48fc26b4aad8b7a0f82036c103264601b401c4aab8b7a1644272848307c2211c8f1458381de03d42a885829553053c0774aa782560ddc1ad4aa586a60a7a551c0c1104621e48cc4aa1820603ba0eac1d303aa0b7a54fca9f1c5238d41598e0e953f2a7c72f82b51c252a7e15882af1c3d2a467428e310562396a547c5c307ce2a262558858950f1ac42768a72882b181c20a92f11b4529ce53984d2950712b425c8c3c9417282c3074007800e4c4253ac007260129ce00392dc94e3001c8c748e1800e238211ac00704692116003884487a7001c1e94a6f800e4bfa536c0071b5529ae00392f294cf001c6d246fd800e1bf2531c0072659116e003845a8907001c2414571800e15c210cc007043123a60038c74842b001c10a421b800e086a45fc00717e922ee0038b6a9173001c5b247ff800e1ffa458c00716c122960038ba09147001c5ce4893800e2da243ac00716cd01c6003807090bb001c45d4859800e22c22b1c0070ac5215e00388a490ab001c449484d800e2152423c00710b1210600391ec905f001c4234601800e18021f0c00707c10b7e00382de9037103c22283e69023001c02b83ff25e610e23fdc00708ea11dc1f0859b0cb619843f3c27917151f0e23c8aca8f4f157462a4721a4121af41ab82e324d21d7a38cc2fb26191a8602b87188d0f1e741ca88408ca301dc63b45ff842e4c2a2fdc057085d17d60298157256117b607785838642044a1fcc0070826148c1ff84030c0a0fe41f490ff117e12ac27292da894b18f45e443fd88920faa1fcc3fd07cd0fd619b829687bb112431f865a87b72be414f43d780ae2f1a1e8c6b919b50f263228244852f1eec883424580b610d20d5c63b22f505be00e91fe82db18fc330416b898e0fd426c926a82d309045ca4143840a07b209dc17723e5026e30f9216800f026c5ae8006818f008c3dc8d568137001c61a8007027605bc0b48cbf16aa129400385ed02de05a42ff8055186e02541228488800f001c2fd85ed02d217fc0a1809b000e031c63d409b800e026c063c16902d6215a04dc3f900be306c0d5809b000e3394199813b07ae05a40b583db079205b414b8cbf18ba32c465d83dd0026081412581db196a07bc0dd801f103220445978b0b15da2b1c59687bb0ff616b42c1822b018e062c1b48c18852f06ac09d83d702de0f6c0b6803903ba0f7465f41ab87f2026c0ca8191000e339409d816907a20f240b680ed05220d6c6bb85f503564b4414b45f582760f5c1ed8d2f094a078c3288d6c89871dac37243f9800e05a40b5805b0255024e32286190fcd001e003809302ee0eea049c0070bf617b40b4816b0bea05b404d80930af24534904805305f603bc297850119920fe426c8cbb0ab6333426181770bfe0f6c43d9143223610ec350863d0d071aac32f43f9969e156c6558ccd1976030493b912c87ef030400c91fe8127001c1ee816902da2a3c0498d891a6e0fdc6648093812632ec1e483d707a2001c1ee83db1a5a2a3c6a9816902da0fde07780ed0a020b8c029816f02d2)))) (q (q (ReplayFast.packedGroup 6 0xcbc1918329065a1b0c3978b270a7a070c39981390b4a0f8450985d30b6a04022e9cb6513ce0a1446389fb01ba047c08b8a2f0b5a25b2080cb2706460cb4397853d0e6604e42d283e1078a0c1c19783290d86070c5098b650baa174c2d48b2f0976259c4f48267018a2fb40804b2f8a7a16a42d78323065a1cbc39981390b4a0f841e28307065e0ca43618b270386284c3038401165e47744634b2f8c1a27b44fa89eb0f2a14bc3a584cb0dd12cb625b83e6942705cc0bb8171005a009c36c890f0b6a16a44b384bb16c2286c5098285175e27da4b3c9051236244c1428baf120d243e50684bb12191da60e082e720711b666ea81bb038a41320e1c5d90bae17442d28173001e05dc0b88929124e248449885b50b5224fc49b8795175e1d2c39e891f127a0a141c4835f16ca1d946ea88e70386329229ec17102ea0cbc1e683d5165a14f447b8931093a1b64497876912ce248a471c02b12591da6197853d165a24c447b849d0db224bc19689210652249c1918929164e1cbc306817302e2181c0bd87690dd20f8c200892d00562d9c5b44769865a0cbc29e89210652249c0bd8b2d126223dc24e86d9125e0f3436d80e1126611643b448c797422d923d4cfa103823eaa3b4c13902e2051448e8ae300c23ab236cc32f11ee0cb44908329124e0c8c4948b270d8604e40078171060e0f341ea83c508761da436d80e112662d0c36c892300fe05ec0a28ae31d591b660b9800f02ee05c40ba86550ed624e41ad891f050a0e241af8b650db207146ea476991ee099c0b88175079a0f5449e836b0b161ea4491822300be1da4471924501411ea621d860b0402198229ecb2d164e1ccc361817102ea0cb4194832f060e0f341ea8bb3121e26044c588fd093a2d24111897d06ce098c3d4898900ca14f436d8b2e8a7b260409c80e1131a051429e80cd0b0a250c63f88c68f5304e430384b307c210741f18405131a22ec2e385c50a7a26444af89990afa1ea25a4c32d121e262c59688fd093a2d2422c89889693017c19688fd06522604191898302ca1b0c007817702ea0c1c1e683c5087601fc59786db0ed619544c6835b132614f42c289850f4609ac5e74b2f9692265a487cb2f17662cb4361800f06520c8c18383cd07aa0f140138905120624345e1805f08b2242c03f8497121e1b6c48c8b4986d6162c5a4490f92060594306817702ea1ba4487876b0caa14f42c2835b122a241c3d18269179f0e249304bc3920618340b9817702e205d411188ff02f63754142890706b62f0c48583e324412f0e21d919e965f2ecc5968329065e47744f44aa393da27641428a00953706f471649e9964e1cbc3998177065a0ca41918307079a0f1455186db13d2260c4c0898d1742033470949e982e22d9454d8ba1165e27a40668e1b037a383a54dcb65027205cc48189d31786275424e82671c2214f406580ff12921f840a2924515352a8e30686e909da05dc0b88aa3130626045598ba10c2638a25d0c171165e0b9c5d08e36965f05cc0b88e25055e3842551c17302e22d94597841d154617a47248e3d1c4a3844720852f055e14244eb4b2f82721834007860b02ee05d4303840524a229ac59783e096cb05dc0b88b6497672cb4593872f02ee05c4303832d06520c8c20083e909fa49d45e789e3130e2dc45d98ab3154606f47144bcf979e00b401488fc979f181c200817717662a8c5b48bc78c26396a551c17117862a8c5d082af130606f470d4aa39c1e38ac71b8e311c5e0b9c28491ef15452f0e0b889cb13022acc17381bd1c6d2ece0b981711c4a184c7214ba1855e0b9c7104ab382e605dc5594b9d837a38425b2cb651c512e562b7875c96f3262c4c383ef131d2dc6013802d12112dae2e2875696cb05cc0bb8b6496d305dc0b88e29201a10248094b679c6e0b9c7124b659c7606f472d4b6392fe05ec4cd4b61930600b44f14b2d964e2cb425b83d508b202f25aec5bb02552cb659683e696b7171c2974b579296254c1f7894e969f0334064895086c70d8c60c4b2d964e1ccc09c860d001e182c0bb81750c0e0f341e284bb07c2107420283eb0b76171c2e286db16592d263b4844310da238a5a1c13902e205d402f8223028a248c034891c967b023c8764b2f8b8e1714596c75724012c9e399832f065a0c8c5934b29924206644924b27827200fc01c84bb07c22c8e07985c701d92c3e0b98177063e2c3a590c17302ee492a58fc14d23261dfa58ec7a304d220f258dc5b30b72293258cc6cd062a1c9a58bc17702e2035416b415d82ba16f42e585c301ea05cc007817701de0c84182839d0261204e1ce92b282bb204c0ae800f02ae2bac04e4a99801e04c2409c00f02ba171c04e8225012e09c42e285bb161a012430681730c1605dc0ba8607162e1d7c3ab8333073e0de40f8824d239e204c40c88170d1604ac87c9137224214a428f8a9905c643c485190c701860a3a54cc5c70a0205dc0b885290a3e03b40848a9900ea2c6c6e7901921462c647304b1ba066431c73f8b198376355a58bc5c70b76003c589c1311383003c0bb8175073e2a9a0aec9c102ba14a47b949c182ba181c2028f7282bb27040ae817502e6093c007860b0c0e16ec2e385c50d1609cc125839f026105760ba81731382093c3058607162617340ae8aed9ac61a2a4e0cb0d0c16181c4e0822d1f2e) (ReplayFast.packedGroup 6 0x30ba616c61b08021014208852907c130ae19581e287af11241eb4c27805a0bc438b4c2587ce0fa4255884482b70f8c08188dd008212dc03780b9108a14a40818aa10076056c05688449843301c0ca4467812a119c04e4bc5978a0bf41d580ec983736ec0704c19879e0f5416c44178a2e105c2014c1589de4ada5fec29f0532182441781fc97eb0bdc5b74b39853a2ce40384a6d8d7a01649048a6d1ad52ef61388bbc963316c458c4bef84fa0c7c16f4beda542088a5e7c7850c861a325e1c3c301ae48640a2440d893210323ebc1650b12032c3eb48a98c6a22a43944bb395ea00ac31b9128974316e433691d4972f0cac0ed40f99a1e0e5c07c4b71869a1d7c1d4829e861b00a4186854101fd2da61e183cf04a12d9e1d6879496c313ac1f54b498cb6314c32f4b4385ce46ea597c39d11612cb61bc82de94eb16fc2bc480b94ea202a360c6c10092447a594c27d17152c9e36d873a964b0e340a64b198dde1dfa39bc6db0e6d2a8e12e80a2950704a4096805b0af129fe29d8b18945f058424e8a2e94e313042d38c9c945f16dc3e54a1387aa0f3405e85f1028927a625983e08ca312dc328408386ee020a197c557065e1cda250c4a10d3910362d7840c92cf05942a1889c923f1c0490e481d964a1ce435686e8840f471c40e82068a3b1adc28e84d6909312ac42448e783660eac1e186731812238c14f86b3036203b407a854b11ce0b840e8811291cf0b146cf48e386e60e7c16f4705832a064c14c87051b3222c23c7c6230eef06bc0d8819303220e945384767959631bc42387d48e9313941f044f188c608b427844678962119a191c74903e21ddc112883e820315740618337172e131c43d8815117a47e40f8402d8646181c3068101005a1d9c2f385c90b861c6c39a47838aa612b41f04767805a04e45d68d5d07c10ba65b888e311ed00b609c8323065e00b43b382e907c11d9e191832f16451cc630586070f1e1a2a397c9bb146219a451b46878c16003c21c8177145e2a8c5dc45d9801e29fa293c527080908a647987f7182906fe33e824c81f3490c0a6402d84520ca419780f9037e249c3b3802d120612ec4e740f98bb22cb41978329065a175c07c89270bb2273c2a0849504520c1c481826717dd17661978329065a175c07c8323139617dc114810102e6182c0ba860707aa0f1425d84b90bb2093434587350e0203ca2ecc173001e26cc04c81991bf1175e01c84bb007d06fe0df85d709760cbc191832d04520ab42fb810102e6003c0bb817102ea0f341e287350db22a0c142835b120e009c48f45d7837e0cbc191832d04520ab42fb810102e605dc0b883cd078a1cd436c828502ee05d42eb802d16e227dc25e8c3d06b5175e007817702ea24b448f802b06b623dc25e8c3c837f0cbc191832d04520ab4080817302e205d41ea83c5049a06fc29e85d70bb21a1c492892d0cd600ac49c84bd11ed1a1e0168b71137212f43358a148bb324c40168a0c8baf05c40b9800f0976026478e86151e8114f682d81c51fed0ab64948b61004e12ec48241bf965206640168027137212ec48040f986460cbc07981010bee0ab4114810106460cbc07c81be855b1c0439a41bf93ea05cc0b88b650a7a06644e490ed029e03b207cc10102e205dc54f80c50bee08a40b9860b02ea0c8c197830707aa0f1439a8a9116ca14f40de81bf18c238d471382ad01f2175c1ca91fa81f305cc0ba8665049a08b449289b50d0e494c07c453d9c8e0ac47124229820208a429e87348baf38cc3978e5c8a7b0c8c19782e98a9203ca114c2e906520cb44c0832f124204040bb817102ea0c8c18383cd07aa1cc4114853d096212b425784ab092a00e447e89871326070c54f854104d6088c062805f249908a6398832d0272003c0bb8175065e0f341e285d7045200fc25d83e10bb21cc409c85d7065e0cb4114803f09760f84191860d0c0e14ac38d42298bae1cc41748329065a2604080813902ee05c4191832f07aa2a7c07980dd0e660f8405e852700ea08a2399c4b709760f9a397c2b11d15175e196873106522604080813906460cbc1ea83c501e61c043c180ed0b8e0f841cac4b509720f9a174c32d065e24840b2832913020c8c4c18101060e0f341ea83c5072a175c4c5872f0dda1ccc25d84b3097223f44c4899304d61e8c3c18701131e14e44638985050a0e241af82e8918f05dc0ba835b0eaa1cf455e89908f07264c4c58173001e182c0bb817102ea26648fd8667049a02646c88f2a8e6724844c38029165a23f2397cbad02021cd21cacbad02021cd41978323065a2eb429e813907c216940128921130605cc0078175079a0f541e286ed0e5e149c38085c7083a26644af8987072a00a447e80bb013a053412687f70cca23cc3c1472f82720f84306800f02ee05d4303871b0bb31e1c2df85cd2401175e25884ad11fa174e01489868387182c32f410182021ccc191832f038614f609c83e10b9603b20e1cd5d02031cbc39981390c1a181c1968329078a14f42d283e10202262c2da85af0b5226644c789910f2a1d2c37484cb24a214ba080c733027214f42d283e10bb2175c2e8872f0d861834303832906460c1c1e281011396274c2da85af0b5227844eb89d90f2a2ebc3a5873d139a1ba44ef838906ca132c3b2852f11ce100465284bb04ce240a080c3c5060e)) (q (ReplayFast.packedGroup 6 0x2bfa2dac5d10b69175644286070272182c3068757236a03bc2ab8ac318e21bb439e858f14c2329c2dac5d50b6216d43e08a10994f181c8da860b0c1a1d5c01680ef0aae2b0c09c8c7114c2163c0b188850f3a1bb439e8ba119ba23b489e8ca718252e864b8896d160a25a2530c56f10a92216303860b0c1a1d5c8da875901de155c56186ed149a25ec53085b302c22212582c53507de126442148858f3e04e46388a370ade047c42a83e112ba286c24a858f0a6a0fbc421c88510852b0e303860d0e3646d4016860b0eb20e743ab86ed0e7a2b0c08f8b1f1a9e28b44d8895d160a298258fc96b145228b658d872f87362c7a2d5c72f0b5619b43358a5a8f8328b44b68a370a6a1f0204fc09f096212ec487896914362e844dc4d5382ee05c46dc4d4f92c225e4582894091af235c0774d4788e60f82561c37504322b0a2c6c58b0b1a256a2f7c2610bdd350e3a68a98983b1d2c3a6813086531e8c3d08a5681974a140658c1d0d5e1dac371832906f62eba69dc3ad073e1d6269bc5c5231534be0cc866b1e7d34b62558c711082332253cc16102ce29e2695c29124fe34961ce830480e30e7c0384c1d8ed6307497d83e8976709ac5d94c1d8d5e1dac371872d0c7a196c22a844f19fa0f825cec6131d451ea65ce8c1d0f51253e4ab8b571296251c4a7866b0c6e432a3bec2790d5516e62dc91950ef933b638d92e497670c2c0cc8bb2975f18f43b586af04f2215c16f87590f1a1e2435585f70e711bfe2c985bb07c119d642b87588197467c31e876b0cba12d435786e3250a0ca433a860f0272032c6648c4b07460dcc16f86a50dfe0f84396918c8dff179c67640cb8d5e18f433a860f0272467c3b5865d096a1b8c942832901961d641b98d2d0ade047c1f0855701bd032e357863d233e1dac32e84b50dc616fc06583e08ceb18f43b586af0dc62ebc3ae87590dfe19d25d7c6af0ed61b8c31e865d233e12d45d7855725ca1bfc6928cc8975f34bc1a8928506e61abc3b586e30c7a197419482df0d4a2ebc6958cc89a5f0d5c8cf92850d5e1dac371863d0cba0dcc19482d71a5e1a9442b4d2f896a4c2c3554d2d8c7a1abc968860f02ee0b5a695c6ff0e72179c8c64d258b2615bc1f04cfd8f0e15bc6644baf823e037a33ac63d0ed619745d7867524a92d6667e854316732d6407e483189de1afc53946818ad20f8217dc41b07d2154401d41fd80b20d4c5a88b3903f90b0e0bb82fb0d721c6430f86810c1d0afe15f82c305bd177e2ba92b718520d5c90486e1253e1d6c1d486431062177a68fc44923a21f5268ec449159610bc6884d1b8e062e8a68cc6b709ad34461f583e7095a21121a7c34f05bd343e31b912a9a170d4c14c4bb58c82482c5948bb4834f09bc1d281a7049906be31181ae91cf0bdc33988e705bd342601080130f75341e0d090fb1871309617381a288d311d42348845184a224c1f547e78ed60f9c8cf87e70cb53406081803a99f31adc66d4cf58a12452260ec1bb038a3ed2581d0310566404257fc8ef1112143a067c6d1019e2a4a57ecb0315fa161c2c48afe95fb2c0c57e858f18392c0e2c2858b0b1a2c0a678c3470eb133b63c3878b0e720f5435546dd86fe1b72675c9e113a625945d089b299c72d8c0bd89611362269c5d0c39717410f961f28bad005a2c9c67140cb8aa60fa2064c0c901962752674c0f701d9193e13e81dc87cb0f943274ce584b6009c0514b9d9c362e7470745ef8f3a468a1f2c3e50bde338e32983ea8bdf1b6c6b843e58c321aac32983e50bde1b6c1f543e58c32194c35583d50ed60f92661c1bb037a3942574c6d50a7a391236ac1bb037a3a0a327c64f0daa1ad466146d58c9e330c35686530daa0f341f2c73b0a9e154c1f247359f523f641588fc88dab194c57487748bdf0f3c1ea85ee8c9f193c329860f0daa4bf439a854f07c91d8e3ce838f0ec64c2236ec3290dba0b6266ec39b0efd15ae21a856b0f05331635f82f7198a0a6a66bc4b507c1334e22783e09907320c72943cb88760f2a668c0191bc5333622283e099931abc31e92ba998b32fc39f45fb955e18341dd446d8bf6015c474846d159520ee16a8d3f239a20ec3734cbf8ce606cc60488e2997713ac1f04cb7843e114c8cf4c0d981a299a293c61f0a4d32d625684bb012d32c628c8caf8a560f82655c4ef07d1327608180ec8a3b15a428e4c91a30a0bdc1628704890315441f0446f890211ba5a2cd4d151e2d1258ac1bb003e2c52047c4b1011d323628484c49907184472847778c0a1dda3ffc2c5053a1ffc14d4c818c4229a263fc005000631ee19b927a98f312dc32f4c75977e2eac46c486f857601c23a9c5f710dd0af617682bd05311a06304861f080a1c6c2e483a30d021d4a583c35f050a2c1c41a8338878309841b383c0970f0b7c10d8b870329082e320820a94cf0dcc5334c718b7a12ac1f04c698b862162631c23703591f8e1e183cf04950ade14e82b7053d13a627487e298c304c409583770b4131762b983bb088a183428d84d71126216262ac177263a046c071408f811e3612629ccbd17fe16f422687d51aba0fac2a691cb07c1310e13781db078a092a61cc22d259d0ade18e81f3056e2e9c0384293863a0c141e182d885230a44149927e986f188c0d84c3580b207ee320820f241607f40fd8195172209bc4714c3385ce) (q (ReplayFast.packedGroup 6 0x37c43a8c3eb07d2106c42a47378c1a134c007817121a640cc09487370036007477a813d1fb51cde30684d3009205cc82c815d0ab60fac1f4843b10aa446c208886718ca431a2dac60b0c1a15dc3af455f80962c3228dc0f50c16183428d875f0ab61d641e084d9013e012c0b981770e7a2bac07783210aa20c1439b8387163605840b98171145a053452689c91412297c3f887f324821e8429b8835235e222428680c3098e2204415828b06be0c5441e833b0e4e089c1588ffa8a37012c0e544e381ae04aa1e0c2e301e90e6609c860718b62ab4202409f813e25bc4bd879d12e216c4025860d02e6003c305817702ea181c39e8aeb01ea03bc4b182e3064215441cc838f0eb21d7c99d87370ab625dc3778537163223bc47a91af111214341e0905120e608b40f490bb12c2195434643c182e605dc0b881750186131c440882b05160c541af8727190e0ac46528ffb044e402204fc04b0c1a182c1e0809f0873072c3af43c18096183430581cb0eb10e3e0b981771a49072e0b9817701de204c07a409f92e214cc4bd800f0e7a1d4499d838f013e25dc3778b1911da23bc8d491af14fe2594077837f09b205dc0b88abf064e031406a82d912821b0c2c484e2813f012c97280ee809704e430386ed236a012c04f8971039625bc1e085bd0f060fa21e0c53312f616c439e89730afa13042af8c991121072e02585b50c0e46d409c800f0db6153c0e58d1909fe04ac06b80ee8397153c09c85bd18e21e0c1f3409f809616d430391b5005a183438d86ed0e7a027c07785570782072c21c8a2d148510e644280ee878304e4306860b0e7a12541f085bd0ebe0de44708a6f145a296c254891a8397181c306871b236a00b404f81610b6a1bb4305873d03961d7c1bc8a6f145a293452a8a5b0a6615f43d18a708397181c8da80ef0aae2c6c0b0804b0b6a1bb409c873d0ea216f463883e1095e28b458f8a4d1412296c2c28533071a1e8c3e5409f8c0e46d42da802d013e1db446b409f9636012c2da8607236a00b4306871b0dda003c39e809f03960f043a8839d05be04ac0778257087228b452a89c913320e5c5f7827b029a296c04a891b0fe21fd412a84a9111e491420f80a10ac2017c2be8c8914850f0630391b50b6a012c04f81390c1a003c305875f0b7a1e0c20183c107c212c404a84898aee09521e0c1390b7a1e0c5d441cb8096003c21c8607236a16d404f81cb012a12c40bb81710dba00b4306871b0dda04e439e851b0782313c2de84890ad7347c1f043c1963605841ce82df04ee28b40a489e11392296c4d887f706220e5c3d183c08a3712c41f2409f8c0e027c5e744399636012c2da8607236a1bb409c800f0e7a0fb420185530f06146c2de812b01de28b452689c9072e05343f988890a1e14cc52186db0553035c27f41cb8c0e46d42da804b013e04e4007860b04aa072c21b856b07cd072e58d816102ee05c430391b50b6a1b74376873d145a27844e48a5b06220e5c3d1814d0fee0f0432c89b0813f12bc1f2404b82ee05c430391b50b6a1b74016860d0e361bb409c800f0c161cf4202804b0ebe173c21c837901de155c1f0877f0d2a027404f8ceb02c22c6c5168a3713922ee41cb814d24821fdc0e5899906220aa432a89b119c632cc1e042a9862227241cb860b0c0e1a540b885ab15860aa479541cb8c16181c34a839d05be095c0b88b2f17de26c42d5836719b21f04795409f801e027430586070d2a0e7416f8439080a05dc0b8897312e225ec4b689650b4e258c04f8bb9073219b44af8b2f17de09ec4b0897511f60d9c0b381cb05463caa3bfc173001e05d44708a6f012e30f4127409f92da25ec24a825702e6003c30581710c0e1a5404e8963073219b43bf88f1248a2bdc04f88fb01463cac33bc1bb1e7d027e13f809f19de25d2025c60702ee05c48da85b50dba183438d86ed001e182c39e875100960e1c1e383a50d2a027433b933b12e225ec4b6896512c616c4336895d12be096c66a876292bb00b4397c17302e2077233bc02d02e605c40ee8b1b02c2182c303869502ee05c436e8677141227844cc89c904b61cbc416d30924822c92397c171030232ca33bc16102e605dc0b8879d19ba23cc41687f70cee1cbc3368b251e563cfc7b089cd130a0aa40db87c1854620f2397c9b312fe2bfc1348261138619544cd467793f6274c4c589bb04b64c22025c5b50ea205dc0b88607236a1b74016860d0e361bb439e87c100962c6c33b872f12b92bfe4db930912fd2576376800f02e205d450489e112ba26641c6835f070a0c44561865514de26c44e4809d19c607a478f4ac382c2296c530c85b163919de02585b50c0e46d4016860d0e36003c0ba873d14c228244ae838505be2fbc13a826f187a16ac4d889c9013a19da530c6ed1459012e0bb81710c0e46d42da86dd005a183438d86ed001e05d439e933b12e225ec4a0896d12ca0e3c2d883850efe0b7c416804b12be2fbc13a826f187a258404e85ab12c619de0f48f508097095c3ce838f2612059c025867711f609fc4ba48858aae00b459347c18b6a1d440078133826604a22eac02d0e75174628788890fe516d630391b50c1a1bb409c860b0e7a1d643ab80ef0aae2b0c6388885023e29842da85d10baa28645258979146a14d41f78aff19b917464a089530b6a2d5c4a58cdd0a6a) (ReplayFast.packedGroup 6 0x1f248d788e5071a25dc5688964871b05341d8838d140e1d9228dc5870b16287221cc5f702721834007817702e2181c09480d725ce13fa1c3c04b02e605dc37680f5162203ba1b1c60b095612bc32d433b84e2092a087c6e7021e2afa153c173001e05d4126824f04e2025a143c17302e248d20d3c0f52422012c1d4813902e605dc18280ef0f0e02be8e183e0813f012c09c817302ee03d407783a906420c143c3809f054e0f8204fc04b01ea05cc0bb83a901de0c841828785013e02bc0ba8fed02e605c40ef898f02bb330c71381c1200902be4b883a902e605dc18286ed0e0629240d389bf072e12543d08161001e05c405782df03b60d744c7831902ba1eb46529245119a0cec52382871a2e071465a8a1086774c3c5c58911142200ac55140af86762aec4c780af038b05cc0b883630382071478e40af801e02bc04a436382e605c479481bb1e790cee0b9817103be26fc3548286866b12d41f34287931e29240b98a470c6a3a0c1168e42834f12541718173001e05d4112824f034e09341388273196a025c4c782571222291c508845d0632057c29f802b177622a2059c17302ee0cd204fc04b02e603d40bb83a901de0c841828785050e26fc04f80b3028e0cd61b18f34828f05dc0ba8f468167003c1c3409f809603d41d4817302ee03bc19083050f0a0a1c4df8aa10e0625c439e809f016627fc1cb817702e2051c4eb82d706fa0b741ae837f12a61b0c19d8a4b1072304a0a3c39706be0cec41b87f7028d02ce524860d02e205d43a68c0d14961b944eb86c9224e401a04fc971009603d41d4817302ee03bc19083050f0a0a1c4df839715421c0c52481710e7a02cc4ff874d0eaa30345258a4513ae16041b586c90b5a027a059c025092a29243d0897102c205dc0b88333071a0cd40f489ab18b2275c18a843905be095c05987ad122249145514439801e0e04094428782e605d4143824c870f02b404a4363845a3d82143c0b302e6003c0ba824f04de32d401e425b825206fe306817702e20df416b910b05b105760b9817504b609a44df81bf148d041e0078373162e04aa04fc76510b6236a025c107013e0a1c526839b1636012c306860b0e7a2bac07a80ef137e0c841c7875913fe07a40a689ab0fee19544798a470cd21e02083c09f050e29341cd815d020e2c6c025860d0c1605d439e8fed05ce27ac0778321071e1d644ff8363070e275a1b1c17302ee0c8418283c3071e27fc0b88293162e0b5c3708953018a28e42c48362870f0d7c0a6923906750ad650486ef14090a1e025860d0c1603d40778321071e1d643b58173009605dc07a80ef06420c141e38387071e2bac0ae809f163605840b8832f0526174414381db08721e743778a05138a0ad44ca443982c228244e48a5f13321e8415ac25b10590a1e0ae804b01de0cbc07a817302e205dc14985d10642182c306838f0ebe0a1c0838aa1056a0a8c284833986720abc1588fd0867345f47d342b5954203bc085851b0ac50a8e0bb81710e6a2c0c0bb8171055e1cd2083c15d013e2c6c0b0804b02e605dc0b8873d0546041c2848aeb01ea03bc190838f060a0f1c19c84390526160c9539011215e16d45508fc9056a17464f086ef13b916d60bb8173209605c480881db1cb216d40dd89988b6b1bbc50289c5132a277411682270ec5160e0b9804b02ee0574151810701ea03bc19083050c1618341c783c706721d7c284817102ea3fb48358fff0bba158c28d8aa103b639340dd855f93321bbc4ca451b8c1a134c2c1850b88324cba21cc04b01de03d4190838f0c1618343b587588673182c30683390eb10f0637786f313e90e6652f86f513e1041e151815d013e2c6c025860d02e6182c0bb8aeb01ea03bc190838f060a1d643af83870ab60a1c08389c90dde271419cc76b065d041e0b98177209205d483381390c16181c116909f029a3d6434a84870fe611cc22e847f07c2222484c8531020e042c285804908523f1472b928f10cd0a8e15182a7a38603ba151c04b15d60a8c526809f16361cf44df839b02e605dc0ba8f471e6a08b48ca87aa8547012c09c860d001e182c151809d012a12c41f085bd08710a8e0258aea851f12f4345415d81ea012c0ae809f0e7a05cc0bb80ef06420c141e18387071e2c6c0078a2d029a04a450487f1162e20d44f0835f0671057602581cb02b90a1e303839882bb012c306851b09a61cf404f828707820572143c00f017e030c7ed8a2d02522824077828701aa27820aec60b0c1a1d6402581710b6a0574816876b0c2a436a0aec04b0a36182c306875f0abe16d439b855b013e2c6c09c800f02e2181c02487510eda057409485d1100a2064414828b051e0a841af838d054634841538fb122e60a94820877f0dce07a4878902308061e0c20242a782e234841c6835f0542182c30687590ebe2c6c30380e10ed64104153877f03d243c48118399880615541cc477f809205843e081ec85472c6c305860d0ebe156c02485d110520a3c1c6828b06be206415182af05621dfc09e80cb02c2374c7808205259e1f06113923b17cd1dfe0658fe68ba344dc3dd84c9098e008c29985d102911db6025851b02e605c47fd86150196418a3a8c56f001e05c4094876d0efe3ec409e8ecb00261d423bfc171002a1d463a88e368edb006c00b801d0eda04f43a88e208edb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e0328d2880574a9c093838902be22d4283802b038e14ec2f4804b24920ea4239843b02ce00b41948361079a0f5433285f7092a12842c0805f029628c421c85af0859160621d860b02e205d45a4453b879a0f540b88175148e052c02f8065044626aa250c13902e205d429b85430a76291c49a8a39029613fc02f806300ca035c1118944838f00ac21d804b075e17a4924812707aa181c0b9860b02ea092c698868e81170414079831d01c100ae0af88b50712059c093802d0652012c1d785e92492022c1b083cd07aa17dc24a81390c1a182c0ba8607077e00ac4d28a1f17da14dc32d81c70e96135c51085a7113a23ac2be84ff143900ae45a8507115621c43328495095612cc01584430942263a221c17302e2110a015c3cd07aa05c40ba82670142028c02f802b0446268a1dfc04b0bd2492409386070c160efc255868f029e43b2250c98b081a261a1dcc119022e1d720afc389009617a4924866502be332c523415f8712012c1d785e92492022c09383cd07aa19942fb860d02ea181c29b83b902be12845f6845b1996288a250c9ad134a2fcc25986331345057e3328263199612540b98171144612ac2598a31142a0fbc0af899308870cac01d81de87730e24093802d0652012c2f49249079a0f5433283b90876332c21cc60b15f6293a1dfc60b24590ee621d8167092a182c2d3857f112e21b4916857f092a18340ba8607199626b45f6805f08850e26093802d0652012c1d785e92492022c1e683d50cca17dc24a860d0c1605d43038911122a245c29b838911fe2fb422d865b12161d2c48985a70afe0ee445a84a111421a641df89010c662ddc216890e877300b448b85370652125444e8967077223dc190832b087223f21c4c9150cca1254305820104ca197c34e84ab096622ac486890910e21032045c4bd01150d863b58127005a1834372831d064e03ca185c9e5144627e418589d08117182c30384b10b12022c347430f93ce28c44fd89d306171e8c0bdc389160d049e02585e924921a8c0b9817700960ebc18283b1254e17dc39c85e92492181c62d849502ea1cf419483610b1205ec4f78a57122a0c3c379853702ce0c2c5bb824b1a2a28c413789ad0b5e264c2c08a150966288c55e8127149e04644ab45818a6e0fbc01586390f8d0c2e30586070b0505ee2c485f70e7205cc0bb83050cca182c0b8860702f627c448b858f0d1e271425584ad0386285c185899504ea0772185c26b03320c2c2c0458f922e05cc0ba8b77049634541378995038612cc50b859b007a18dc0158e688b1305cc30581750c0e12c419d868e82f717dc39c81730c1605c4303817b0c6a16243f581dd04de160a2c4c1730c1605d430384ad09661a3c1c8cd150cbd05ee0b98177060a19943058607072224145f988af235e05ec2c1cd5d0d1d05ee29b817302ee05c40ba824b0fc63454137899f13060c64394872b0d860b644e5817b205e142480f43918de63e421b0c32901e619940b9817113d62924523830f06c2263c0ef81dd04ea040c01b803104ae09bc4d58ab9142224444df89d70c66059c5f9839106ce45a21b0c30f148e199424a860b0c0e18d4134869f06c21a3c4df84ad0962066450889110b0300ac6874361915a44f445b804b075e05cc0ba824b1a2a09c44d589110b0227fc1c483608b03012c39e874d022e292c44d89528a372bdc66542e585ca325a21cc31902e605dc48289150de618d41348dc520be2ec485a442d88ca15fc91143b1829e012a1d4c473001e182c3038099097a1a3a1cbcc130b1e207a1c3c26f04990dae6748920862b00b407c42a9805a05cc0b8864f0265069e0de8f2a826712f425c803c820f0fbc6ff40f982e605c4327409f801e0254258809c80970e1c0d385f7092a027c02581390c1a05cc30581770e7a03d407783a906420c143c2870301f2135c6a1875d0266041c3cf86e506d625cc52889d902c216cc29b8ad1062a1b24465842d113a25542c382a914750dae2fb849502e6003c0ba85a70b020e5c1d885370a66096c1b58cb50fca093c9208be713890ec60b085810b4e1e7c09c85e3112a29c43f691af06d62b444ea84ff018a035c4a4837111050dae2c08139147e277427f836b018a035c4418958872f25dc4b2853706d62b4436488c2871b19ac7bd425b8a6e14d450b41338bee17a424a860d0c161d745298a5d020e169c3d085370dca04cc25584b3096a0a9c1c6413392f2058409c8a270afe29c452084ff1a220a9c51a8807138d03e602580f502e605dc1d480ef06420c143818785070e069c04f800f0e7a1d2c3aa92a7087203e4099825a81f3160c2fb85e9092a215425584b5096e0a9c1d88329071a16240b0839701f228fc28d8a328b1325bc47d858702ce2e8207cc161072e03e451e851b14610e5e50789b9141a24242c38397145d03e60b0863301f226f44dd851b8b0e2c1207cc161072e03e451585870f950e364bc8a5d143228d452c89c70c6603e212dc58301ea03bc190849504b625e4520895b14ba289c0b085b30b0a06fc3d0889513be46bc53f425b8b0603d407783210a36096c2d983b112ee250425784ad037e25d44b489650c66226212dc0f501de0c8424a800f04b6146c1c68161077225dc4b7896515a21b1c46145838a6e14cc51f43b18b6616bc4b6438d8f3e146c2f18895113a) (ReplayFast.packedGroup 6 0x76a2d6c607004e04e421c83e10b5a2eb48da40c98772032449345ad8096009c09c843907c202f42c6858e8b371aac2d5458f81e62a548e0458d82e605dc974443982a6012a05ec027009604e405e84390aaa0e5a29bd1c107c110e605e8027009604e48e0839782a60f82083c2e911fa174c49040bd804e012c09c8107017a1dac06586c50a9a17341f040bd8872041c1cb8027009604e40a983e10a6e1534070802d079a0f540b9817107d6106c55b8459017a16842c089270b0726044a480c90f5116060b9817107721ea44ca898d11fa250c36680611d7d14de08380270272012c0a983e10a9a0f341ea860d02ea181c5778bec8a0f05dc0b88fe521720abc81e40cf924e24cc48e80cf1279041e01680f3063a1224013804b02a60f541cb814f190a049c303803f0806141c35585370ace24844c78987131623f401481068acf1224025817702e20ba429c853b02c6037454f89dd0c72273a29dc65307cd14e6303840302ee05c47348a9125b114de013804b091619ec88886530d89141e1ea8c8502ea0f140b9824b005a181c01f860b09420ba4283868f0faa122a283c4910f3216ac05144c39c62185474244a1807e05dc0b889211302261c3f588fd00522a42244c60d098510e618e80f2878300b418389951302250c4cb87eb11890ee65718b4f12650e6647482dc872f0c7c079438791d21b9a013c395004d0d0e6f085671bbd09a60bb8171258d00ae57480a31fee070481b4027809600ac36282690bee009c0168b2707d509a6025802b0bee009c01684b30d8a2c9c1f440698c1a182c32c867080cb019403489a48297182c1a140998c1a182c08c81170ebd0226303860b0111009e01586070c16009c044cd5d0d15009e025802b0c0e1834388802704d2071c39980891aba16ac0ba817311b2093a044c0891aba0262044c17320c205c481f83ab15c2022487081bd11fa264c3f5897d0966052c4c44099801e02647cb426982e605dc1d392b2838f071c1cc8a4884cf05dc0b88a49146627742cd83391771009e39986070c1a00ac388804b004e057c07941c78782293437889ea82bf0e9c590408982e605d41d58386804f00ac39e85d7011212b40af8027133223f44c9898f131616c437786670ef606de28d88f0804f00ac2eb8089095a057c303860d0e2205cc0b881b714b6291c48a89390dde099c01381c71c6e06f472441b78056175c04484ad02be182c303868b080e183438882690c6a0ee40e3893f036e0e5c49841c7804e071a1dcc91b1222243c37783978cce43820afc60b0c0e1a2c52f8a57122e24ec4ca8a33004e199c05140898bae00ac0af808906c3096c52b8637142d096e31a86391429022601585d702be0ba4303860d0e223a1c04481b7926a24fc377893a811305c471881731c8606dc303860d00561c4424a81c70112245a0e3ce870056071c48d86ef1221071e24a8bf082bf181c30687111332265447e898f12421fac4c386ef00523a1a07ec17302e239bc54d8e3e814705cc0b88e330daa3912044c31704ce028c5f887d31492494c12d80fe8057012c0a781c70096058c1c2860b001e046462692a7072a00ac0af870306521e1437683af0c0e316c2fb8495027205cc0ba873d049e039412a812705be0d8413b865904ea0fac1dc84ff018a10e41d88089126a24ec47b8937125e14dc1cb40898652059407e8a49144a294429c85af011103f618b854316b203f431a87e1122a270c9228ce4887328cc4988a3113160c6431a8b588773182c3f343b1932a23f449089891322150c1cb438d88a247920e3c395001e182c22781c70cb50d861ca844f038501a603280691289076e47e8987130224840148a9e838f1d2c3a6812e82bf003c0af874b0e9a071c097406580ca01840ed406591f201944a641c78c16003c0af874b189a18340bb81710c0e00ac38b86dd0e9a00b41ca878500960ebc62d817302ea1cf41c282df04ae0ec412782550d0e0ea43d181c704ee0d841878bb90cb20ee41df816706162af4210838d137e14cc4de43bf920a0a1448343b993ae240c4e889d50a660e5e0b38abc838f181c0158785072a057c30687170762012c0b98175049e0e5c0e3836107d10c3e4868167061d0ea612a8177146227bc50189db050a2ee21cbc02d075e0e1416f873305010e26229821923c90d8601685f7164d057e025815f02c7183430583b882bf181c306802b0e2e0e543c2804b02c6057a0edc90b00d32b1403488fe82c706d401683af0c0e316c2fb860b06c6196c32e84b3096e2b8401e873b129e03cc3618113018a2a4c52c8919143227cc5d989c682bf181c306802b0e2e00b41ca804b075e17dc305873d02c6196c32e84b3096e22c401e815f01e6031408941c7957600dc0794163872a182c0b184b30cb5058e02581630c0e316c01587850c1a182c3ae814f0911058e303860d00561c5c01683950dda071c25b80f30062264c4c789891316261c4a187a30b5e16340b18b04806305cc0b8827b0062076a0e3c60700560e543068717005a05cc0b881c7007a077401e860b04ea19720e3c6070c1a00ac38b802d0bee05cc0b8873d01e6044c06281df02bf00b44a189970e760dc43618396824f18343038c2680570e54093802d0056295c1c483cd07aa17a402592490cca18340ba8607077e26bc5f6805f1a51)) (q (ReplayFast.packedGroup 6 0x3cfa1b8c6771c0d06de2d5895f11fa26644c981b70f5500ae0b9817100550db60078095007a1cec198862b06870d8419dc1c51c090cc601e817302e20cc41b08ae9206d0cc600780950fd63e3209ac029001e307207dc1190101033e57e80c9019e03ec3ee916d10d604d44a5894d093e25420b1c3e10a96058a156cb9f004d058e05c80b704f622fa07ec17302ea0cea031c54700c5028e0b88175070620ca014c0270052151c2e380638bee2162014c029004e171c09c873307c100a601380e70052018c051817702e2036c16e86e102c5028e05183e881330d8426140638052028c28680270b8e04e404c83af00c6158495b80fd055a448c1f042ad8712110c19840fd875e171c2a485390e022bc45ad406380c6028c01385c701f901ee49083431329018e0b180298146009c2e3860d001e00a403e807b00c60db41b886e90cae032406e82ac86e3009c09c854508a20f821b6c00f005201ec32c807c80c7003c014807b00fa028c32c80270b8e018c186854508b50d0e2a184e0861b18340bb817101be1b8c16e42ad855a0c2e0168b7a85cb16044c042ad807605cc0b881b995761ea42504069804e04e4305876b0196467c32e854519ad00a601480270a9201a4362876b0ba901a60138549005a328a031c0270a9200b42e3817702e20ee416e86dd05ae1b7c36283c3256e1c0429c8af10a5d00a6051803b0a1a1cf403481b9157600ec0b389951306261c49088fd12861e8418d8029094e0ab4031897c855b05cc0bb836d04c601840528de105ca3792031c6550cae265c4c4858b06e2226c0318cc6837301a4051803b0c1a182c30382e9055a06e418586391296242403180611416195c4d1430b922e25640318061144a195c4d741b9814600ec174814f1c0901a6051803b0a1a05cc0b8817507ce0c2c174836116ca0ab47218e511c6206e4102844100d22bd418688af127624a48d782e71a2d01a60b98e430a1a278c4d18ab3033201a43c28343137111060b98e430a1a27bc4d68ab3033201a43c289c306870ebc570430d8a822bd445a8b5301fd0c2e0b9803b02e2077c4c18987124223f43f589931a7a22d45a9830c855b05cc0b8834282f705cc01d81710c0e077c013860d0c1605dc0ba865b0296197c3b88bed1832037425087a9019203f699783d28147143401385c7027218340b9800f0c1605dc0b881750c0e1cf4426854707c212e425980e70afa0ca4185844101fa04bc32d865f16921d34572868f0e2616ac45f83b101462ba429e82ad0ed21b6207ec02701ce159c18584410b8e04e42a383e1097215f442684b30a1a05440a7849b022e0ca40b3860b001e10d430681750c0e1cf432f8bed04ae0f5413a817b14c60ec40e280fc8ac304e4070849b0289110609c80270b8e151c1f0857d0ace039c2598489023203742ba87248617009c00781390b8e151c1f084b300fa026400780270b8e04e42a383e1096601fc25c860b0cb6017c2b38495109a143439e874d0e9611020bdc30b061e10844f689d902f62802220c3af01ce059c305800f086a171c0b981750c0e053c68a868f0f3214b434383a90ac20c2c18784210881158612f826b12011106185830f0afe16a42208561111a21a22bec02d004e04e42e3854707c212cc25c814b0e750ee60bb81710dba00b401386c50772247a2b3c567004e04e42e3854707c212cc25c817702e2052c16e4567804e171c09c854707c212cc25c860d001e182c0bb817102ea181c2b38c190cb6197c1bf92ed17d9159e01381390b8e151c1f084b30972052a1dcc17702e21b7c36e816301bd03261dc80c9129114e6380879887630ec44c5450d81d6009a19cc33921421f7c80644c182ee05c416e89351276249c496893d12621b241f78339214110e65288a3f0afa29242d384c10871138618d8b3917c110e628684e12352221a0edc287157502f64f389b50cda27d2025c60b0c0e096c3464027804e04e421c83e1238610e4025814f004e076c29c849102a204e41f080bd02e605dc0798305175a2cda29cc027027210e41f0860717ad059e0b3816511ed126e1c2816283b7012c0a781da84b71834305865504f219d211dc00f0c16181c11d928683b7009c09c843907c2470c0ed80bd02ee009c21c817104b60b74151c8451835096e02585ad01e605cc05e8177075e0c14381802708721834474876b0dc5076e0b985ad017a05dc02583af01e60c143818027087218341c3817302ea16b405e817700960ebc07983050f0a093c38186ed222e181c20292a7004e04e421c83e10a6205c40ed854d01c2096c24d82a3145626f451e8bb90cd6141c15882b31f590a8e1518a3312621b340668f16854705dc0b88bb905460ce429c850709be0ac47d6453982ee05c42318d811e49126e19489d713ba249c4ea89d313b60c6c0b285af09361f5c4a4811913b2099e2be8a7084b72ca412d803904fe4c3a12dc54d15aa2ca4070813902e605c45c583eb079e09e422c8653028a2adc06785810b05076e02585ad01e605cc05e8177075e0c143818027027210e41f08559108a012c2d680f302e602f40bb83af060a1c0c3c291170c0e10140b8826703b60a1c0ef856709420ba412d85388acf02f4143802707ce116405b41db82e602f40b8864f009616b40798173017a05dc1d783050e0605c401f8ad50ace) (q (ReplayFast.packedGroup 6 0x3c0b883b901ba36fc05a871f09fe032455b87a905c904de013806117b22cac0258029027205cc0bb8137078e0c1429580e90a320f841e381730c1605c435480a10cbe12cc01d84ab03be0a9c198413780c2012c01381390c1a182c0bb81710c0e04dc16f839d026a1d643af8203046215d412c8265080212ac257865e84cb22ec131c4b90cbd09662fb83010a5d08c61f083d30a96306a101c1370272182c306806105be0e743ac875f026a0e940138b2b009600a456381450aee080c32f930f23c9080e0b9800f02e222ec329807508a602540ee848f066104de014800f026e0de41c28128826f18343058cf080ef009c30681730c1605dc0b88c19063a0a4c53382d90e1a0dfc3ac40618272009c030884d07ce009c0308139109a12ac6344061809600a4013813902e6003c305817500c2093c1538097073e04d4050807707c1028625e8c7880c3012c014800f02ee05c404e8203026e266c4b189bb136a24040b083930b6e1274131814d0fea490492280a100c2251c076823113660d9c184883d19be33041588cb2826f00a4007809d026d08c61be82688407445c0078029013a009c09c8607040604a409a836108020cec1188137826e052a118c13906c205dc0b889b5136e0a144d982dd18320df416c832501aa00b445f897f261e0d0a101c029068e0dec183802d0462080c13480ec826f185409b423186f600b40078029013a05c41188f2d02961b2c4e2423186f600b40078029013a012c059899b12c626ec4da8265138a2d8c1b385b70f420cac64a8924816702cc15881368407003c014809d009626cc4e98965139626744ee814b02c20e4c2db82590f422f9c3fa9241104220f41b7820313be08c43a6866d13c10dee0078029013a012c0b98d5310ae09ec13f836306f604dc0a582b113b6274c4e58d2f1301052e0b9817102ea052c795413782e605d409b8f9486f7266c4b189bb136a26cc4bf89c302c20e4c2db830906ce29821b1c17702e23c840598b6313650996025899b04ae099498789c286c3151c25d83e0826b009c306860b0b764b7a03bc54b01d9012e01480270272003c025813500e601dc2a384bb06c101de025813500ee0f9a19dc17706750d865ae83e086772ee405989ba843318447044135804e2e7c09a41a786c21faa0a5cf1f028f08b478e41379ea608b47a040b38166051a09ac02902e605c409a827503ba0c7c5ba4135829619540258027027204dc10c8135109a230209ac02902e6003c0b88175012e093c09a85ab034d0c3e45d812a861705dc481890f077e2ee212ed1e307c108660a58655005204e40b9800f0c1605d4303821904b6345409a868c84b7025c2438d468433052c32a8027027218343058607078a1e34346868b0ed619641cf83a5109a170c39d875f0e262bc4546852e826f052c32a804b00be23f44c981370cca34a20dcc17302ea3cf490d8f8c826f052c32a899311fa00a4025805f004e04e40b9800f02ea1dac0dc897f15c2093c1e280970e7604dc42687ea8373264c47e8139026e34a4335898b109a0c2c3f5414b8096017c014813902e6003c0ba873d07620f840a584b51b8612bc25c807d012e0e04351824f037208641e2844307722f2c0e28a79132e26244ca89871316096c3cf853f118d07160b9800f012e05c40e2833b1bee06f46fc425b91fa25fc4cb8989130a09741b284a28433052c025813907620f8425784b90c0e1004013860d0c16086412d83a30f121d742ba8ad8837300b45d7873a82970ec40a5804a82f7044c06b83ea8297182c22d865a809700a409c860d02e6003c30581750c0e012c32b865907620c3c0a5817b07c20d8c04b868f1a7634520bdc14b009605d40b8865902f6195c01381770a8a15242a580cb036e0c3460c8a80836f009c2a5803b0a9206da0a5c17102ea09dc41981b915020dec0a5430f809619640bd8027061e0e243288d7f03710e26187804b0cb205ec1d8802715120e22187c17500961964306860b15ca465c187875c871305cc0ba800f0052025c127804b0cb205ec32b80270c1a182c198802d0a921cec39c80cb0e021b7c187875682f7009c2a3817a86630cc401e800f012a0d0c4bf89930cd6262a187c02702ea05c4025865907620e242208a81078e1e64386853900520e04419800f04da025413a82570cae1cf408f857711762df4198803d001e02543038401061e0ea4335834312fd110602586590773183430587150ead0ec6013860d0c1616ec5b543898296012c09c8cd28373012c32c81390c1a182c13b84b715ce2e541f041b7891202620bdc0270272183430584b311762dac1f0409982e605c40ef84a1020e02620a5c1710096195c01381730bee15142a4854b0a8e032c07180c9029631dc0dc414b82e205d4143803b079a20ca025c17502e2012c13c8ae71502028e0148ac6809705d40b88029004e1834007860b0c0e1cf432d814b16920e0c0518bed04ea012c2e185bb0b8a16ac095817b19120faa0bdc6070c161a3c0bd8b2b01d905ee01c832900560ec2025c1750c1a181c0b8860b0cb60e0c5f683d50146052c013813902ee012c1f083d30a92152c2a3817b18360512025c5f702e205d40a5860d0c0e182c32d838317da09d41ea80291692003c0518095004e04e40b9873d026a012c1b6884d0b5606dc0d3cf8d034e) (ReplayFast.packedGroup 6 0x115e27584568acf10641f04447888e33321fdc63f07fa112440d8a6b08660fec3ea4563959e30c40764561880e23022a7c6b11165150e3088ed08a8313b4065453f88aa2d8229ec6bb07c2158c28f84d68a7343fc2918605080914be35b8aae8a57104c6ad45218032006c0098e0e8a231c1c5d1450d853e0dcc14d44778f2a092c34a43c9889211dc1e444f78802101429489e8898708b48818c38897b07340e782de88db015c2248d1f18de0fac8e5846d09fd0b26164931c894f0fa440483e6894706440c98201054231fa0d2c2e70349128629485bd0809127e06d8b92893b117424e41158206340401f827b03ba0c9408a80dc893b08945df4087807e00e404382711599126e0118e9c89131af414f875d0eb6190c5ec4269859209a2243c50111b112160e98c6288fb2b3c5d2840488f7137c931447980b615c2239c027119d0d9e1b3829a88cb0e7c596445b92fe0042229c0530139013602692c888871af414f875d053a0dfc18e82de888330c409481310b2e29d2216c02100463892210cd750a9a11f41f043e58822144420143c1838206821dfc47b07c10ee61958c0a876f2da46eb43b1878a07921d5d16723650e4e11e82de87130124887437b804e186c933436f8dca1ba42a792c086cf32fc14f4365a5f203d21b1c4b907c90d8618180f4868f18ec1f0844f0d46196a19dc623066330fc209830f18d21002187cd5d24a104060248100861301143e842678a66099a0c7c365031d0c1e27b9186816702cc0a542e584aa0cea158c39b0b710ab623c8810852717a42fa41378c7a04da04ac0950329027e26c809e851f127467242738d7a2dc20a1c047028509a627e8c5482230b2c088426586964c52131d10d1781096e061828a84b30c948f5424d80ae1f0a119c61b250108c61198b6c84530c7c597420b890a326a101c61d2649076e2e69248836f030c93e414d81862b5a09bc6af231904d638b85c50e25028e4608459043e344c6028b2923360252050c233041500d625d803524bd026633f81ae812b06441f583e7153a198c330863b165102165da83e680ef15241f04069855e3caa031c01f22b5012e0f281df063e2dba014c3ab074a03b2013c029004e012c2dd85c51991012e0258069005101864ce8923019a26a2014c061004e00a403185491fdd018e03b8063012901de014852b004d00a6031807700c21994014802702e6182c0b886070e7a028c1568099026a16942e185bb0762028413e8653010a0772031c07700c200a43c28b0f16ea009c03080770b8a018c02581370a96151c0ed409f813e2b7436389dc826f04e40b9800f0c1605c430383e10e5e1a9c0ef83cf04de09ec347884d09560a1c03f81030289028e016921c80c700a400780a300c61d54095406380ee009c0148061014604dc03181358272003c305860707c20534126817302ea04d20a6c473051e096a09ac39f161504ce18f81dc813304d404ac13904620f8203bc02902ee05c404a807705b2354c1be8ac680ef025403b8029262d0216042896b145208a43d5409580c219940258029004e04e430586070e7a025442681330bd216942dd85c5076204d404c80a10d2a0e7c139865305be0f941838085036e2742042c085040605343fa87f710ee23cc3c08a3708ca2952042c96d12e615fc2328421010a21ca101c161076e0e6c1c98a3714be29544fa8497085a0c842a1893e836f25ac4d28a29131205841b3839b0bdd04ce01380950a8e04e4025860b07c212cc131409f8da22b7204ac061013e1a9404a8061004e182c30388590143170c2e2868a812b027c1ea83c7012a018401480270c1a17a42fb80ad15e21cec07681b702262abc297409f8266027c05080270a96018404c8af1012a352c0db852f005215d454c413381420f3442b40ad807a04cc05685888143009c04f854b00c204e4305860704060b7c3c6825907c2170c050425980c21e34118424d8d1a12bc34a4203812a027c03080270a962bc40148139001e00b408281b704060f8429792b709960f9c2288c6084630184025860b0c0e1a8c34584ab0cbd080e09c851f0a4106de30686071af504de0148027001e2d72050c135073e1a5204fc095005203b204cc3b106f204d204ac027013203a407080270a8a026407480dd004e018404a860d0c16181c55783e7013e1c341dc8653089e31a4345409f804e14bc56c85c30b762bca04cc027165604e4074803f07d2151427f83e70a3e0f8425b84b50131025628b8af080c3009c09c860d02e6182c0b8806100ee2f6409b83d5063e0c8404f809507620ee43ab88bf07c2037453585310a8e03243d486ab0781025604f813707aa0f140308321063e012c305809501421a0a05ac9d30cda26ca050c17502e609340148027001e028404e80b9190a01d418740a18272228a04ac1370272027c1ea817502e60f14126806106420c7c0138bd900ee012c01480390142194c04a884d0b8606dc1f04095801e02540b885ab038a0d8c7958f9505622602050c13707aa027c025860b0d05027e09b83d502ea05cc1e2824d00c20c8418f8077004e2cac02580290c1605c42eb809f016a0284101865f097212bc08381c51bee2604059897e8407194c25984ab066102d6014813707aa05d40b983c5049a027c013806116560c7c19085d70bee2f6403b804b0272)))) (q (q (ReplayFast.packedGroup 6 0xfac32c8459029a00cc044824f05020b7c3c881638b563e343098f2a829b00f4013800f02ee05d407080390b42164456683c706b64b5a067c1390aa60f84016802702e6003c0bb817102ea2aec0ee8037078e0fac070845906b6168496b40a580ea1b6c1f4406980d23c52047c03d001e182c9624089807a003c0ab809680c301d40bb813902e6003c1c28379025204bc2e0806107c101d60138139001e1dd41c28379025204bc032c5c1175a0f82030c5490e5a4baa01ec08900ea0194030803d02721942044c06123c501d60308a8f00c201d401e8139001e182c0778153023202246268650811300f4016806100ea03bc079858d0e06054c55486070806122c12a84af0111018601e8139109a01843c14075951e01d2041c723014901d601e85570272478c1f080618bb201841bb8065801e054c2de812a80c3009c0bb817502a6176407a839d06b500f603a8083007a14c42f385f700c2009c09c860d0c0e023c012803f082e01941e6831f064a03b4079814f0a8a058c3a986e700be113465e87750232033a032c08f00c200fc032808304fe1cba04fc09f04be275207dc60d0c0e03ac388815e811f020c032803d00c22b548918aa88107020c032803d0bce17dc030860d0c0e100c03a803b155203bc07985590ea6124426c867b0e22057c0838be5011b181c30687110806009c0b9817702ea02347218e891cb639a47438e511cf20cdc0a6408d82e2184c6fb4075807a01848e04065807a01848e0808300ea01845548064810701845474075807a009c04780750a9614642b14075811e00f42f3802700ea2e8c61880f480eb181c0308403004e020c01e85f70c1a003c0bb81750e2e4574180808d0ea6470401f8c8501de02dc1e7827706b603ec5698075025d03ee007860b01f610da046c5e7004e04e4306800f02ee05d40468aa908fe17742bc8aa70261023e01e860d0c0e023c28c8710811f018401e808f23822a3c554408f807a179c2fb80610c16181c0b3854b0216100c047868d0921059e030803d0106043430385e70bee05cc3058177050e321404783c70d1a0c14248851701e504362fb83d5021a3212041c60700c200f42f385f7004e05cc305817103be042c20b803b050e2cf418f80ed01e6053c28c849118621a3201ec061027200f40a9825c80cb00ec55d81a7020e381201ec061001e00f42068064807b0184007803d00cb04a4098884907cd00f60308027027205cc0bb817102ea059c2e183e1095e12ac258806501da00f40ee807d878e0f3c1ad403d8c0e009c306860b02ee05d401e811300fa0ddc06a811f01ae0d6c4e086e707461a341b6407d804e003c0bb817500fa070c1ba8ae7078e0d6a032c02702ee05d4074839d00760d6c55d837706ea020c0d3810700ca37aa0b3c0610272183430380f5071e1c448f1884080c304e43068607109a12b4030884107c21c440a981cb0bb10186030841b157501ee194816702ee05c406280df18360464361825709c224d449c8937126601ec47b42578652292451f8a5714a2245c03dc4a904cd018609c884d0aaa03bc0a88a950a9a14c4013860d02e605dc0b8860700c20c7418286ed0e22457456f8665061a0b7c16b82d904ae031406f86c3023201ec21c83190e4e1384464893915ee18d434d4165804e05dc0ba837306b5018609c884d152a155455480ef02a20594013860d0c1605dc0ba860700c210341ad838f06ea0de43888adf0cb90596013860d02e605dc303868921da1c4418240618a9a18343738139109a15540778151152a2aa4013860700c22b7c388858d079a1dd40ae825f056a063c0b2855f131d097e04f8add0d9228fa0c7c60d0dce038412f818f056b181c30687110dce03844ff82b5125617bc7f3425f82ee05c40ba8fbf20e20abc803418f82ee3d8c0138171066e06048214165804e05dc0ba90bd21ce0cdc849415d93ae27344ea89b30ba227844ef809f0716161c0c740618a9a1554298832902ca15342aa80e1027221345548173001e05c4423841b07d604bc3d4815d00f201820b2c985131a264c490897f1302097c0b2831307160d7c0668c1682bb05c40ba815d1fd919465d483e08bb3003c2de85cb0261018603085d9137a03344d9450f840a4b32206c02702ee05d41e283cd06b50c361bf837d061902d605a89e087df16bc1f7840d1116143a2e4c5c90f25193e0b98177242518e6007809d074a0a9a31bc3c7078a1cba319c023229e44c22f6c5ed0cda1792014c1730c1605d4303824f00522bb2315cacf01d917d60b9860b02ea181c12787e321da29bc34541e98b56381a030c061044a07a42ec85ef93fa03344e645ed949a0fbc50d45e5937626fc1f789b88bc704e41f483eb0a8e27a22eac60b0c0e1a5417245d3804610248a580628a9f18740b9854e826f33242e481368b73083c94d443181861b3c36984308b6f2b3469a83fe8b6b1c448aa871a8b6736d443745398a4647dc1ff85390c0a103c2e08cbb09a516c6291858888d7466c04a43bf8c8a10cc23583be8b5b12e43ea43838c7e0f7463783830cbd16a631f92f687070e0c2ca42b98ae6440415c45a780a21d9a2c9c5e50bce13fa2c5c2e7259916262f680f48b07160c25983e308221a0426845838b261664268458183c22d342b487488aff13bc268457d832a2e448ba457187c2) (ReplayFast.packedGroup 6 0x286c4fb8741056101f601c8029007a04e4306800f0c0e01f438b8711064231cc0a78bbf0bd616fc09488e107c20504085808c80fb00f4007807d012e055404e409780fa0e9446c407d80522364190858d0c9d00e601c803d0c0e00a401381390c1a053c5df8aeb13821c442df8536807300fc206802900c200f4013813902ee05d42ab83e10b4a025c0ab831508a60e7c153867d11c60d6c332835d06ea00e41c786ed00ee1e7c04580a700ca273c4b48a1b130e01f44d140a7807a28dc4b689d3131601f44d3408b92e229344eb89ab131e01f60b0814907360c44130923a80ef00f451a8a191496019629a83ee807300a4303860d19d900a60b98171005200b4032803903ba00fe013817702ea01f201cc029027200e43288065005200f4013813902a600fc22989c100ee03ba01fc039007e022c56a81070171022e0a9806500c2009c305817702ea022c1ad83750cb9022e01c803f00ca00f41e3839d017607141b54039805200e40454097807a009c007860b0c0e055c04b8453073e270415385bf1661022e09c855307c200b401e87390a4e107201cc1390052154c1f08065005a018401c873b0116043c013860d001e05dc0ba835b02ca0f3c1bb83750dd22b34052c3e30101022e014802d0272154c1f081530e760194030803d0c1a182c22980a70156238c57386e907c61982032c00f00ca04c409c8397175a00a2032c0290272019409f40778b7601da03dc03d02e23cac0a58f251e46118c4dd4029829a0b8c086808b00c218340a7802905e20294371807b013e03ac78b80c9022e03ec07e802702e604bc83240fd9e2e05dc7b180fd162a382207ec1711e5903ae052814d027204340a983e101d6106c2ac40f9818602fc7ec40a5821a054c09c83e1011605dc0b8854d0732053401482f10dda04e4086815307c214c401e860701d610140a783a701160184306817302ee05c40ba86e5098202943f180fd14de340c01d8107034e2a7c0ac40a5807a181c0a6810d01d6101404580610c1a1b942608027074e054c01487110f2e04e41f08531029e182c0bb81710d1e03e401f80a515aa0c5c17480ff153e1f844e989b31206491414740f9829a00a417880f882b300f496c89d313ba273c18d84990f8d00a609c810d02a60f840a680eb029e022c030803d004e183430586071862057c2c6802907aa103418e86950dca05642a6803f014a1aac2d5802a82b31834372803d0c0e182c34a800f02ba027c0c7850713162664336845a829b043409c815301e60f842a285e280e705c40ba838100e620ca086c027001e05dc0ba813f025604c41bb810c827f03bc53588b8825f05cc0bb81751fda0cdc82740fb8bde24aa052c17102ee0b7401e8607080a26045bc833881170184306817702e20294045811901f61b8c0708c1b063a03b207dc0a50116046453580ee817305c46fb80b78c263812046c03d016e4abc229408b825e003c0988027011630c42e6813907c214640bb860d02e2181c03080a525ce049c151408b825e003c098813f014a04f409c860d02a631cc1f084e9029a070c07d80eb07aa022c89c80b909b21534046414d82720f840798a9510b104fe052806102720f140ac81bf07c213d4070412f814a04fc013817702ea045c086c35b073a03b2052c0270272037405283e1015e059456481590b7603ba057c00f25ad029627a80de80f705dc0b8830d05ad0186013810d014a058c3ca86ed02720f842988797029a018401e800f0c1605dc0b88607015e059c097838503962a7412a8b1705ae0b7c11d86a50d1e146407e807a84ab009c306831d0bc607220e5c139004e02940a6800f02ce04bc1c2877500c204340b1860d070d059e0e580a5021a058c013813902ce15e20e5c061014a04340b1813907c2009c3ca860d15f2144c2ee84e50ab1059e052810d02c604e42b540af829a00f401381390c1a003c0578129070a1dd40e5857917fe059c2d1823b060e0b3c16f41cb8c1a2be428985dd09ce15620b3c00f0ecd058e2e685bf015d04360b18167021a171c2f1410d821a058c09c81530b1e0f820b3c10d02c604e40e58153090203ca086c163014a0184013813903860f3418f832102ce1dd426c81cb02a6053c1f0854d09ce00fc086808d820e02320e5c5c707a5070e306817302ee181c18280eb0e21059e01381390c1a0f3418e86e70ee9058e052806102ce058c1e985e302c71834303816282cf029405780610c1a181c2dd81638e22193c07a414d804e05dc0ba857a815f009c007817702ea04ac098838506b5029609c800f014a054405783e101de16ec098810f873a2c8a067c03d02ea02f44cf8ea5040a3d42057c151014a02bc2a280ee815f179c0a880a500c202bc42c8558815f151c07740a5827202940ac80ae814b04e401383c30eea0f1c030803d001e05c430380a5019e0f84081814d025204c42d185bb0b7e03d41d288c1013a20fc087414d878a040c1e183c7007a003c0b8860708ca0e741d1809d01ea20fc2dd812b0b462304087cb8b02c5033e3068551021d029609c80af078e0f14306800f0bce044c03a86e701ae04a409585bb073a03d203ac00f01aa04a40958a6700e9018601680a500c2350203ac5bb01e901860bb81710dba01d436d806102720294067855307c20d8c016803d02e605d42938731083a)) (q (ReplayFast.packedGroup 6 0xe455d80610075009e01485e9004e1e5c1d78030807300b4014860b007201840834039805a00a42eb803302ea05cc01e85eb049e00e40a8803103d100e60ba8173049e00a42f4803d004e1e5c0f44033807a05cc30581750c0e1a2c34783ad006200cc0a78390806700f401380290bd2182c303868b0d1e00b40b9817102ea12cc25b85eb0076310c01c80f31a3600ca01cc029096e00b42598175007a17ac0b886070c161a3c0b9803b1886041c34580270bd22d9c38081a71c0900c601680270c5603ba016c0290a1600b4014800f007212cc1f4844508a200c42718c60807300b401485f7007a003c3058435006204c4095840d02f500c601480310bd2009c09c860d0af2132c5394031805a00a42fb85e9007a009c09c860d02e6003c30581750c0e03d42c48031196a12cc25c843500721a3c8b1803f02622abc2bc4039805212e425d800f196a2aec01e817502e6093c0e2803d001e116c47e89931316257c4c7866b0b5e146c3fa8be6806300b407a803d0c0e101401485e9004e05cc0078171009a00c4376864f15d600e45d183c7013a16ac5cb8f2b1ede0dc45bc404d866a00a2018c02d01ea00a42fb8589007a181c0b9800f0c1605d4018868f009a458c01f91db02510136303803d0c161a3c014817102ea17ac25b80a9169100ce0d3803d0c0e10141a18b791ed900c601680f506420b8c014803d0c0e10142f4802702e605dc0b881750c72093c01883010f2e16ac79f8e071e563e647b78f511ec200841b8833703462de44018b970fd2448401f8289030a2682018c17502e600f431c824f005217a40138ba30b563e5a016c0290bee00f4013817302ea053c072815101ce00b401983d5072a044c0268c31007200c2026c0290bd200f4013860d02e6182c0ba86070e361c5c3cb868f1a2a0134030c4b30cbd00ce016803d0c0e039c0a880e5029e00a42f480270c1a05cc3058175049600cc38d87170f2e2ac434784b9009b356c6a5403382ea05440a78173049600b40b88b97007a181c073840501ca00a40138c3100ca00cc7a18f3f1e8a3cdc3bc85ab146e12e42f64033807a181c2028029001e182c0ba80330b5602f425c84b5086a17541738f731eaa08b42f2403382ee05c47038f971e563d840dd82e7130500b6073815101ca053c016860d0c0e1c6c014803d02e6182c0ba83950d1600c612785ab25ca071c7cb402d807a181c01485e9004e18340b9860b02ea07243cb82a90d1e092c1378419015900a609c8029006200cc01680f502160e5a016c03d0c0e182c026802d0bea1a5403083c70b3600b401e860700621014305804d0bea1a5409c80330052042c1f0808f00f6175408182e302e605c40ba80691e2a3cfc7b78f511ef602fc00e8023009246ea030c00f0052039403981290c0e013401e802d0bea00cc081860b0d2a018403a80790efa196a03ac139006600a408180e5001e01cc0948075079e0514058845900fd01d6303804d02e600a41908033007a00b42fa860b0d2a01840b881dd17961972039c607006201340bb817300520c84182803d005a17d420281390066042c1f0808f0baa03942e785690ab6040c305869502e20ccc01f8a6700e613640ee8bcb0b5601a45458f8480e7181c018860d009a00cc014810b00c201da026c029064200cc09c800f021603941f085bf026204ac01f880e806700cc30380310052018409c860d001e049c026807300ea0f840898153015e04c406a85bf00ef1ba42da4075809a47140144073809a00a409c8073238a0f82039c03f009a00c401981270052179c0a9811301ea01d440780e2809b00c40198127007a181c202802d0052009c09c8173001e182c0bb817509b215446498c6b07c2035c04781530a3a02bc09580f5066600fc2ad85bf073a458c34a85d506b60dd403d841d02e600a40b88b97005a01345b18d5b0165013601e86070062101401692d915163daa019c031005204e4019855107c2054c07a858906420e3c06b80ae806700c430684d3005a00a4030803d004e04e40b9800f0c1605c40ba860707d215541f0808f02a62bac07a858906420e3c327804d015e11041e183c7044600cc58b8695172e1b8c04f815d1e5a02cc5b14065807a009c0b9860b02ea181c0a9815108ed00e601e80270c16181c347868b18622baa019c02900c21834558832f01aa1ba2018c1390052152c1f0808f005a16ec2e38027001e04c44e0803d0c0e182c2e286950a520b94018840d02560ddc58b803f101e0184306817300f600cc08992e101ae2b9c06786e9065e027c7a082e71f3500ce01681390052152c1f08529007a181c30585c50b76171c013800f0262270434a808f00f6147c018840d02560ddc58b80610c1a040c019933125ca1b92019c1390052152c1f085c7001e16ec098840d02560ddc58b803d0c0e182c2e2802713821a5401680610c1a05dc374832f1b02027c05a8f94806304e4014854b195d00b6014803d004e04e4007802d0a960f842e385bb1626114a016c029007a04e4007802d0aaa0f840ab808908a600cc138829311b22bac093858911c201d4026813d01c60dd4052402d8052018401e8139001e00e403e802d0aae0f842d280af02ae02240988453006216fc575803d08a601cc30686070dda1c6c31c88e10cca0d741be80770f3e022c053806512d2) (q (ReplayFast.packedGroup 6 0x101c26c825686db11c4928436b8c2240aa1b3c43b14f50d8e045876b0d4629f20b8c63d02e10d7e1bd830686bb01240238eda86b73bac0998ef6838f039c0e341a18f5e1eec87c81a08687118c1e592ac864b030c03941a3803e01243dd8819100a06ec1028325034607ba19cc2e318e90cd6171832f88c608b45dd41a3850a068a194c55b19910c9610283218f7646ec3fe83090332062a18dc3571852014c0a78c0306fa453209ec7b902790c663ab8d370eb90c5e00e82708627448412d430b8036007475c42e98036007475941c7819e071a148ce0b08e6381a0e3c1c700362e720e3c291049e0c2c0e3826105d202fc30983119f06305478942e98046310418b80490156184c16c814d1f05071e01180c3038e098402487bb0156206430a861305b23e3c1168463225e080417441c7832e098418881c70bb618b4309826d1f22185423983131f1d0c46061802305ce14240558047062206f47a786271d450c5e30a8f4d0a823d4a188d1310c662014211887e86170a4418580c3062205ea185c17b0616184c12f8f9086170c5c148817b05ce0c2c02480ab003e033c05b863d24b20cc428586050c2a184c7c78ea30ed623a41028b0106662e5218bc317038e05ec30987a51f210c5e37681c706b2176c30a861308563e3a188c61306223e0a18ac68526310c4e17c82528623148c953430d81823f2a148c29104a90ba631e919f252610ec34b866e85931844838429185d205dc1ab87190616184c148835714da3d3c7c8804923d23db401185090c2a3e3c1648c4b1e26156c0b342919852482431e82910ed609aa185c24f04c10c1e3b586af0c7a0d642ed8b950eb21e6417cc63d0d5e1dac69d42f18c2a3d4a174d2a70aea177c614920906ae1354244831d0ee20b82172c43b23ce133a16ece7b08e639fa04fc4590dee084c04f80b10cf2466a16ccf8d08e63e4216bc6111e2d0b3e3088e0485973d7c3088f6285871aec285853f14e6139429e414d88c6053215ac6111ee10ac68a8882b050102ae3d790f905ce02ac61242a9a186184486242a788e639d2151c6131fa505fe0bf929c85271854859428f8c263bba144c6131d0d0a1e30990d685030b9c6b3914084ff184c86e42779dda184477542718c263c4a135c6150385099e30a8f8e84c3184c7bc425f8d6a187c056425d80264b2a12bc509228909563098f5e849f1124888424b8c2641da111cf2d0c223ca20d2c223034908ee79183c91e5508c62908ddf002a3ab2111d13710a214243ec413d845a04f414b422184d207920f4c611204107963088f2c83bf11742ad8cf483bb008c430884a82d711246378acb0ab611740b541d58c263f5a0e5c6131f790726428913700e9071e3098f4e80eb01d464641c58c26420a0a2c6190289070e3098f8e837f184c72841b9803e37ea0dbc01f1bfd015e02b8d1d08d9069e3098eea834320640d0817d225d014602881a68357184c84e41a797be112c5c4884719ed01460288bdf227e2e2467f8420831f184c856417b8c263db20bbc6131f0505d688a91e082e713f4065417188b21f9a0b7c6050c0644d44684167818205ba0b2c08f065a0792025c04b1b95058e1dc81e482c3116463e415f89fa356c1f58407087610920aec46321de13643d8415b8aba2fda0acc3f116fd055e0438b7e82ab0cdc0248c0f22be0a5a0a6cbe324e62fda0a5c6470175052643291e0828b43e488287850c86008c8988d5705c608946ac8bab0d290506116804907e904fe024887d23e104f619983da82730abc145413598ca451a007c00f180104ce00781aa825f003c67c412b801e499a093c00f1785046e00783d0822f003c8fe4115801e49ba087c00f152d0436007931a820f003c1dd40ff801e338207ec00f19f503ee0078cda81d7003c3fc40e7801e47ca071c00f23b1035e00786d6819f003c90c40c9801e046a05ec00f2211004600780108177003c307406599624892030c89f193a4894030854716b5018603280608173081468340b5818614248f7887916fd02ce23184928163003c45940af8f723092056c00f231102ae0c091ba81531acc38440a7801e1acc45940a5809e227a04fc63d04261d3c622404b8482187419d847d035e08c4025409d814618ec624409785aa34fc27e87ee812303cc0da8b34811f188438981350442348a046c4592391022e007923081131ae417c8366810f11746e4403785aa356c01b91dc8107004c3de407f8c3e104c6b4407d8a5a0b0a03dc00f14ee49640ad801080f3104c92c8a77094e145c17d855107fe01bc02080ef012234d203bd28d036e01d6907922a80e7498c9078b4a80d30b9c8dd87bb054220140c981b518490196680921504f604ca030c1151939017e1628006809b07443178071035900fe1658b8c807b0304932403981824562019c41b0acd00c61f4843b080e1c3a016c463045a174a015c01f078100a60079109090a07548df82df035a0c9c0434027a26647fa012c5431d9d003e014839500521ccc0198027005a00f40b981750bd6093c2d5803102e605c4007803b03be041c703400f82ea05cc127800f02e200940ef802b08b6052c30981b8804b003c01e860b005212cc21a8407092a05cc0b88175004a175c20a8637105e09d40ee83cd081a0c7c11183a90616017c13580830d3900c601680290c16) (ReplayFast.packedGroup 6 0x110a254c0490d822f4c425444387be3c9a220c0c306ca110425284c107e7012423185090f621364646887910f644148a185fd07e511061b28463096213042548441088512a61b284630092030c25884c10d5a12a419b855d020210a426c876110c513060738f2e896302cc254c0e71e61110622091f4846f011476341658d5a348c181838f046e0592250c013051111061128d22879f01141e5c0c30042004c039c50900e50f0e05f80c31f5109e602d8278872b43e401543838d622aba1b6c41f06c909e66378383072a09e41e7859502d905ae3d787b7220a44d40b541df98de077c565436586ca039c792436586da0d921d4c10f0ecd0db61af84bf00ad0d961b2836b06ca016c2b98c6e86cb041c813435f80b61d9a196c44924e10c7602d831380ae1d9a144c02108122d2a0b1c0170506042430f8162842347c40dfc55d014313640504017837e012c2338017008e184c1e54017838e030c1f68211002e007c3de888110ce184c6e28dc721ca15745bf91f117ee109c29985af092e161442141bf88ce012c06181bf003e02ac124c043002108fe0678ea2837f119c025823f05ce0a0c0848249051206fc2548613243e46447414289988e08fa124c1c7088108fe1418109016d012e025861301ce3e42108c28302120a220d7c20524f5012e02586130287039c79e40a1a3020faa025c6230626119c061861504920314157861300960124050855d066e2b6c4149115226e12c421440a18c460a0c0848f9300a6053c06781af1b3a050c77e404b8c46119c20f828302120d7c025855d0cca1de41d480a1047e084402383c28423014c311836d018a0a0c08480cf029e06bc6ce92af06ca17ac171845d0f6a096a050c62305723e3c7a78059014208443208875047a0b7c6048bb709420bbc2bc8c3709f21dcc19686ea84930c4c233861309820c747f18f13010e09247ee431d863a039c1028f931f1e157419b84fd24ee2c22260cc410907039c7a7404b898208fc0258f8c86bf423c11f8f92863b033c0738ea28627133c18980c5055e184c1af80490c26119c061828302120e0431e876b06f605c406586af063a3b3c27984f9040a3cf493d805309060ccc0a785eb0252284c1b2435f87020d7c8234313899e184c30a8fb502e641720a1c22506ca050c1718313102d133e30a861301ce34cc7c744c19e9e092484544bb89fa2bba220c28302121102013c02717ed0ece639814f094212ea0c1d13716fd021e06183370aba1de41d98087029102ae0c180aa897715e42cb8128847f188c645823f1bae09ec0a78b5482c70c0c1c7867302c62d02233c2b909720dca0d7c467035d12e630982b902a7039c7c141278a1612ba085c22d01860b9c94b880082130cec20992d501ce0fa453b806f0b32042c084850b07c214a40a983ff01ea16f409344b7882630fc200830f0a52123a25ac61f14d10a063dd880510520a02258d13316fd0eae40c882907560e2203cc07b00f112be2cc84f31a5a1dac47483ff0b760c62255d0ad0c264042254c22d0809127e02480471d9910160248337071243f464743a9a4b61724202438187520e020a0c01f02810ae607382b886f318fc5ea42c9859241b215cc2b906f112663088f78875708941d54495a0fe184483e436ba0522a1c1b544919a9a354423a889289130dac81444859ef218447be44819e72071c79243b18ce630dc1d892bc88ef11dc00a80191bd911fe994829e88fb11f400a80191bc911f670980131d6511de75e80131c3911c675780131c2108c61188521002e00746ee446d88da37dc00e8df488db005c00a8f0488cb119400b801b1bb511966fb80131d29116e7de86111f7d114e2288df100323882228c013002a3b02226cdeb0c2237ba225ce1b0c22387a0c1c00500020b9c0c18189244e3092222d0070c224012221d0430c2240ea220c6131d1110e678b84378c223c4a201c805103246821f7c6111ebd0dbe1f78f92863b0c741b743f9832620340ca40858c82083c042920b0cba09f459d406f882629dc46e8011096e01bc95f43798a460fe41bc860509ae100c5394435968617e4612442ba1721844858442588460f961f28f288847184c30a8a871f1d108632081fc88370954790439d808e3a52149c41b07a20a4a133c3db04cd049e182839d024e04b220dc3d120250ede1e783b68833011c0248e98882f184475344158c7a1afc2ba92a706ae48245ec875e881b191c0fe4403955e2aac27285390b110fd63088f9a87df18447ce43e5950e0f6e30886131e590f4e3088f5287a3184430990168797033c77d43c3819e3b6a1e0cf3d0c2215047a043bb9e7a18445438f4080db01b40c843af841e34e4905928b0c8209f42cf43a7905220641d343ad9e3a184c79e43a98c22184c7fc43a7866e308a1cfc79b0e0901de0618076873711242d4438388920e0a1ccc27308850e5e2d98d44872b2e2c3ea41278b3a049a1c8c6410b7100de01b91cc82db11240b642b998ba0ae2044c62101110df61be849e871f188499041c782f2071a1c5c4ad0ff50e1e196881c863b0c7469543858c7a1f9a1bcc523080a0de4201426784ce3ca21c0c3811fe9052e30d814a83fb2a940fe83a516a10de629183f907ca160c2f985b10b960de21c0c61520b90de65b0860086eb071c1b9c0e71e4d0dc622c88c107d6))))) (q (q (q (ReplayFast.packedGroup 6 0x184c0ef8f9081771abc2bb91170176129409b40f781ee03ca149c337064508a62d38dda8163187405840bb8c3a191405d41ef9bb2483c64640518c0601420abc0211c19026630a86131f1e15047c1404b81323c8c04c8f21019e012c06184668097012c04c8c41020e119c78f8f25073a055c1d5404b8132012c79841578aba445489b81570851026604c817a830b2064414828d030a07ba01ac03523c907fe3dd92a910524c9a050c0a123e105a632382412586372c0b4822903fd06ae2aa841c81330954025809882c7012490140d78c263e4a04cc09902c6098204cc3c90c46026431f844907fa0f7406b85a8809706ac025838f201906ae149804b03550a4e699804b05250ade2378c2c8097012c13ec17b1e45012e181827d1a66065c30a8f7d04be012a14ec64b01c618743248306851f02fc0618fce84db39ac3088e68824f006c093423d8036007475b414f829e04a2007c61d001d08de8418611210907ce31e86af01961dac5ca88e8835f17840d6417582da1df41ee41598aba00741578adb1052445489b87bb02b210a20aac01b003a3b0a074c33701d1052619b806e827b41e43089076824f01148a9806e81d30abc02281ae81cb184c7f14087808a0a3a03ec55d2366055490f882907e205d2037c04517d500ae10d865e804f009c15c86650291009e013806f1fe60dd40138f270cca021c015829d00b20d4c0a483b300de19940a4802b010e08f4074406f8cca021c0a480e50055009e3328087005629b43328026805719940a48107046e00ac09e8413010e01f435e863d07d20f9c093806f0aa2129a093c413024d04f6209861f187e0c3c6d48400805708dc79382371e3e19940f98087046e041c03e86bd1e4a01240158165078a0adc09e402b9f423894060802a846f199413641f38cca0e520f4c049046d03a61a98c3b03d207ca013c08700fa0a74074814904da0cc479883b70aba065c0b283c5019e0e7401382b781823c1214ec603052b18140fe423d86a60adc3028b9a81d301f404380e91fea1844320836b1ff103a603e80870292039602c835305ee2fd461b823d17f901f603e826d1e4d01f61368395076e3c7c782807d0032033c74a407d8182021c0a480e500fa3cba072c08702923cc478e822d0aba012420f82950666033c1d88165082612dc794860507b64964037829f053a13e41be80e501d22a0c09685bd07fd0ec602483b102790ede13683b887631814013439584da0524043862305ee2fd495e8da1077a0a621b0c62305ee0ec45fa426d8276021a0f4c26d04a62e9c1de8d0a810f00b41b082b9010e407c15c854103d10d861b0810902910d860738f2102920e541db80e702be021c1ea846d1bee3c74794836107b21e9479743d99bee30cc40287bb066a0e721eac149010e0edc32580e70c46038c1114395876e039c0a48087072a093c24043958c96188c071839509110ede1db80e702be0f5478f8df700570f141b080490f76201478e802b1e510f56043814901ce09f21e1d1d307d509f669982228133188c04c827d17a10ede0738087049e3c921cac62307f611241fe8d511a9a2f741c54303a22e444423a8302871f34cc1494087810e039c15c802d1e450d8600f8f1c810f310404343038922145c2234149805a051a043c02d02920f1404341498212051e0738f22810f0f0c0af808701ce3c840a48f1f00920cdc0a381659e3a007c6fb4149a0163ff471c8049003e1ebc1ca903a810f05241e180e71e423c7c23386231e62021c1db8f2f060614b41b041498786057c0168fa7201a40948008f23071e00b480e90250202137c810802d204a0cdc80e855d1e4601240b290230292127414a43c5819e08c2156c4130662496440d82ac8787039c1dccf25005a3c8c40d805b085e0ff44748278855b180c156438fa01a40047f88e2b066e08b400f8297008a02f476242e589da0b949384381819e0e721b0c62106c203cc1dc86fc86e7179c2e185cb0b110dae35981fc866b116446082130dee2ef41ec432f808e004c5fb405d80460172192c509064900b6620802c834b118c0ad405d8186193402e81a485c32e04667856d088d051e0a38296857f0afc60841d382060c0c691838f03a62f1464e814f04a102461818091071d057e1e1901101823e92030c2e3090d00b601680e71e5500b6016844280532a1c35f8d7905ee143441882e1078a0f545b9802904a100b601680e707c900b61b2836b005a0dcc2228441019e039c26784b1065e3cbc231804902be0fb42848061066a0e02197c42d1f420cbc7d8442d80920304216815d1d9510b623180c1095100b61b5802d202204ec793402d86ca0dac260844101ce10b401684b18e3236c41998f1d09e21574798442d885a012428490f72226213c2ad88a7096218f4390432f8a1202cc197913b1f6500b67fd8e37005a40e2260c4c106c90576284815c89830dac222c4410276022487a84b11e5d11060738f2086d70dac2208a8708890dae220836b0982012407380cf099e00c474a84cf08c63c1405f84a9803212a2267c0231e3913061ef83e4806313bc01883ea82930cdc3bc814886d70db41b5844186e6110c220836508c6030c0738f1d004608b425491f51e62130422c838504451306011804908c63a5400c8f0502be088a220c4410887039c78f44418882) (ReplayFast.packedGroup 6 0x1bc0bbc1730c26120a037c31d02e601bc073817680df039c110817304ce307c21d84bb04c2035c08688670f7e184c037422182e6039c134826a80df084c0378ea284273e4c19b8f5e83a70124057c0230806118c42891150c51019e057806700fa0322032c16900c9032607381de815f01f40b484491a3e1f541f580950b52085c5c585ad077e10741f085c1015d019e064807d0262039c033807d03dd05663088f8280cf01f4242809d02c6008c03e81590186019c3088f9d014315741d39115226e0282032c50b00c9019e0618f8f1d463e4c2ae8337074e10c493d91150f76019c213415980fa0b2a098c0e7025104168608611217d03763088f6c8193065c162819502620fe408282bd01920372098c2c5007e086c17a834b053104a615a8f6c81b71574879407d89fa34fc6ad91cd183e0b5404b865900f90356094813101b6035445c80f080f701ec2248c1f02b1068e75180131c09050620c8f4a821b157488d407b802201ec0b4809d036e074c07381970346065c086814103df3e0c0f2c6111f0d07868578611215905060cb810d0282077e1e98f4e8283065c08682cb0186077c3088ea71f2a3df40a08e0883bf08fc7028f8d1ef20506009814083a7039c0cb807b021a0dba0dbc61b04662ad415b41a9a11e184484a41a3858a064c1fc832b05da349c15e418d806e04320c1c023036d05ce073802c82cb425c83d80772111043669f91cd02ca09d461540b18162043200bc179002d059616a91dc829706a4000409f87be000204dc54d0715020600d81a280fb154c1c3402d844600b45438f26805b088c000814b1e46133c016809b0d5e093c240807d0c96038c07f8173013e02047978f051d2a0e7428483f68297026c111807d0d5e052c7958173004d02be2dd8aa081370d940008165099e088c03e809b004e3cac3238f0501823cc407f8f2f0a122dfc43c8881220a376420388c1015d0596798809b004e08ec7928f2b1e46186c78280c100020cc40b2846d070205d2057ce95073a063204dc09b044601f401686470002133c78e8d5b01fe101c797922b10a601641b58f2101860ac204dcf23044601f40008f1d030614ac7928df702ca3ca40e08269013612ec7908f2f073a119406180ae80fb000403e8f23099e00b478f8f1d03a6093c24086430092088c07f8f2f0a1205cc0658f0509b2030412b9263080e00644608e9483a70d940e98f050182088c78f8f31000201f479184cf005a3c74024855d01fa3cbc28491ff00320dc474a41d38446307c0ef82231ab6101c60f843b1e62000403e8f23099e00b478f855d2236217c8828dd901fa3cba03ec07d044605cc013837b1e5501f678f8f3107da000403e80271e0a3cac11d80c10c363c94024833102ca11b40ba407d9e623c7c03e8f210186088c2958c1f03a6077e2248f2483a7307c21d800102ca01242ae842710ce12ec23287bc830713f495c81828367317c8f8418388d20b820bac7bd10ce2204108416988aa13ec1f540298c8200a20acc3c904f102ee28581f28103156c1ac83150bb5013e15880988053013c22c8c4504260fac04086610b3a0ddc3ba4001805202ec0008f2905ee080c11c82bf03c902ee00080291e56009c03ec2211e5100a6000807d02b205a4000807d03ce0bdc014873f02420042014c6bf05ee00a45f482eb01da2abc05d416980fa05a454382f082d3000403e86bf0841056630e8cc4824b0bdc39f81e1024a2fa209bd0cf0c22432a05dc515022501f6000813700fa00040448107017643d400040bb8c2602ec7c841378c3a0232075c44907d60f9c68f8b5f073503a60ef804300e502ee0748f788153029c742407d82f601f43118001011b029c135407d80fa000431180a904d501f6311800106620d82025c3dd0b5a05d2000c08d1e420234000804b005a3ca42a783da80030234793807d000a000c000835f1e4a012c016861d1e5202ec79883db0c7603ac797850919e610ec3d340bb811a012c09b8f2880fb023403e83e51e4d01f6046835f1e4a012c016861d01863ca405d8f1f00920564798833700fa0f6c17181b30c7603ac1128f2f03e214240c1881882b302340258137805a46b41ed40bb8096023405d802c811b09542118177026e012c061808d0c3a18543098f8f235a03f47c98f910aba124c284845d16fe21ec40a88bd01763d3c0248292811b030c09b808d0096184c7c681691e9e01241f98f910c4212940e98f931e260cdc0ac41698c2a184c7c78641053a19240748f90826f0d7c130408d811a033c232408d811a095205dc05902d10266429888103dd02361358a870c2602ec135804b016e008404c808d009205dc06181ff066e3e4a046c0b70042184c09b80fd1f220c0c7a68f570a121574633808d08310c0e19a8f831d46011c1924137816e184c7a780210c820cd432480e91f123e7c7cb8ea901861574231832e81d33e4c7c180b31f190266025826b017602dc0108613235a0a747a78049094a02647c88f8d0186057205dc26b0176184c1968f78817709ac02581370c263de4309805b017603a47c58e03066e00842d38d1d1d423c4405f812681d3016c06180e9004218fc0ef86491f2103a602d80bb0b4e34747068ddb01d237d209bc26b026e030c6208f4c826f184c7a786131ef2184c0258e0500423e0c326864900b2)) (q (ReplayFast.packedGroup 6 0x26c21985c10b1108ae158828b04550ac600f8013008a01a43dd83a708060a6407e80748553039c15442ab808a099a154cf591eba01cc7b2429780922f32133c0e71d3509160738e9883831d7c0ed812c82b7039c75240ff802a004c75840e1900a20a407080e381ce3aa203ac0e71f31018e00f803700c611f40d280750ed6150407f8ed320ce41ac071807320e611cc1c2804b20de10ec09a906881ff032c27984f90a82007c0e0815b01fe3a6a0adc0cb09e613e426c85410ed6007c0228d090f7a100c440815b00e6131c2ad8cc9048a42ec3c38385089e23a2122c78b068d056e00f800d0f9a3424402815a8383032c26c876b003e00dc76f909b1f8a011494787bb1102100c263909f0ab60d1c3c58cc8834b00dc543816582ca03040738f0a82cb039c7ae4075806e018c23e801f00ea3b4c76f8e9b150e03fe77180571dc2012405780731dce03f47744075950e00dc031847d003e01d483a906720d6038c039907301fa41bc0d290690c7e0912071c043008e0ea48344075806e018c23e801f008a1eec2018257003e00dc23e80450f76201400687cd0f7a2204429863b01fe020c071807502b742b40e084a108120a5a071c0e71ec9020e0738f5880c700dc0318083018602fc2a08276810715040ad81650a821dac01b80831daa3ac476c8015236201dc4408edb05564b2c76e804b08c63b5a041c63d01c6032c00f81970026020c034888105520e1413386248553032c27984f90a8213643b5863d01fe0d1c154908682b7056c0218049008a0ea414ec0e71d3d056e2a0876b0c7a007c01b829d02b6005475a8eb900ee114c07f804b1d7a074c75b415b806e05e43de87bb00d2220420182ab070a3af464f8ca1089e07cc199815a8557032c27984f90a8213643b5863d01fe0d1c77a82a98f160ca401f42a588ee11440858eb8853b032c279876b003e065c009808300d22204433829d08921f54025836308390a7606584f309f2150431e80e309b21dac1498625068e17a43c5841d19920f9c2ad843b007e446c8694293819618f407f838504cf113c67e88e880c700dc0318293150e099a149c2931daa0a7402183a904f10a7601b8eb1002a007c00687bb0f9a201476d81c108120a2414bcc2f005e03de28082e301ed0a4e115804307520a2e07380668457007c01b8207002a089e0738e92840f1eec1d380e71d55056e14b8a652552089c11582a50556081a031c06302b62a1c0b2c0430515056e543803700c6088c0ad908f20f6059412e86ad01f63d5c848805708c642020adc013003e00dc03182230f76201400687cd0d86056c0e08c2f05c60a4c2048289005e140407b429381ce3d220adccb90026007c01b81790c2e41dc7de8d612106056c83e80571e9d091622487d51a3e1074256824480c700dc03180c3017e2a1c13b426d866e09861308a6480c7004c00f80450f7620141d3843505321ab407d801f0f760e9c2018f99100a1ef4429826d0526018c617822506710a660738f9e8527039c7c94223950e088a145c31304f3039c0a0415b8f7a22048f8815b09b61374230845f112909de0738f1084eb039c7c5426d8f760e9c0738f7484cf030c94a426197b64aa212bc0e71ec108fe06180c11c2508ee2398f188467039c7044223818602fc7dd4221803e383210cc0231ed507963558b3b0be20ed45cc41e38046007c73241ab81ce3d2a09bc4d9007d047e2ae804901860cdc146927b1052209488a8815117a04348f083890e8e125c11391a680f701ec0848f68823b039c7b640d581ce3dba041c01f0105031663a8f9080cf058c0a0403f8186131a01bc067182a019c0e3817301ce00fc0cb8067006e0354165403f81ce033c01f80c31f06065c033803703c900fe01f80c50492019c06a8109032e00dc08e8219003e30cc40286110f76004c753411d9c0a3a8c00f801300d100fe033803f032e00dc1fa8f90820b007c70540c581ce065c0338037018a04a2032c459043e344c5c8919b0bfe078a01fc31d007e019c23980a2807f30d40338197006e031401f84b5055100fe08280c50186039c03384b5083204740338473096a1ad40568197006e09dc09b811f007e06ac03281d706022e1a08fc18308061eec009826c823b065c0338037027904160628067032e00dc25a8104809f008c02740c581ce0312088ce7d0c2239e2062c0cf032e019c0e3802d006e031403381c7005a03540cb82cb006f1abc01b40c580ce071c0168c3500ce071c01680c5023a047c08841aba646064208fc1e500ee0fd208ec067038e00b4239835f023a12140e9823a823b0d7c03381c7005a11cc0a08f4f1d323d2c7a88f4d08c6030c12e8dfb007e008c03282e30602086c98f403789fa00dc41d41199f2e01dc7c24111838e00b418880771f21038617391411b5e0a2a06fcf4d00ee3d5206ac6bd0ffd019e06780e700ce0e0c15c81290442019c27782b907d2088c2f984b3083a04440cb805f0a5e06ac07085470afe037c08f8119023a035418283c703c6064410085fb186a179c55785110ea618141d2883f05c6060c1c18233083200c411dcf95047318447c64233892a3a7c2618f7a8447019c27783e902d200cc2b4851f09a108860738067005a0e0c13541ab857206ac655407b803e3802033cc4100cd01be3088ef080cf01bc03d806680df) (q (ReplayFast.packedGroup 6 0x1be0738ea0800700dc00180e30032039c78c400388e6001400180370a1601bc00c80c503a607ac7e9833301ce07cc05d40c5806e3f5407382bc80df056c0e981eb1dde0ccc0f9806e8177184413c40af90ae07ca02bc107007a0a2c01f8057015e008c05d80c3058600dc13b40bb806e1eec034840301ce08ec78a40af806e039c7864057807a00fc161803d017e0a2c01f805700461ecc3dd806904c220544028403066636bc07091bb05c6031407380af02320b1414982be815f3194429802300d202bc30880bb057d015e02b833301ce142c7b681f30569015e05f828b04c2032405f80e700ae3dbc11681f1102e448414682a10566064c5c68f7103ae215c05d405788e63dcc1738b010402142c5c78191025207cc0eb811710b900fe0838057006e034c01f80e71d56006478d403f800a000c01b8179074e445489b80e701a23a4c6548f0f195a3c4c01f8f11150e0b5a01fc005007d034600c8e9f1d4603447508a87082d034600c80d0807f157408684c9007e184421e843f0a0614148d540d1823e1574068803e81a700dc0738e9d00323c3202bc05701ce02fc061803704ee2a1c063c43704f1015e083828b018e0a9401180d5045a015c07380f700f63dd4173840480af008c06a822d01ce01ec7ba8389066e04a440b8a870d5a015c10c40c781a6031c07380f701f22a1c0348023025103e617380f9004601ec10c8f75074e4b3488a8201021a10ec04a40f984da1ef47c580991ee903de7b98299004609b2069c2070193039c24d40c781ce031c13680fd06dd031e01180fd025103160da819903ee0642057c0230f5e031c0a282250189015e2ae88d5020100f602b803d01ce37f201ec057022a00f402b80af150e034c064844c81a700dc06940c9950e00dc06480190895032602282b9150e11e401b80c91c2e39cc0f182b30f762d0c201823e8193011415c80c9004605343dd8805086a0782057c03d00ae00dc08880f9015e006407b40af815e077402280e71c0a04bc085825f1c1504be703861121d63822057c045025e02bc064802300ee1eec201824f047f0a9c73840af819201dc05781e181ce0a42097c045006e386473380231ba21eec87c8403086a0b7201ec057007a04560738dfa807b015c01b803d022a034e05f80d2822b03e401b81150032034a08ac045057200dc08a8e6d1c46008c6e887bb21f210d4748812f08063a3208ac04505720e9c3dd80e7030500f602b8037007a044611f80bf1c3100f601e80f9022a04440ee8107008a039c7038e01045a042c8fa91b91c1507760738e028223011401b83c9022a0e9c89b82b1089604440738e090072380208ac0e71c1900f601e80f7003203e60738dda81ef00dc069c0e71be900f601e8de71be637a4011833700ee081c0f58df1051637b408a80ea807b00dc02280c9004631943dd8881100a10d41d38e231d023a4401e84031d1e03f4746403d8f7620a400687db056645cc26f803d01ee034a064c0e71bfd026e00a80131d71018e023813480af041c031809b057200dc0b2806300ae0b2401b806308fa026c02b82970596007c3dd8403003e1ef444082b9085631b40db850108aa0fac26c84c503c1018e04d82b900ae00dc03180c3017e03e43088fd680c7032400f803700c6092407382d5002a0baa031c01f0492018a07fc03702c9026e04d8057044d026e04d8057006e03fc23c84491a3e1f541f5874309fd03fe02b809b01ce03fc06180bf04f2184418840ff81ce019c02b809b003e00dc16c80ff0f76201421a80671e963d542398f51027a04d623181dd02690b6607380570136007c01b82d905c20bae0098e9285c309e403387bb100a10d416242d981ce019c02b809b003e005416ac7bb100a100c21a82bf058b1eec201861105b10afe7ca84731f350386070847302b50ade01b8f0a8137015c113809b00ae02fc07382b704f10af601b80af1e290ade01b843684f300dc78b409b80ae026c113c0e70595026e15b809b056e089c13c42b7820e0ada0eec43b03b90ade01b822701fe015c15b80e7092a007c3de886710a63d241a18f50856f015c075822700ae00dc07f801f056e039c7ab42b78f76201421a87bd01ce3d4c308907d0423219c440821105573d540978f4c8073157401c422780ae089c075828a854b1eec20183a700e9089e02b801f00c700dc03180150026089a031c7bb074e039c1b74057806e018c15c82ab054a015c0738f4680af0a9402b8063056e01240228e9b19ce3b8215bc2a500c6015c875801f006e11f43dd840304ad0a960318057054a092400f803701fe01a412f80e71ea90a9612490eb0572007c01b825f056e005400982a4856f1eec034840301ce3e5a02bc06300ae00dc15c82ab85560592158c369036d0aae01b82b90457030c05f827680af018c02b822b1da60aac02382b120d10aae15c906b006e11f400f87bd1102219c15582b1849a3d1a155d075042241a2115c06300ae0aac0318057006e11f400f87bb080608ac1e4824d1ec108ae00f806300ae00dc23e80e705723d9c7ae81751eb5015e11582b100ae026e02183a880af0ac401b80ff003e01a440d82b900ae0da431f84491a3e0ff43ea83e10136149c7aa42b1849200dc00f80ff01ce0ae47a68f5702ea3d2a115c037045618fc22487d51a3e0fec40d83fd11d2) (ReplayFast.packedGroup 6 0xdc0138fa502be40541e4861b18da403c084850120260124714928f11022dfc1e8808b2035026e001813b0059021e07380870006106a049c6130059021e03c80e7000600b40bd80870126008c01b8003005a184c7c18f131f1a314c060822d06123a8a049c023006e000c016809b0c26024c7c18f1318a63e440608ea3008a01ca04dc3170059021e001802d065a09aa03cc0e700f2000c13e407981ce01dc03c8003005a184c0248f7880f301e401b8003005a09c40118003005a00743098f83018231944338f79010706fc09f4079800600b40e380d680ef000c212403f80060db201ec00303d20124043403981863f6a015ccc90746312a002c2cd0055000e0838077000a00f461a8079186a00dc00180051f6e00fc01c40039aaa000c002803d8212310401e4077832e00ea001c1970076000a034c63d0ed6344c10f8cb70cba075c3554063809231ea020c1b3021900be066802e8057086c8bf80ba800730d402080050056000c84c402b80560014011800320d23b8414b801900c603040398d6500ee42aa031ca872149010661a800500060104031800520ce12fc01c40638082030425f802301060064023806300e6026c002800320de12fc034409b800a00ac00180fd007241ca041c005000612fc0348ed2808330d40028003008101e60028002808300ac0028041150e426a020c041003200ac00281a50046011c3de800500f201a4835407990ce214c01586b105c901060158005150e3b8a01fca87005730d401f802b006b344c10f8459006a230201fc1970056087c0b080648077344c10f806508b2230463e803480570014001802a80730014034402b844e00160cb80390d7a366c002835501f2083c1c881f911be06441d2831f04de08d41294005807218f435e8083006e001422480c50202472c3b78273043605b2002c0390d7a02b40418037032e03fc002850b007600fc002c005032e019407f80390d7a18f401b80c906ae040454280eb03821af4080802a800b065c032800500721af404180370266038c11b845b018203ec01c86bd0c7a00dc90483570082040417181410f7a2ccc44081b50322085c10d83990f1a156c3ac84c70cb248f2002c0ff00721af40568083006e065c002850b007e00ee051803a807f00fc01c400580721af4080800501fe00dc0cb8065007203ac1ab86bd0c7a0d0454281c10057472c1a0863d01ee0b7c00885ff024600ac077844f114900160cb80370072019402086bd02660014094404186ae0d046014005832e00dc01c80ff00ca0d0454280790d7a0344099809b24120b8c00281010082030407380c680f30d5c021814f02c5010601c920905c6034407f86bd166601cc0da81910436099402982c51f350016229807901a6001404c9151089630bc0098eba8077189453b92590826164c404855100762164020403f807e1af4099863d068202ec1a6878d04e6237c3ac83a52396142c073856f091600cc29d869082030aec5fc829a81ff36c401c40fb802a334207cc2c10679038e01180e281ef0bd4904409b8636060a03ac09b00ea386201cc0f7058e34e401c40f7807203dc320820f041200fc0ca82c10b3e02ec0f28349048607e207bc039032e0eba075d1c30225038e00f8e4e81c30f2407540df8892012c1f592f5012903563088f9081a738540098eb4818b0f0c1f34079803200542264039820e00e203ac09b003237a201fc2bb171900e6405803f092a020c01b803900ea104c92c84a70bee0bec2a8854501a6010203ac0d1007e00dc22d8249027606a40dc8c83018200540ba4039807e00e409e403f901600fc09d848480df039c7b4403f807200fc041889f00f204c201fc06f007e00dc03a803f006e04ec21b403f818a00fc119861101ce3812069c3310826496430d84a70b2618c42a2848f07fd00fe00f803e8083010409d85b6818b04ec1b7406f9016034201cc09d007100fe0608049002a4a3c0374039901600e424a8083007200dc073823708b6019c01180c11d32006403980230f7a00fc10881a8807304ec24280d1006e039c21c81d30092008c01c80c51d4d01d60738f168073006406080730f6e44d401c80e71f2a046c7cd403980720a6435c80fb00e9034604180d101ce3e1a068c0830c22054a041c0370d7e020c06480d10d7e0d5c95b8575254e2e4c23f40d18d7e0324041803714e62e4c27580d10a16034c2c040d1800e1afc0648083006e29cc5c98c93000e0aec35f8a7309d6034c2c0844f012a034410d40d3800e0aec35f8a7309ca13ac265851f08fe0f841a5844f04360252068c69305ea03c2064c2c1067d03163088ea281770b7c10d8d048107001c15d82c10d7e29cc2728457010602ea032c065013902ee16f8215032209ec1c685710a3e1602041c34b05ea1cfa034c00300d2099c00c80e7056d01a6083806880df04fc43384d924ee0432034c003052e03fc0348023055201a4001829701fe01bc113407781fa42a2037c0230f76100c07e825680d3000c0414057861a42b2001c03d0212000c12280370006015c00c80e71e11015e0838003006e015c05f822308b5015e073806700063d24011806900ae12fc5438495055600fa02bc0670006077c02b80fd01bd015e0d5803f826a3d42001c03d0212041c01e803f00ae034c1618037000601dc037801904ed)))) (q (q (ReplayFast.packedGroup 6 0x30c7b180010182324478b40bb9e82184479e400f801e000405d400f8176149400880cf0d7629cc2758a87182a003c9538575082a031c0ca857d172245c409682db03b60dfc3ad40c78c7a0c648c1821700ba070442b8121010e03b2062cf49004237ea05dc3c10173000c0e3802c80f34c0c03c80a8816b005423d40af8326065410e84bc81534c0c05481f9041a0e4a054c24103f1029e0108072814b080c04c80571705028e04c84cd043a308204cd16b04060b7c177809881431af407b81010435026630e8203097a06c2046c385089e07ca043c3270656064a03dc02300f5020e1078b3f173101e61a2834e80c31af4266405d97f20bf410d4057897a086c168404d94ce013202ac2030f1e06dc0e784550ede086c330404fa33a086c0c8819505a612f201fcc470059009e001801f00aa311c01f8e39201604241418026807f0154623820b003e065c0278413007d015611081090572000c016801d01190146141802e809f007c1e481091cee398c8bc8016807f0a0c725802f1ca9009601b8e22803b186403c8025014600fc027808300a2184c0118057050e0abc00e81c7018243947c880550092011c84688d31df501567c8855d23760184633405180f20094051803f01060074060802300b605ac30c805100f20094051803f009e020c02b86131df6011402a4057855e030494e81c91051013e012806500f200fc06080250146008c30d8619038e013c3098057010e41f4846908f0a1215740b3837106b9015e309804f004a071c03c803f0146008c30c8605081a429c85b90b50aba14247af8167008e234c772404f8c261864012802f009e01568468c471f21013e03c8025014600fc060801d004603a201fc0250c3601540438025009e181402a803f006e184c7de840d1f9501560278051004a093c051803700f2186402a80570132017456080a68133186401280370132015202bc0570133184c7f040578186029c0de8fe301423aea02ac0250006013c12780a3006e01e430c802d1f623ecc62386a10a120b9c7d1855b240d013e0518025006e000c03c861b0c32013c02a8173038e015c15181c70186008c024809901563faa04cc6130aba0cdc2468fe080af3f0c7e08fbd016a3ee202ac03700aa021c0e540558006021c7d1404f804a028c01b80790c3218140278055013202943098056814b181420640998006029202ac0790146015430c8025009e00dc0018605013202962068fa48133186402780370c0a180c04c80a50546142401b8b7f008e21e488286132456158475d40a5838e039204cc1c7006e02642068fcc813300dc04c855d03fa3f1a04cc509004600dc26491ff10f24414915840707ce10ec3d3823d014a3f1a02ac619004a00dc0018054809f00dc001804f00ab3f843098fb0809f030c01180370006180c053804f0132010c02a882b0f7a05fc01640a785ce142406180230c0a3094914880510060a8489b9121114e323426491410df21bec26c83330e3a1b343a2816f0dce3fa2051c0830c36184c08e40a1840a162c0174083804a0196001817280a7414c3098ff0804b18740a180250c2605ca012c025020e18740738f38804b01e430d861d00a6030c012850b0286019461a90450136415c05081d703b2215c04140a18092064c0c882a1040249ec199808383e6020a04dc04901860282032c61d0c32028c03c8053004a18740a18c350076026c032861101ce142428580c31e820b3400283c7014e13646469137074e02bc7a240a787d6032c21d87a71e8901960738f32804b187403280250137010c0fd849e804b187404d807900a6186401280e71bf1009603280a7002a004c238818d0049029e01080c300e6028e0738f428137187430d80e71e6d020e308905480a7187404181430c22202c00880531e81020e0738f3480f3187403c80e71e7501e6041800300f20f5c01640838c26020c3018605215a00bc0fe90828107186403c805104fe093c01b82e70c26437c7eb8ef3017e143c8418c471f0501e6001861900f24374309903280f300dc001861b00f2020c051817281070b9c01b86030106071c30990df21863f5c8688023055e02fc5a180471de6303c7c188d32105020e1738283006e000c80e802d0106409c0af8023206a303c80180550502011c4698ec880f3029c04d861b015201e40e240a98c060a54053c0030955028e00e81d48107000c1ba40418006407c0e390cc807b445489b8040805f00bc067803d04aa009a01ec087021200dc04382b902ca021c1268027006e0ba414b803d003e2f1a01ec03d004e071c30990a702ea42da01ec027010e0ae40c7402f819e028c0138087005e04ec309833114ee186c21d8ea3008a081404181070079020e0e38f92807b3e347bc81f5225d00be309802f014e007c0dd803d1d4602e47c6403d814e007c0178613000600dc118803d0376007c05c8045006e071c7ee90e3049a030494790d510ce020a01ec003006e08c401b8ef71d760304126803d0341029e309813b1c0900be3098615000600dc118861b015202340dd801f0c360f2433286130c2a00dc1f6820b18da101c280803d017600bc0538fde805f081406087bb1ba2498c3fe87cf005e062a05dc6130c2a3be4359835a8153186c05440a3804e184c04382b902763e0a013c003010e0ae404d9011005a) (ReplayFast.packedGroup 6 0xae229815d08ed00a600080071016002a008c3ed002a0064014400f800200d40154005800e002c00a800103a20cec11792370c5e4a4468991cd241618841508201000a01740d68225150e01540078029002200ae083806680533d9c7b08f5d1eca02cc0838f5a802300447a88f571e9a3d5405981071e9500460f6927b10320cdc89b8f9f04ea3e642848c8d020e13643d88f80801f3d6474e8f4900663dd2003c0010d86010c003800f03a248dc3178b851a262fec0a5810305b5003e021800f0d8600540008011260619040418b47005500461678043001e1b0c0038029002a0004010803501be019c02b80110a0218447c681a31ef23d7c5f18031017e3c4a008c001002201345fc805d05fa064404a8047039a2cec07591df01de182409184d680af00540008043001e1b0c06f802907da1844686404d81ea03cc0a88087008e03aa021c00100520fb436180150032037c24c801500520fb400c804302b208e43088f93016602247c8404380520fb400a801900860004361803507da037c30882cb1f2638147c18f791d4634342ae802101860cba025ce9f1c023ddc1e58f7e8087000401a802907da1b0c00a81d1246e18bc0a5920b042e013410d80190086037c361861105963e4c7c18f7901363d3a021c00103a21ddc179829e8057083c32091de8053037400ec001002a2d143c78b2900021e3c0e78b45081e10449958623003a35245e2821b08d6115427b837307c100760368000802b00ac02f812900b2348c02f800b01aa00540008203015d005602f801d0002012c00581cf0052187411782a104b2010c3088e051e263e0c00a80070afa3d7c01a80e1015202fc03380568087017c00580010c3a08bc16785090002017c00580290c3a08bc01086111e26030405a8043013207ec6d3876700cd017e0008203009d0166000804b039e091c10d81950002012c12384bd048200a4015801d0c3a08bc15082c105a6002c01a80e100ce01643088f6d1c0a3c4c7af80bf00ad016630881a280af0084532861104263d3a02ac22b02c9012e0008b830131011e8c2821b00ae0642014c029000100ae00081b708aa028a00ec00f003a00ac7c1401d8c76000402a800f0002006403091ad00160fbc00c8001008e0074117804b079a0262025d1ad00160004640807901aa000401a86111c0a3a8c1e78f4e808f00647b6802ba35a0162014d1850149006631e8bc9003200a400c800100560a840c981cf0e1601ac094402b80323dac0008f6d00563d646cd805880570004061804704b620a40949137009e032c62b802a808f3db400082e3008e073c308870b0016025c02780cb070a02340158c6b09e6113c37f83a101e1011e1718001241606440d6821704a20be40944029800a04a200cc4a50031001600086af0ed601a400281d1246e052c1e382f9009a06ba00cc01903de000431e804f0d5e1dac1e3802b00960214058855b070a02347bb80291e99006631e800100320354005804f0d5e1dac1e3802b00960214058855b070a02347bf8f55005308041b340198052000402380190015011e30880010a12017c26c80351d4601c420387d507ce3de421d804724da4ab4004924e80e30004284805f09b21b0c038824f1ef101c62849247109e44d487a8c510595017e01a83eb089218447518f79008e1ec2014cf8d00b2000400cc04f06a20232009cf3d012602ec00980191e69004e1dd8f3b00263d140838f39013630d4799401381760eec35780290026097c31e80cb070a0f8c22784ae8053007409540139e6e3cf405d8013020e3ce41dd808b003a189420581711d2e475c12e8df9005236c479a401387763cec06180c100263cd202cc611001500ce19b804524f500a61dd8f3b18823ccc0148f4501360eb2014c0cf23ae0eec79d80290ab615bc2b284290066218c1f49135026d00a679e86110c26002c016802b0009006640583ac802709a4783400d950e002a003c00700ee0eea003c0070001002e06680c9001a000c7a080c71f0e0ae47b8800b0012001c7b180bf1e2e461401880a51f29001e008805f0f36001c17b80eb01da048439f400d9f1e0f6c01a80191f0e03347538047001a0f6c0018f41265648dc3178b8503a208bc1318f7117f618847ca8f9b016614247ce87b101420362006c3db1d4e382400980cd008e00647c380031e8200a47b180591ee20084204828900e600342808f9b0f9a024202cc0031e8200647c380cd0f1e2d1431181cf039a01c46a48011178a016425e8f5301363e7405680af04361dc431e8c070cba015459d407180063d04036cb4508221e3c0e7840f00ae05a40a882fd07c214a407a40299c12000c7a0879b00323e1c17b8089073e3e6c16080a711ce188c7b84019819a0ae47b880291ec61afc1ed80030ffe3d0478b806d1d4e011c00c80071c120a242808124800f001c3cd862f03a24c1c038839680db0f6c007809c80530a0c15c8f71001e00a401180211e823824000923703a22e14008809d00da052c16d4029819a003c0698f9d01a200a47a980d71d4e02741ed40d78036004c0168e090006128c0e88f40805300a4753801b002600b47048003041e18bc7a040d38092011c7a980291d4d03460078f9d07b630d41368f52819b3df4066824f1f39033639e80c900063d0422480a301bd03260e1802c818f)) (q (ReplayFast.packedGroup 5 0x436474682ad1f31001e0078013004a0064005800d0046000c00f8009000d00a600580250026003400780190046000c00f8009102e4484003d1b30212001a00dc00d000a09240058025001206740cd817d0302209a009c01b001a001400980230972000a00dc019001a00740078025000a002c0678013006e0c2c02a861304ea0cdc09381ff009200a2009c01300360034011800300fe003400286130046000c30f801f00560de4737401b8026033c002800b0c26006c022802880370014309801b00530a740878ea28037006c014402b816e0012009c0cf001a001400c80130056008c00f80030c2604246f5402b804a002c002802b0092030c016833700c6061c0ff402d804a002c0068005001e030c0098049006e055430a81a11e0603f477f402b800a0094005800f001a004c02482af005600b419b80371d8500b6012800b000a030c0c481fe80570064012800d000a0abc011801f0006042401b8ddc802700940058005001a012401582af003600dc009401b80160094002800d0036030c0ff828503022cca009c0250016001400c800d0186004c30980230006042470d402b800a002c0128019001a003c06180490026184c10280630052008c00181091d1100a60058025001a001400d820501860c82012c00d005e002a00cc00b00a20032005cc41001605da008c187031249ea001c0030016027c02940038006002c0a340038006007400880250032081401781c7006e0a3c01490c91f9e0abc0314029803a00640178037051e184c020802d005d006600c824a80230064008824b0051004600e8011005200dc001802f051e00ac01680bd1ed500b619b8049007a0612015c0110052071c05e8f748053002c05e802c8023002c04f8010804b002c0d38ec4800700340378003021e3db2001c0030c260db200cc0190c26311c7b64021803a02fc01c401d81ce108c002c00100ca001200cc019000600fa00ccc35013e001200ac1051e85004e040802e802300ec029400f8016027c07380b90009003600080048017000400180048003039c0004007800600947488e39017e0b9c09c400581ce004a000c001000e002c00e800d000a003c4058f58801f00740068005002a00647ba801103ce003a008c011001b001c0064011803a00040028c351e91003e00280011e923dac04d81071ed1001600780070016000400280150c42022c356807d009e0bfc0478ab11789003e0008c35000200d40008015000e002c00283ed0032003c01480110042016c3e2402187da01f40258055005600840ab80c50136380a015c02b1f163d3403a826c805700ac3d9807322863e5c7cf80db1ea9) (q (ReplayFast.packedGroup 3 0x3c009800321c9001630980048007000c00583370049000e00180068003000c1248001004a0014055800c8007004c0068025006e000c0104007804a09240058005000200440ff4003800a000412480250032007400680550155000600680190046000c0848005004a00340008013000e0b9c0118003002e007c00a824d1ce9001e00680250016001400d8613003e00a4003882321f2067c11680090292009c01580bd1bd500ae0098005001600940068019004e00a400d8007104643e40cf822d001205240118003002e007c114807a804f003400c80230212000a004c005004a004c006800f0046000c00b801f004e) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35135 : (runProg 6 (evenMask 217) (s35135,get4 s35135 0) p35135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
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
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h7 h50 h66 h67 h75 h77 h98 h116 h118
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s35135 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,Z7503,(R u1 Z3 1)⟩,⟨Z1095,Z4534,Z1095,Z1095⟩,⟨(R (R Z1814 u67 67) u97 97),Z5767,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),(R Z6740 u7 7),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3706,Z7666,(R Z298 u66 66)⟩,⟨Z1250,Z4773,Z1250,Z1250⟩,⟨Z2020,Z6045,Z2020,Z2020⟩,⟨Z2827,Z6868,Z2827,Z2827⟩⟩,⟨⟨Z591,Z3994,Z591,Z591⟩,⟨(R u75 Z1405 75),Z5171,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2189,Z6349,Z2189,Z2189⟩,⟨Z3031,Z7034,Z3031,Z3031⟩⟩,⟨⟨(R u50 Z898 50),Z4262,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1559 96),Z5529,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6525,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3235,(R Z7151 u7 7),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,Z7536,(R u1 Z92 1)⟩,⟨(R u118 Z1141 118),Z4602,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1873,Z5815,Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z6762,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z377 u7 7),Z3764,Z7702,(R Z377 u7 7)⟩,⟨Z1307,Z4906,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z6087,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2866 u54 54),(R Z6894 u7 7),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u77 Z658 77),Z4058,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1445 96),Z5239,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z6395,Z2229,Z2229⟩,⟨Z3066,(R Z7084 u7 7),Z3066,Z3066⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4326,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1601 96),Z5580,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2389 112),Z6604,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7202,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3616,Z7564,(R Z193 u66 66)⟩,⟨Z1187,Z4666,Z1187,Z1187⟩,⟨(R Z1948 u54 54),Z5852,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6811,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3856,Z7773,(R u1 Z415 1)⟩,⟨Z1338,Z4933,Z1338,Z1338⟩,⟨Z2084,(R Z6127 u7 7),Z2084,Z2084⟩,⟨Z2942,Z6915,Z2942,Z2942⟩⟩,⟨⟨(R u77 Z705 77),Z4122,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨Z1499,Z5368,Z1499,Z1499⟩,⟨(R u48 Z2260 48),(R Z6428 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,(R Z7104 u7 7),Z3109,Z3109⟩⟩,⟨⟨Z999,Z4402,Z999,Z999⟩,⟨(R u32 Z1642 32),Z5660,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R Z6662 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3331,Z7236,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z261,Z3665,Z7628,Z261⟩,⟨(R u32 Z1212 32),Z4730,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1988,Z5973,Z1988,Z1988⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6837,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3876,(R Z7838 u116 116),(R (R Z509 u66 66) u73 73)⟩,⟨Z1359,Z5063,Z1359,Z1359⟩,⟨Z2159,(R Z6160 u7 7),Z2159,Z2159⟩,⟨Z2991,Z6984,Z2991,Z2991⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4194,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1521 32),Z5412,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2319 u13 13),(R Z6471 u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3158,(R Z7124 u7 7),Z3158,Z3158⟩⟩,⟨⟨(R Z1039 u116 116),Z4466,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u96 Z1658 96),Z5716,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2469 48),Z6718,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3436,(R Z7281 u116 116),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3509,Z7510,(R u1 Z9 1)⟩,⟨Z1122,Z4550,Z1122,Z1122⟩,⟨Z1828,Z5778,Z1828,Z1828⟩,⟨(R u113 Z2515 113),(R Z6745 u7 7),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z330,Z3719,Z7672,Z330⟩,⟨(R (R Z1276 u17 17) u57 57),Z4782,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2024,Z6054,Z2024,Z2024⟩,⟨Z2833,(R Z6873 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u75 Z599 75),Z4010,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1414 32),Z5192,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,Z6358,Z2203,Z2203⟩,⟨Z3041,(R Z7041 u7 7),Z3041,Z3041⟩⟩,⟨⟨(R u50 Z903 50),Z4278,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u32 Z1573 32),Z5547,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z6570,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3250,(R Z7156 u7 7),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z159,Z3560,(R Z7540 u116 116),Z159⟩,⟨Z1152,Z4618,Z1152,Z1152⟩,⟨(R (R Z1897 u33 33) u53 53),Z5826,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u50 Z2640 50),Z6795,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z383,Z3824,Z7708,Z383⟩,⟨Z1312,Z4912,Z1312,Z1312⟩,⟨(R u48 Z2050 48),(R Z6101 u7 7),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2882 118),(R Z6899 u7 7),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4074,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1452 96),Z5309,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2233 75),Z6400,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3077,(R (R Z7089 u7 7) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z969,Z4342,Z969,Z969⟩,⟨(R u96 Z1605 96),Z5585,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2403 48),Z6624,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7208,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3620,Z7579,(R u1 Z213 1)⟩,⟨Z1193,Z4682,Z1193,Z1193⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5864,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u113 Z2724 113),Z6816,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z471,Z3862,Z7781,Z471⟩,⟨Z1343,Z4942,Z1343,Z1343⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6138 u7 7),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2959,Z6952,Z2959,Z2959⟩⟩,⟨⟨(R (R (R Z746 u7 7) u11 11) u13 13),Z4138,(R (R (R Z746 u7 7) u11 11) u13 13),(R (R (R Z746 u7 7) u11 11) u13 13)⟩,⟨Z1503,Z5379,Z1503,Z1503⟩,⟨(R u112 Z2274 112),Z6440,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7109 u7 7),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1014,Z4418,Z1014,Z1014⟩,⟨(R u96 Z1646 96),Z5679,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R Z6668 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,Z7241,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z267,Z3671,Z7635,Z267⟩,⟨(R u32 Z1219 32),Z4736,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2004,Z6002,Z2004,Z2004⟩,⟨Z2796,(R Z6850 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u75 Z548 75),Z3880,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R Z1383 u11 11),Z5070,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2166,Z6177,Z2166,Z2166⟩,⟨(R Z2997 u114 114),Z6990,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4214,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1531 32),Z5453,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u77 Z2334 77),Z6488,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R Z3184 u54 54),(R Z7137 u7 7),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1044,Z4486,Z1044,Z1044⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5730,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),Z6724,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,Z7291,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3517,Z7515,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u118 Z1130 118),Z4566,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u98 Z1846 98),Z5782,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6751,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z341,Z3737,Z7684,Z341⟩,⟨Z1281,Z4848,Z1281,Z1281⟩,⟨Z2028,Z6065,Z2028,Z2028⟩,⟨Z2837,Z6883,Z2837,Z2837⟩⟩,⟨⟨Z607,Z4026,Z607,Z607⟩,⟨(R u32 Z1424 32),Z5198,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z6374,Z2217,Z2217⟩,⟨Z3046,(R Z7046 u7 7),Z3046,Z3046⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4294,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1577 32),Z5563,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),(R Z6580 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3256,(R (R Z7161 u7 7) u116 116),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z184,Z3572,Z7549,Z184⟩,⟨(R Z1172 u7 7),Z4634,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1911,Z5831,Z1911,Z1911⟩,⟨(R u50 Z2644 50),(R Z6800 u116 116),(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z391,Z3829,(R Z7719 u116 116),Z391⟩,⟨Z1316,Z4920,Z1316,Z1316⟩,⟨(R u112 Z2065 112),(R Z6114 u7 7),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),Z6905,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4090,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1463,Z5328,Z1463,Z1463⟩,⟨Z2242,Z6408,Z2242,Z2242⟩,⟨Z3088,(R Z7094 u7 7),Z3088,Z3088⟩⟩,⟨⟨(R Z986 u67 67),Z4366,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R u32 Z1627 32),Z5624,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2407 48),Z6640,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,Z7213,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3649,Z7586,(R u65 Z227 65)⟩,⟨Z1198,Z4698,Z1198,Z1198⟩,⟨(R u98 Z1963 98),Z5868,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u118 Z2770 118),(R Z6823 u116 116),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z479,Z3868,(R Z7797 u116 116),Z479⟩,⟨Z1350,Z5035,Z1350,Z1350⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6146 u7 7) u116 116),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2965,Z6968,Z2965,Z2965⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4162,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u77 Z1508 77),Z5394,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2281 112),Z6452,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3141,(R Z7114 u7 7),Z3141,Z3141⟩⟩,⟨⟨Z1018,Z4434,Z1018,Z1018⟩,⟨(R u96 Z1650 96),Z5700,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),Z6700,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3393,Z7262,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z283,Z3680,Z7640,Z283⟩,⟨(R u96 Z1235 96),Z4746,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z6018,Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),Z6859,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3884,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u75 Z1396 75),Z5087,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2172,Z6206,Z2172,Z2172⟩,⟨Z3006,Z7013,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4230,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1535 32),Z5508,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2338,Z6504,Z2338,Z2338⟩,⟨(R u118 Z3193 118),(R Z7142 u7 7),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4502,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1783,Z5746,Z1783,Z1783⟩,⟨(R u112 Z2478 112),Z6729,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3462,Z7492,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3524,Z7520,(R u1 Z40 1)⟩,⟨(R u118 Z1137 118),Z4582,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 Z1857 98),Z5787,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2612 113),Z6757,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3760,Z7697,(R Z349 u67 67)⟩,⟨(R Z1301 u73 73),Z4900,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u48 Z2035 48),Z6074,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2861 u54 54),(R Z6889 u7 7),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R u77 Z648 77),Z4042,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1431 32),Z5206,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2225 75),Z6389,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3050,(R Z7051 u7 7),Z3050,Z3050⟩⟩,⟨⟨Z941,Z4310,Z941,Z941⟩,⟨(R u32 Z1581 32),Z5570,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z6592,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3262,(R Z7169 u7 7),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3596,(R Z7555 u116 116),(R (R Z188 u66 66) u67 67)⟩,⟨Z1181,Z4650,Z1181,Z1181⟩,⟨(R Z1923 u97 97),Z5836,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2648,Z6805,Z2648,Z2648⟩⟩,⟨⟨Z403,Z3852,Z7727,Z403⟩,⟨Z1333,Z4924,Z1333,Z1333⟩,⟨(R u112 Z2073 112),(R Z6121 u7 7),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2934 113),Z6910,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z695 u13 13),Z4106,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R Z1489 u13 13),Z5338,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2249 48),Z6420,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3103 u116 116),(R Z7099 u7 7),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z991,Z4382,Z991,Z991⟩,⟨(R u32 Z1634 32),Z5649,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2411 48),Z6648,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3325,Z7230,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3656,Z7616,(R u77 (R u65 Z237 65) 77)⟩,⟨(R u32 Z1203 32),Z4714,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z5930 u116 116),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2780 118),Z6832,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z501,Z3872,Z7814,Z501⟩,⟨Z1355,Z5056,Z1355,Z1355⟩,⟨Z2136,(R Z6155 u7 7),Z2136,Z2136⟩,⟨Z2982,Z6975,Z2982,Z2982⟩⟩,⟨⟨(R u77 Z766 77),Z4178,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u77 Z1512 77),Z5407,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2292,Z6464,Z2292,Z2292⟩,⟨Z3153,(R Z7119 u7 7),Z3153,Z3153⟩⟩,⟨⟨Z1029,Z4450,Z1029,Z1029⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2460 48),Z6712,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3399,Z7275,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z293,Z3699,Z7657,Z293⟩,⟨(R u96 Z1242 96),Z4768,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,(R Z6029 u7 7),Z2016,Z2016⟩,⟨Z2820,(R Z6863 u116 116),Z2820,Z2820⟩⟩,⟨⟨(R Z586 u11 11),Z3978,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1401,Z5147,Z1401,Z1401⟩,⟨(R u98 Z2179 98),Z6222,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7024 u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4246,Z883,Z883⟩,⟨(R u96 Z1549 96),Z5520,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2342,(R Z6512 u116 116),Z2342,Z2342⟩,⟨Z3222,(R (R Z7146 u7 7) u116 116),Z3222,Z3222⟩⟩,⟨⟨Z1090,Z4518,Z1090,Z1090⟩,⟨(R (R Z1791 u33 33) u51 51),Z5750,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6735 u7 7),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3467,Z7498,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,Z7505,(R u1 Z4 1)⟩,⟨Z1100,Z4538,Z1100,Z1100⟩,⟨(R (R Z1815 u67 67) u97 97),Z5774,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),(R Z6741 u7 7),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3708,(R Z7667 u116 116),(R Z299 u66 66)⟩,⟨Z1254,Z4777,Z1254,Z1254⟩,⟨Z2021,Z6046,Z2021,Z2021⟩,⟨Z2829,(R Z6870 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u75 Z593 75),Z3998,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u75 Z1406 75),Z5176,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2191,Z6352,Z2191,Z2191⟩,⟨Z3032,Z7035,Z3032,Z3032⟩⟩,⟨⟨(R u50 Z899 50),Z4266,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1560 96),Z5530,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6528,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3236,(R (R Z7152 u7 7) u116 116),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,Z7537,(R u1 Z104 1)⟩,⟨Z1142,Z4606,Z1142,Z1142⟩,⟨Z1886,Z5816,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6763,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z378 u7 7),Z3778,Z7703,(R Z378 u7 7)⟩,⟨Z1309,Z4907,Z1309,Z1309⟩,⟨(R u48 Z2045 48),Z6092,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2869 118),(R (R Z6895 u7 7) u116 116),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u77 Z659 77),Z4062,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1446 96),Z5241,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2230 75),Z6396,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3073,(R Z7086 u7 7),Z3073,Z3073⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4330,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1602 96),Z5581,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2390 112),(R Z6608 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7203,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z194,Z3617,Z7565,Z194⟩,⟨Z1189,Z4670,Z1189,Z1189⟩,⟨(R (R Z1950 u34 34) u54 54),Z5857,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2718 113),(R Z6812 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3859,(R Z7776 u116 116),(R u1 Z426 1)⟩,⟨Z1340,Z4934,Z1340,Z1340⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6128 u7 7),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2946,Z6916,Z2946,Z2946⟩⟩,⟨⟨(R u77 Z706 77),Z4126,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u77 Z1500 77),Z5371,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2261 48),Z6434,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R Z7105 u7 7),Z3115,Z3115⟩⟩,⟨⟨Z1001,Z4406,Z1001,Z1001⟩,⟨(R u96 Z1643 96),Z5661,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R Z6664 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3333,Z7237,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z262,Z3666,Z7630,Z262⟩,⟨(R u32 Z1215 32),Z4733,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1989,Z5977,Z1989,Z1989⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6838,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3877,(R Z7839 u116 116),(R (R Z510 u66 66) u73 73)⟩,⟨Z1360,Z5065,Z1360,Z1360⟩,⟨(R Z2162 u34 34),(R Z6162 u7 7),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2993 u114 114),Z6985,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4198,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1522 32),Z5414,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,(R Z6472 u116 116),Z2327,Z2327⟩,⟨(R Z3179 u54 54),(R Z7125 u7 7),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z1040 u116 116),Z4474,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u98 Z1749 98),Z5724,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u48 Z2471 48),Z6719,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3437,(R Z7282 u116 116),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3510,Z7511,(R u1 Z12 1)⟩,⟨(R u118 Z1125 118),Z4554,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1843,Z5779,Z1843,Z1843⟩,⟨(R u113 Z2517 113),(R Z6746 u7 7),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z334,Z3721,(R Z7674 u116 116),Z334⟩,⟨(R (R Z1278 u17 17) u57 57),Z4798,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2025,Z6056,Z2025,Z2025⟩,⟨Z2834,Z6878,Z2834,Z2834⟩⟩,⟨⟨(R u75 Z600 75),Z4014,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1418 32),Z5193,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2211 u11 11),Z6365,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3043,(R Z7042 u7 7),Z3043,Z3043⟩⟩,⟨⟨(R Z904 u17 17),Z4282,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1574 32),Z5550,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z6572,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3251,(R Z7157 u7 7),Z3251,Z3251⟩⟩⟩,⟨⟨⟨Z160,Z3561,Z7543,Z160⟩,⟨Z1159,Z4622,Z1159,Z1159⟩,⟨Z1899,Z5827,Z1899,Z1899⟩,⟨(R u50 Z2641 50),Z6797,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z385,Z3826,Z7710,Z385⟩,⟨Z1313,Z4913,Z1313,Z1313⟩,⟨(R u112 Z2058 112),(R Z6102 u7 7),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2891 u116 116),(R Z6900 u7 7),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4078,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1456 96),Z5312,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2234 75),Z6402,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3078,(R Z7091 u7 7),Z3078,Z3078⟩⟩,⟨⟨Z971,Z4346,Z971,Z971⟩,⟨(R u96 Z1606 96),Z5586,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z6628,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7209 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3644,Z7581,(R u65 Z221 65)⟩,⟨Z1195,Z4686,Z1195,Z1195⟩,⟨(R u98 Z1957 98),Z5865,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2725 113),Z6817,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z472,Z3863,(R Z7783 u116 116),Z472⟩,⟨Z1347,Z4951,Z1347,Z1347⟩,⟨Z2110,(R Z6140 u7 7),Z2110,Z2110⟩,⟨(R u50 Z2961 50),Z6957,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4150,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u77 Z1504 77),Z5381,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2275 112),Z6444,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3134,(R Z7110 u7 7),Z3134,Z3134⟩⟩,⟨⟨Z1015,Z4422,Z1015,Z1015⟩,⟨(R u96 Z1647 96),Z5683,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),(R Z6672 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3341,(R Z7242 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z275,Z3672,Z7636,Z275⟩,⟨(R u32 Z1221 32),Z4737,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2006,(R Z6005 u116 116),Z2006,Z2006⟩,⟨Z2797,Z6853,Z2797,Z2797⟩⟩,⟨⟨(R u75 Z557 75),Z3881,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1388,Z5072,Z1388,Z1388⟩,⟨(R u98 Z2167 98),Z6182,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z2998 u114 114),(R Z7003 u116 116),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4218,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1532 32),Z5484,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2335,Z6492,Z2335,Z2335⟩,⟨(R u118 Z3189 118),(R Z7138 u7 7),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4490,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5731,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),(R Z6725 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,Z7292,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3519,(R Z7516 u116 116),(R u1 Z36 1)⟩,⟨(R u118 Z1131 118),Z4570,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u98 Z1848 98),Z5784,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6753,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z342,Z3756,Z7685,Z342⟩,⟨Z1284,Z4867,Z1284,Z1284⟩,⟨Z2029,Z6066,Z2029,Z2029⟩,⟨Z2838,(R Z6884 u7 7),Z2838,Z2838⟩⟩,⟨⟨Z617,Z4030,Z617,Z617⟩,⟨(R u32 Z1425 32),Z5200,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z6376,Z2218,Z2218⟩,⟨Z3047,(R (R Z7047 u7 7) u116 116),Z3047,Z3047⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4298,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1578 32),Z5564,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6586,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3258,(R (R Z7162 u7 7) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z185,Z3589,Z7550,Z185⟩,⟨Z1175,Z4638,Z1175,Z1175⟩,⟨(R Z1918 u97 97),Z5832,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2645,Z6802,Z2645,Z2645⟩⟩,⟨⟨Z398,Z3830,(R Z7720 u116 116),Z398⟩,⟨Z1317,Z4921,Z1317,Z1317⟩,⟨(R u112 Z2067 112),(R Z6115 u7 7),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2928 113),Z6906,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,Z4094,Z671,Z671⟩,⟨Z1466,Z5332,Z1466,Z1466⟩,⟨(R u48 Z2243 48),Z6414,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3094,(R Z7095 u7 7),Z3094,Z3094⟩⟩,⟨⟨(R Z988 u67 67),Z4370,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u32 Z1628 32),Z5628,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2408 48),Z6642,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3321,Z7214,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z3651,(R Z7599 u116 116),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1199,Z4702,Z1199,Z1199⟩,⟨(R u118 Z1966 118),Z5870,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),Z6826,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z483,Z3869,Z7801,Z483⟩,⟨Z1351,Z5041,Z1351,Z1351⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6148 u7 7) u116 116),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u50 Z2966 50),Z6971,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4166,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u77 Z1509 77),Z5396,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2285 112),Z6458,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3146,(R Z7115 u7 7),Z3146,Z3146⟩⟩,⟨⟨Z1021,Z4438,Z1021,Z1021⟩,⟨(R u96 Z1651 96),Z5701,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2457 48),Z6703,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3394,(R Z7266 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z287,Z3682,Z7641,Z287⟩,⟨(R u96 Z1236 96),Z4749,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2013,Z6020,Z2013,Z2013⟩,⟨Z2816,Z6860,Z2816,Z2816⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3885,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1397,Z5107,Z1397,Z1397⟩,⟨(R u98 Z2176 98),Z6208,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3009,(R Z7016 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4234,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1546 96),Z5514,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2339 77),Z6506,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u118 Z3201 118),(R Z7143 u7 7),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z1070,Z4506,Z1070,Z1070⟩,⟨(R (R Z1786 u33 33) u51 51),Z5747,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6730,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3463,Z7494,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3525,Z7521,(R u1 Z41 1)⟩,⟨Z1138,Z4586,Z1138,Z1138⟩,⟨(R u98 Z1859 98),Z5788,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2613 113),(R Z6758 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3761,Z7698,(R Z351 u67 67)⟩,⟨(R Z1304 u73 73),Z4902,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u48 Z2038 48),Z6076,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2862 u54 54),(R Z6890 u7 7),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R u77 Z652 77),Z4046,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1432 32),Z5222,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,Z6390,Z2226,Z2226⟩,⟨Z3051,(R Z7052 u7 7),Z3051,Z3051⟩⟩,⟨⟨Z942,Z4314,Z942,Z942⟩,⟨(R u32 Z1582 32),Z5577,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),Z6596,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3264,(R Z7170 u7 7),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3613,(R Z7556 u116 116),(R (R Z189 u66 66) u67 67)⟩,⟨Z1184,Z4654,Z1184,Z1184⟩,⟨Z1924,Z5837,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6807,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z404,Z3853,Z7728,Z404⟩,⟨Z1335,Z4926,Z1335,Z1335⟩,⟨(R u112 Z2074 112),(R Z6122 u7 7),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2936 113),(R Z6911 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z697,Z4110,Z697,Z697⟩,⟨(R Z1490 u13 13),Z5339,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2254 48),Z6422,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3104 u116 116),(R Z7100 u7 7),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z992,Z4390,Z992,Z992⟩,⟨(R u32 Z1636 32),Z5651,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6652,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,Z7231,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3658,(R Z7619 u116 116),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u32 Z1206 32),Z4718,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u118 Z1970 118),Z5956,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6833 u116 116),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z504,Z3873,Z7815,Z504⟩,⟨Z1356,Z5057,Z1356,Z1356⟩,⟨Z2140,(R Z6156 u7 7),Z2140,Z2140⟩,⟨Z2984,(R Z6976 u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u75 Z768 75),Z4182,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1514,Z5408,Z1514,Z1514⟩,⟨Z2295,Z6466,Z2295,Z2295⟩,⟨Z3155,(R Z7120 u7 7),Z3155,Z3155⟩⟩,⟨⟨Z1036,Z4454,Z1036,Z1036⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z6713 u7 7),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3412,Z7276,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3701,Z7659,(R Z294 u66 66)⟩,⟨(R u96 Z1244 96),Z4769,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2017,(R Z6030 u7 7),Z2017,Z2017⟩,⟨Z2821,Z6865,Z2821,Z2821⟩⟩,⟨⟨(R Z587 u11 11),Z3982,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u75 Z1402 75),Z5156,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u98 Z2180 98),Z6224,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7025 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z894,Z4250,Z894,Z894⟩,⟨(R u96 Z1556 96),Z5522,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,Z6520,Z2348,Z2348⟩,⟨Z3232,(R Z7148 u7 7),Z3232,Z3232⟩⟩,⟨⟨Z1091,Z4522,Z1091,Z1091⟩,⟨Z1796,Z5751,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z6736 u7 7),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3488,Z7499,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R Z7506 u116 116),(R u1 Z5 1)⟩,⟨Z1101,Z4542,Z1101,Z1101⟩,⟨(R (R Z1817 u67 67) u97 97),Z5775,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2512 113),(R (R Z6742 u7 7) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3716,Z7670,Z328⟩,⟨Z1255,Z4778,Z1255,Z1255⟩,⟨Z2022,Z6048,Z2022,Z2022⟩,⟨Z2831,(R Z6871 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u75 Z594 75),Z4002,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨Z2200,Z6353,Z2200,Z2200⟩,⟨Z3035,(R Z7039 u7 7),Z3035,Z3035⟩⟩,⟨⟨(R u50 Z901 50),Z4270,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1561 96),Z5541,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z6532,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3248,(R Z7154 u7 7),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z141,Z3557,Z7538,Z141⟩,⟨Z1148,Z4610,Z1148,Z1148⟩,⟨(R (R Z1894 u33 33) u53 53),Z5823,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z2626 u116 116),Z6793,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z379,Z3820,Z7705,Z379⟩,⟨Z1310,Z4910,Z1310,Z1310⟩,⟨(R u48 Z2047 48),Z6096,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2870 118),(R Z6897 u7 7),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u77 Z660 77),Z4066,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1450 96),Z5254,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2231 75),Z6397,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3074,(R Z7087 u7 7),Z3074,Z3074⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4334,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1603 96),Z5583,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,Z6616,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7204,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3618,Z7569,(R u1 Z200 1)⟩,⟨Z1190,Z4674,Z1190,Z1190⟩,⟨(R u98 Z1951 98),Z5859,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2719 113),Z6814,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z459,Z3860,Z7779,Z459⟩,⟨Z1341,Z4935,Z1341,Z1341⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6134 u7 7),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u50 Z2957 50),Z6950,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z723,Z4130,Z723,Z723⟩,⟨Z1501,Z5372,Z1501,Z1501⟩,⟨(R u112 Z2269 112),Z6436,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z7106 u7 7),Z3121,Z3121⟩⟩,⟨⟨Z1005,Z4410,Z1005,Z1005⟩,⟨(R u96 Z1644 96),Z5662,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R Z6665 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3335,Z7239,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z263,Z3668,Z7631,Z263⟩,⟨(R u32 Z1216 32),Z4734,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2001 u7 7),Z5996,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2787,Z6848,Z2787,Z2787⟩⟩,⟨⟨(R u75 Z544 75),Z3878,(R Z7842 u116 116),(R u75 Z544 75)⟩,⟨Z1371,Z5067,Z1371,Z1371⟩,⟨(R u98 Z2164 98),(R Z6164 u7 7),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z2994 u114 114),(R Z6986 u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4202,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1523 32),Z5416,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2331 77),Z6480,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3181,(R Z7126 u7 7),Z3181,Z3181⟩⟩,⟨⟨(R Z1041 u116 116),Z4478,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5727,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2472 112),Z6720,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3451,Z7287,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3514,Z7513,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1126,Z4558,Z1126,Z1126⟩,⟨(R Z1844 u34 34),Z5780,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2519 113),(R Z6747 u7 7),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z335,Z3733,(R Z7676 u116 116),Z335⟩,⟨(R (R Z1279 u17 17) u57 57),Z4818,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2026,Z6058,Z2026,Z2026⟩,⟨Z2835,Z6880,Z2835,Z2835⟩⟩,⟨⟨(R u75 Z601 75),Z4018,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1419 32),Z5194,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2212 u11 11),Z6368,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3044,(R Z7044 u7 7),Z3044,Z3044⟩⟩,⟨⟨Z920,Z4286,Z920,Z920⟩,⟨(R u32 Z1575 32),Z5560,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z6574,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3252,(R (R Z7159 u7 7) u116 116),Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z161,Z3564,Z7544,Z161⟩,⟨Z1161,Z4626,Z1161,Z1161⟩,⟨Z1901,Z5828,Z1901,Z1901⟩,⟨(R u50 Z2642 50),Z6798,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z386,Z3827,(R Z7712 u116 116),Z386⟩,⟨Z1314,Z4915,Z1314,Z1314⟩,⟨(R u112 Z2061 112),(R Z6103 u7 7),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),Z6903,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4082,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1457 96),Z5313,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2235 75),Z6404,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3081,(R Z7092 u7 7),Z3081,Z3081⟩⟩,⟨⟨(R Z983 u67 67),Z4354,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R u96 Z1607 96),Z5597,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2405 48),(R Z6630 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3317,Z7211,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3645,(R Z7582 u116 116),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1196,Z4690,Z1196,Z1196⟩,⟨(R u118 Z1960 118),Z5866,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2726 113),Z6818,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z3864,(R Z7786 u116 116),Z475⟩,⟨Z1348,Z5001,Z1348,Z1348⟩,⟨Z2112,(R Z6142 u7 7),Z2112,Z2112⟩,⟨Z2962,Z6959,Z2962,Z2962⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z4154,(R (R Z749 u7 7) u11 11),(R (R Z749 u7 7) u11 11)⟩,⟨Z1505,Z5389,Z1505,Z1505⟩,⟨(R u112 Z2279 112),Z6448,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3135,(R Z7111 u7 7),Z3135,Z3135⟩⟩,⟨⟨Z1016,Z4426,Z1016,Z1016⟩,⟨(R u96 Z1648 96),Z5692,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),Z6692,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3351,Z7247,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z276,Z3675,(R Z7637 u116 116),Z276⟩,⟨(R u96 Z1229 96),Z4738,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2007,(R Z6008 u116 116),Z2007,Z2007⟩,⟨Z2807,Z6855,Z2807,Z2807⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3882,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u75 Z1389 75),Z5073,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R u98 Z2170 98),Z6200,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z2999,Z7006,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4222,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1533 32),Z5487,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u77 Z2336 77),Z6498,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3191,(R (R Z7139 u7 7) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4494,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1765,Z5743,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z6727,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3458,Z7489,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3521,Z7518,(R u1 Z37 1)⟩,⟨Z1133,Z4574,Z1133,Z1133⟩,⟨Z1851,Z5785,Z1851,Z1851⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6755,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z347 u67 67),Z3758,Z7686,(R Z347 u67 67)⟩,⟨Z1287,Z4882,Z1287,Z1287⟩,⟨Z2030,Z6070,Z2030,Z2030⟩,⟨Z2839,(R Z6887 u7 7),Z2839,Z2839⟩⟩,⟨⟨(R u77 Z646 77),Z4034,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u32 Z1426 32),Z5202,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2219 75),(R Z6380 u116 116),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3048,(R Z7049 u7 7),Z3048,Z3048⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4302,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u32 Z1579 32),Z5565,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),Z6588,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3260,(R Z7167 u7 7),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z186,Z3591,Z7551,Z186⟩,⟨Z1178,Z4642,Z1178,Z1178⟩,⟨(R Z1920 u97 97),Z5833,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2646,Z6803,Z2646,Z2646⟩⟩,⟨⟨Z400,Z3831,(R Z7721 u116 116),Z400⟩,⟨Z1327,Z4922,Z1327,Z1327⟩,⟨(R u112 Z2070 112),(R Z6118 u7 7),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2930 113),Z6908,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z693 u13 13),Z4098,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨Z1471,Z5335,Z1471,Z1471⟩,⟨(R u48 Z2247 48),Z6416,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3099 u116 116),(R Z7096 u7 7),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z989,Z4374,Z989,Z989⟩,⟨(R u32 Z1630 32),Z5631,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),Z6644,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3322,(R Z7221 u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3652,Z7602,(R u65 Z232 65)⟩,⟨Z1200,Z4706,Z1200,Z1200⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5871,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 Z2775 118),Z6828,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z497,Z3870,(R Z7804 u116 116),Z497⟩,⟨Z1353,Z5053,Z1353,Z1353⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6153 u7 7),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2973,Z6973,Z2973,Z2973⟩⟩,⟨⟨(R u77 Z764 77),Z4170,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1510,Z5402,Z1510,Z1510⟩,⟨(R u112 Z2286 112),Z6460,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3147,(R Z7116 u7 7),Z3147,Z3147⟩⟩,⟨⟨Z1023,Z4442,Z1023,Z1023⟩,⟨(R u96 Z1652 96),Z5703,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2458 48),Z6704,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3395,Z7268,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z288,Z3683,Z7642,Z288⟩,⟨(R u96 Z1238 96),Z4751,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z6024,Z2014,Z2014⟩,⟨Z2818,Z6861,Z2818,Z2818⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3886,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u75 Z1398 75),Z5114,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u98 Z2177 98),(R Z6210 u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3018,Z7020,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4238,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1547 96),Z5518,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2340 77),Z6508,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3207,(R Z7144 u7 7),Z3207,Z3207⟩⟩,⟨⟨Z1071,Z4510,Z1071,Z1071⟩,⟨(R (R Z1788 u33 33) u51 51),Z5748,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6731 u7 7),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3464,(R Z7495 u116 116),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3528,Z7532,(R u1 Z43 1)⟩,⟨(R u118 Z1139 118),Z4594,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1869 u116 116),Z5800,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2614 113),Z6760,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3762,(R Z7699 u116 116),(R Z352 u67 67)⟩,⟨(R Z1305 u73 73),Z4903,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u48 Z2039 48),(R Z6080 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2864 u54 54),(R Z6892 u7 7),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u77 Z653 77),Z4050,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1440 96),Z5236,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,Z6392,Z2227,Z2227⟩,⟨Z3052,(R Z7082 u7 7),Z3052,Z3052⟩⟩,⟨⟨Z944,Z4318,Z944,Z944⟩,⟨(R u96 Z1599 96),Z5578,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),Z6600,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7171 u7 7),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3614,Z7561,(R (R Z190 u66 66) u67 67)⟩,⟨Z1185,Z4658,Z1185,Z1185⟩,⟨Z1928,Z5849,Z1928,Z1928⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6809,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z405,Z3854,Z7730,Z405⟩,⟨Z1336,Z4927,Z1336,Z1336⟩,⟨(R u112 Z2076 112),(R Z6124 u7 7),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2937 113),Z6913,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u77 Z702 77),Z4114,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1497,Z5342,Z1497,Z1497⟩,⟨(R u48 Z2255 48),Z6424,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,(R (R Z7101 u7 7) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z993,Z4394,Z993,Z993⟩,⟨(R u32 Z1637 32),Z5652,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2429 112),(R Z6657 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3327,(R Z7232 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3660,(R Z7620 u116 116),(R u65 Z239 65)⟩,⟨(R u32 Z1209 32),Z4722,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1977,(R Z5958 u7 7),Z1977,Z1977⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6835,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3874,(R Z7821 u116 116),(R (R Z506 u66 66) u73 73)⟩,⟨Z1357,Z5058,Z1357,Z1357⟩,⟨Z2143,(R Z6158 u7 7),Z2143,Z2143⟩,⟨Z2985,Z6978,Z2985,Z2985⟩⟩,⟨⟨(R u75 Z769 75),Z4186,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1519,Z5410,Z1519,Z1519⟩,⟨Z2312,Z6468,Z2312,Z2312⟩,⟨Z3156,(R Z7121 u7 7),Z3156,Z3156⟩⟩,⟨⟨(R Z1037 u116 116),Z4458,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u96 Z1656 96),Z5712,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2464 48),Z6714,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3433,(R Z7279 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3703,(R Z7661 u116 116),(R Z295 u66 66)⟩,⟨(R u96 Z1245 96),Z4770,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2018,(R Z6032 u7 7),Z2018,Z2018⟩,⟨Z2822,Z6866,Z2822,Z2822⟩⟩,⟨⟨(R Z588 u11 11),Z3986,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u75 Z1403 75),Z5158,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u98 Z2182 98),Z6228,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3029,(R Z7026 u116 116),Z3029,Z3029⟩⟩,⟨⟨(R u50 Z896 50),Z4254,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1557 96),Z5524,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6522,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3233,(R Z7149 u7 7),Z3233,Z3233⟩⟩,⟨⟨Z1093,Z4526,Z1093,Z1093⟩,⟨Z1797,Z5764,Z1797,Z1797⟩,⟨(R u112 Z2484 112),(R Z6737 u7 7),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3495,Z7500,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,Z7509,(R u1 Z8 1)⟩,⟨(R Z1121 u54 54),Z4546,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1818,Z5777,Z1818,Z1818⟩,⟨(R u113 Z2514 113),(R Z6744 u7 7),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z329,Z3718,Z7671,Z329⟩,⟨Z1260,Z4779,Z1260,Z1260⟩,⟨Z2023,Z6052,Z2023,Z2023⟩,⟨Z2832,(R Z6872 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u75 Z595 75),Z4006,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1413,Z5191,Z1413,Z1413⟩,⟨Z2201,Z6357,Z2201,Z2201⟩,⟨Z3038,(R Z7040 u7 7),Z3038,Z3038⟩⟩,⟨⟨(R u50 Z902 50),Z4274,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1572,Z5543,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z6569,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3249,(R Z7155 u7 7),Z3249,Z3249⟩⟩⟩,⟨⟨⟨Z158,Z3559,Z7539,Z158⟩,⟨Z1149,Z4614,Z1149,Z1149⟩,⟨(R (R Z1896 u33 33) u53 53),Z5824,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 Z2639 50),Z6794,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z380,Z3823,(R Z7706 u116 116),Z380⟩,⟨Z1311,Z4911,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z6100,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2876,(R Z6898 u7 7),Z2876,Z2876⟩⟩,⟨⟨(R u77 Z664 77),Z4070,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u96 Z1451 96),Z5266,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,Z6398,Z2232,Z2232⟩,⟨Z3075,(R Z7088 u7 7),Z3075,Z3075⟩⟩,⟨⟨Z967,Z4338,Z967,Z967⟩,⟨(R u96 Z1604 96),Z5584,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z6620,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7206,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3619,(R Z7572 u116 116),(R u1 Z201 1)⟩,⟨Z1192,Z4678,Z1192,Z1192⟩,⟨(R u98 Z1955 98),Z5862,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2720 113),Z6815,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z460,Z3861,Z7780,Z460⟩,⟨Z1342,Z4937,Z1342,Z1342⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6136 u7 7),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2958,Z6951,Z2958,Z2958⟩⟩,⟨⟨(R (R (R Z745 u7 7) u11 11) u13 13),Z4134,(R (R (R Z745 u7 7) u11 11) u13 13),(R (R (R Z745 u7 7) u11 11) u13 13)⟩,⟨(R u77 Z1502 77),Z5374,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2273 112),Z6438,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7107 u7 7),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1010,Z4414,Z1010,Z1010⟩,⟨(R u96 Z1645 96),Z5671,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R Z6667 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3337,Z7240,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z266,Z3670,Z7634,Z266⟩,⟨(R u32 Z1218 32),Z4735,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2002 u7 7),Z6000,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2795,Z6849,Z2795,Z2795⟩⟩,⟨⟨(R u75 Z545 75),Z3879,Z7852,(R u75 Z545 75)⟩,⟨Z1375,Z5069,Z1375,Z1375⟩,⟨Z2165,(R Z6168 u7 7),Z2165,Z2165⟩,⟨(R Z2996 u114 114),Z6988,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4210,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1530 32),Z5417,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2333,Z6484,Z2333,Z2333⟩,⟨(R Z3182 u54 54),(R Z7127 u7 7),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1042,Z4482,Z1042,Z1042⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5728,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),Z6722,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3452,Z7290,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3515,Z7514,(R u65 Z29 65)⟩,⟨(R u118 Z1128 118),Z4562,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u98 Z1845 98),Z5781,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6750,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z336,Z3735,(R Z7677 u116 116),Z336⟩,⟨(R (R Z1280 u17 17) u57 57),Z4825,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2027,Z6060,Z2027,Z2027⟩,⟨Z2836,Z6882,Z2836,Z2836⟩⟩,⟨⟨Z606,Z4022,Z606,Z606⟩,⟨(R u32 Z1420 32),Z5197,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2214 u11 11),Z6372,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3045,(R Z7045 u7 7),Z3045,Z3045⟩⟩,⟨⟨(R Z931 u114 114),Z4290,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u32 Z1576 32),Z5562,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),(R Z6578 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3254,(R (R Z7160 u7 7) u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z165,Z3566,(R Z7546 u116 116),Z165⟩,⟨Z1163,Z4630,Z1163,Z1163⟩,⟨Z1905,Z5830,Z1905,Z1905⟩,⟨(R u50 Z2643 50),Z6799,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z389,Z3828,Z7715,Z389⟩,⟨Z1315,Z4916,Z1315,Z1315⟩,⟨(R u112 Z2064 112),(R Z6104 u7 7),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),Z6904,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4086,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1458 96),Z5322,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z6406,Z2236,Z2236⟩,⟨Z3082,(R Z7093 u7 7),Z3082,Z3082⟩⟩,⟨⟨(R Z985 u67 67),Z4358,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u96 Z1608 96),Z5616,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2406 48),(R Z6632 u116 116),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,Z7212,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3647,Z7585,(R u65 Z226 65)⟩,⟨Z1197,Z4694,Z1197,Z1197⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5867,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 Z2762 118),Z6820,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z478,Z3866,Z7791,Z478⟩,⟨Z1349,Z5020,Z1349,Z1349⟩,⟨(R Z2130 u97 97),(R Z6144 u7 7),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u50 Z2964 50),(R Z6965 u116 116),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z4158,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,⟨Z1507,Z5393,Z1507,Z1507⟩,⟨(R u112 Z2280 112),Z6450,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3138,(R (R Z7112 u7 7) u116 116),Z3138,Z3138⟩⟩,⟨⟨Z1017,Z4430,Z1017,Z1017⟩,⟨(R u96 Z1649 96),Z5698,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2453,Z6696,Z2453,Z2453⟩,⟨Z3352,Z7258,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z277,Z3677,Z7639,Z277⟩,⟨(R u96 Z1232 96),Z4740,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2009,Z6016,Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6857 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3883,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u75 Z1394 75),Z5078,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2171 98),Z6204,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3005,(R Z7010 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4226,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1534 32),Z5505,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2337 77),Z6502,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨(R u118 Z3192 118),(R Z7141 u7 7),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4498,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1770,Z5744,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6728,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,Z7490,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3522,Z7519,(R u1 Z38 1)⟩,⟨(R u118 Z1134 118),Z4578,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1853,Z5786,Z1853,Z1853⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u54 54),Z6756,(R (R u50 (R Z2548 u34 34) 50) u54 54),(R (R u50 (R Z2548 u34 34) 50) u54 54)⟩⟩,⟨⟨(R Z348 u67 67),Z3759,Z7687,(R Z348 u67 67)⟩,⟨Z1293,Z4893,Z1293,Z1293⟩,⟨(R u48 Z2032 48),Z6072,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,(R Z6888 u7 7),Z2840,Z2840⟩⟩,⟨⟨(R u77 Z647 77),Z4038,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1430 32),Z5203,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2224 75),Z6388,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3049,(R Z7050 u7 7),Z3049,Z3049⟩⟩,⟨⟨Z936,Z4306,Z936,Z936⟩,⟨(R u32 Z1580 32),Z5569,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),Z6590,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3261,(R Z7168 u7 7),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z187,Z3595,(R Z7553 u116 116),Z187⟩,⟨Z1180,Z4646,Z1180,Z1180⟩,⟨(R Z1922 u97 97),Z5834,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2647,Z6804,Z2647,Z2647⟩⟩,⟨⟨Z401,Z3832,(R Z7722 u116 116),Z401⟩,⟨Z1328,Z4923,Z1328,Z1328⟩,⟨(R u112 Z2071 112),(R Z6120 u7 7),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2933 113),Z6909,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z694 u13 13),Z4102,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1484,Z5337,Z1484,Z1484⟩,⟨(R u48 Z2248 48),Z6418,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R Z7098 u7 7),Z3101,Z3101⟩⟩,⟨⟨Z990,Z4378,Z990,Z990⟩,⟨(R u32 Z1631 32),Z5646,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2410 48),Z6646,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3323,Z7227,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3654,Z7604,(R u65 Z233 65)⟩,⟨Z1201,Z4710,Z1201,Z1201⟩,⟨(R u98 Z1968 98),Z5872,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 Z2776 118),Z6830,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z498,Z3871,(R Z7806 u116 116),Z498⟩,⟨Z1354,Z5055,Z1354,Z1354⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6154 u7 7),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2978,Z6974,Z2978,Z2978⟩⟩,⟨⟨(R u77 Z765 77),Z4174,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u77 Z1511 77),Z5404,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2287 112),Z6462,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3152,(R Z7117 u7 7),Z3152,Z3152⟩⟩,⟨⟨Z1027,Z4446,Z1027,Z1027⟩,⟨(R u96 Z1653 96),Z5704,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2459 48),Z6708,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3397,(R Z7272 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z289,Z3684,(R Z7654 u116 116),Z289⟩,⟨(R u96 Z1241 96),Z4767,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2015,Z6028,Z2015,Z2015⟩,⟨Z2819,Z6862,Z2819,Z2819⟩⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,⟨(R u75 Z1400 75),Z5137,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2178,(R Z6212 u116 116),Z2178,Z2178⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7023 u116 116),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4242,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1548 96),Z5519,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2341 77),(R Z6510 u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3211,(R Z7145 u7 7),Z3211,Z3211⟩⟩,⟨⟨Z1077,Z4514,Z1077,Z1077⟩,⟨(R (R Z1789 u33 33) u51 51),Z5749,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6734 u7 7),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3465,Z7497,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3533,(R Z7533 u116 116),(R u1 Z91 1)⟩,⟨(R u118 Z1140 118),Z4598,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨(R u113 Z2615 113),Z6761,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z353,Z3763,Z7701,Z353⟩,⟨(R Z1306 u73 73),Z4904,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u48 Z2041 48),Z6085,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2865,(R Z6893 u7 7),Z2865,Z2865⟩⟩,⟨⟨(R u77 Z654 77),Z4054,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1444 96),Z5237,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2228 75),Z6393,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3054,(R Z7083 u7 7),Z3054,Z3054⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4322,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1600 96),Z5579,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z6602,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7172 u7 7),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3615,Z7562,(R (R Z191 u66 66) u67 67)⟩,⟨Z1186,Z4662,Z1186,Z1186⟩,⟨Z1933,Z5851,Z1933,Z1933⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6810,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3855,(R Z7770 u116 116),(R u1 Z414 1)⟩,⟨Z1337,Z4929,Z1337,Z1337⟩,⟨Z2083,(R Z6126 u7 7),Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z6914,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u77 Z703 77),Z4118,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u77 Z1498 77),Z5362,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2259 48),(R Z6425 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,(R Z7103 u7 7),Z3108,Z3108⟩⟩,⟨⟨Z996,Z4398,Z996,Z996⟩,⟨(R u32 Z1639 32),Z5658,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2430 112),(R Z6660 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3328,Z7235,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z247,Z3663,(R Z7621 u116 116),Z247⟩,⟨(R u32 Z1210 32),Z4726,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1978,Z5964,Z1978,Z1978⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6836,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3875,(R Z7822 u116 116),(R (R Z507 u66 66) u73 73)⟩,⟨Z1358,Z5059,Z1358,Z1358⟩,⟨Z2146,(R Z6159 u7 7),Z2146,Z2146⟩,⟨Z2988,Z6983,Z2988,Z2988⟩⟩,⟨⟨Z777,Z4190,Z777,Z777⟩,⟨(R u32 Z1520 32),Z5411,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2318 u13 13),(R Z6469 u116 116),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3157,(R (R Z7122 u7 7) u116 116),Z3157,Z3157⟩⟩,⟨⟨(R Z1038 u116 116),Z4462,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u96 Z1657 96),Z5715,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),Z6717,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3434,(R Z7280 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3704,Z7664,(R Z296 u66 66)⟩,⟨(R u96 Z1247 96),Z4771,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2019,Z6035,Z2019,Z2019⟩,⟨Z2823,Z6867,Z2823,Z2823⟩⟩,⟨⟨(R Z590 u11 11),Z3990,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1404,Z5163,Z1404,Z1404⟩,⟨Z2185,Z6232,Z2185,Z2185⟩,⟨Z3030,Z7033,Z3030,Z3030⟩⟩,⟨⟨Z897,Z4258,Z897,Z897⟩,⟨(R u96 Z1558 96),Z5528,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6524,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3234,(R Z7150 u7 7),Z3234,Z3234⟩⟩,⟨⟨Z1094,Z4530,Z1094,Z1094⟩,⟨(R (R Z1813 u67 67) u97 97),Z5765,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6739 u7 7),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3500,Z7501,Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35135 ok35135)
