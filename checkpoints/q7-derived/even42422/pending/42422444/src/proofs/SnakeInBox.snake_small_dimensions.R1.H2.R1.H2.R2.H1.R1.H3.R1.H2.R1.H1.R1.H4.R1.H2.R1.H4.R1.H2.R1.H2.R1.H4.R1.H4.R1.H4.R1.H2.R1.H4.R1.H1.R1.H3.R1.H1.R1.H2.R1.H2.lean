import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s17036 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 115454224252948) (lf 1138821) (lf 1138821)) (lf 1646789) (lf 13872528070710259286072) (lf 8855274910680699322396)) (node (node (lf 115459056910483) (lf 738675004102967322) (lf 115459056910483) (lf 115459056910483)) (lf 8929188018558074372242) (lf 3227925) (lf 9371927876426256826426)) (node (node (lf 1319065) (lf 9076707901557701165092) (lf 1319065) (lf 1319065)) (lf 121510733373595) (lf 3309935) (lf 909817295487451172)) (node (node (lf 34638576115755) (lf 130849266565170) (lf 34638576115755) (lf 34638576115755)) (lf 892965) (lf 6641602564839673528336) (lf 8781388846397831544844))) (node (node (node (lf 10268844165) (lf 134148204101652) (lf 10268844165) (lf 10268844165)) (lf 44535388921925) (lf 139105067163867) (lf 9297933719155262193694)) (node (node (lf 84628054252200188107210772) (lf 7453367395972985421850) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 990910679573217476) (lf 3457321) (lf 1125988426924900364)) (node (node (lf 59926403964941) (lf 107756703334442) (lf 59926403964941) (lf 59926403964941)) (lf 6241869901) (lf 3187075) (lf 111061479538738)) (node (node (lf 8389107741) (lf 9002956971651933814852) (lf 8389107741) (lf 8389107741)) (lf 68727060930605) (lf 9298077826646756917264) (lf 7748542315054057996300))) (node (node (node (lf 42334217707533) (lf 9224110709665224228886) (lf 42334217707533) (lf 42334217707533)) (lf 43435743043599) (lf 2089087) (lf 8043699237328807100446)) (node (node (lf 8043618172539944263818) (lf 945846087204552740) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 9076798002144061571270) (lf 3506497) (lf 107762944606228)) (node (node (lf 7583703057) (lf 108858899480618) (lf 7583703057) (lf 7583703057)) (lf 8523604059) (lf 981891930814890000) (lf 909835987185123398)) (node (node (lf 1515681) (lf 1107994367904022598) (lf 1515681) (lf 1515681)) (lf 62129856946257) (lf 7527046284777389129752) (lf 9002749776382260445198))) (node (node (node (lf 9731956875) (lf 7748515298953851863062) (lf 9731956875) (lf 9731956875)) (lf 16174948559) (lf 2105597) (lf 7527109346167288709164)) (node (node (lf 34636696870935) (lf 882795694166409252) (lf 34636696870935) (lf 34636696870935)) (lf 14564368537) (lf 3342675) (lf 882794047985975322)) (node (node (lf 103366442524836) (lf 107759387836466) (lf 103366442524836) (lf 103366442524836)) (lf 1827037) (lf 6862891436130552741904) (lf 1126030759531855982)) (node (lf 5839118407) (lf 139104933028053) (lf 9297870667660967264284) (lf 909817289648668692)))) (node (node (node (node (lf 1597579) (lf 909834881834975252) (lf 1597579) (lf 1597579)) (lf 50033081294923) (lf 16712114393) (lf 8043699236229295472668)) (node (node (lf 46732801187861) (lf 7453223280784909303834) (lf 46732801187861) (lf 46732801187861)) (lf 46734814781461) (lf 3473689) (lf 725157614727577612)) (node (node (lf 11544076420) (lf 9002956954059747770404) (lf 11544076420) (lf 11544076420)) (lf 122610245001371) (lf 3482023) (lf 1125990077601628196)) (node (node (lf 67623924949019) (lf 1099009158747635762) (lf 67623924949019) (lf 67623924949019)) (lf 16712081609) (lf 7895981161854204739600) (lf 76973062045708))) (node (node (node (lf 13422952580) (lf 6051225692985136201750) (lf 13422952580) (lf 13422952580)) (lf 59928551710733) (lf 9298289549712696230074) (lf 8043591150937750011934)) (node (node (lf 972878685320454294) (lf 7748524308352129875994) (lf 972878685320454294) (lf 972878685320454294)) (lf 65426781003847) (lf 3260715) (lf 88520215904270)) (node (node (lf 846773498580074636) (lf 130849266090026) (lf 846773498580074636) (lf 846773498580074636)) (lf 6241755165) (lf 3342715) (lf 141303216980018)) (node (node (lf 12685058221) (lf 1098986069003436100) (lf 12685058221) (lf 12685058221)) (lf 69826572574799) (lf 8855419019271705673744) (lf 1098955282677858316))) (node (node (node (lf 112709673787531) (lf 909809593067323414) (lf 112709673787531) (lf 112709673787531)) (lf 131405532717255) (lf 115457138711704186634616894) (lf 9298086841542593069086)) (node (node (lf 15944730714125) (lf 1125990074983727140) (lf 15944730714125) (lf 15944730714125)) (lf 9076798002144061472918) (lf 3211591) (lf 111061479538708)) (node (node (lf 11879686289) (lf 111057922768938) (lf 11879686289) (lf 11879686289)) (lf 8523603999) (lf 878296495940796446) (lf 1071965573770756166)) (node (node (lf 1630403) (lf 1098989367538319434) (lf 1630403) (lf 1630403)) (lf 16577896691) (lf 711654505716105244) (lf 78072573673486))) (node (node (node (lf 927828394321764490) (lf 891795196839772182) (lf 927828394321764490) (lf 927828394321764490)) (lf 14027432081) (lf 3350935) (lf 9371909854331165917228)) (node (node (lf 52231030431771) (lf 9224254832549881741348) (lf 52231030431771) (lf 52231030431771)) (lf 67626206978075) (lf 3490139) (lf 1157540563290570778)) (node (node (lf 2023609) (lf 909835981346619442) (lf 2023609) (lf 2023609)) (lf 1810649) (lf 7895909104260166680592) (lf 945832893064839180)) (node (lf 113263121064130) (lf 1135043461982863572) (lf 7822194192156302082076) (lf 1107975676205760532)))) (node (node (node (node (lf 1351813) (lf 108858899480596) (lf 1351813) (lf 1351813)) (lf 120410416455883) (lf 69827377979483) (lf 9150566931048665137180)) (node (node (lf 1237015) (lf 9002749782979330211866) (lf 1237015) (lf 1237015)) (lf 102762974726248130400518164) (lf 3375389) (lf 88520081686540)) (node (node (lf 1333096279248805924) (lf 1098968476817391652) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 138003407790235) (lf 3252619) (lf 108862456250410)) (node (node (lf 16778756283) (lf 891820485607211076) (lf 16778756283) (lf 16778756283)) (lf 2031816) (lf 7822230214356251344912) (lf 76973062111244))) (node (node (node (lf 10403029131) (lf 7231862349700968775702) (lf 10403029131) (lf 10403029131)) (lf 121509793849485) (lf 68727732019293) (lf 7600896314765679738910)) (node (node (lf 50031738724379) (lf 945840591391571994) (lf 50031738724379) (lf 50031738724379)) (lf 103367511432038939215052822) (lf 3227955) (lf 88520216379406)) (node (node (lf 103365704188044) (lf 909834881834975274) (lf 103365704188044) (lf 103365704188044)) (lf 14832853149) (lf 3506557) (lf 909834887673495620)) (node (node (lf 4228341791) (lf 9224480030123436720196) (lf 4228341791) (lf 4228341791)) (lf 140203907735787) (lf 6346382606463792283672) (lf 738668406630416398))) (node (node (node (lf 7526974222789667537028) (lf 1107967979624415254) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 8781650092566125297862) (lf 1153061709118619870) (lf 9150566932148176764958)) (node (node (lf 51129237069837) (lf 945846087204618276) (lf 51129237069837) (lf 51129237069837)) (lf 5973385241) (lf 3244363) (lf 135250735710228)) (node (node (lf 20535787571) (lf 134148204101674) (lf 20535787571) (lf 20535787571)) (lf 17114587343) (lf 1135014319085289502) (lf 115459526328402)) (node (node (lf 5167980613) (lf 1126034055449444460) (lf 5167980613) (lf 5167980613)) (lf 16577880275) (lf 7379409283991684235292) (lf 82466727706644))) (node (node (node (lf 10035389090458612408332) (lf 9224281846451064619030) (lf 10035389090458612408332) (lf 10035389090458612408332)) (lf 185823237144659) (lf 3547567) (lf 8043681238323460374586)) (node (node (lf 87421577519247) (lf 8781541981979301953572) (lf 87421577519247) (lf 87421577519247)) (lf 67626072694859) (lf 3408225) (lf 1107974029354909722)) (node (node (lf 3825541145) (lf 1107994367903711282) (lf 3825541145) (lf 3825541145)) (lf 1777825) (lf 9371648630159615164432) (lf 7453160222693544607756)) (node (lf 114912455614661) (lf 205616728432726) (lf 6862999529118679597084) (lf 111055640805396)))) (node (node (node (node (lf 13221798021) (lf 945866977925742612) (lf 13221798021) (lf 13221798021)) (lf 8634004080183119200394) (lf 1702428837122097210) (lf 981871586225487902)) (node (node (lf 5838725143) (lf 84669643440154) (lf 5838725143) (lf 5838725143)) (lf 134704470319301) (lf 3522845) (lf 945844441829752844)) (node (node (lf 1417261) (lf 9076870031144286797860) (lf 1417261) (lf 1417261)) (lf 9224371956933029609626) (lf 3449251) (lf 134151224066090)) (node (node (lf 4094124085) (lf 909834884116725828) (lf 4094124085) (lf 4094124085)) (lf 137454927306954) (lf 8043618164838932889616) (lf 7453376395475658784780))) (node (node (node (lf 13624369291) (lf 738672809508896790) (lf 13624369291) (lf 13624369291)) (lf 990906280989769868) (lf 114852675792886373586534460) (lf 8855274911780210950174)) (node (node (lf 120407194820755) (lf 9003083049351756234778) (lf 120407194820755) (lf 120407194820755)) (lf 135804653068499) (lf 3350935) (lf 90170758299668)) (node (node (lf 1958031) (lf 1107993268392067114) (lf 1958031) (lf 1958031)) (lf 14832738461) (lf 3441023) (lf 1157555959272161348)) (node (node (lf 516145) (lf 945864780647383110) (lf 516145) (lf 516145)) (lf 140203773485263) (lf 6862900447727854010392) (lf 7305649321597894688782))) (node (node (node (lf 7527046286980976582788) (lf 82470620250134) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 5436416017) (lf 1056893) (lf 9298239963929923944478)) (node (node (lf 121508719730843) (lf 1125990074983792676) (lf 121508719730843) (lf 121508719730843)) (lf 14564384969) (lf 3195219) (lf 1125988427595989014)) (node (node (lf 64324987412517) (lf 1126035154961088554) (lf 64324987412517) (lf 64324987412517)) (lf 761945) (lf 7526956208386795044880) (lf 1157559258746617938)) (node (lf 918844288368394372) (lf 68727597867093) (lf 7895918118056491204636) (lf 84669643309076))) (node (node (node (lf 7674638256168252850316) (lf 1098960780235997206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 118211795902611) (lf 3440913) (lf 8043735281518988918842)) (node (node (lf 270361) (lf 7748542328248197529636) (lf 270361) (lf 270361)) (lf 104576584825608357357961242) (lf 3514795) (lf 882795697723179044)) (node (node (lf 1515673) (lf 1071967769371164722) (lf 1515673) (lf 1515673)) (lf 1990851) (lf 7600770206279531741200) (lf 738667308058443788)) (node (lf 14564270279) (lf 17114800375) (lf 7600896313666168111132) (lf 135247849406484))))) (node (node (node (node (node (lf 1204357) (lf 7248166932) (lf 1204357) (lf 1204357)) (lf 1712329) (lf 13872528070710125068344) (lf 9150422815860589019164)) (node (node (lf 29139004497941) (lf 738675004639838234) (lf 29139004497941) (lf 29139004497941)) (lf 8929206032956583854226) (lf 3293461) (lf 10805583892)) (node (node (lf 1319057) (lf 9224281854147646013476) (lf 1319057) (lf 1319057)) (lf 138003542139035) (lf 3342703) (lf 90170758889508)) (node (node (lf 67624193450035) (lf 134148204101682) (lf 67624193450035) (lf 67624193450035)) (lf 958533) (lf 6862963493724590800912) (lf 9002749775282748817420))) (node (node (node (lf 13490069637) (lf 135247849947156) (lf 13490069637) (lf 13490069637)) (lf 59928551710789) (lf 9372081034555501134042) (lf 9371720695450234617886)) (node (node (lf 10330573028833030774806) (lf 882790196608270362) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1098999269854716114) (lf 3506473) (lf 88520215658510)) (node (node (lf 59926403915789) (lf 108856349179946) (lf 59926403915789) (lf 59926403915789)) (lf 8389369947) (lf 3219847) (lf 115459526115378)) (node (node (lf 12685107373) (lf 9076743947946906239044) (lf 12685107373) (lf 12685107373)) (lf 7315497005) (lf 8043708236831480463376) (lf 8781596011980690964492))) (node (node (node (lf 42334217805837) (lf 82466727870486) (lf 42334217805837) (lf 42334217805837)) (lf 61028197556239) (lf 69827243729007) (lf 8855355976573503766558)) (node (node (lf 8043618171440365453450) (lf 90167201579044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8191327264458147414166) (lf 3522881) (lf 108856349040660)) (node (node (lf 1450157) (lf 1071965570347876394) (lf 1450157) (lf 1450157)) (lf 6376087583) (lf 878288799225069596) (lf 945864784204152902)) (node (node (lf 1450145) (lf 1126008766681940038) (lf 1450145) (lf 1450145)) (lf 13577380161132323012656) (lf 6862999526919656341528) (lf 9076536752677232869390))) (node (node (node (lf 113810124972175) (lf 882787997585014806) (lf 113810124972175) (lf 113810124972175)) (lf 14027448465) (lf 2105593) (lf 8043618180232095678508)) (node (node (lf 52228882915351) (lf 8781532974780047196196) (lf 52228882915351) (lf 52228882915351)) (lf 16711884953) (lf 3391829) (lf 891801247240732698)) (node (node (lf 134153036562613) (lf 1071964470836232242) (lf 134153036562613) (lf 134153036562613)) (lf 1827033) (lf 7526974222785304559632) (lf 1108019659557224564)) (node (lf 1468220762757857351) (lf 139104933028021) (lf 9371657643955939688476) (lf 945846087204503572)))) (node (node (node (node (lf 1597587) (lf 107759387836436) (lf 1597587) (lf 1597587)) (lf 181424653697099) (lf 16712114361) (lf 8043708243428550230044)) (node (node (lf 1243022086335823893) (lf 7748371185964799000602) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 64327135158293) (lf 3490073) (lf 88520081440780)) (node (node (lf 12080947332) (lf 9076743930354720194596) (lf 12080947332) (lf 12080947332)) (lf 138003407855819) (lf 3506545) (lf 1157562554194542628)) (node (node (lf 67623924883483) (lf 1126035154961088562) (lf 67623924883483) (lf 67623924883483)) (lf 16644964552) (lf 8043555114444149587984) (lf 882782497342373900))) (node (node (node (lf 13423018116) (lf 693636813235109910) (lf 13423018116) (lf 13423018116)) (lf 59928551661581) (lf 9372076526007534436538) (lf 8855247890182446678046)) (node (node (lf 1269787) (lf 891797395863027738) (lf 1269787) (lf 1269787)) (lf 47834326425623) (lf 3309867) (lf 882794047180668942)) (node (node (lf 103365905588388) (lf 135247849472042) (lf 103365905588388) (lf 103365905588388)) (lf 8389369885) (lf 3375485) (lf 134151224066098)) (node (node (lf 16980091061) (lf 1107993268392394820) (lf 16980091061) (lf 16980091061)) (lf 201218144985166) (lf 9371927853336512643088) (lf 1107962482066817036))) (node (node (node (lf 112711552835723) (lf 945838390623158294) (lf 112711552835723) (lf 112711552835723)) (lf 113813078204559) (lf 115457138711704186097745982) (lf 8043735266125826129950)) (node (node (lf 33537051025429) (lf 882795691481907236) (lf 33537051025429) (lf 33537051025429)) (lf 9076798001593970114710) (lf 3260743) (lf 115459526115348)) (node (node (lf 16174686381) (lf 1107996566926999594) (lf 16174686381) (lf 16174686381)) (lf 14967070935) (lf 878304192522305566) (lf 1157555959406379078)) (node (node (lf 1663171) (lf 9003083080138081812562) (lf 1663171) (lf 1663171)) (lf 16846332147) (lf 6346391615862070296604) (lf 1071934784022134798))) (node (node (node (lf 1187857) (lf 9002902903167637831702) (lf 1187857) (lf 1187857)) (lf 14027399313) (lf 3449251) (lf 7822257255745224917044)) (node (node (lf 86441664369572614550798358) (lf 7453376408669798318116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 52232909905947) (lf 3539291) (lf 88521021685786)) (node (node (lf 2023575) (lf 945864778902454322) (lf 2023575) (lf 2023575)) (lf 1810641) (lf 8043483056850111528976) (lf 6051207673089068548108)) (node (lf 117661167575234) (lf 1135043461982863540) (lf 8043555121041219354652) (lf 1125990074983677972)))) (node (node (node (node (lf 1613957) (lf 1071965570347876372) (lf 1613957) (lf 1613957)) (lf 129206509478091) (lf 69827377979451) (lf 9298140883638609985564)) (node (node (lf 2080579607) (lf 9224110711864247484442) (lf 2080579607) (lf 2080579607)) (lf 134704738771155) (lf 3391773) (lf 882794047046451212)) (node (node (lf 19998801963) (lf 1107975676206350372) (lf 19998801963) (lf 19998801963)) (lf 9224371956933029675210) (lf 3375481) (lf 111061479538730)) (node (node (lf 137451571470490) (lf 9076689904751377694788) (lf 137451571470490) (lf 137451571470490)) (lf 16846282987) (lf 7527109330774125920272) (lf 1107962482066341900))) (node (node (node (lf 13624254603) (lf 7305649325995941199894) (lf 13624254603) (lf 13624254603)) (lf 114912724033677) (lf 68727329366109) (lf 7822257243650597011486)) (node (node (lf 50031738740763) (lf 1098962979259252762) (lf 50031738740763) (lf 50031738740763)) (lf 135804250415315) (lf 3277107) (lf 1098966829294845966)) (node (node (lf 846773498580074636) (lf 945863679390810154) (lf 846773498580074636) (lf 846773498580074636)) (lf 14832804045) (lf 3539325) (lf 945863684692525124)) (node (node (lf 8523341883) (lf 7748542346939895201862) (lf 8523341883) (lf 8523341883)) (lf 140203907735759) (lf 6862891440528599253016) (lf 6051207674188580175886))) (node (node (node (lf 7527046280383705464964) (lf 1125982378402332694) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8781650092566125297806) (lf 1153061709118554334) (lf 9298140884738121613342)) (node (node (lf 85837127663781805736280084) (lf 90167201644580) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 5973286937) (lf 3260747) (lf 137449758998548)) (node (node (lf 1482805) (lf 135247849947178) (lf 1482805) (lf 1482805)) (lf 17114587295) (lf 981891933633462330) (lf 1071972170840522834)) (node (node (lf 1459212463857270853) (lf 1126035154961088620) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 16846315731) (lf 7526983236581629083676) (lf 909809593067159572))) (node (node (node (lf 9731956877) (lf 945838392368316438) (lf 9731956877) (lf 9731956877)) (lf 185823505580115) (lf 3178765) (lf 7822338323837052616762)) (node (node (lf 1318945) (lf 9002902910864219226148) (lf 1318945) (lf 1318945)) (lf 50033349713947) (lf 3440993) (lf 1125988427864424474)) (node (node (lf 8120639529) (lf 1126008766681628722) (lf 8120639529) (lf 8120639529)) (lf 1712289) (lf 6346391609265000529936) (lf 675616917167456268)) (node (lf 13490512069) (lf 205617131085910) (lf 7822230220953321111580) (lf 7248101396)))) (node (node (node (node (lf 188431) (lf 1071972167417741332) (lf 188431) (lf 188431)) (lf 8634058123378647646346) (lf 1702429936633724986) (lf 6862963501421172195358)) (node (node (lf 10268893331) (lf 882790193923768346) (lf 10268893331) (lf 10268893331)) (lf 134704738771141) (lf 3359007) (lf 1157540562351046668)) (node (node (lf 24741897609229) (lf 9224443983734231646244) (lf 24741897609229) (lf 24741897609229)) (lf 9224362949183415074970) (lf 3473785) (lf 137449758998570)) (node (node (lf 4094124061) (lf 9224281871739832057924) (lf 4094124061) (lf 4094124061)) (lf 7584194637) (lf 9297996761853464100880) (lf 7748524300655548481548))) (node (node (node (lf 1155085) (lf 8781388851895389683734) (lf 1155085) (lf 1155085)) (lf 990906280989720716) (lf 139105067245757) (lf 9150422816960100646942)) (node (node (lf 6862900449933387776138) (lf 90163309264932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 135804116164807) (lf 3408193) (lf 10804871188)) (node (node (lf 15973351566) (lf 1126007667169984554) (lf 15973351566) (lf 15973351566)) (lf 16980353181) (lf 3473791) (lf 1098986072023400516)) (node (node (lf 96718788214909369626001440) (lf 9224317901636362715206) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 17114718443) (lf 7822131139562495524888) (lf 7453223274187839537166))) (node (node (node (lf 1171471) (lf 1125982378402398230) (lf 1171471) (lf 1171471)) (lf 7583965201) (lf 1056889) (lf 9298275992726942973982)) (node (node (lf 990895282853224602) (lf 7305793448880598712356) (lf 990895282853224602) (lf 990895282853224602)) (lf 16711885015) (lf 3227987) (lf 738678859909857306)) (node (node (lf 64324987412501) (lf 891820483057057842) (lf 64324987412501) (lf 64324987412501)) (lf 1056857) (lf 7600743184681767469072) (lf 1108000967859552338)) (node (lf 954873085387358340) (lf 68727597867061) (lf 8043492070646436053020) (lf 90162772344852))) (node (node (node (lf 10403111059) (lf 1107967979624955926) (lf 10403111059) (lf 10403111059)) (lf 120410819158163) (lf 3457297) (lf 8855419042361449857082)) (node (node (lf 270353) (lf 909817291930681380) (lf 270353) (lf 270353)) (lf 104576584825608357357895706) (lf 3539297) (lf 1157532867380150308)) (node (node (lf 2039993) (lf 1107996566926999602) (lf 2039993) (lf 2039993)) (lf 16242262210) (lf 8043492064049366286352) (lf 7231862344203410636812)) (node (lf 1646791) (lf 140204310421719) (lf 7822257242551085383708) (lf 137447141097492))))) (node (node (node (node (node (lf 1597573) (lf 135247849472020) (lf 1597573) (lf 1597573)) (lf 1777865) (lf 16712130805) (lf 9297996768450533867548)) (node (node (lf 46731190542357) (lf 7231862351899992031258) (lf 46731190542357) (lf 46731190542357)) (lf 8929206034056095482002) (lf 3326229) (lf 88521021857818)) (node (node (lf 1351717) (lf 945846088949710884) (lf 1351717) (lf 1351717)) (lf 122610245066955) (lf 3408241) (lf 1071946882073083940)) (node (node (lf 32439015923739) (lf 135247849947186) (lf 32439015923739) (lf 32439015923739)) (lf 958501) (lf 7527046280379342618640) (lf 9224110704167666089996))) (node (node (node (lf 10201727108) (lf 137447141638164) (lf 10201727108) (lf 10201727108)) (lf 42336231399437) (lf 9372081034555501002938) (lf 6862999530218191224862)) (node (node (lf 10330573028833030774804) (lf 9224254827052323602458) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1098999269854716100) (lf 3195179) (lf 725164211931660302)) (node (node (lf 97318390243469) (lf 111055640870954) (lf 97318390243469) (lf 97318390243469)) (lf 6241869853) (lf 3244411) (lf 10805411890)) (node (node (lf 12685107357) (lf 9224317900536851087428) (lf 12685107357) (lf 12685107357)) (lf 68726792233005) (lf 9298086833846011674640) (lf 9076743917160580661260))) (node (node (node (lf 1207006483456327693) (lf 882787994900447254) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 114912858300559) (lf 115457138711704186634747998) (lf 8043708244528061857822)) (node (node (lf 8043618172539877081226) (lf 1071946878649974820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 9076798002144061571222) (lf 3547567) (lf 108862456250388)) (node (node (lf 1450129) (lf 1107994367903711274) (lf 1450129) (lf 1450129)) (lf 6376054815) (lf 878304192388087836) (lf 108862456561734)) (node (node (lf 1153024871049330848) (lf 9003083073541012045894) (lf 1153024871049330848) (lf 1153024871049330848)) (lf 13577380161132188794928) (lf 7822257240352062128152) (lf 9224110705267177717774))) (node (node (node (lf 13892722831) (lf 9002893895968383074326) (lf 13892722831) (lf 13892722831)) (lf 14027432137) (lf 2105585) (lf 7896125292435443646508)) (node (node (lf 34636696870927) (lf 9002893903664964468772) (lf 34636696870927) (lf 34636696870927)) (lf 1794139) (lf 3359063) (lf 909815645750247450)) (node (node (lf 1098981675520925860) (lf 1107993268392067122) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1827025) (lf 7600761199080276983824) (lf 738667307118788620)) (node (lf 118211393167559) (lf 136905641074869) (lf 981870486713860124) (lf 90167201529876)))) (node (node (node (node (lf 106662426919044) (lf 909835981346619412) (lf 106662426919044) (lf 106662426919044)) (lf 181425459003467) (lf 9445854497302812229816) (lf 8043735265026314502172)) (node (node (lf 1243039680132481045) (lf 738675008532152346) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 64327135043605) (lf 3522841) (lf 725164211797442572)) (node (node (lf 98967590576260) (lf 9224317882944665042980) (lf 98967590576260) (lf 98967590576260)) (lf 120410684874907) (lf 3539313) (lf 10804936746)) (node (node (lf 138001394393243) (lf 7453376426261984362564) (lf 138001394393243) (lf 138001394393243)) (lf 2031856) (lf 9297933711458680799248) (lf 891789696731332620))) (node (node (node (lf 13423018128) (lf 738672805079711766) (lf 13423018128) (lf 13423018128)) (lf 114912724082829) (lf 2072701) (lf 7379535385880762466334)) (node (node (lf 32437673631771) (lf 9224263834251578359834) (lf 32437673631771) (lf 32437673631771)) (lf 65426781003799) (lf 3326251) (lf 909815644944941070)) (node (node (lf 96768634421388) (lf 137447141163050) (lf 96768634421388) (lf 96768634421388)) (lf 14832853205) (lf 3391869) (lf 137449758998578)) (node (node (lf 12684992669) (lf 1126007667170312260) (lf 12684992669) (lf 12684992669)) (lf 1648386740367253582) (lf 9372080975723843518480) (lf 1125976880844734476))) (node (node (node (lf 112711552868493) (lf 82470620184598) (lf 112711552868493) (lf 112711552868493)) (lf 122609439694991) (lf 140204578889967) (lf 8043744273325080887326)) (node (node (lf 51129237069845) (lf 891802890870865956) (lf 51129237069845) (lf 51129237069845)) (lf 5973401685) (lf 3162443) (lf 10805411860)) (node (node (lf 20535738419) (lf 115455969345578) (lf 20535738419) (lf 20535738419)) (lf 14967038159) (lf 981891931754414110) (lf 1098987171535028294)) (node (node (lf 1728707) (lf 1099009158747635820) (lf 1728707) (lf 1728707)) (lf 16443662547) (lf 6641539521041959993372) (lf 882783599538503694))) (node (node (node (lf 82209907429036952849072140) (lf 9224263832052555104278) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1728595) (lf 3482023) (lf 7896044232040197341236)) (node (node (lf 86441664369572614550798350) (lf 7748524313849688014884) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 52232909840411) (lf 3318163) (lf 1071945232335880218)) (node (node (lf 16510288022) (lf 108858899480626) (lf 16510288022) (lf 16510288022)) (lf 1810593) (lf 8855139796094808195088) (lf 675616913275142156)) (node (lf 117661570228418) (lf 1117027414004367540) (lf 9297933718055750565916) (lf 107756703268884)))) (node (node (node (node (lf 11074117765) (lf 1107994367903711252) (lf 11074117765) (lf 11074117765)) (lf 129207314800843) (lf 68727731871803) (lf 9371927859933582409756)) (node (node (lf 47830836387863) (lf 882790193923702810) (lf 47830836387863) (lf 47830836387863)) (lf 121510330785989) (lf 3473693) (lf 891801246301208588)) (node (node (lf 163831125213227) (lf 1125990074984267812) (lf 163831125213227) (lf 163831125213227)) (lf 8191345281055680184474) (lf 3408249) (lf 115459526115370)) (node (node (lf 137451571470490) (lf 9224263857341322543172) (lf 137451571470490) (lf 137451571470490)) (lf 16040943819) (lf 7600896307069098344464) (lf 7305793435686459179020))) (node (node (node (lf 10403045515) (lf 7453223278585886048278) (lf 10403045515) (lf 10403045515)) (lf 990906280989769924) (lf 114852675792889672658288700) (lf 7896044219945569435678)) (node (node (lf 1270064576834273307) (lf 1107970178648211482) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 119311441649815) (lf 3309875) (lf 1125988427059118094)) (node (node (lf 1450127) (lf 107759387836458) (lf 1450127) (lf 1450127)) (lf 14832803997) (lf 3359103) (lf 107762944933956)) (node (node (lf 8523341855) (lf 909835983628353606) (lf 8523341855) (lf 8523341855)) (lf 17114734831) (lf 7526974227183351070744) (lf 738668407570071566))) (node (node (node (lf 7527046286980976582794) (lf 882787994900512790) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 5436465229) (lf 1153061708850118878) (lf 9371927861033094037534)) (node (node (lf 85837127663781805736280076) (lf 1071946878650040356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8120901657) (lf 3293515) (lf 738678859641421846)) (node (node (lf 31339638579221) (lf 137447141638186) (lf 31339638579221) (lf 31339638579221)) (lf 778329) (lf 5756068777307456864272) (lf 1157555960211685458)) (node (lf 117111747322053) (lf 2007157) (lf 7600770212876601507868) (lf 82470620020756))) (node (node (node (lf 14026940559) (lf 9224317875248083648534) (lf 14026940559) (lf 14026940559)) (lf 185823505596499) (lf 3244301) (lf 8043699252721969889338)) (node (node (lf 270367) (lf 9076689887159191650340) (lf 270367) (lf 270367)) (lf 67626072694811) (lf 3473761) (lf 90170758348836)) (node (node (lf 8120639513) (lf 945866977925742642) (lf 8120639513) (lf 8120639513)) (lf 9445732885817342951584) (lf 6862900443329807499280) (lf 8781325796003048243212)) (node (lf 13490512069) (lf 136905775538391) (lf 8043591149838238384156) (lf 130849266024468)))) (node (node (node (node (lf 581647) (lf 1108000964973576212) (lf 581647) (lf 581647)) (lf 8634058124478159274122) (lf 140204713140467) (lf 7527046288075924013086)) (node (node (lf 14429642899) (lf 891797393312727066) (lf 14429642899) (lf 14429642899)) (lf 134705007206597) (lf 3522847) (lf 88520082161676)) (node (node (lf 59926403964965) (lf 9076897052742051069988) (lf 59926403964965) (lf 59926403964965)) (lf 9224371956382669815962) (lf 3506553) (lf 107762944606258)) (node (node (lf 8389107771) (lf 945863681135755332) (lf 8389107771) (lf 8389107771)) (lf 7584194605) (lf 9371783738148436525072) (lf 891789699281633292))) (node (node (node (lf 24740957921293) (lf 9002749780780306956310) (lf 24740957921293) (lf 24740957921293)) (lf 1695823) (lf 1153060609606779068) (lf 9297996769550045495326)) (node (node (lf 8043492070650799079562) (lf 882795691481841700) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 118211661586583) (lf 3440961) (lf 17247322132)) (node (node (lf 3288702993) (lf 909835981346619434) (lf 3288702993) (lf 3288702993)) (lf 6376087639) (lf 3506559) (lf 1107993271278157892)) (node (node (lf 1548465) (lf 1071965570348187718) (lf 1548465) (lf 1548465)) (lf 17114718415) (lf 8043492068447412797464) (lf 738668411462385678))) (node (node (node (lf 2080514063) (lf 7305793441184017317910) (lf 2080514063) (lf 2080514063)) (lf 14027448525) (lf 1056881) (lf 9372080983420424912926)) (node (node (lf 990895282853224588) (lf 7453367401470543560740) (lf 990895282853224588) (lf 990895282853224588)) (lf 14564384921) (lf 3277139) (lf 88521021145114)) (node (node (lf 64324987297813) (lf 909834881834975282) (lf 64324987297813) (lf 64324987297813)) (lf 729121) (lf 5829873768000938803216) (lf 1126015366369067090)) (node (lf 954875284410613892) (lf 139104664576213) (lf 8855148809891132719132) (lf 90163309215764))) (node (node (node (lf 14161207443) (lf 1125982378402873366) (lf 14161207443) (lf 14161207443)) (lf 120410953375891) (lf 3490065) (lf 9150566947541339553850)) (node (node (lf 1319071) (lf 8781559996377811468324) (lf 1319071) (lf 1319071)) (lf 138003542139091) (lf 3211631) (lf 891802896977936420)) (node (node (lf 1531963) (lf 1126010965704917042) (lf 1531963) (lf 1531963)) (lf 958573) (lf 9297870661063897497616) (lf 7305649320498383061004)) (node (lf 14027399365) (lf 17114783959) (lf 7896044218846057807900) (lf 108856349179924))))) (node (node (node (node (node (lf 1204363) (lf 891820483057057812) (lf 1204363) (lf 1204363)) (lf 1663051) (lf 136905775554777) (lf 9371783744745506291740)) (node (node (lf 46732801155093) (lf 7305649328194964455450) (lf 46732801155093) (lf 46732801155093)) (lf 1744981) (lf 3424537) (lf 137449759055994)) (node (node (lf 3557138469) (lf 8781596025174830497828) (lf 3557138469) (lf 3557138469)) (lf 138003676356819) (lf 3457393) (lf 1098968479837356068)) (node (node (lf 67623924949035) (lf 137447141638194) (lf 67623924949035) (lf 67623924949035)) (lf 565285) (lf 7822194185559232315408) (lf 891789696731267084))) (node (node (node (lf 109961364504708) (lf 1099009158747635732) (lf 109961364504708) (lf 109961364504708)) (lf 59929625469003) (lf 9372081034554964132026) (lf 7822230222052832739358)) (node (node (lf 14563877015) (lf 7453376403172240179226) (lf 14563877015) (lf 14563877015)) (lf 1761367) (lf 3244331) (lf 88520215838734)) (node (node (lf 103915460010125) (lf 7248166954) (lf 103915460010125) (lf 103915460010125)) (lf 6241820701) (lf 3309947) (lf 130852689133618)) (node (node (lf 16980091067) (lf 1071964470836559940) (lf 16980091067) (lf 16980091067)) (lf 1957999) (lf 8043744265628499492880) (lf 1071933684510982156))) (node (node (node (lf 1207006484530167821) (lf 891795194289405974) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 131405666967751) (lf 115457138711704186634747966) (lf 8855364983772758523934)) (node (node (lf 1286173) (lf 1107975676205809700) (lf 1286173) (lf 1286173)) (lf 9076770979996205891734) (lf 3293509) (lf 108860308766740)) (node (node (lf 1974449) (lf 1126008766681628714) (lf 1974449) (lf 1974449)) (lf 6375989279) (lf 981891931620196380) (lf 108860309078086)) (node (node (lf 1614019) (lf 9224317903835385970762) (lf 1614019) (lf 1614019)) (lf 1153054011731607728) (lf 8043618169236979400728) (lf 891790796242894862))) (node (node (node (lf 13892706443) (lf 9224254824853300346902) (lf 13892706443) (lf 13892706443)) (lf 16174948557) (lf 3219847) (lf 8855401020266358947884)) (node (node (lf 52228882915343) (lf 9076680879959936892964) (lf 52228882915343) (lf 52228882915343)) (lf 51133398278219) (lf 3359067) (lf 945844442769276954)) (node (node (lf 1515671) (lf 1126007667169984562) (lf 1515671) (lf 1515671)) (lf 1826977) (lf 7822122127965194256400) (lf 891789696731086860)) (node (lf 963883583378350274) (lf 139104664330421) (lf 6641602571436743295004) (lf 1098968476816801812)))) (node (node (node (node (lf 1155205) (lf 945864778902454292) (lf 1155205) (lf 1155205)) (lf 181425459019851) (lf 2056315) (lf 8855419025868775440412)) (node (node (lf 1243039680132513813) (lf 8781388854094412939290) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 102762974726248130400632852) (lf 3293467) (lf 88520081621004)) (node (node (lf 162731479400489) (lf 1071946878650515492) (lf 162731479400489) (lf 162731479400489)) (lf 138003407855771) (lf 3211639) (lf 107762944606250)) (node (node (lf 12617998490) (lf 7748524331441874059332) (lf 12617998490) (lf 12617998490)) (lf 1966280) (lf 9371720687753653223440) (lf 945832893065084940))) (node (node (node (lf 9597722763) (lf 738672805616582678) (lf 9597722763) (lf 9597722763)) (lf 112713566560397) (lf 68727732084845) (lf 7527109338470707314718)) (node (node (lf 50029859676187) (lf 909811794372542490) (lf 50029859676187) (lf 50029859676187)) (lf 65426780905495) (lf 3195187) (lf 945844441963970574)) (node (node (lf 103365905588364) (lf 891820483057057834) (lf 103365905588364) (lf 103365905588364)) (lf 14832853197) (lf 3416479) (lf 891820489163980868)) (node (node (lf 16980091037) (lf 9224444001326417690692) (lf 16980091037) (lf 16980091037)) (lf 201219084509262) (lf 5829873772398985314328) (lf 9003083041655174840332))) (node (node (node (lf 6346382602072256233604) (lf 1071939182068580374) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 131406606491847) (lf 1153061709118619886) (lf 8855419026968287068190)) (node (node (lf 33537051025421) (lf 909817289648783396) (lf 33537051025421) (lf 33537051025421)) (lf 5973401625) (lf 3195211) (lf 134151224066068)) (node (node (lf 168229171789875) (lf 130849266565162) (lf 168229171789875) (lf 168229171789875)) (lf 14967038111) (lf 1080971123556745246) (lf 945866983227408458)) (node (node (lf 1613893) (lf 1108019656671527020) (lf 1613893) (lf 1613893)) (lf 16846348531) (lf 6862900449926877265948) (lf 9003083042754686468110))) (node (node (node (lf 10035389090458612408334) (lf 909809595349286934) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 1522266157846528083) (lf 3514795) (lf 8043618184630142189620)) (node (node (lf 86441664369572614550765582) (lf 891802893421166628) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 67626341195803) (lf 3375457) (lf 1098966830100152346)) (node (node (lf 3825639449) (lf 1071965570347876402) (lf 3825639449) (lf 3825639449)) (lf 1777873) (lf 9297861653864642740240) (lf 7305586270103599759372)) (node (lf 1646665) (lf 2023543) (lf 9371720694350722990108) (lf 108856349114388)))) (node (node (node (node (lf 13221601413) (lf 1126008766681628692) (lf 13221601413) (lf 13221601413)) (lf 8043708269824413548682) (lf 69827243499579) (lf 837756396002148382)) (node (node (lf 5838675991) (lf 891797393312661530) (lf 5838675991) (lf 5838675991)) (lf 134705007206611) (lf 3490077) (lf 909815644810723340)) (node (node (lf 19998916651) (lf 9003083054849314373668) (lf 19998916651) (lf 19998916651)) (lf 9224371956933029675162) (lf 3424633) (lf 10805411882)) (node (node (lf 16778748058) (lf 7748542345840383574084) (lf 16778748058) (lf 16778748058)) (lf 16846250187) (lf 7822257235954015617040) (lf 882782500026875916))) (node (node (node (lf 13624270987) (lf 7748371183765775745046) (lf 13624270987) (lf 13624270987)) (lf 8117504253868195217548) (lf 114852675792889672121417788) (lf 8043618172535514284062)) (node (node (lf 1270064576834289691) (lf 1125984577426128922) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 122609976631495) (lf 3326259) (lf 88521021014036)) (node (node (lf 1958065) (lf 1071964470836232234) (lf 1958065) (lf 1958065)) (lf 16980353229) (lf 3383707) (lf 1071964474259128388)) (node (node (lf 516157) (lf 9224281872839343685702) (lf 516157) (lf 516157)) (lf 16175194319) (lf 8043483061248158040088) (lf 7231862345302922264590))) (node (node (node (lf 7527046286980775231620) (lf 891795194289471510) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 5436465169) (lf 1056895) (lf 9150666011339979096094)) (node (node (lf 85837127663781805736230924) (lf 1107975676205875236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14564384981) (lf 3342667) (lf 88520753250326)) (node (node (lf 29140480991253) (lf 1108016358136594474) (lf 29140480991253) (lf 29140480991253)) (lf 778321) (lf 6346364587667236257808) (lf 1098993768604794962)) (node (lf 954875284611965122) (lf 8389599349) (lf 7822131141761518780444) (lf 1071939182068416532))) (node (node (node (lf 14026940557) (lf 1071939182069121046) (lf 14026940557) (lf 14026940557)) (lf 120410953392339) (lf 3293453) (lf 8043708259921224646714)) (node (node (lf 270365) (lf 9224263839749136498724) (lf 270365) (lf 270365)) (lf 67626072629275) (lf 3490145) (lf 90170758414372)) (node (node (lf 1515701) (lf 111057922768946) (lf 1515701) (lf 1515701)) (lf 1990891) (lf 7526983229984559317008) (lf 693631315676971020)) (node (lf 14027399367) (lf 140204444672215) (lf 7527109337371195686940) (lf 134148203560980)))) (node (node (node (node (lf 581655) (lf 130849266565140) (lf 581655) (lf 581655)) (lf 1679437) (lf 140204713140459) (lf 8043555122140730982430)) (node (node (lf 963857191877664914) (lf 84669643505690) (lf 963857191877664914) (lf 963857191877664914)) (lf 9003002018649834406084) (lf 3424553) (lf 1098966829160628236)) (node (node (lf 59927477723179) (lf 9224480012531250675748) (lf 59927477723179) (lf 59927477723179)) (lf 6241869909) (lf 3539321) (lf 108862456250418)) (node (node (lf 4094074909) (lf 8781596042767016542276) (lf 4094074909) (lf 4094074909)) (lf 68727060930637) (lf 8043699229632225706000) (lf 9224263826554996965388))) (node (node (node (lf 42333143965709) (lf 9076536757075279380502) (lf 42333143965709) (lf 42333143965709)) (lf 61028197556295) (lf 1153060609204125884) (lf 9371783745845017919518)) (node (node (lf 8043618172539944263826) (lf 891802890870800420) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 122609976533143) (lf 3473729) (lf 10804936724)) (node (node (lf 3288670225) (lf 945864778902454314) (lf 3288670225) (lf 3288670225)) (lf 6376087631) (lf 3539327) (lf 1126007669787672644)) (node (node (lf 1548449) (lf 1098987168515063878) (lf 1548449) (lf 1548449)) (lf 1974385) (lf 9297870665461944008728) (lf 8781388847497343172622))) (node (node (node (lf 43432789811215) (lf 7453367393773962166294) (lf 43432789811215) (lf 43432789811215)) (lf 14027448521) (lf 2105599) (lf 981886979388424232)) (node (node (lf 17044242358287) (lf 7748515306650433257508) (lf 17044242358287) (lf 17044242358287)) (lf 14564368585) (lf 3293523) (lf 88521021210650)) (node (node (lf 134702591025317) (lf 945863679390810162) (lf 134702591025317) (lf 134702591025317)) (lf 106390194915959185433296928) (lf 6346382602065745772560) (lf 137449758998636)) (node (lf 1630279) (lf 139104664576181) (lf 9150296715071022415900) (lf 891802890870751252))) (node (node (node (lf 14161240211) (lf 9003083047152732979222) (lf 14161240211) (lf 14161240211)) (lf 8929206034056162730178) (lf 3522833) (lf 9298140900131284402234)) (node (node (lf 1319069) (lf 9002920925262728740900) (lf 1319069) (lf 1319069)) (lf 121510733439131) (lf 3285391) (lf 1157533966891794468)) (node (node (lf 33539064487979) (lf 1126015363751493682) (lf 33539064487979) (lf 33539064487979)) (lf 892997) (lf 9371657637358869921808) (lf 7748371178268217606156)) (node (lf 14564270277) (lf 2039929) (lf 8043618171436002656284) (lf 111055640870932))))))
set_option maxRecDepth 524288 in
private def p17036 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e0e3838a870f052a865508a9907022a6c505837d154a0074553888f15531efc0e3801f1076004c27c4aa78726298409c87c08fbf29643ef4aa591e223cc551c39314c12a860f981e9047a2a6c54fc20b153b2a5426b4a9b843e146254cc381054e0aa454488f10726298416ec37d11e5093e0fd81e903d600ac12782dd058929de1798a769517044c25284ab09fa137c54583aa952f0dfc471439d8416295c26b839d152b11a4089442783e607a2212c42706ee1092549c01314352a0e26e8a82952308fc0f14a8f86fe0df41bd83cb11c929ae17282f314d52a361bf88da9517082413a4a8983e607aa53fc3ff14fd2a1e00b8a1b03b20b5c1998374950b05f4534433b95020cea541c28704e12a060c681c486770f2c1c98429087607120afc15f021506be19d81af01b9145628a852d086929fe138814d050e054c1f64a7d85520ab44194a7b830a233253cc2f303d207ac11e82a714ef083c293849294170bcc505849294eb11dc25549e9806227a252cc28b02b627aa529c2f3030a27ba527c1850a2d28d60188017038e00324fdc185029e04540a9853782320432297ca6902fa045a288c01903b913ee11e820a89f300d403d800c89eb072452344f183ea009a276c2f3030a083c24ec151096e135a249c2f304e911ee07a849c81ef03dc24940f981f211ea274c2d114b1131622c8a5281af03dc06b440388b6100a200c45b0801035607b80d481a703dc069444988ae1122225c4570895111622b8444888f115c223407181f601c2052c0f90149028607c80a0814703e4051443588b210d221cc459087110de22c84368933131424c44b989f213a225bc4b9096d121625c8484891f13b4247448389da120a23bc4ed08ed139e29b84e688eb144423a435f89f60d7a277c4f506bd1306278835e897f13bc1af41bb898206ea232c4bf0375118e0e389fa81d703d407540ed81ea03b2037c0fb00dd03be07a80ee88c3005c52741db8032076a036c0fb00d9117e22e852e83b3071c0ec4079820601e210cc1cb04310f1e23283c685030734140427f839a09fa0ebc1c703ad07ae0e481ea83d307240f44283839a0a0a142c1cd050908760e5821c8153040405442178396085a10dc1cb043510fe230843e88ab117c22a440d88c61032229c45f08a5114622f8450889f117c227443d88c210f228cc1c71469127e28c849e8a2f05442598114898706ec1af8517098529ce0dd84c5098529c60a884ff822e12ce27f84b294df03c40344a6d805e01cc0294a6b9066221c534c07b01e228aa533c2a914cb0bc4531c20f0a4e09d2530c1c7143d13561e9837a8993106c26484d494bf0bd41394a5d85ee083a500c41b140209d2291c2ab04e912b6256841b097214a21d7c443075d13f629184fc94b708a409089ff93fe045252cc0f7010a05c405243dd87ba0dea52bc3ab041627842804a5584ca0cbc1ba43c388ba0f0a06ec0ff01b9294e0d08436946b004c51a4a3f86c20d9411c44f386be13cc077449d81d60be451f849c88f705d416a835f08f602824eec1f313b905ce0b98110949f08bc019805088fb13e423e406d8282096c03642bd857a027a340c1c9002607d40ec44978a6213e424b461587920dea303c6810c2a181c05985e28d03293c31f80af0d0129460e4837a9407075411d447188e212721e2ca030789293e05880ad0ca929360c581148b1f29342b880430b1d293601f80410bdd292e0e481f303b51426009800c894314242504a49813a07b2523c07b00620032243c519090d12f625e81ba948b03e405280711487121c28c8478891713e42454a41806e003206bc1a101ad13ce24d84ee88f7121c28c84f288db11b423d4a3f88e213aa24dc537093528f61f984af0a1f148c28749eb84e227ac0a64a3b85e228b251cc37707d128de1af840308d613ca51ac20103b111fe238847e9467118c232838c8a0f11b42834165820a0592518c039001914be0a0825b078914b6297852c898f13b42634a2f879a0dea246c471091928b60c389ee945700d40624a2981e202f2513c07f144b00d40064a2385e209ca0f6c1c903d9124e24980d681b703fc06d44f786be13dc2794a2181fe06940e24a1f87960dea50ec143025d030616f82a2817f030400380be897712ec0dd4a1b838e076a0eec1c703b92866018804e942f06a40e24a15830e054228bc47109f513de200846b88d6145a249c35f092614bc27844e38a5e138a237c46f09ee0d7a29ac5370a69084610883149427243417989028e17062449047098e121c2c0e24a11879e0dea27fc4ff0951283e10f820a8d7b1aec35e81c493c7082c4f18114941b071c1bd4a0b841a149e26884da899313b429344678992119c267820a94130e4c1bd41e78392079a503c52f0925281622e83c3140706ec2838509097d280626d85258a221492272c53709c927fe4f1820c93fb003c11d49fb805e27a2234c469095927e610789f793c6045a268c51109a127d60e58017045e07724f9c0c9016927c60a789eb04e5137e27684de89bb13fc26e49ef84ea27b60a889eb89be13b425a49e9802e0032047c0c9011d14860ac814e88e7148423949e789fe12ca4f2c9e1041d278e25589e189da13524efc2230419277623284630715276e0ea823493b3032402349d7801e00bc00649d58a461322253c511094d) (q (ReplayFast.packedGroup 6 0x125606a806d08da12521d2c525094e04541d28418922f062c08b4909806a29ba45cc67f015a184a447c18714e1221e17b818b13f121fe0078a6c904f087c02a47df888628023e7c039061a086a3e5c4110c7d1ebe1d281128eb30f3c1624755802204223a9c01303b11d264fb820a895b12b408b473993ca12aa332c66509b514ee283853a8e6f061c28b4729877a11520a3c147078d1c9e1e9830f00fe0a0a34dc04703ae004434d46fb847e082a34dc3a714660424085814302ee06a41cd813b038a04bc11e84a581fa040c0178068852b042c0bb816c84f30d4412841f784860e6a0afc4350a5a12ea023c1d7002200160eb869b000a011c1bf837d040e129413c8749003a1c9c39487cb1312057c084810b026a285a023c1d70d3600141bf8737094a0df434d800503ae081c13c86fb03ee2a6c1058295138a09043e7801f10fe01f423187af104e0484064811514ea011a37dc20704f20df437d473786fa0dfc2528185040e09e437dc295138a22e4127801d0f9d0a560e682990402076a13cc1cd084e2a240f9834d03b6076413c829504ba08e423182528d37016400242b7861e01fc123424f839a289a002c1d7049e00143aa875306fe0df44cf89cb0032057c0858109026f06a40a181c4800b0e4c12781d7040e1a6c09b8005056d1a6e1c9824f03ae0df453087570eb21bea34cc69b0d320712374c6e90dce071237dc13700320424443810a849f1bec0eb837f049e0044252c73902161cdc084424f83ae006412787490552042408581190352044c252850f028628cc0bb83f1038a0ffc1b9874b878e0e3239bc1a90e6e050c3ef47498e921d2c084810b0286221e0d487df82ee0712183c30702251e0e1e583e708511e061be86ee8df70e4c0eb82070f0204dc00280110df500165198a1f00120014085810902be06a450e81c506da0dcc07f8103046a01423c0c1d70726006453086fa8dff0b0404f46fb821604240bb81a902c50e7617080a88297052c1e343078232042215bc37f06fa2682127c1c900322a2412781f3054e134c54181da83ff12ac25a89fa83ef135c23484d313ce00644fd41d787020dfc0fb81d711b60e7415b41d786fa07dc0ff8381056e0e6c11f824311e60a640eb807f110e0e8c46641d78dfe1bf437d830703ad1bee3dc84630ef907de0ff8381056e1e041bf837d07361be437d88e5047a07a40fb807f110a0e8c46547818f020ada1d1c18514e10c1e26b8121152907fe1c082b703fe0c1c476839d847e0e6e1ce839b07460eac08984690a050c1e1c082b703fe0dfc46f81f303d208f4183811307460e72183c4ab13c20dfc46f81f3049e07a400b823d0efe08a41ce42b787020adc1bf88e307020adc183837d122e1d9614c842384022a4a15bc30700b30f4c0e68a0880ab0164000805483af0f4c15b81d6834f10ac21181a7087d199e0bd840c860f07fc1c08907060e0dfc46f4307872607fc183424f83e6093c0f44665894e0452204c115067712cc0a742b785060a0416c81fd04cd075e14181d705ca087c10641f787a607dc0fc8267048e0a0c15b829706e90c1e530837d12110bf614c81dc84cf0bf41838374849f08f450781d8848f0f4c14241ff86fe093c13381ff07020cec123883108120e7411e852f83f607a2123ca0b110a232c29784b109b609d412382e50f6e29a40be81508a5f129c268820b041a090c172852f0f6d102600f88da86770e040ff88e30676236c00e8666867707fc1c08408849f07fc111838104ce093c46d833b047e29dc4428379070207fc111824f11b60cec11f86fb04521dec133803100f6232c1be88e507961d9410782e5003a1edc0788a69017a04d40b38a2086770e040ff822304ce19941c081ff0446093c46d833b06f3007c418433b84460e040ff88e3026e0e4c12788db0df61be413388cb06fa2a3c47283790eca1e0c10782e502ce0cea3c1c2410ccf04e43db424f84ce093c1d1839b1515093e1c081ff044608a43bd826707de238c1278665910a294c465424f84da1994007824e8ccb07240078a4684cf07fc1c082a7055219941338a8d03da08f41ce4267855207fc1c08a8d03fe0e040e4837f04cd199615482a703fe0e0411188db081707ec0f544098392099e4718393151d091e121839c83ff2a6c12381ff047e0e720ffca9b111e0e04123878114161024090803b110e0e9c136820707de2a74105820d04860b943dc840b026a044c09684ab09be09c414381ff147e0b2c22a86690752199c13383c683ff19940eb81ff058d102e01a807b0a5e03c405e84ab018e11dc0234409910e1df43c1801700f623343ef88f304020e44015840b081202a2447ca9b0702091c3c082a9055a29f444782f3041a135c2348a7b022d223e37f86fd110e01ec3c1812102260e74255824313c21ee41068a6b02ce04d45404783838e1df44f488868f0307cc0f4823d15360e723b2c4cf09a6143c4f384dd14fe0fc2382c20f09eb149c139424795320fbc1c08aa10242091c3828a0b09ea23c4447801d155113d654c83ef07022a84090824709ea00741be8aa68e0b0e8c55044f5954a1f7c466424784da07cc4ee8a8914f207a411e834d1536082c26984dd048e1c144478781002e13d4543836f0589091e0f981e9069a0a9c4ee8393048e29843c18271050e0a2c50d80170ec9) (ReplayFast.packedGroup 6 0x1934328835707ee181c223846b14e604fc30c446b81fa05c430c444786e2070407e853f0a6611241f7840d07aa0f8422343f786e20d9c0e083f7150610321abc0fd0a9a03fc0d9833787f2181a052c0fd027a02b4081857b0a9a13dc03781c101fe06fc30c813f02e20cdc30383b50c9e096c1fc8651014a2914038808308f218a4235849f080605cc1ea8164814b05c409f80fd01fe06fc0e1803b007a03242f780a50266122408284a102e50cde27b8171020603f4056857b027e066c07983730386115c0d9833714e606ec064853f08fa01c41ab825b0896193c1d383c68a370f8c21f43f986e20d9c1fc8a830ccd144e0a5843e876b0dcc0e183b5078d111e21a865288670964174c0a5019201c209ec4f7020603f407980ff037e0db42ed856b036204f4309843f05d20f8c1f085f50c1a06640b7808705a21a0c2f28337827e0cdc05242e981fe04f430980ff06da06fc21e843f0a8e0dcc0e182e30e95052e1b3841f0c2a2a0a09ec0fd01fe176c0d881030ad613dc1b9842d033a0ba4308817505aa10cc2128447027a05042f5860f076a052a223c2d502ea116407f81c101e606fc539851f08060f541ed81630be910ce07f80fd00de0d9c3af844708a2181c07e80ff0bb60d2422c81030ad603cc289860f0282096c53984c30a3e10cc201451381fa03fc2ed834908b2040c2b580f306e6070c1e383a7089614e429e846b080610cc23783b704ae182a223c45901fe040c2b5806f01fa03cc1b983ef0802144c28f853514e604f40a085eb0c1e052c1da83a7088e181a174c42d05d21094037875f01fe03f428d860f073e1824301c10306e60db40808603040227f4012460382060404016451b820604041ebc38900590ba6216837106ce07041fc845508a210341c983cb085101be1b3840f00de11441fc806f06da06fc207843d01fa03fc1eb82e9016602c420a85e085d3103c1b3845107de114c08180ff0b720ba428d80af0ac2096c12b8601076617e2174c2e905dd16f608180fd0aea050431c45b981fa03fc31d80af0c0516de07e80ff1311146e08180fd0aea096c12b8639076618c2177c0fd01fe04042d980af0b710ba617782e90a0f03cc22d443180da032405043d7881e0d9c037845107de114c1b681bf087a03f407f83d70862141c30880ad0ca1141e27b83ef01e603fc0ba82d50802146c28385b708b616f40568347077a182a2dec3a7020603f42bd82cb076a193a2dbc3a7020603f42db80ad0af60b2c12b864f076619122dbc3a7020603fc2b582cb04ae183c1d9860a8863062c1b681bf081e10f407e80ff0b6e184c21887168b6f02b4195865289ef03f407f81010b7a02b42db445b88b605d416a84f687af0e9c08180fd01e603fc08086370b3219fc2ff85c70cfa1164195817505aa100428d851d0a0e0b2c33d83b30cee0d1c12b846e80df0db40df840f087a040c07e80ff0c0e2684547859900de0f5c286c13f0cbd0f5e07f85ff06da06fc207843d0cfe0cac0d080fd0c6e0d240da81010b8e040c2cc845701e62a4c539851f0a1a19ec1eb867d071219c412c82d309850f5e1b681bf081e10f433f81010b8e0b541eb84028a1b03cc539850d02060b2c2cc4a938202171c232c1710cbd01be1b681bf081e10f407e80ff0c0e268454785ff0cfe068431b81b50206166422b837303860e9c1e3867b0282096c08085c70206166407981c30276016c32f817100de11b423249a181fa03fc20b841313412a3e07e80ff082226264c4863c951b005c0284a8b8dca1a3411486ea950f062417b8a5d08861322054c39102f202a2233c23f143607740f7821f08ce2a42541c45105c61152540c29b053a0dd2514c21b04ba0872500c003000228a24f4c22f042d069e1cb81a6848f09741e989e907a6091c500828294ff0a2413941db838e076a53dc1f3071d29e608180ff037e0dcc1b681c3046a29de02a8a6f025529d6001805094df040c07f801500a129b61bf86e094d70dfc3584a598e560e0c38e4a5587060e1c3834a47820603f40344a3f947e1d0a125c10301fa092c0344a438d5e0c343524a3f861a1b8a519c38706fe1c0a243c6e106fe1baa15ec0fd020201f415e436386fe1d4219bc48709790cc60d0843484c706fc0c841bd880a0e42032c26300c904c601a80f114d201ec05d833101b904b609681bd02610b2e0a0825b0785028e0ba82d50146290c03742c785960d8c1634127838e072c19b8234824b049409381c48eab004409bc10b0eaa05dc09b4065828a019403c442b884a10ac1e5843e83d307a40f682d986960b62382c2f10e09289e19c80dc835304240d4810a94430bc413a435186a2114a394c3510e51272e1548a7685b30b644e5448584e6121427046d58daa287608181010022009250bc1910175283e38e8a09870e1bda500c2d7069a0dd21aec30b04350b8e1c98a1e82bf0d641ad835d082606cc0af40a985c602a24fdc43d072627e650f843e93ef003c06e43df87be06ac1bd8393087927a61978333050504de519813693bb28cc54342679466099a4e5ca3314a927165198a2086eb28cc1ba41c5946607124d0c8b90ca5262605786048a7714ec1e146758242044a320c3a9153d187e1538a588c13182432080ad0ce9186e03f830f017917be2e5861f0162186a02fc05f153d01362f7804d0ae1))) (q (q (ReplayFast.packedGroup 6 0x16c036803b047204bc2e980410bdd039607f80fd06da06fc21e83cb0a86107c1bd40cd814201c405980ff01fa02c42a18367067a0d0417682eb067e176430385d5019a01c405080b3016203f407f83410c0e0cfc1de85d4814b096c0a080f31409028e0508071016202cc07e80ff06e6070c1e380a306820cfc30383b30ba9028e0508071016602c405280a301fa03fc2a1837303860f1c06585e1033a0c8c22c8103020201bc079846f0a62128c21a802d07aa03f407f854306e6070c1e380cb0bc2040c2ae81c1037e0e242ef85c907b604fc0b981650b99029607e810101fe16bc16982d50ba20e242ef40a380e203f405080b3016203fc1b981c3078e040c2ae8257076e1752038c10301fa0dcc0e180a30aea01c412d82570c7218c41db83c680e3028417780710b720b540ba80e501fa03fc05185cf064a040c2ba806f01e60dcc0e180a50c0e0d04237835f0a7a03a41e383a7089606e407340e981420bbc03885b905aa03cc07e80ff0146173c19280e5014a181c1a0846f0a1614740ba81030aea18e4201837d08bd029605082ef00e216e407e80ff0146173c192836701e60294074845507de116a074c3b501fa028c1d380e501420bbc03885b905aa03fc2e7832501e60294237850b0c7216f41e140e7891a11fc17440cf889a0dc41b381bf06da0b0416483d300fa10a40678282819b115422983fb019a03861cb837a819b0d9c1b9825105761d3a052c0a301fa028419f8631014a16f419e863505de01c42dc82d502ea040c2ba80ff0b9e152c1b381bf06e60db4066845508a60fbc1fd84010a3a0d5c31681e504f20e5c06bc615087e10a2066c0a30b7a03f431c80a105de01c42dc82d502ea03fc2e78325020615d42a5806f074e032c16585b70a1614140d0847d0a5a033426283d9073e18cc070862e814b0dcc0e183b3078d01c607280fd0146152c05080ff01ae01c4052833d068218d41fb860681cb03f4051854b00de03fc0df836d08ae116434386070a2618f2038c0fd0146028417782d105a618cc31680e5071216f407e80d7020615d430b817100e211e424f810e81cb03f4081857501fe173c1b9836d007600fc501862e81af03f4081857504b6096431c83890c59029605080fd01fe028c2e78325020615d417780f308de13041af85310946281c271847f091a029431c83890c2e18b409f81710865029605080fd01fe028c2e78325020615d4177806f037e0db41df8141014a0f5421f85b7098a0e7c1d0862f0bde035c31980e181fa040c2ba80e101c700ec03840e186e60db411d81d5071d035e07e80ff0b9e06fc0e1808501ae00ec09981050c2e05c408840a581fa03fc2e781bf06da0cc431e843f07c218cc042829106fe1b32051c0a105de040c07e80f301fe06fc1b680af06861584052860708ae028c300825b01c210f421f842b07aa0e5c07185b907c20f8c2fd85f1063e0b4404384c10d92138c179828e81c703fc05080af01460d0c07e80a50c0e115c1b681bf01c210fc1ea843d08560e5c177817505aa0ffc08180ff0ac2180412d80f306e60db41c584030a3a11bc190831f0bee276c2fd40e181fe028405780a30c02029403785b7084a1d7c1cf86030bed037e29d844a81a306fc1b683930855028e07e80ff014a181c22b80a302060284057854506860bbc0378373038604041e383a70196112c2db853d064603441eb85b881a3040c07f856101e60b542378257076e17e2052c0ff014202bc05283b50c01029607f80a1015e151406880a507f216e2052c3a7020603fc057856104b6050422e834305de03cc16a80a501fe151419180cb0c09034605080af01fe0d9c22a845307de037c2dc80e10646181420f80d081c30284177810301fe02bc2b0825b0686141a06fc0ff015e15141fc40d181fe15140df836d06460c7c30285fb019f0f7421f40a588de142c1e140a3820603fc05080af0ac2151417780fd037206d407280e10c0e0ed41fc86010b72096c05140a181fa03fc0528637014219ec06781b5076a181a067c0ff014a17fc07e86370aa60dcc0e180a10cf60f1c06588b906560e9c08085c7027a19f416a819f0206166403780f3076a181c1a4844b0a7a11bc12b83b70ced033628a8402819706fc1b689fa8143040405285c7027a19f416a8175033e03fc2ff81030b3203f431b80f3037e0db40a0825b01ce22e421e843f019a028406580cf148903362a980fd0c6e03fc0da814b0c0d0286071825b0282130c0dd80cd01a211f4245806d01be0282071c14101c5039e0a082d502ea068407c80e381d2039c07181bb08fa122c21840f983420cac12d814105aa05d4261835f01ca038423f806d019203e209ec19f014a04042e384650279067e052855301fa18dc03780ff037e0db422b84590d0e181c45c841f13f104f60528337033e04f408085c701fe17fc081859901fa18dc03780f3037e0db40e181bb097612f423e848b06ae14b424f86710cbe13a433c8355087e22e41c4832b098a044433d810504b60e840388663007604ca19bc55301fa18dc07f81b5066d067e07f80a50bfe03f431b81bf06da067c0d0866f0a3622e21abc48b08fa0b4c219435587aa0f8445c832b086904f6081850d0b310296037810301fa03cc07f84f7027a02b40cd854d0af602941aa835b06b20b4416782d50c96) (ReplayFast.packedGroup 6 0x1682033c40507190016051806700de00140e5836d037e144a002c0fd01fe02fc03680a10146019c03786dd0dca1bac03883a7089a1bc405880051516035a002c6eb037e1b9403883a7089a1bc40e180b3000a04aa059c6eb06da06fc21f86e500e20e9c22686f1016203f42a4814a8163047409086db0d1a001600a800480e3107420f836d037e10fc1df86eb06ce040c07f837308aa10141c580b100e20464090868d143e049c02a40b18dca1bac1118a0d0dc101c637686e506e6033406b86a5005e291c53c81f304f101be038806f0336019c05180a101fa03fc05f806d0dd60d9c05886ed08aa0f3c21483970dca1b7405980cb073e033435280d701bf00bc523823d153d035e07e81bf06e60db40e18239025e1872066c243153d032e1b3810301fa06fc1b981c30ca615f43108325025e00ec24a805b0486094c32440b38336040c07e81c307420484329857d064a125402d813a8163028c07e80ff017e01b4375839308520f2c3c0406f80ce028c05083bf06e20704058844d072601bc05880fd0a96032a058c07101fa18dc19281030aea152c03380a3014203fc05f806d0dd60d9c1b9836d0dda11540528397083e1b9436e863d03420e7c1d0862f13c608e4121803b092902961e781bf06da035a033c0a3014201c403680fd01fe02fc0df836d01a210ac1cb80a500ce18fa052c0fd01fe02fc03680a1014603440df836d08560e5c03881030386066c0588325014a15fc09d805b092a00ec01e812f0c45029636e86e50dd6029437640678dda0ea436e86e5020603f40e1813b00ce15e4523802f0d1a2a2c0594067838604ec37683bf06ce0dcc128806714f61b7437286eb020603f41b9836d0dc208d453c82230aee1a34059c03d0c8102c637586ed0dba1b9407e8655014b0ea41cd40a380da03f407f80bf06ce1bcc05180a508a602c420a84130ca902c63e58636814b03f407f80bf00da1bcc37580a3085e1bbc1b380b10c6e152c20880a50c7d02c61b380fd082a104c2a68655014b11441dd8614814703f407f80bf00da1bcc1b681bf087a028403883670ca618f420b819b0cba114c1d380a3014a060c36f40a581fa040c052857c8147040407e85bf0aa205d41fc865a814301b407e80ff017e06fc1b680a1087a1bcc05180b10ca618f420b83b50cb902c60e1837301fa0db40df80a1087a01b407f80bf0de6028c1e386eb06ce10bc37780b30c6e152c20880b10c7d02ce1b380fd082a104c2a68655016311441d88614814718e432784150cb1028607e80ff017e01b437580a1014611041da8647077a1ca437680b1079e10b41d684290a02140c1cb89e108d21b9436e87af041502c607e837303860f1c05840a3814201b407e80ff017e0d9c0df837306da070c068842b078e1bb41cb864704a61b94375810301fe019c52b821f04462a2c54686e0814301b407e80ff017e06fc1b9836d038608f405080b301a210ac1e383970c9e1b94104813b0146190a059c3b501fa02c60df836d0a9e144c32c40a1847a01b407e80ff017e0d9c1b9836d038610b421280a1078e1bb422a864f079e10a41cb86e50412090c32186a50147129411c40a1885a10941b881c1089a0e4c21483cb081a03f407f80bf00da1bbc1da81c101fa06fc32b83db02c618aa038c06d01fa03fc05f83730386173c2ed854300e217741e380cb0bc2105437983b5084901c607e80ff0bb6173c05f806d0dd60d9c1b9836d00e21bb405085e1082a0e7c1d086f30ba6172c2128455079e10a41cb86e504721b740258a9f047a090c52386a4814303f407f80bf00da1bac03886ed0a8606fc1b6843d087e052c2f1842b07520e5c372839b0db901c607f80fd00da02fc03885e106da06fc21e8393087e03fc07e8543020216bc1ef83dd0b9a175c04386b680e30efc07e80ff0bb6173c05f806d06e2070421684150de61094226839300df10a41e5840d071901b608180fd01fe01bc0508071016602c42ae80a30bba050412d80cd00da0e9c07186070366037a071c06d074e033407f80a100e202cc08180fd0162157405185dd04b611742a180f3037e0db407282cb0a1611bc191831f0bc2175c21e843f083e0f72036c0cd01fe028403880b3020603f4058855d0146177412d814108ba150c08085af00de0dc40e081bf06e60db4036843f0bc20c8c0ce80e30c0e10940d9875f0ec20e7c1d485d30baa039c16882cf05a60b542eb85d90ba2177c0ea840d07ea08d4109837a81cf03f408080ff0b5e0dc407984bf098614d40ba84490bbe0fbc33340e381fe028403880b301fa02c41b681bf087e17840ce8323019a040c2ae80a30bba096c0a0845d00de0d9c079837308aa114c07283cf0852130427783970a5a11b421b839f0ba6038c11c40e581fe03f42a181010b5e0b3c16a85d907ee177a036c0cd01fe028403880b3020603f4058855d0146177412d814108ba150c08085af00de03cc1ea806d0bc20c8c0ce84350a6211bc16882cf05aa175c2ec85df07ca0fdc2e6860702de057a036c3d5019a03fc05080710166040c07e80b10aba028c2ee825b08ba04042d780f300da0f8c1f385df0bae05d416a831f146d01b61b681bf087a03fc05080710166040c07e80b10aba028c2ee814108ba04042d780f306e6070c2e6819902de0394303842b03660e5c0dd847d0276)) (q (ReplayFast.packedGroup 6 0x5be439807b116105960ae898282bf227c03d8858829705640ab87f68283123c25a413f927622940c28966822b061408a413d85ca27ba099c7d900f61f52093c2ab1459036e25b852880a7013c029833901b5047e10e821906960cbc18b4111800607ec015410f81fe040c0274077801e01dc101802881af08b406b40fb8cda189404a85c281f301440d6805281e70bcc0c289f081db0bcc10640eb849208740f4821881d307e415a81ea81cf0cb4199821a81cb0c2c06582470439038e15580df83120bd44f740d784620dd2069c317000903460c482f513e101b607d806c8143097405040cf87262842066c03313d1032e1cb835c814b00dc12540a3943a1d52050c25f03b101c618e8361063501be195843880db050412d83c480bf03f40808003013d013600f86e28097110c1f94009807a17da002c0fd01fe02fc08181bf06da01b402f80a10012046402a80a506e603fc05081030012046407e80bf00da1bac36e811d0db6005402780330dca00bc1b3804b019e03fc00480a1020603f405f806d0dd61b7408f803b00be001408085a30b2a15942ad834303620c94037404b81fa03fc05f806d0142002408c81030dd61b7408e86db002a013c01786a500661b9412180d30dd90026050805f01fa03fc05f806d0dd6040c0df81c300e204ac025821f14de00cc01786e50d4a088c3708009014603442d182410d021b8a004c04b043e06fc0e18071025601b407e80ff017e1bac0508a6f00661b9411186e10a22002402f86dd06ce0704081836d0412032c20782f1087a1ba4066829908a61144377804d085e0dec1dc85a4819701b407e80ff017e02840df81c300e204ac025821f14de00cc37282090dd6089c01d805f000a040c08086f301a215942ad80cb0b2903460df81c300e204ac03680fd01fe02fc02586eb0142087c53780330dca00bc36e836706e6033e06b8252819706c41a1819b00df0354248849b012603aa025c1bf038601c409580a100be01b407e80ff017e040c02585930b3e01bc53785630de600cc06586e4809706fc02f806d01fa03fc05f810306da012c052c43d0de6028c05280cd819a1054208859c819b166c20b85ac814b0334051806d01fa03fc05f86f306da06fc21e805f0dba1bac1b3845308a2013405240cd86e60db40e581c70469013608183c90099029602f806d01fa03fc05f86dd0dd6040c052804d8dde10bc026859a814b07040df837306da070c1bd83950dca08d417886e905320fa41fb827e814701b407e80ff017e1bcc02f86dd02061664026c1870dbd012e03880a10096013405180cd00be040c2a08367072e087406780a508a9033e1cb805f0206150403680fd01fe02fc0e081bf06da070c22682490de21b8c0678a1f0b4e10fc154842907a61ba2066c04d01fa03fc05f806d0dba1b94058ca9d0419028e02f806d01fa03fc05f86dd020606fc1b9836d0386034421585ab078e1bb41cb80b10b51013607e80ff017e01b436e804d014502c632086e48147145c36f404d800a0d0c20780a10076017c03680fd01fe02fc36e81c1020604040d8804d0aaa0c940cd80d50922126c27380ed01d602c417d404d814201b407e80ff017e040c02686e508c2121a026c1bf0386017c03680fd01fe02fc0e0810306e60db4103823501960134191831f05ce15bc2b386e9053210fa026c0cb000a06c41a1840f0142017c03680fd01fe02fc36e81c10206028c23d82f90122025427584b90ad211c429e816d01da0fbc1fe80cd088a0132051c0050362017c03680fd01fe02fc36e86eb0d0a0d9c08180f306e6070c13680a30936037c1e386ed0ada19041e08571097e115416783fd0ad1037e07e80ff017e01b437586dd01af0e9c069c0d1089a011c37840a380be01b407e80ff017e1b74002837106ce040c07680eb019a024404a86ed014615a2065c00503620d0c050803b00da03f407f80bf0dba0704192819b01aa124424d80ed01d602c606680910dda0344226816c80e3028401d805f00da03f407f80bf0dba00141b883670206040402a85570b06162c2af821f03620d0c03883250336035420784910936139c07680eb05f60be40668091012a09b437685890147034422682c48143017c03680fd01fe02fc36e86eb020606fc1b9836d03861a340978121014208e45458584814303f407f80bf00da017c0e181bf025e1bac36e868d0242040c2c1858b00e2103c2af819b064a00141a181010aae0704103839705f613ac24c80d3010602142c085870f06058a038c103037e0db421e86f3082a163202fc06d01fa03fc05f800500be01c437280a1006e02ca050c21f020603fc0df836d0386086c10b8397072a10f4379835114ee1b74375810301fe06fc0e1868d025e00fc090858f0bd610442f64071843e1bac08180ff040e088c54586e1002e01440ec802f0d4a07cc00e86e280bf03f407f80bf00da1bac36e80050206017c08c811d02421b6c3468015009e00bc059405f80da03f407f80bf0dba00141b9836d00e20284372823900be037c35240a181fa03fc05f806d0dd6040c0df81c30142028c09740a180e203f407f80bf00da1bac1b9836d0162028411d40b380ba1a92058c10301fe028e2308a6c8143004c1c081090db501c603680fd01fe02fc375837f0a321b82037c103037e0db42078415087a) (ReplayFast.packedGroup 6 0x1d0a042c15b0dce03fc0df81010e2a063c0c285c30cd602142f8409d813a0d8c399409d82d61d6c04e839f07420c4e06980fd01fe06fc1898191007202ea1d0ca61072e1d4438a869b0e9d0e7e1b881c1081a07cc1c8439b94c20e361cb82b481a70d9c069409d813a2a221c5c1030202004c10080268713000c000836701fa03fc1b6800501760c521afc21f13fd0d76131835506250d6e03d80bc856301f415843598e1e1cf434d873486af06fc0e1812f006229e2189c367037e0db40c8831300090d5607e80ff037e01fc30d8a1685630d9c0df836d00f60ac21a8c10301fe001c53a43198e72044a131c36706da0c64131433f803a1c7a19ec37306da08d2131c26300090cee50e832d837e070c095425186ce040c07e837300d204e4128432385ca05f4002431b82d61bfa183c18b030e220a17dc03100660c6217cc2f9114e0c6c4d942f985f226ec17b88a885f30bcc17888ac85d7072c51842e78066003214bc33505450a3e14b828e85b3061419d811485a30a2c242808e820f061425584b5022a041c0a742478516091a162c2c505e60bd44cd42c5934a0bdc4cb42918522224c44582f111110a4650982f705ea23e2130c261076e051a147c3cd0505084e19682d706960dd2104c2091435082e112820c8413077416c828283ff08bc0ec40d78062035a036c45d00d907e60e5820881cb0e5c07241d5802613c20e8c03903a9066e1bf88ee8327123c0ff411f803e0244136811f0416066a08fc11f0326066a08fc11f07060dfc0e889c903f225420e8c38306fe26fa08fc01f023d066e1bf83870335047e1c18387012209b408f80a3041607440f588f2823f072c1bf83870146047c1098a711185082e297840b03f60d341c882db058907ae0e582ba83a3024419188f68337028c477419383f606f2092c1cb148103ae11f8a9103a2082a040c0eb024a020419e82e681d703ac0c982d1026f0e5c0058003026e0a420c9c0eb072e020419e800b070e287c0cd408186fe0cfc144833f03d60bac04082fb03260be41798a7f09b6129c14742f981d6000c17c82a904e2136c253830685f3103c005897b05f2284219fc19310050bae175819312d9020600580eb072e07ac055800301010bee0c98926810309b409b808083d70bec0c9c1eb024a064a0f5c003001603ac13680ab0102064c1cb8137826e059c0df810b143e058a0c9c38706fe230c175819303d623bc47d81e505ab078452941eb870e064c14480eb072e0b541bf833f055209c426f81ea867f002c19f43438552231a19fca111225064e075833f072e04940c9433f867e0e8c00186bb026d0cfe1c380eb00160e0c50f87e6867b007c19e41d5872e075219ec2d505d60e1c1bf833c85a303ac1cb82d085ab0e1c075839705d6002c001838305a90cf609288ee86730dfc4a042d5943e0cf2168c00b142103ae07582d105aa0ce40018387026e06a219cc6f300f61b6216ac01f06720b4619f80eb070e0dfc00182d105a90d06434807b11550cfe00f833f05d60e1c466871f000604da19fc01f111e0dfc1758940867b23cc3a6813681d70e1c0758003067a1cb409b88d8867b0e8c07583870146232219cc2eb06fe270a075c38701d60ce40c48a708673062417a833913da29fa19cc37f0fe50cde15487de86630dfc4b6432593ce0542191c8f514fa037a190c18913e50c7e1ca83c6863b129c48b431b85ea26da175c26d05d50bee1c388d285f3261c1cb897685df0bcc10742ed888612b2175c0a9070e03ae1bf80030e4a04dc46940db81b6106a054c38706fe02a4075890484b7087c12d42e986fe244a0e9c37f0f79066e1c1819a815302a40e942d380160b8a12bc3831239074e16980eb05ce0ba41bf838703a607ae12b88c283a70a241bf8007098e137c53f8a5f04e20b9415381eb03de074c10f821b072e2452174c2e706fe0e1c461838706fe07e447d42e786fe0e1c16ac83900f62232169c0eb03270dfc1c387e481d703ac048819305210aee1cb8a1e81d70aec075837f00060b4609b86d700f61baa075c0ab01d50b3e426807b11310b2e45a807b10f50aee0c9829100f6000c09b82b586da06fc1b382b1862a0a560c780048523000c14a428f80060c1a0c9c193015302440544279800607b212dc2f309ea03b212cc4df14bd095e2558185022d092e0c489548493089408d89fe824b073c00180070249064e1c3819284871394158419382d6090a069c36d037e064c069424386fe090a123c15b01a1090e00188390dae04da118c16b010108b608e8a4e844f051c1c640eb8016000c00381370386029409d8249149203aa0f6ca1d026d06a6420807b112504461e48110823f0e5c5084111880a0fb2075c249072a03ac0f6837b023e0d9c1b88758815307ec054811082870bdc10640d781ae0dd41808216824b042c08481a902ee050c0978a79024903ae1ca80ea842706140c488c884130e5c26a419b833620f20fcca53054e07b411e84ec83d3056c0a641e585e6083c2938a7e83ab0c4410d41bb8312251a0dcc2f313bd06ce468807d105d06c642a807b113506b60d6807f00fa20a20d6c88b00f620da0cfc8df00fa20c20cec21f10fd066e03d8890833320c403d8884830720d403d888882eb061408a84b30a4105ce0f0849282df05bc03f807d105505c6482807d1071)))) (q (q (ReplayFast.packedGroup 6 0x17402f82fb01c2002400d86a880130cec000800900361a9a004c0010012006c35a4009820603fc0c381130d561ab411286610012164a089c01b00010386000801b0d1100ee131803b01c2044c069868e8227025453840e184c6034c348403b84c606fc0c880010076006c35480a5003e1c7a01dc263000200ec00d86a7014a007c388403b812a00ec070410d891e27ca01dc263012a00ea084ca4d064a12a201dc001003600ec0df81c3025e042435880a5003e1d12084c22b02421982070c0e10e6902c6003835d037e064400283cd039a070c1bd8395042a291c09d40af803e1a5204ac185030e1bca042c10301fe165c01f85fa80a700040e080fd01fe06fc0e181010e361af436e8189019216cc2e780950bf9000600080530109022608d8112810b000436a405d81fa03fc01c810d0179005600a80ae80a70e0436b403181021c8a000c38b0002014c507400180ba0cec1588031000a03f407f81bf031e02f4000810880bb00c400280fd01fe06fc0c7808506b500c6029805d0062017c09886a88063014c02e807b021a00c438e872106761c3408180ff0112006450c869102521c9409080b08113017403d810d00a600c438e872106761c341728137002e0e240448690826f014c37b810301fe2864348811b016204a6114872481630b94058410d861a0c44189403180a6017403d80310d220b9407e81010e42089410684d309ba043401a809f0d520a9c094813180a60af419f41298e461afc144826e821b00c439086910e1a0b9407e80ff017602260be8a5b0e4900c601880af002a282202ec05d056a0224069c0330167003c057c33b021d02260298089015e1c72044c0530d2201741b3836d062e1c3404481210e49022602980b30dee06fc0e1812f003207040df810d0112058a059c0530d220ad41cb81cb037e070c0828129020a014c36f81c101fe06fc35f81610192179c0ae8a1f0e5501760df80530dbe1c340e080fd01fe040403e805d0d220cec35f80c9013e09dc50e86f702c2046c2f385b1010e17a2057ca1d1411020e009812480bb014c15e871f00fa07344eb801d0d51014e08180ff00a60af402e8a1d0dfa1c4404180ad0e820cec05782e5061e1b8c0c281510a2e12d408d89e10d2a209c10640ad837e0c2c002818f010a0d52041c05d00a60af43888a1d0dfa09b40df8191000a020c51f822d0e89020e056835c80bf00d41aa405d815e020c02982bd013a000402f82a700ba094400e8a6b0d550176007830b061a000413681030202004402e802d095e12d40f789d5091e00740598a47047a078a059c2e514861a2435183210d6902be0df8005031e03f4029807d01fe02f4056c001013b040c0808024810708040414085837e00e40c74083820604040418001004d020e029807d039a142202ec14d02a205f4002830b00ba055c36981890d6d01760e081bf03861c240c486da80a705ac041805d03be0dc41b3836d0582017c057807b0546014c11e8085010202b43b1873b0552286c0f781e30996279c26e815106460272056c08506da0dc41518367015a05440f4817d0d82001410881dc815b06fc25a84df052a0272042c1bf0382058c1b6837105461d5c04286ca80a701740ef80fd015e001c081806900a60074357405380ba077c1b88367058202bc03d80d3000e017c04180ad026e0e5c10e82e5013a014c27084b7029a02cc0c286ef03d21ada056c05d03be0ac40574053820606fc056833b00a502ce0a586f4815b07040df81c302a212d424784df013a1b9c34c89f30d95027613a827305521d8c14586d0810701740ef808300f602b2041c16b01a601740ef80af03d60ac202ec09d010601ec02e80d307960e34528409d810601ec04e808100ba022439740af86e20d9c07e81010dfd020e04180ad86e20d9c07e81010635020e02e809d01fa04040e4809f02d60a9c05680af0626020c15d83590e61020e02e809d01fa04040b5809f054e02b405780b3062607240988289070e020c138815309c212dc0a8817d000a0aec000836706da0c541ab837f021a1c0a098c3130da21b3409886c90d361aea098c001038206fc0e182eb00661adc35e868b030a038609085168167072400680b301a60f2c09880e1071104c60df818e816703f407f80b2815f03f407f8089146a02bc059c0bb017a05f409e40af81120dcc1b68001007208e40ee40ad820203f404f82a700ba02741b8836701fe06fc1b9836d050e0a8413884e1096e05440be8089146a02ec0988313007229841c98253084d02261cd80d2810703f4080809f054e27aa02ec37106da0a8c02e86c50d9e020c0ed83830d81020e36783850d71017602e808302ae056c50e8706810701ec04e810301fa0404041874d013e0a9c0a684b509be09c414481d50e75020e03d80fd0202187c04f405d837e07040b1836d06e20a8c04e810301fa017437186ef02b60a2c2c88627056a0294059405d86da0dc4151809d01fa06fc08080af02b61d3402e8083011216ec056818f0b8901760ad81570e0e0db41b882a3037e0d8c02e829585ca0a5202ec0ff01fa175c081856706ce0db43068315014a0174359436386da0dc415182890e76076e0f981da815f06fc0e0816306da0dc41518103020202bc144828b0e7607543a640af81fa03fc2f98627015e02b44f8409d813a) (q (ReplayFast.packedGroup 6 0x516040813d803e06ca09dc293056609fa09bc2e911cd04c617982f512f902fe0d180be825f228c03d8862811b025c0464129810205ba077c1b501dd024e03d8092822f002c1bd411386a61152044c40507920fa40d58110809b0224026410f8702005205cc0b90199042e1c087cc81df0d240774109870e2592081ca97121d04061c3885481ff0e1c4c740fd917603a61c0892681cf090c25f40dd865e0d2c01940db870e2182060c0db02a102961e88284814329340c580a4811f0c24066408986ca0dbc1614079884228e2034c039060a0d941b0823b042d010601b804080c3097c1358068802f005c0ff404981ae29a40d280dc803300640f6402b866600ca014c2a904e1009e009840b08461a0429782d706660d340508032802b00544a8800303da0e144614015802a253414c893500060e1c0154015810224d4014801f050e2134167807d129a249c00a8941004e2524179827309b6138426884b7009201844aa806b83120542030c00b05de08fc171894e80930a1c426807d129a249c167802712920bcc13984db09a200544a08081126a1fcc001800712a2056c1688789007a0764060833500a2083c12080730f9100f6143825a804f213403e894d010224d449387f3059e000c0038287007a2544123815b12aa0e5c07380c1054607640ff82e1043e1e24064808f090211d4022806b004d00f600582bb109a01f44a689270fe60b3c001828700c10056426807d129a020449a89270fe60b3c0018287002a00f4024806192aa03440a981570216230a024c39714c100f600a884d00fa253449387f3059e001c4a8824712aa0e5c07380e905450056426807d129a020449a89270fe60b3c4a482f3002a25440ad82d1007a1e2200ac287109a01f44a682cf12920bcc13984db09a2020449a800305360a7400a82a7057e00cc0f881d9043e282a00ac1f50d0200540f3402b83da230a014c089128100360e382010026108c28c802b005209a40068061009201e207dc0c5017a069451340d58656068406a4079828a01e2072c381115501be0d0806e81c326540c3892e81af280427c40d381a602cc4a081230f0d034e477877d024222fa059c11d02361e72058c3d105720a12057ca3d02a102b6178818704e6136c2538116814b12ac24780b4813f0e1c4b0409d813a055c0b2409d90060564410409b91860dfc45e4095870e2662049c0f1013d022600184271512292c050834d007d00f600181f3084e2a241a6803c810f0e1c1c088a2810b061c44d4001879a0a64000403d83b208cc01e405f915e0e04444405d8702221202ac37f1209014e1c3893280030a040008208809b000410940438002035a020c00101c900fe0008a80807b00044ee403b8002099a019c00106e900c600081c4805700ac04d81790739005610f84fa80130f4c13f4005847e2972000c38b002a0014000837306da08ec0198008802b0cf40024001800a00041b9836d003e006c39786ab143a02941968237001e00bc0874005800a000408180ff02020cec02a80150d26024c01e8031007e010c2ab4031820603fc080803d0b6201042aa4015800a040c07f805500761a4a002c0010036001401881d10002005435280a50099005600280310002005401b80ad00a61aba00ac001000a00c406580150d5e029405840158062000408f8015014a1aa200ac001023e0054155871e802b00c4002839704360b9400a8001003e1c4413a84db094e287404486fc80a7047c35440158062005400081130d1202940574015806200141cb81cb0066005450f8a54806300c408180ff067601541bf869c8063014c112803080a7000419d803d012600ee029803a807b03fc08085b5020604042e0803d0ab1014e08180fd01fe014c2e9803d0aed014e08180fd01fe010c020855c8063040c07f833b00aa000408087130d2e2874380811b0076024c01885568077040c07e80ff0c3a172c01f8572806303fc08085b1007e1702004c015146500161b881c101fe06fc1b681c3032200ec0298163054a0014004803100be1c6c36e86bd0e32062402e405f81fe040404a83830dde1b3c06485fb0b66021c2f8405d81920a342fd403181fe1cec38786e10d82056c04a80c90be10026002826300a600ec08180ff00121cec349870f0dc200cc02a8a6f023205d437c4009800a098c01d837106da0a940df81c102c6014c0c88031001200dc05980850d3d00c608180ff0d6e1a2c36986bb00aa061c08c81088013098c06980e0800b00ec1b8836d054a06fc0e0816300a600c41898191000a0d9c07e80ff0176017402f82fb00121a2c34f8693010b1a84094868e80a700ec52c4031807606fc0c880050382000c1a8803100fe09f413d8163013a014c395872d0e1a1a4436f86bf051a062c042867280a7000407e810100a6025409780fb0d9e1adc3698159021214dc35c405380a61a3a097c00505ca000407e8101012a03ec0ad81570dde1a7c383819313e502760df81c10062058c0c8800504fa01fc00080fd02021c7439d870f0d8202540ad80fa806306fc0c8837103820db414f803102c604bc39d870f0e7e1ccc360818705160272097c0810eae1d7438a86cb0253061c146809d82b619aa01dc03b0626000c04e40b1803e1d0a018c0310e3900ee0df8191000a00041b380fd01fe0db4058803b0176) (ReplayFast.packedGroup 6 0x19d4469406d839a275c05840458066011402e823f02d60e8c46c80d711ad011601c81cd006a03c44eb80a5006608fc0b5806905ca083c26784fd008a23641d788d6808b07441bf823f041e133c26684d309fa11cc4f382ff0f0a1fac1128a7102fa06040bf814d075602ec0aa80c700da0112034c1cd00d1035e22182f7062502960198039039a003446589d7014a02c60ad82da814b232c11f88e9014a232c4748187039a05ac473844302760b9403440a580ba05ac54388e680d329a406b8041834a0642019c0fb05f603ec182803901f600cc0a5804100930c1c53840418082054a019c0fb009200e40e6800d13ae0c340ef812100d2029405882b3006501a603483cd04ad04860ef83ef024201a61868283050a0b5c164834d00d100ce0b1830d006e0a3c202803b0066085c132839082430f3400f824481f703ec09080fb119e0b6c07d8039039a275c0ad888f1205056e0e682bc81f7012407580490072056407d804102ca223c0a9c3a3112503ee01b81cd061a03c407d82a50325048600e87ba81d700740e940d9834a0652024c00d11ba003401c80490082011a024c00d1196223c4744047803a1eda01cc04905ce012446a8049118a00e40b58919111e246c023890e8073012447e804911aa23140ac800d11c600743df80d901e200e4447891a80930124006837906fe007c41c409b803e210202ac17b07210126024800d00a9012604d800d117a01243ed828901d605ac46340eb855203aa04dc16b009208fc04d805d13960e8c46b409b801a012411f809b02b604840a9816f05d5056e09b82a903ae0a4c075c27109b2136c4ea84d101d50486090815391ae1fa448f82890159048611f82a902de236453182e5150a29c204dc31511ce299447481d711c10126024804b801a026a024c04900960b6c467404b801a012c0b2800d009603665388383030a0c1c44881eb1125012e465888502b2061428b812111c1012606c801d0092233c3dd831b0fc20c5c1c188ff051209c426c84e10a1e12dc0b38135142a0fc44f5803112060ffc0a9815a809300740ac80490fba1ed414480f102d600e446b88d9055209c426c850f009501260b5801d02b201243e180f100720746447891e80930aa41c180490f621f04144827109c212dc0f58a150f8901260ac81cb01e200e40e880490fd507460ac80f100720aa4144827106fe138425b8a151229036600688dd0396056400e87b701e200e40b580d8807300e40e8831101f5036647388cb11d201260c3833705ca29a402480d701b2064218dc2a9062f05ac480431591be0aa4473404d809a0b241a780bc8627062c09d430980fa08f2182c01d003e1eca17fc187088604ea17dc01f10690bae00e87c480970aa402542e983160cda173c01f1075023e126808e835f046c2044113835e044c21242e394d205b202ac05511bd0a4e14487e484d70e641bd425f84be233a09fc13f10cd082e24e820a84b7110c17b84ac83ff07fc04d40af888602ba09bc22b026d0916122838704d5091641e83831061058e0b1824504b62382122c383070e2442097c245035901e61498078825304a40974277839a28ba026c277009903d607a84f285c30e044d642db87460172168c38110ed0a3e03f82ff051d0b0e33a88388583275c3c542bf932e118c3d042bd861e0a9439342bb89be148a15cc035038d0ad61c0884c85630e041a0415f8702057a152c0d7066a0122014c4df00510a861c089b4853f0e044e0429b87020e1c4d340958702025214ac38113010a3640384630ecd0a0608d831884ff0e041c28982838f071c284427d87020e144a8427b87022042137c381103d09ae1c28864819f073406742698ea6258a133c38710bd098e198895a807b146401e842284c30e1c4cb425f870225da085c387021509761c3898c84b70e144d4425387022662128c3d3072e045a125c01f10a907fe1c381fe848b02040cc4243870225020d3c455034d090646d811f1065066e0cd88da847b007c416423b870e0e044ce4239870e0e044314237870e0e044b0422b870e0e044d5422987021e2210dc3811299084e1c087aa84230e043c842098702254a0ffc381126907ee1c28381137d07d61c0879c83e7055c16c41f1870226f20f7c38703d107b61c0896c83d30e044c841e7870226e20f1c339125d00ae01582c900110176006805c83bb078451041db83f614bc130838e82771324107407987a204ec203807883b3055c0a6416f847e299a02ec05d070e05ba02fc05f003222841bf88ae828f055c14489ea822302240b0811080cf051c033402b84ba00aa06ac0d5092e01ba0eac381129d072608d8736838b0e1c4ad41c3870e21120e0c11d02361e420dfc38712b906ee1c08986836b06d40dd824b113106ee0c38185116d06d649389870316227a0c9c1930f9d05460c4814e807709140a84009807600220d9c013049d06860d089230376225a0d0c1b30342062c4b941b3913a061c45641a3819202820d0c189030a251a0c9c3770505063e0c380ae82df0dfc446416586fe234a02ec05d114504fe1c38840810b04fc0b2818b01090596385889482c70dfc1be838111c90486090811d0ef505761c389a482b70f2c21d83ea82b3003c0ac40dd85b609a406e415983960b9a027c04f00a204641af4151849a00ca0a5c01f105d))) (q (q (ReplayFast.packedGroup 6 0x120c15c8995051202340a34047936e25a40e4804681a323dc01ec03d117d010601780410163203c47689bb127e25ac0ab81870812046c3cd846301fd01060178041128e008449e82f10fde22fc4918157016201740d080c901a212d4144848f125e27cc23187868163010401788bf00bf0e1c15c892e808304e402040478f32118c12e4041804200bc02f8041102620543fe880d05e2011a020c05f004200bc02080b100ba01c417c81970342026606e806f0f1a118c0e2406f80b6055c1c08107048e0324337848f09be12c40bb8161035602d405b82750a4a19fc0378099083614ac24d80ee81630084017804100be02c4071c3870572256a058c157030e13fc0a7405f805e0084020804f870e00344ca404191ee00f647582f1119a061c50a84b50962278410683a511dd00be01e804f005e007c0b5884a805f00840278041007a0174038805f02d6040c0c580b105ee038c4008517023600bc3b440e385ee062c07140b181e202c2081c01f10e9038e06e80e3005e1e3a071c0c9063a12c2027c041007a017402780fb01b3232445d816b01c620b2027c03d0082008402e819700e2013c0b580d905ea062c2a9810301b6043400f87d0821b0bd406e801f13ae1db2081c2f502061ffc09387d282070bd406e801f04ce118c3b840d981b2036c05040d9803e21c206bc23f110d013e02e816b009e0bec00f80c7105d013e46c890310820aac529403d807a013c10d88c0809f0084020803d00ba01c402f8103027204340c582f7005e013c06b881d01ba1e92027c81b01ba1e8a017c9d7005e01cc007855301b2013a086c3a312fd035e11f80d6820720644ba826102ae073c16c811b057d017e010804100e20a443f1888b121a062c0cb88d10aa628544eb84b5021a1dfa01ec0410042017c081805d0272044401e89570ff2256411f870503ca0a1c2118938807b272c11f8387007a24da088c387001a24c2081c05f0082220446388c90552037c45d405f8042010403680710272065c02f805d05e6036c081898b100a062c06e855313ae1e4a081c9cb055208fc505821f070e09a4100896281b7041c4f084df02e60bba02fc05f074604c44bd897905d225f2043c2d509d9014e467890312020aa406f4041808205ac0438035038e01b400f81c28083021c03680210272010406d801f1095010601a81c700820b94029811102061fd43fd816f0ff1040e081812103b212d426f8a2114fe0aa449c4121925205bc495410392b224b4081893a8223252c3f889251262040e154814681f705ac00f82b481b7007c424885110a605bc42740878272021a058c9c712ea07243d0408780da00d404380b1038e007c06d40f188c60982058c08700da05ac058404181e200d40208a68816300d40e380f1026a059c05882e502ba0e1c4d1899f008e257a043c087004201b401a81c702d603ec0818101803e0402081c0c7003e04fa07dc01f04cd031e1788a15147612d40f089e48143007c42d4087804201b401a80a1038e021c063888f05e206fa012c073001e0092063c3870167007c43340a1826a00d40788167038e02c41728087870e021c447895d12ca05bc4b14087933626c44d7823f0552298a036c1390015008609c806d014e079c09c806d014e00841c080a112820e0404340a188c607ba043c0b3014101b609c806d0016020c11d406d818e008409c800b07020e1c04189ad070e0e04043880b12c2058c0ab806d050e0342075c16b0ee5037608d81a28193055c0a840c78272032406381ef014d03262318139018e029c01080d303ce0e04050c81112821e7445589c301920282063c021010604e4005823b018e04e414d800a818f04e40058137070e0e0445189ad007208da062c8b50f56254c41189d3017b032408d80a185ea028205dc7770f2200e43d64021804204e405d81390016008415c829a817707c4478409380aa05b2010c1cb13ae008404183a700aa05b4033c163037a080c0334075803e218a02ac05502f6080c1134065870a00b61c088788047055c3ea4021806e049407880bb00ea0c0401b802d121208640118021012603741c8402d80760194102802c80eb00dc07880bb024a08544848135004601d418f838e81770314020c041017902c606289c5017902be1d284da814f076c005800d0335029601281790061004e47a81d711dd00060098000813723dc466888f117d012e1be88ee80930b744774047830e0bb2016c0a7005900e617a8189066d002e0198039008e01f402482e704da0c2409e807d04da012c00f800b035a06145088171072e20d411f82230e91012e00f807d04da20fc128883503ae05c2024c033008e09b400680a4808f00340198047028a232a023c00d0066012c024801f0102011a024c01f001a00cc02583a3033100e6019800d007207fc03e814b00fa01fc024809a814b007c0cf40398066003401c88e30102241a01cc00d0066012c01c808111a20e8c00f812e80730034019804b0072007c0b5883080db05a4088404b917a020446040398072020448688d10102242c0c38045008f0e8c0d64045855e02ba01cc8cb11d20c544738187015d00ce00681030096003401980eb008d00ce0198039001a01140e689d706f2007c3b582250df6135c23482c2808b02940198039008a07344eb806d0ef2089437d84d708d2) (ReplayFast.packedGroup 6 0xe14005804a8027004c01088ff07022722010c00703b600dc09c802500fa00841e983970616032c10e8a29049a00ac1b481a68043001c012807d00fe076c09c802104fe076c1c089d1139a26fc4e781b5008a21e2012c08302c5008600588f28027004c00781eb001a0252009c00f03d6001c0ed88eb00b2002a007c139014e0e1c053800f000e0f340e6826a801f00340ff8007001a01540b6807d02b20b841c0823703921e5a003c1db001e004c00382d3001a058a009c0210026003411b40218042029c0128039801a07ba012c00f014e00341c083a3003e04a200bc1eb03f5003e09c800f00be003411d400f8272003c009801704be009402e81ed004200e423182368073070414a82f3047e0c62012c00f00260ae411b401380162332007c00f002e00fc003805d0026009401c8243007205ac01d822d1322047c434403b830a118c069851680730bcc45f88ef030a296c3be846302d60902009c025002600e40f182f300b60614083803b0492123c4f084df023e02d405b80ed0372124c1398a7f064e0d141108747059a03d40db80f68073004c23180d30486004c16c8157007100fe09c803e807300e43f7403f801e00fa020c1fb009100fe05382b903dd00ee4c881d7132500e640881d71029004e00988be804b0a84475400f8272003c010c00d03fd003e00782db0572019a007c01700da001c16d800d026a00d40108073001e01dc01280a501f205e40c6823506060b8a010c00d012a29c40be802905ca0082014c0350186044c515402184560aa4531823f0535005e003808303d6058a003c021000e003400b823b11a202a446f4017801a001c11d80070272017a003c1db000e0084040800d0072005c4ad8081125e26344ca82f101c2201c0ab8409029e06bc08c84b50f2a27840ce820c802f008404080291262248449d8017010a00ec3f640298042020401480ab058a01c40cb80850272020401f895d12c6035c4b3403f8102036c4cd806f101100a6010808100ba01ec0148253018e02ca01ec381003e21ba01dc2f102ae053c25a89e109be07741074039800e008401c803d0042001c01c803b007e22ec06c834301bd00fe0558307000e0bd4010823100a6021c04488d68077017403d823d00ba01ec0a5801f018e060a01cc8d9119223dc1d1801f0351008e00f884e802b007c43b4007800e00540ff4017810201ec0574015800e00540458021021e27d2003c08b0042008c0038017046e02040f4813901020e0445189a70072013c4d58287070a00c44d44029803e06c200bc08103d20e0403d808100e9001e01180150116008409c89f5050e00a40038017034222744b68a5f023a199200bc381113e06d44c082f5066e007c4c2816b10b1001e00b89f505be08bc0018007011e00ec14b82a300ae01441b583010292010c0958063017d00a6010801513ea0a1c011808b009e00a407281fb0077023c00b89f505be001c14e803f007602e4030402993ea0a1c0278029030e0e1400f83810081013e12c81068083005c4fa82df050e22cc099829d02ae00ec4f882e5019900a6047807b002e27d41c2801f070221e40fe803e8047022c010808105c2022c0dd808b009e008400a89f5050e022c011801f00520e040b5887c80530e0445b89d30052041a011c07b003e0e0443e401581160234074808b011a090c0458139011a010401180910042022c0468014812307541c088990072254a046c08d0046022c04882110702227c05e880281230234011808b027202640e481f501220e043bb877305ea0aec083409181220e040754099813207d405883810176031204cc187035e055c13d8187035e055c13783810fb200e4062408d8046022c0dd808d02360e0441281f3116d008e04580230132008400ac38507020054018895080830e044aa402380820084045802303ea007c03d83810ee5008e03d80ab004607240f64023803e057c0c381af0702008a04cc021011604e4020844f013202b2057c01f108902b603d82c7041208a40ea807b088602b409680d3108e0ab433440ad888604b405582a90cd2048c00f82ce8133008409c844f0082022c09680ad0162084c03d82c70132110c05740b187021e9a057c669031e0702056c0ad053e007c0558381059502b608d807b058e02643348443015a007c0e4896e815b01ec168409981560aa415682b0812f007c42940418042022c03d8040811b0e043d6408b8272029a044c2a90926282c0578a5311a5014e02988ea80bf002c476404792c624844b382ed12c900c609a8169011200c2020c3811386007c43e402f870e0b82010c1db005e02c4017802101a201044a387ef127a248c1788387125e118c3c3804700ba0684064814113e5011e010802f0082017c0684041804200bc02080d107de011c02e807105f2065c0d0808b011a205c3fe86c70d86041c529848f13c2137c05a80b714ba050c5118329068e095416680e7023e0724146408d813225cc0ab80f305b20a2408d899508c61e7a045c9b7101a01bc4b44047804200bc02080d102d6011c40b888f0ff9011e0558047011a037407180ef08c60e1c178895b02ae0e040c381d9147602b425a84b1012e0a2c24185250116035420c40ef8f1a02b414482b90f29038e42b876f015a118c144885c81bb0724071408d92e621b40ab81d9096a)) (q (ReplayFast.packedGroup 5 0x2400d87c70022004a00bc88f002a076c05188f68003028c000400981460004051800903b60e141c3886b0eca217200ac1db03f61d940f74007800e2892009c0070249003e0098007800e09e400780a6800f0e1c00380150eca076c0fd8105000100560ed8105000207a2004c0010011001e08280068027275c0e6800a801f04e4001400b8146001a000c001000500160028002800f001c001400983b620ca001c0090006074c0018009001a1eda004c00d0216000e00e800b0006076c04d40038006076c004800b001e004c551819a80271ee447888eb03ee23ba007c1db0081002e0ed80388013076c00481eb009100260ed8016800707fc0018027117d000e0ed8242800301b4001800502d600040804003800e00140b5800102960e041c2800f1305000600280070026033c00580010006007c03e82b48007001c0028013019e0004005801f002a001c03f805d00fa08e406783d1022e01f4001802107020e1443c8079001100860108175022a12ac23b89e1005a0bf410f86fb0fae27643ba4015800e07e403e803c8003001c0028013019e002c07d8013000a001c00a805d019e002c00f8007000205ac11c400182d6118c0108175000200b2010c11b023a1dca00ac01f000e001400980cf0016001c393816b0472001c0b5829900c9004e00f8013000a05ac036800d111e070a009c06d001a00ba007c29900610016002800f000e016403e809280130bf414c823300120a9c2338014801f004c0ed800f0042248c4b8800503ae25b2010c00f01fa001c00280590026003c0028033001a042400681d7013d003e003800500b20014003800f00ba00341d181fe801f07344eb81db056e1c9c1878035049e056c01482d7059201340c6836113ed00160098007001e01fc02e800503b60084491897312e2068412d813912dd00860098007001e01fc02e8005004204e403e8023003e210a011c0a105ee062c00680248043001c007800504da04f2007c00503b6003c46681db03d9003e09c800f0046004c003805d05ee002c00281cd070e00340104023801600140038023070e06cc1254025870e011a011c00700d20b940058005002607340d983870043258c1608921047e0a02007c00b037600160108013000e003c03f805d03b600144a2894703420bdc06084430272250a002c0210026001c007807f00ba01f409c8097000a12d4035400593c200140114021800e003c03f82da801f04e40098207000e0e64007827704fa004c10380070732003c0e6837b079a00840078187070202741c2816308c606bc3d44021870a0e044e8400f83b6003c09c800b0091004e009813903b6) (ReplayFast.packedGroup 2 0x2c00081db000a05ac001800d04c5001605180048007002400f80a3000e00540ed8003001e1df2003c00700b2005405180a6800f076c00b8013127a251c00a88bf0012073400d87c70022001c44b81a105ee082c00c892e802700540ed8017117e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17036 : (runProg 6 (evenMask 217) (s17036,get4 s17036 0) p17036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h68 h74 h83 h85 h89 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u84 := (R u116 (R u83 (R u68 Z1025 68) 83) 116)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u87 := (R (R (R u83 (R (R Z985 u67 67) u81 81) 83) u84 84) u115 115)
  have u91 := (R (R (R u83 (R (R Z986 u67 67) u81 81) 83) u84 84) u115 115)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u95 := (R u96 (R u91 (R u87 Z1603 87) 91) 96)
  have good : Claims4 f s17036 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7241 u74 74) u89 89),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u116 (R u68 Z1860 68) 116),(R Z3077 u52 52),Z5144⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z7399 u85 85),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z2133,Z3415,Z5746⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7544,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2330,Z3824,Z6370⟩,⟨⟨Z1477,(R (R Z7723 u89 89) u118 118),Z1477,Z1477⟩,(R u50 (R u49 Z2529 49) 50),Z4800,Z6955⟩⟩,⟨⟨⟨(R u68 Z178 68),(R (R Z7284 u74 74) u118 118),(R u68 Z178 68),(R u68 Z178 68)⟩,Z1925,Z3139,Z5220⟩,⟨⟨Z588,Z7445,Z588,Z588⟩,(R Z2184 u74 74),Z3512,Z6098⟩,⟨⟨Z1105,(R (R Z7633 u85 85) u89 89),Z1105,Z1105⟩,(R u48 Z2350 48),Z3866,(R Z6502 u89 89)⟩,⟨⟨(R u32 Z1535 32),Z7751,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2749,Z4874,Z7009⟩⟩,⟨⟨⟨Z263,Z7319,Z263,Z263⟩,Z1990,Z3211,Z5280⟩,⟨⟨Z668,(R Z7505 u85 85),Z668,Z668⟩,Z2236,Z3618,(R Z6194 u74 74)⟩,⟨⟨(R u32 Z1221 32),(R (R Z7655 u85 85) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2404 48),Z4032,Z6570⟩,⟨⟨(R u96 Z1653 96),(R Z7789 u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2843,Z4957,Z7092⟩⟩,⟨⟨⟨(R u87 Z329 87),Z7355,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u112 Z2064 112),(R u112 (R u96 Z3306 96) 112),Z5455⟩,⟨⟨Z736,(R Z7526 u118 118),Z736,Z736⟩,(R u112 Z2281 112),Z3706,Z6310⟩,⟨⟨(R (R Z1354 u74 74) u89 89),(R (R Z7692 u89 89) u118 118),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u112 Z2472 112),Z4757,Z6698⟩,⟨(R u3 Z1783 3),Z2984,Z5071,(R Z7207 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7249 u74 74),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1873,(R u116 Z3092 116),Z5160⟩,⟨⟨Z478,Z7403,Z478,Z478⟩,Z2145,Z3436,Z6030⟩,⟨⟨(R (R (R Z932 u81 81) u84 84) u114 114),Z7549,(R (R (R Z932 u81 81) u84 84) u114 114),(R (R (R Z932 u81 81) u84 84) u114 114)⟩,Z2336,Z3830,Z6398⟩,⟨⟨Z1485,(R Z7727 u89 89),Z1485,Z1485⟩,(R u116 Z2671 116),Z4807,(R (R Z6977 u85 85) u118 118)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z7293,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,Z1934,Z3156,Z5242⟩,⟨⟨(R Z614 u74 74),Z7454,(R Z614 u74 74),(R Z614 u74 74)⟩,Z2203,Z3522,(R Z6126 u89 89)⟩,⟨⟨(R Z1142 u85 85),(R (R Z7639 u85 85) u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2363 48),Z3872,(R Z6520 u89 89)⟩,⟨⟨(R u96 Z1556 96),(R Z7760 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2795,Z4894,(R Z7028 u118 118)⟩⟩,⟨⟨⟨Z277,(R Z7335 u85 85),Z277,Z277⟩,Z2015,Z3234,Z5290⟩,⟨⟨Z676,(R Z7511 u85 85),Z676,Z676⟩,Z2240,Z3644,(R Z6202 u74 74)⟩,⟨⟨(R u96 Z1241 96),(R (R Z7662 u85 85) u118 118),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2411 48),Z4196,Z6586⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z7809 u118 118),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2921 113),(R Z5057 u84 84),(R (R Z7113 u85 85) u118 118)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z7365 u118 118),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u112 Z2071 112),Z3328,Z5498⟩,⟨⟨Z740,Z7530,Z740,Z740⟩,Z2305,Z3739,Z6324⟩,⟨⟨(R u91 (R u83 Z1395 83) 91),(R Z7697 u89 89),(R u91 (R u83 Z1395 83) 91),(R u91 (R u83 Z1395 83) 91)⟩,(R u112 Z2477 112),Z4762,(R Z6910 u74 74)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z2993 u114 114),Z5095,(R Z7213 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7260 u74 74) u118 118),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1899,Z3108,Z5184⟩,⟨⟨Z512,Z7408,Z512,Z512⟩,Z2162,Z3451,(R Z6058 u89 89)⟩,⟨⟨(R (R Z1015 u4 4) u52 52),(R Z7558 u118 118),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,Z2341,Z3854,(R Z6458 u85 85)⟩,⟨⟨(R (R (R Z1514 u85 85) u89 89) u95 95),(R Z7736 u118 118),(R (R (R Z1514 u85 85) u89 89) u95 95),(R (R (R Z1514 u85 85) u89 89) u95 95)⟩,(R u116 (R (R (R Z2678 u84 84) u114 114) u115 115) 116),Z4831,(R (R Z6987 u89 89) u118 118)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7310,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1959,Z3166,Z5260⟩,⟨⟨Z628,(R Z7469 u118 118),Z628,Z628⟩,Z2214,Z3557,(R Z6150 u118 118)⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R Z7644 u85 85),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u112 Z2378 112),Z3878,Z6538⟩,⟨⟨(R u32 Z1575 32),Z7768,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2815,Z4906,(R Z7039 u74 74)⟩⟩,⟨⟨⟨Z295,(R Z7341 u85 85),Z295,Z295⟩,Z2024,(R Z3260 u95 95),Z5304⟩,⟨⟨Z680,(R Z7515 u89 89),Z680,Z680⟩,(R u48 Z2255 48),Z3665,(R Z6226 u74 74)⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u27 27) u57 57),(R (R Z7679 u85 85) u118 118),(R (R (R (R Z1280 u9 9) u17 17) u27 27) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u27 27) u57 57)⟩,(R u112 Z2435 112),Z4248,(R Z6634 u118 118)⟩,⟨⟨(R u50 Z1724 50),(R Z7847 u118 118),(R u50 Z1724 50),(R u50 Z1724 50)⟩,(R u113 Z2933 113),Z5063,(R (R Z7177 u74 74) u89 89)⟩⟩,⟨⟨⟨(R Z379 u4 4),Z7376,(R Z379 u4 4),(R Z379 u4 4)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3339,Z5712⟩,⟨⟨Z761,Z7535,Z761,Z761⟩,Z2312,Z3759,Z6342⟩,⟨⟨(R u32 Z1430 32),(R Z7703 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2483 112),Z4767,Z6924⟩,⟨Z1845,(R (R (R Z3023 u27 27) u51 51) u57 57),Z5116,(R (R Z7230 u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7265 u74 74),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1920,(R (R Z3130 u53 53) u57 57),(R Z5203 u84 84)⟩,⟨⟨(R u3 Z530 3),(R (R Z7429 u85 85) u118 118),(R u3 Z530 3),(R u3 Z530 3)⟩,Z2170,Z3458,Z6074⟩,⟨⟨Z1095,Z7562,Z1095,Z1095⟩,Z2345,Z3861,(R Z6482 u85 85)⟩,⟨⟨(R u32 Z1520 32),(R Z7743 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2731 u85 85) u118 118),Z4854,Z7001⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7315 u118 118),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1974 u118 118),Z3184,Z5264⟩,⟨⟨Z657,Z7483,Z657,Z657⟩,Z2227,Z3613,(R Z6178 u74 74)⟩,⟨⟨(R u87 (R u83 Z1193 83) 87),(R Z7650 u85 85),(R u87 (R u83 Z1193 83) 87),(R u87 (R u83 Z1193 83) 87)⟩,(R u112 Z2389 112),Z3883,Z6556⟩,⟨⟨(R u32 Z1629 32),(R Z7777 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2827,Z4926,Z7086⟩⟩,⟨⟨⟨Z299,(R (R Z7348 u89 89) u118 118),Z299,Z299⟩,(R u48 Z2048 48),(R u48 (R u32 Z3280 32) 48),Z5308⟩,⟨⟨Z707,(R Z7521 u89 89),Z707,Z707⟩,(R u112 Z2273 112),Z3699,Z6290⟩,⟨⟨Z1316,(R Z7687 u85 85),Z1316,Z1316⟩,(R u48 Z2461 48),Z4742,Z6644⟩,⟨(R Z1761 u114 114),Z2958,Z5067,(R (R Z7197 u74 74) u118 118)⟩⟩,⟨⟨⟨Z403,(R Z7389 u118 118),Z403,Z403⟩,Z2113,Z3394,Z5733⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7539,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2318,Z3763,Z6362⟩,⟨⟨(R u96 (R u91 Z1445 91) 96),(R Z7708 u89 89),(R u96 (R u91 Z1445 91) 96),(R u96 (R u91 Z1445 91) 96)⟩,(R u113 Z2518 113),Z4776,(R Z6948 u89 89)⟩,⟨(R u116 Z1852 116),(R u91 Z3032 91),Z5140,(R (R Z7236 u74 74) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u116 (R u68 Z1863 68) 116),(R Z3078 u52 52),Z5145⟩,⟨⟨Z471,(R Z7400 u89 89),Z471,Z471⟩,Z2134,Z3418,(R Z5887 u74 74)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7545,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2331,Z3825,(R Z6382 u118 118)⟩,⟨⟨Z1479,(R (R Z7724 u89 89) u118 118),Z1479,Z1479⟩,(R u50 (R u49 Z2530 49) 50),Z4802,Z6956⟩⟩,⟨⟨⟨(R u68 Z180 68),(R (R Z7285 u74 74) u118 118),(R u68 Z180 68),(R u68 Z180 68)⟩,Z1930,Z3152,Z5221⟩,⟨⟨(R Z590 u4 4),(R Z7448 u118 118),(R Z590 u4 4),(R Z590 u4 4)⟩,(R Z2185 u74 74),Z3514,(R Z6102 u74 74)⟩,⟨⟨Z1114,(R (R Z7634 u85 85) u89 89),Z1114,Z1114⟩,(R u48 Z2351 48),Z3868,(R Z6506 u89 89)⟩,⟨⟨(R u96 Z1547 96),Z7752,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u50 Z2753 50),Z4878,Z7018⟩⟩,⟨⟨⟨Z267,(R (R Z7332 u85 85) u89 89),Z267,Z267⟩,Z1993,Z3222,Z5281⟩,⟨⟨Z669,(R (R Z7507 u85 85) u118 118),Z669,Z669⟩,Z2237,Z3619,(R Z6197 u74 74)⟩,⟨⟨(R u96 (R u87 Z1229 87) 96),(R Z7656 u85 85),(R u96 (R u87 Z1229 87) 96),(R u96 (R u87 Z1229 87) 96)⟩,(R u48 Z2405 48),Z4124,Z6574⟩,⟨⟨(R u96 Z1655 96),(R Z7790 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2865 u52 52),Z4980,Z7093⟩⟩,⟨⟨⟨Z335,(R Z7357 u118 118),Z335,Z335⟩,(R u112 Z2065 112),(R u112 (R u96 Z3309 96) 112),Z5459⟩,⟨⟨Z737,Z7527,Z737,Z737⟩,(R u112 Z2287 112),Z3708,Z6314⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z7693 u89 89),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2473 112),Z4759,Z6702⟩,⟨(R (R Z1786 u33 33) u51 51),Z2985,Z5072,(R Z7208 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7252 u74 74) u118 118),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u116 Z3093 116),Z5167⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z7404,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,Z2146,Z3437,(R Z6034 u74 74)⟩,⟨⟨(R (R (R Z933 u81 81) u84 84) u114 114),Z7550,(R (R (R Z933 u81 81) u84 84) u114 114),(R (R (R Z933 u81 81) u84 84) u114 114)⟩,Z2338,Z3831,Z6400⟩,⟨⟨Z1486,(R Z7732 u89 89),Z1486,Z1486⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4808,(R Z6982 u89 89)⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u67 67) 68) u84 84),(R Z7302 u118 118),(R (R u68 (R Z191 u67 67) 68) u84 84),(R (R u68 (R Z191 u67 67) 68) u84 84)⟩,Z1943,Z3157,Z5243⟩,⟨⟨Z618,(R Z7456 u118 118),Z618,Z618⟩,Z2204,Z3524,Z6130⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z7641 u85 85) u89 89),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,(R u48 Z2364 48),Z3873,(R Z6522 u89 89)⟩,⟨⟨(R u96 Z1558 96),(R Z7761 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R (R Z2810 u23 23) u51 51) u53 53),Z4897,(R Z7029 u118 118)⟩⟩,⟨⟨⟨Z283,(R Z7336 u85 85),Z283,Z283⟩,Z2016,Z3235,Z5293⟩,⟨⟨Z677,(R Z7512 u89 89),Z677,Z677⟩,Z2241,Z3647,(R Z6206 u74 74)⟩,⟨⟨(R u96 Z1242 96),(R Z7665 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2428 112),Z4212,Z6588⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),Z7827,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2924 113),Z5058,(R Z7124 u89 89)⟩⟩,⟨⟨⟨Z353,Z7367,Z353,Z353⟩,(R u112 Z2074 112),Z3333,Z5601⟩,⟨⟨Z747,Z7531,Z747,Z747⟩,Z2308,Z3741,(R Z6330 u118 118)⟩,⟨⟨(R u91 (R u83 Z1406 83) 91),(R Z7698 u89 89),(R u91 (R u83 Z1406 83) 91),(R u91 (R u83 Z1406 83) 91)⟩,(R u112 Z2478 112),Z4763,Z6918⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z2994 u114 114),Z5097,(R Z7214 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7261 u74 74),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1900,Z3109,Z5185⟩,⟨⟨(R u3 Z517 3),Z7410,(R u3 Z517 3),(R u3 Z517 3)⟩,Z2165,Z3452,Z6062⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u23 23) u53 53),(R Z7559 u118 118),(R (R (R (R Z1065 u5 5) u17 17) u23 23) u53 53),(R (R (R (R Z1065 u5 5) u17 17) u23 23) u53 53)⟩,Z2342,Z3858,(R Z6462 u85 85)⟩,⟨⟨(R (R Z1515 u89 89) u95 95),Z7739,(R (R Z1515 u89 89) u95 95),(R (R Z1515 u89 89) u95 95)⟩,(R u113 Z2718 113),Z4850,(R Z6990 u89 89)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z7311,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1963,Z3175,Z5261⟩,⟨⟨Z634,(R Z7480 u118 118),Z634,Z634⟩,Z2218,Z3559,Z6158⟩,⟨⟨(R Z1147 u118 118),(R Z7645 u85 85),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2385 112),Z3879,Z6542⟩,⟨⟨(R u32 Z1576 32),Z7769,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2821,Z4910,Z7054⟩⟩,⟨⟨⟨Z296,(R Z7342 u85 85),Z296,Z296⟩,Z2027,(R Z3261 u95 95),Z5305⟩,⟨⟨Z694,(R (R Z7517 u89 89) u118 118),Z694,Z694⟩,(R u48 Z2260 48),Z3666,(R Z6230 u74 74)⟩,⟨⟨Z1307,(R (R Z7680 u85 85) u118 118),Z1307,Z1307⟩,(R u112 Z2437 112),Z4536,Z6638⟩,⟨⟨(R (R Z1734 u2 2) u33 33),(R Z7848 u118 118),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u113 Z2936 113),Z5064,(R Z7180 u74 74)⟩⟩,⟨⟨⟨(R u68 Z380 68),(R Z7378 u118 118),(R u68 Z380 68),(R u68 Z380 68)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3372,Z5718⟩,⟨⟨Z777,Z7536,Z777,Z777⟩,Z2313,Z3760,Z6346⟩,⟨⟨(R u32 Z1431 32),(R Z7704 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2485 112),Z4769,(R Z6927 u118 118)⟩,⟨(R u116 Z1847 116),(R (R (R Z3025 u27 27) u51 51) u57 57),Z5120,(R (R (R Z7233 u74 74) u85 85) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),(R Z7274 u74 74),(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,Z1922,(R (R Z3131 u53 53) u57 57),Z5211⟩,⟨⟨(R u91 Z541 91),(R Z7434 u89 89),(R u91 Z541 91),(R u91 Z541 91)⟩,Z2176,Z3460,Z6076⟩,⟨⟨Z1101,Z7563,Z1101,Z1101⟩,Z2346,Z3862,(R Z6490 u85 85)⟩,⟨⟨(R u32 Z1522 32),Z7747,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u50 Z2746 50),Z4857,Z7002⟩⟩,⟨⟨⟨Z247,Z7316,Z247,Z247⟩,(R Z1976 u118 118),Z3191,Z5265⟩,⟨⟨Z665,(R (R Z7501 u85 85) u89 89),Z665,Z665⟩,Z2229,Z3615,(R (R Z6186 u74 74) u85 85)⟩,⟨⟨(R (R u87 (R Z1198 u85 85) 87) u95 95),(R Z7651 u85 85),(R (R u87 (R Z1198 u85 85) 87) u95 95),(R (R u87 (R Z1198 u85 85) 87) u95 95)⟩,(R u112 Z2390 112),Z3884,Z6558⟩,⟨⟨(R u32 Z1642 32),Z7781,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u87 Z2828 87),Z4930,Z7087⟩⟩,⟨⟨⟨Z300,(R Z7352 u89 89),Z300,Z300⟩,(R u48 Z2050 48),(R u48 (R u32 Z3283 32) 48),Z5310⟩,⟨⟨(R Z720 u74 74),Z7522,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u112 Z2274 112),Z3701,Z6294⟩,⟨⟨Z1317,(R Z7688 u89 89),Z1317,Z1317⟩,(R u48 Z2466 48),Z4743,Z6646⟩,⟨(R Z1762 u114 114),Z2959,Z5068,(R (R Z7203 u74 74) u85 85)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z7390 u118 118),(R u65 Z443 65),(R u65 Z443 65)⟩,Z2116,Z3395,Z5743⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7541 u118 118),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2319,Z3764,Z6364⟩,⟨⟨(R u96 (R u91 Z1446 91) 96),(R Z7710 u89 89),(R u96 (R u91 Z1446 91) 96),(R u96 (R u91 Z1446 91) 96)⟩,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z4779,Z6949⟩,⟨(R u116 (R u68 Z1854 68) 116),Z3037,Z5141,(R (R Z7237 u74 74) u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7246 u74 74) u89 89),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u116 (R u68 Z1864 68) 116),(R u116 Z3080 116),Z5146⟩,⟨⟨Z472,Z7401,Z472,Z472⟩,Z2135,Z3420,Z5895⟩,⟨⟨Z883,(R Z7547 u118 118),Z883,Z883⟩,Z2332,Z3827,Z6386⟩,⟨⟨Z1483,(R (R Z7725 u89 89) u118 118),Z1483,Z1483⟩,(R u50 (R u49 Z2531 49) 50),Z4804,Z6958⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R Z7286 u74 74) u118 118),(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,Z1931,Z3154,Z5236⟩,⟨⟨(R Z591 u4 4),Z7452,(R Z591 u4 4),(R Z591 u4 4)⟩,(R Z2188 u74 74),Z3519,Z6110⟩,⟨⟨Z1133,(R (R Z7635 u85 85) u89 89),Z1133,Z1133⟩,(R u48 Z2352 48),Z3869,(R (R Z6514 u89 89) u118 118)⟩,⟨⟨(R u96 Z1548 96),Z7753,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2754,Z4881,Z7020⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R Z7333 u85 85),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z2007,Z3232,Z5287⟩,⟨⟨Z670,(R Z7508 u85 85),Z670,Z670⟩,Z2238,Z3620,(R Z6198 u74 74)⟩,⟨⟨(R u96 (R u87 Z1235 87) 96),(R Z7658 u85 85),(R u96 (R u87 Z1235 87) 96),(R u96 (R u87 Z1235 87) 96)⟩,(R u48 Z2408 48),Z4148,(R Z6582 u118 118)⟩,⟨⟨(R u96 (R Z1658 u95 95) 96),Z7791,(R u96 (R Z1658 u95 95) 96),(R u96 (R Z1658 u95 95) 96)⟩,(R Z2866 u52 52),Z5005,Z7094⟩⟩,⟨⟨⟨(R u87 Z336 87),Z7359,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u112 Z2067 112),(R u112 (R u96 Z3310 96) 112),Z5475⟩,⟨⟨Z738,Z7528,Z738,Z738⟩,Z2295,Z3716,Z6318⟩,⟨⟨(R Z1359 u74 74),(R Z7695 u89 89),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2474 112),Z4760,(R Z6903 u74 74)⟩,⟨Z1796,Z2988,(R Z5083 u84 84),(R (R Z7210 u74 74) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R Z7257 u74 74),(R (R (R u65 Z34 65) u67 67) u81 81),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3101,Z5173⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z7406 u118 118),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z2156,Z3439,Z6042⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z7551,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2339,Z3832,(R (R Z6450 u85 85) u89 89)⟩,⟨⟨Z1502,Z7733,Z1502,Z1502⟩,(R u116 (R (R (R Z2676 u84 84) u114 114) u115 115) 116),Z4811,(R Z6983 u89 89)⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u84 84),(R Z7308 u85 85),(R (R u68 (R Z192 u67 67) 68) u84 84),(R (R u68 (R Z192 u67 67) 68) u84 84)⟩,Z1954,Z3158,Z5258⟩,⟨⟨Z621,Z7460,Z621,Z621⟩,Z2205,Z3525,Z6138⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R Z7642 u85 85) u89 89),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,(R u112 Z2375 112),Z3874,(R Z6530 u89 89)⟩,⟨⟨(R u96 Z1559 96),(R Z7762 u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R (R Z2811 u23 23) u53 53),Z4903,(R Z7030 u118 118)⟩⟩,⟨⟨⟨Z289,(R (R Z7338 u85 85) u118 118),Z289,Z289⟩,Z2018,Z3248,Z5298⟩,⟨⟨Z678,(R Z7513 u89 89),Z678,Z678⟩,(R u48 Z2243 48),Z3661,(R (R Z6214 u74 74) u118 118)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u27 27) u57 57),(R (R Z7668 u85 85) u118 118),(R (R (R (R Z1278 u9 9) u17 17) u27 27) u57 57),(R (R (R (R Z1278 u9 9) u17 17) u27 27) u57 57)⟩,(R u112 Z2432 112),Z4236,Z6590⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R Z7843 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2927 113),Z5060,(R Z7132 u118 118)⟩⟩,⟨⟨⟨Z377,Z7369,Z377,Z377⟩,Z2083,Z3335,Z5602⟩,⟨⟨Z748,Z7532,Z748,Z748⟩,Z2310,Z3756,Z6334⟩,⟨⟨(R (R u91 (R Z1409 u89 89) 91) u95 95),(R (R Z7700 u89 89) u118 118),(R (R u91 (R Z1409 u89 89) 91) u95 95),(R (R u91 (R Z1409 u89 89) 91) u95 95)⟩,(R u112 Z2480 112),Z4764,(R Z6921 u89 89)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z2996 u114 114),Z5100,(R (R Z7228 u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7263 u74 74),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1911,Z3115,Z5186⟩,⟨⟨Z519,(R Z7424 u85 85),Z519,Z519⟩,Z2167,Z3455,Z6066⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7560 u118 118),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2343,Z3859,(R Z6466 u85 85)⟩,⟨⟨(R (R Z1516 u85 85) u95 95),Z7740,(R (R Z1516 u85 85) u95 95),(R (R Z1516 u85 85) u95 95)⟩,(R u113 Z2719 113),Z4851,Z6992⟩⟩,⟨⟨⟨(R u65 Z231 65),Z7312,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1971 u118 118),Z3181,Z5262⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7481 u118 118),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z2224,Z3560,Z6166⟩,⟨⟨(R u87 (R u83 Z1180 83) 87),(R (R Z7647 u85 85) u118 118),(R u87 (R u83 Z1180 83) 87),(R u87 (R u83 Z1180 83) 87)⟩,(R u112 Z2387 112),Z3880,(R Z6550 u118 118)⟩,⟨⟨(R u32 Z1582 32),(R Z7771 u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u87 Z2822 87),Z4912,(R Z7084 u89 89)⟩⟩,⟨⟨⟨Z297,(R Z7343 u89 89),Z297,Z297⟩,(R u48 Z2032 48),(R Z3262 u95 95),Z5306⟩,⟨⟨Z695,(R Z7518 u89 89),Z695,Z695⟩,(R u48 Z2261 48),Z3668,Z6238⟩,⟨⟨Z1310,(R (R Z7681 u85 85) u118 118),Z1310,Z1310⟩,(R u48 Z2457 48),Z4733,Z6640⟩,⟨Z1749,Z2946,Z5065,(R (R Z7183 u74 74) u118 118)⟩⟩,⟨⟨⟨(R u68 Z386 68),Z7382,(R u68 Z386 68),(R u68 Z386 68)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3375,Z5720⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7537,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2314,Z3761,(R Z6354 u85 85)⟩,⟨⟨(R u32 Z1432 32),(R Z7705 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2487 112),Z4773,Z6928⟩,⟨(R u68 Z1848 68),Z3028,Z5122,(R (R Z7234 u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z7276 u74 74),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1923,Z3132,Z5213⟩,⟨⟨(R u91 Z554 91),(R Z7435 u89 89),(R u91 Z554 91),(R u91 Z554 91)⟩,Z2179,Z3467,(R Z6082 u118 118)⟩,⟨⟨Z1102,Z7564,Z1102,Z1102⟩,Z2347,Z3863,(R Z6494 u89 89)⟩,⟨⟨(R u32 Z1523 32),(R Z7749 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 Z2747 50),Z4858,(R Z7004 u118 118)⟩⟩,⟨⟨⟨Z261,Z7317,Z261,Z261⟩,Z1977,(R Z3208 u118 118),Z5266⟩,⟨⟨Z666,(R Z7502 u85 85),Z666,Z666⟩,Z2230,Z3616,(R (R Z6188 u74 74) u85 85)⟩,⟨⟨(R u32 Z1215 32),(R Z7652 u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2402 48),Z3885,Z6562⟩,⟨⟨(R u96 Z1649 96),(R Z7787 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u87 Z2833 87),Z4932,(R Z7090 u118 118)⟩⟩,⟨⟨⟨(R u3 Z305 3),Z7353,(R u3 Z305 3),(R u3 Z305 3)⟩,(R u112 Z2058 112),(R u48 (R u32 Z3284 32) 48),Z5312⟩,⟨⟨(R Z723 u74 74),Z7523,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u112 Z2275 112),Z3703,(R Z6302 u85 85)⟩,⟨⟨Z1327,(R Z7689 u89 89),Z1327,Z1327⟩,(R u48 Z2467 48),Z4751,Z6650⟩,⟨(R Z1763 u114 114),Z2978,Z5069,(R (R Z7204 u74 74) u89 89)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z7391 u118 118),(R u65 Z447 65),(R u65 Z447 65)⟩,Z2122,Z3397,Z5744⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7542,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2327,Z3820,Z6366⟩,⟨⟨Z1466,(R Z7711 u89 89),Z1466,Z1466⟩,(R u50 (R u49 Z2527 49) 50),Z4782,Z6950⟩,⟨(R u116 Z1856 116),(R u91 Z3044 91),Z5142,(R (R Z7239 u74 74) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z7248 u74 74),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1871,Z3081,Z5147⟩,⟨⟨Z475,Z7402,Z475,Z475⟩,Z2136,Z3434,Z5951⟩,⟨⟨(R u50 Z901 50),Z7548,(R u50 Z901 50),(R u50 Z901 50)⟩,Z2333,Z3829,Z6390⟩,⟨⟨Z1484,(R (R Z7726 u89 89) u118 118),Z1484,Z1484⟩,(R u50 (R u49 Z2532 49) 50),Z4806,(R Z6973 u85 85)⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),(R Z7287 u74 74),(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,Z1932,Z3155,Z5240⟩,⟨⟨(R u68 Z600 68),Z7453,(R u68 Z600 68),(R u68 Z600 68)⟩,Z2189,Z3521,(R Z6122 u85 85)⟩,⟨⟨Z1138,(R (R (R Z7638 u85 85) u89 89) u118 118),Z1138,Z1138⟩,(R u48 Z2361 48),Z3871,(R Z6518 u89 89)⟩,⟨⟨(R u96 Z1549 96),(R Z7759 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2787,Z4889,(R Z7027 u118 118)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7334 u85 85),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z2009,Z3233,Z5288⟩,⟨⟨Z671,(R Z7510 u85 85),Z671,Z671⟩,Z2239,Z3639,(R Z6199 u74 74)⟩,⟨⟨(R u96 (R u87 Z1236 87) 96),(R Z7659 u85 85),(R u96 (R u87 Z1236 87) 96),(R u96 (R u87 Z1236 87) 96)⟩,(R u48 Z2410 48),Z4172,(R Z6583 u118 118)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),Z7802,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2890 u118 118),Z5007,(R Z7109 u85 85)⟩⟩,⟨⟨⟨(R u87 Z342 87),Z7361,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u112 Z2070 112),Z3320,Z5495⟩,⟨⟨Z739,Z7529,Z739,Z739⟩,Z2300,Z3733,Z6322⟩,⟨⟨(R u91 (R u83 Z1394 83) 91),(R Z7696 u89 89),(R u91 (R u83 Z1394 83) 91),(R u91 (R u83 Z1394 83) 91)⟩,(R u112 Z2476 112),Z4761,(R Z6908 u74 74)⟩,⟨(R Z1812 u115 115),Z2991,Z5089,(R Z7212 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z7258 u74 74),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3105,Z5183⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z7407,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z2159,Z3447,(R Z6054 u85 85)⟩,⟨⟨(R (R (R Z1014 u4 4) u19 19) u52 52),(R Z7557 u118 118),(R (R (R Z1014 u4 4) u19 19) u52 52),(R (R (R Z1014 u4 4) u19 19) u52 52)⟩,Z2340,Z3852,(R Z6454 u85 85)⟩,⟨⟨(R (R (R Z1513 u85 85) u89 89) u95 95),Z7734,(R (R (R Z1513 u85 85) u89 89) u95 95),(R (R (R Z1513 u85 85) u89 89) u95 95)⟩,(R u116 (R (R (R Z2677 u84 84) u114 114) u115 115) 116),Z4812,(R Z6985 u89 89)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7309 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1957,Z3163,Z5259⟩,⟨⟨Z622,(R Z7463 u118 118),Z622,Z622⟩,Z2209,Z3555,Z6142⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7643 u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u112 Z2376 112),Z3875,Z6534⟩,⟨⟨(R u96 Z1561 96),Z7765,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R (R Z2813 u23 23) u51 51) u53 53),Z4904,Z7031⟩⟩,⟨⟨⟨Z294,(R Z7339 u85 85),Z294,Z294⟩,Z2020,(R Z3259 u95 95),Z5303⟩,⟨⟨Z679,(R Z7514 u89 89),Z679,Z679⟩,(R u48 Z2249 48),Z3663,(R Z6222 u74 74)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7678 u85 85) u118 118),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 Z2434 112),Z4240,Z6602⟩,⟨⟨Z1712,(R Z7846 u118 118),Z1712,Z1712⟩,(R u113 Z2930 113),Z5062,Z7167⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7372 u118 118),(R Z378 u4 4),(R Z378 u4 4)⟩,(R (R Z2105 u9 9) u33 33),Z3337,Z5603⟩,⟨⟨Z749,(R Z7534 u118 118),Z749,Z749⟩,Z2311,Z3758,Z6338⟩,⟨⟨(R u32 Z1425 32),(R Z7701 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2481 112),Z4766,Z6923⟩,⟨Z1818,Z2999,Z5101,(R (R Z7229 u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7264 u74 74),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1919,Z3121,(R Z5197 u84 84)⟩,⟨⟨(R u3 Z521 3),(R Z7425 u85 85),(R u3 Z521 3),(R u3 Z521 3)⟩,Z2168,Z3456,Z6070⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u23 23) u53 53),Z7561,(R (R (R (R Z1068 u5 5) u17 17) u23 23) u53 53),(R (R (R (R Z1068 u5 5) u17 17) u23 23) u53 53)⟩,Z2344,Z3860,(R (R Z6474 u85 85) u118 118)⟩,⟨⟨(R (R (R Z1518 u85 85) u89 89) u95 95),Z7741,(R (R (R Z1518 u85 85) u89 89) u95 95),(R (R (R Z1518 u85 85) u89 89) u95 95)⟩,(R u113 Z2724 113),Z4852,(R Z6996 u118 118)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z7313,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1972,Z3182,Z5263⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7482 u118 118),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z2226,Z3561,(R Z6174 u74 74)⟩,⟨⟨(R u87 (R u83 Z1181 83) 87),(R Z7648 u85 85),(R u87 (R u83 Z1181 83) 87),(R u87 (R u83 Z1181 83) 87)⟩,(R u112 Z2388 112),Z3881,Z6554⟩,⟨⟨(R u32 Z1627 32),Z7775,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u87 Z2823 87),Z4916,Z7085⟩⟩,⟨⟨⟨Z298,(R Z7344 u89 89),Z298,Z298⟩,(R u48 Z2039 48),(R u48 (R u32 Z3274 32) 48),Z5307⟩,⟨⟨Z697,(R Z7520 u89 89),Z697,Z697⟩,(R u112 Z2269 112),Z3670,(R Z6274 u118 118)⟩,⟨⟨Z1315,(R Z7683 u85 85),Z1315,Z1315⟩,(R u48 Z2458 48),Z4736,Z6642⟩,⟨(R Z1759 u114 114),(R u50 Z2957 50),Z5066,(R Z7184 u74 74)⟩⟩,⟨⟨⟨(R u68 Z392 68),(R Z7388 u118 118),(R u68 Z392 68),(R u68 Z392 68)⟩,Z2110,Z3378,Z5727⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7538,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2315,Z3762,(R Z6358 u89 89)⟩,⟨⟨(R u96 (R u91 Z1440 91) 96),(R (R Z7707 u89 89) u118 118),(R u96 (R u91 Z1440 91) 96),(R u96 (R u91 Z1440 91) 96)⟩,(R u113 Z2515 113),Z4775,(R Z6941 u118 118)⟩,⟨(R u116 Z1850 116),Z3031,Z5139,(R (R Z7235 u74 74) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),(R (R Z7283 u74 74) u118 118),(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,Z1924,Z3133,Z5217⟩,⟨⟨(R Z560 u67 67),(R (R Z7439 u89 89) u118 118),(R Z560 u67 67),(R Z560 u67 67)⟩,Z2183,Z3510,Z6090⟩,⟨⟨Z1104,Z7566,Z1104,Z1104⟩,(R u48 Z2349 48),Z3864,(R Z6498 u89 89)⟩,⟨⟨(R u32 Z1531 32),Z7750,(R u32 Z1531 32),(R u32 Z1531 32)⟩,Z2748,Z4871,Z7008⟩⟩,⟨⟨⟨Z262,Z7318,Z262,Z262⟩,Z1989,(R Z3210 u118 118),Z5267⟩,⟨⟨Z667,(R Z7503 u85 85),Z667,Z667⟩,Z2233,Z3617,(R (R Z6190 u74 74) u89 89)⟩,⟨⟨(R u32 Z1218 32),(R Z7653 u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2403 48),Z3886,Z6566⟩,⟨⟨(R u96 Z1650 96),(R Z7788 u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2840,Z4935,Z7091⟩⟩,⟨⟨⟨Z309,Z7354,Z309,Z309⟩,(R u112 Z2061 112),(R u112 (R u96 Z3300 96) 112),(R Z5368 u84 84)⟩,⟨⟨Z735,Z7524,Z735,Z735⟩,(R u112 Z2279 112),Z3704,(R Z6306 u89 89)⟩,⟨⟨Z1348,(R Z7690 u89 89),Z1348,Z1348⟩,(R u48 Z2471 48),Z4753,(R Z6686 u118 118)⟩,⟨Z1765,Z2979,Z5070,(R Z7206 u74 74)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7392,(R u65 Z450 65),(R u65 Z450 65)⟩,Z2130,Z3399,Z5745⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7543,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2328,Z3823,Z6368⟩,⟨⟨Z1471,(R Z7717 u89 89),Z1471,Z1471⟩,(R u50 (R u49 Z2528 49) 50),Z4783,Z6952⟩,⟨(R u116 Z1858 116),Z3052,Z5143,(R (R Z7240 u74 74) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17036 ok17036)
