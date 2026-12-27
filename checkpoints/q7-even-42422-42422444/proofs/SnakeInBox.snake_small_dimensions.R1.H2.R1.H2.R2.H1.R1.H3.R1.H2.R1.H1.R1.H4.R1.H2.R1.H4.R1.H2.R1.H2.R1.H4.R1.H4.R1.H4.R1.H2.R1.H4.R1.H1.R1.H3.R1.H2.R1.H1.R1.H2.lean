import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36351 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3309943) (lf 107762206851140) (lf 1138821)) (node (lf 12684992677) (lf 7379409277394614468624) (lf 12684992677) (lf 12684992677)) (node (lf 8117504253868195217548) (lf 9372081032898448162936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175161549) (lf 13288669226) (lf 16175161549) (lf 16175161549))) (node (node (lf 7527046286980976582794) (lf 981874339165716504) (lf 1071941381897699354) (lf 7527046286980976582794)) (node (lf 135252682408119) (lf 7527109335172172431384) (lf 135252682408119) (lf 135252682408119)) (node (lf 8929206032956583854226) (lf 17248600214) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 69827109511223) (lf 108861046800396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1261056277933719577) (lf 1144006675268616232) (lf 13288554538) (lf 1261056277933719577)) (node (lf 4228341807) (lf 8043555122140730982430) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 141301337702442) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708313116862) (lf 108864805650500) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 105014032031895) (lf 1144016570873266234) (lf 9076897093423981297774) (lf 105014032031895)) (node (lf 117661167575234) (lf 9371909855430677545006) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604059) (lf 108861047504908) (lf 8523604059) (lf 8523604059)) (node (lf 3309875) (lf 130849266090004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 882795696314450053) (lf 3416479) (lf 130851951034478) (lf 882795696314450053)) (node (lf 3288719401) (lf 9371864802941729341456) (lf 3288719401) (lf 3288719401)) (node (lf 122609439694991) (lf 1157509776025010188) (lf 122609439694991) (lf 122609439694991)) (node (lf 69826438094895) (lf 1071964472581406788) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927837191354318991) (lf 954852741669879836) (lf 1071946878650040356) (lf 927837191354318991)) (node (lf 12416639145) (lf 7895918118056491204636) (lf 12416639145) (lf 12416639145)) (node (lf 134704470319301) (lf 882790193923629082) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 130851414065172) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1270064576834289691) (lf 837765199141748782) (lf 1098986069003108402) (lf 1270064576834289691)) (node (lf 12819226783) (lf 9297996769550045495326) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195859) (lf 8187691041) (lf 67626341195859) (lf 67626341195859)) (node (lf 3547567) (lf 111060204863562) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 1135020366734786638) (lf 270353) (lf 270353)) (node (lf 114912455598217) (lf 9372080995515052818484) (lf 114912455598217) (lf 114912455598217)) (node (lf 14966972575) (lf 135249460789366) (lf 14966972575) (lf 14966972575)) (node (lf 3490121) (lf 945866977925742612) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9597722763) (lf 878288798419763216) (lf 909811792090578970) (lf 9597722763)) (node (lf 11879653521) (lf 8855139800492854706200) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 90169483231265) (lf 5436465169) (lf 5436465169)) (node (lf 1657395039200723024) (lf 1098993766927073362) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 7674566190327676371080) (lf 837759151492251678) (lf 108862658002980) (lf 7674566190327676371080)) (node (lf 67623924949035) (lf 7527109337371195686940) (lf 67623924949035) (lf 67623924949035)) (node (lf 135804250415303) (lf 84671053381658) (lf 135804250415303) (lf 135804250415303)) (node (lf 9445854497302812229816) (lf 84671925141530) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539944263826) (lf 927840490224205876) (lf 909835989533933636) (lf 8043618172539944263826)) (node (lf 2105535) (lf 7822230229749414133804) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 141303620354164) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522841) (lf 134150485868564) (lf 3522841) (lf 3522841))) (node (node (lf 810740302977712260) (lf 1117012565295038554) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 120410282221707) (lf 8043699252721969889338) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105567) (lf 10067443754) (lf 2105567) (lf 2105567)) (node (lf 3227987) (lf 90170020151332) (lf 3227987) (lf 3227987)))) (node (node (node (lf 95118293049483) (lf 734173610880778264) (lf 9002893898167406329882) (lf 95118293049483)) (node (lf 93091568025198314593337364) (lf 6862945483724127797272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16174948497) (lf 111055640731668) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 1107967981101432844) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87421443301523) (lf 774711505823563816) (lf 13287964714) (lf 87421443301523)) (node (lf 8389107765) (lf 9150566931048665137180) (lf 8389107765) (lf 8389107765)) (node (lf 9076770979996205891734) (lf 1098968476816801825) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664395965) (lf 1107975677817045028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 981891933365026870) (lf 1107993268660912196) (lf 103914386186381)) (node (lf 1613893) (lf 7896026214343152943150) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 1099009161767583854) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 945846087204503572) (lf 3211559) (lf 3211559))) (node (node (lf 12416524425) (lf 6641512492847125954576) (lf 12416524425) (lf 12416524425)) (node (lf 114912724082885) (lf 9371927886321861476428) (lf 114912724082885) (lf 114912724082885)) (node (lf 133056612024482) (lf 945840593270620186) (lf 133056612024482) (lf 133056612024482)) (node (lf 3440993) (lf 135249997512746) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 134153707372660) (lf 1204363)) (node (lf 1433647) (lf 7895918111459421437968) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407095882) (lf 17248600200) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16980517037) (lf 135249057988650) (lf 16980517037) (lf 16980517037))) (node (node (lf 96216999387275) (lf 1144003925751349272) (lf 90163309264932) (lf 96216999387275)) (node (lf 135252682399894) (lf 9372026936926361485336) (lf 135252682399894) (lf 135252682399894)) (node (lf 64327135158341) (lf 141303217307758) (lf 64327135158341) (lf 64327135158341)) (node (lf 1684412239320891446) (lf 7748515293456293724172) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119309428007063) (lf 837764099630121004) (lf 1107996566926999594) (lf 119309428007063)) (node (lf 4228309023) (lf 7379481342685233922078) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 141303753916458) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 1098986070748332100) (lf 1056893) (lf 1056893))) (node (node (lf 122608365592731) (lf 1080973872671359048) (lf 122608365592731) (lf 122608365592731)) (node (lf 180325813190729) (lf 9371927869829187059758) (lf 180325813190729) (lf 180325813190729)) (node (lf 6376054815) (lf 76974941749260) (lf 6376054815) (lf 6376054815)) (node (lf 3375425) (lf 108864805044244) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 738675004102967322) (lf 92919001325701)) (node (lf 3288702993) (lf 9372026932528314974224) (lf 3288702993) (lf 3288702993)) (node (lf 131405532684431) (lf 108861046661132) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 111063963074634) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10035389090458612408332) (lf 1080953531236483100) (lf 891820489365291044) (lf 10035389090458612408332)) (node (lf 12416622745) (lf 9297870667660967264284) (lf 12416622745) (lf 12416622745)) (node (lf 990910679573217476) (lf 909815645750247450) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13872528070710259515480) (lf 84672462831642) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 120407194837147) (lf 954858789453594670) (lf 134153707094066) (lf 120407194837147)) (node (lf 516145) (lf 9150566932148176764958) (lf 516145) (lf 516145)) (node (lf 67626072694859) (lf 1157536168062566468) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408145) (lf 115458251374674) (lf 3408145) (lf 3408145))) (node (node (lf 1319057) (lf 981901280086278228) (lf 1319057) (lf 1319057)) (node (lf 14027399305) (lf 9371846809433940754486) (lf 14027399305) (lf 14027399305)) (node (lf 778329) (lf 90169080578068) (lf 778329) (lf 778329)) (node (lf 3260747) (lf 1108019656671526932) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624270987) (lf 810737552788455440) (lf 84670582964250) (lf 13624270987)) (node (lf 32439284441139) (lf 6420178589958019465240) (lf 32439284441139) (lf 32439284441139)) (node (lf 7583965257) (lf 107762945212484) (lf 7583965257) (lf 7583965257)) (node (lf 1974511) (lf 130851011510382) (lf 1974511) (lf 1974511))) (node (node (lf 10403111059) (lf 918823944785068062) (lf 9076707901557701165092) (lf 10403111059)) (node (lf 12752224443) (lf 9150422815860589019164) (lf 12752224443) (lf 12752224443)) (node (lf 135804653068499) (lf 90163309215777) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243499579) (lf 945840593673273370) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 1080962877555081268) (lf 108864805486660) (lf 1286173)) (node (lf 2105533) (lf 9371783753541599313964) (lf 2105533) (lf 2105533)) (node (lf 999920078253801626) (lf 1098989367538040865) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326235) (lf 84665750994964) (lf 3326235) (lf 3326235))) (node (node (lf 450601) (lf 1117024659922944112) (lf 450601) (lf 450601)) (node (lf 8043708269824413548682) (lf 8855364999165921312826) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105565) (lf 111060741849162) (lf 2105565) (lf 2105565)) (node (lf 3391829) (lf 909817294749253668) (lf 3391829) (lf 3391829)))) (node (node (node (lf 95117487743109) (lf 878296495538143256) (lf 945864783734390810) (lf 95117487743109)) (node (lf 1098981675520925860) (lf 7600833261072361553944) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823237144659) (lf 134149076582420) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104664576181) (lf 693631316616495116) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171548823) (lf 819747502097350696) (lf 135247849472042) (lf 118208171548823)) (node (lf 12685107381) (lf 9372062967922403770396) (lf 12685107381) (lf 12685107381)) (node (lf 5973401685) (lf 90168141053985) (lf 5973401685) (lf 5973401685)) (node (lf 69827243729007) (lf 13288718378) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 990879889489084556) (lf 1144014371850010678) (lf 1108000970342580306) (lf 990879889489084556)) (node (lf 1459212463857270853) (lf 7822257252446690033710) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353243) (lf 141303217078382) (lf 16980353243) (lf 16980353243)) (node (lf 3522857) (lf 90168141053972) (lf 3522857) (lf 3522857))) (node (node (lf 163830319906859) (lf 8043465042451602014224) (lf 163830319906859) (lf 163830319906859)) (node (lf 13758980293) (lf 9372026966613175435342) (lf 13758980293) (lf 13758980293)) (node (lf 16712081609) (lf 90169080627236) (lf 16712081609) (lf 16712081609)) (node (lf 3539297) (lf 111060741341234) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1071967772055814218) (lf 1597587)) (node (lf 131404458745999) (lf 6862999522521609830416) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 141303619846260) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573144236) (lf 111059801817138) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 113811198713999) (lf 774708756574732316) (lf 1071946878649974820) (lf 113811198713999)) (node (lf 8120639543) (lf 6346391615862070296604) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045589) (lf 738675003700289562) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204444672183) (lf 1098987170125742092) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 954857689941966892) (lf 115456908869674) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 8043591150937750011934) (lf 8523341855) (lf 8523341855)) (node (lf 9150562459341049888920) (lf 141300398063666) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105597) (lf 115462009634898) (lf 2105597) (lf 2105597))) (node (node (lf 8191075032088930599054) (lf 954875282128011340) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512069) (lf 9372062977818008420398) (lf 13490512069) (lf 13490512069)) (node (lf 14967070935) (lf 9530572842) (lf 14967070935) (lf 14967070935)) (node (lf 3506497) (lf 1107993268392067092) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110511187435657) (lf 3441023) (lf 7453223280784909303834) (lf 110511187435657)) (node (lf 7583703057) (lf 6198808653873847435288) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 1157555955514064908) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773485231) (lf 135253218885750) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 97316511015053) (lf 756694358199435294) (lf 9002893903664964468772) (lf 97316511015053)) (node (lf 16711622809) (lf 9297933718055750565916) (lf 16711622809) (lf 16711622809)) (node (lf 1098999269854716100) (lf 1071945232335880218) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 16712130805) (lf 107762207014980) (lf 16712130805) (lf 16712130805))) (node (node (lf 120407060603019) (lf 1080959579020197934) (lf 1098989367538040882) (lf 120407060603019)) (node (lf 466977) (lf 9372080983420424912926) (lf 466977) (lf 466977)) (node (lf 104576584825608357357961290) (lf 1098986069003108385) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522833) (lf 134149949046900) (lf 3522833) (lf 3522833))) (node (node (lf 3020234789) (lf 1144030864524427348) (lf 3020234789) (lf 3020234789)) (node (lf 50033081294923) (lf 8855392018564662329398) (lf 50033081294923) (lf 50033081294923)) (node (lf 761889) (lf 13288669204) (lf 761889) (lf 761889)) (node (lf 3440973) (lf 84672462077978) (lf 3440973) (lf 3440973)))) (node (node (node (lf 24740957921293) (lf 918823943845543952) (lf 945840589646479386) (lf 24740957921293)) (node (lf 1482805) (lf 7526983234382605828120) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 141303217242222) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 738668413609869324) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 954870333990141982) (lf 9076743930354720194596) (lf 29139004497941)) (node (lf 12752216218) (lf 8043699236229295472668) (lf 12752216218) (lf 12752216218)) (node (lf 135804116164759) (lf 1157532867380150308) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 90169483280420) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 837769597188259894) (lf 9076707919149887209540) (lf 33537051025421)) (node (lf 1450145) (lf 9372026947921477763116) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 111061479931978) (lf 6241869909) (lf 6241869909)) (node (lf 3473693) (lf 945840589646282772) (lf 3473693) (lf 3473693))) (node (node (lf 3288670245) (lf 1144050655733727352) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 9150566947541339553850) (lf 1679437) (lf 1679437)) (node (lf 1777825) (lf 135249997660278) (lf 1777825) (lf 1777825)) (node (lf 3424599) (lf 1107975678353915940) (lf 3424599) (lf 3424599)))) (node (node (node (lf 112711552868493) (lf 819744752580083736) (lf 108861986914330) (lf 112711552868493)) (node (lf 1098981675520925860) (lf 9371720692151699734552) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605092925651) (lf 88521022029850) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664330421) (lf 7748371178268217606156) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118209782210711) (lf 927833893154439208) (lf 945863679390810154) (lf 118209782210711)) (node (lf 12685058221) (lf 8043537107742221467678) (lf 12685058221) (lf 12685058221)) (node (lf 5973385289) (lf 10804936746) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186097745982) (lf 134149948997674) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302559) (lf 927843788759089210) (lf 9002956974950468698186) (lf 1302559)) (node (lf 954875284611965122) (lf 9297996778346138517550) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832803997) (lf 141303619731572) (lf 14832803997) (lf 14832803997)) (node (lf 3309867) (lf 111055640805396) (lf 3309867) (lf 3309867))) (node (node (lf 26941055131685) (lf 6862891436130552741904) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 9372026971011221946454) (lf 13758980237) (lf 13758980237)) (node (lf 16644964552) (lf 909817293809729572) (lf 16644964552) (lf 16644964552)) (node (lf 3408241) (lf 135249997512754) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 13221568645) (lf 3309947) (lf 1098993767866597458) (lf 13221568645)) (node (lf 1071961176731410574) (lf 8043618164838932889616) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609439695047) (lf 78074721083404) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 9127804978) (lf 1957999) (lf 1957999))) (node (node (lf 113811198828687) (lf 837759151358033948) (lf 882795691481907236) (lf 113811198828687)) (node (lf 3825541145) (lf 7379409283991684235292) (lf 3825541145) (lf 3825541145)) (node (lf 119311307530437) (lf 141297579278362) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805995245751) (lf 90169483231252) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50029859676187) (lf 1116987276527599660) (lf 134148606820394) (lf 50029859676187)) (node (lf 17114325179) (lf 7822257243650597011486) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978123) (lf 134148203626529) (lf 67626206978123) (lf 67626206978123)) (node (lf 3416479) (lf 13288718458) (lf 3416479) (lf 3416479))) (node (node (lf 1318945) (lf 1135019267223158860) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 8043618184630142189620) (lf 14564270279) (lf 14564270279)) (node (lf 14967038159) (lf 111060204978250) (lf 14967038159) (lf 14967038159)) (node (lf 3293509) (lf 130855172161556) (lf 3293509) (lf 3293509)))) (node (node (node (lf 900803498022609028) (lf 734170311808974864) (lf 9076536759274302636058) (lf 900803498022609028)) (node (lf 16174686383) (lf 7526974227183351070744) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 10805756046) (lf 1712209) (lf 1712209)) (node (lf 1080995317913600174) (lf 1098989368880562250) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 114910844559503) (lf 783715955963707422) (lf 945864784405479460) (lf 114910844559503)) (node (lf 34638576115739) (lf 8043591149838238384156) (lf 34638576115739) (lf 34638576115739)) (node (lf 1540295950055702615) (lf 1107974029354909722) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 16712114393) (lf 134150486081652) (lf 16712114393) (lf 16712114393))) (node (node (lf 120407194820747) (lf 819754099167117364) (lf 1099009158747635762) (lf 120407194820747)) (node (lf 1564861) (lf 9371927866530652176424) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 107760327360545) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375385) (lf 107762206408724) (lf 3375385) (lf 3375385))) (node (node (lf 95119098552453) (lf 1117010366271782998) (lf 95119098552453) (lf 95119098552453)) (node (lf 181425459019851) (lf 9372026953419035902006) (lf 181425459019851) (lf 181425459019851)) (node (lf 106390194915959185433296928) (lf 135249057988628) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440975) (lf 1071941383776747546) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1206988891270283277) (lf 1116982327450206224) (lf 891820488694202394) (lf 1206988891270283277)) (node (lf 29140480991253) (lf 8855148807692109463576) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 90162369667092) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 82472767488012) (lf 2007157) (lf 2007157))) (node (node (lf 1243022086335823893) (lf 1080953531370700830) (lf 1071946879455838244) (lf 1243022086335823893)) (node (lf 4094124061) (lf 8043735265026314502172) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 1157536165915082788) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227422780) (lf 909817294212382756) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127537679366701088780) (lf 954863187500105782) (lf 945863682075279428) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 8855247898978539700270) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 1098993768604794962) (lf 6241820749) (lf 6241820749)) (node (lf 3440927) (lf 90163309215764) (lf 3440927) (lf 3440927))) (node (node (lf 101716168319113) (lf 5829855753602429288464) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458500) (lf 9372080998813587701818) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1990891) (lf 84671522553882) (lf 1990891) (lf 1990891)) (node (lf 3490139) (lf 13288783914) (lf 3490139) (lf 3490139)))) (node (node (node (lf 112711552966797) (lf 918823944382414872) (lf 9002956948562189631514) (lf 112711552966797)) (node (lf 7986405427) (lf 7822203197156533583896) (lf 7986405427) (lf 7986405427)) (node (lf 133605092909203) (lf 17248206890) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513849524) (lf 108861046734860) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870386419859607) (lf 981877088682983464) (lf 111063962566698) (lf 963870386419859607)) (node (lf 16980091053) (lf 7379472335485979164702) (lf 16980091053) (lf 16980091053)) (node (lf 5973286937) (lf 13287899169) (lf 5973286937) (lf 5973286937)) (node (lf 140204310257855) (lf 13288718386) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10551960982613844549658) (lf 981891933633462330) (lf 9076897073632771997770) (lf 10551960982613844549658)) (node (lf 954875284410613892) (lf 9298086850338686091310) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9298154428528259072156) (lf 82472768438284) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162419) (lf 107756703334420) (lf 3162419) (lf 3162419))) (node (node (lf 11068316686594672508940) (lf 6346391609265000529936) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738501) (lf 9372063002007264231514) (lf 14832738501) (lf 14832738501)) (node (lf 136355549610152) (lf 1107975677414391844) (lf 136355549610152) (lf 136355549610152)) (node (lf 3506545) (lf 945863683954327620) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 1204357) (lf 3375481) (lf 111063963189322) (lf 1204357)) (node (lf 11611185293) (lf 7526983229984559317008) (lf 11611185293) (lf 11611185293)) (node (lf 1695823) (lf 141296640524300) (lf 1695823) (lf 1695823)) (node (lf 16175161517) (lf 111059801817130) (lf 16175161517) (lf 16175161517))) (node (node (lf 7527046286980775231620) (lf 1080953530968047640) (lf 9076897047244492931098) (lf 7527046286980775231620)) (node (lf 1107989974287310998) (lf 7822257240352062128152) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8929206034056095482002) (lf 111060741341217) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440148023) (lf 1098955282677383180) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10330573028833030774804) (lf 783720904101576748) (lf 945866977925742634) (lf 10330573028833030774804)) (node (lf 4228341791) (lf 9297933719155262193694) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 141303216980010) (lf 14564384921) (lf 14564384921)) (node (lf 9445881518900173848766) (lf 909834886398427204) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 122606218076311) (lf 918844286085726280) (lf 1099009159150338158) (lf 122606218076311)) (node (lf 117661570228418) (lf 8855419035764380090414) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376087583) (lf 909804099670196236) (lf 6376087583) (lf 6376087583)) (node (lf 3326259) (lf 134148203626516) (lf 3326259) (lf 3326259)))) (node (node (node (lf 84122371432581) (lf 3441021) (lf 1108019658819027060) (lf 84122371432581)) (node (lf 3288719377) (lf 8043735258429244735504) (lf 3288719377) (lf 3288719377)) (node (lf 131405532717199) (lf 76968632786956) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648379043718479918) (lf 1098986070345678916) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 927837191354310794) (lf 963859940924637212) (lf 1098968476816916516) (lf 927837191354310794)) (node (lf 12416639129) (lf 8043492070646436053020) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771141) (lf 882794047985975322) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371592886) (lf 134149948997652) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 87421711769747) (lf 900815593925050414) (lf 107760327360562) (lf 87421711769747)) (node (lf 17114325167) (lf 9371783745845017919518) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905947) (lf 10805526578) (lf 52232909905947) (lf 52232909905947)) (node (lf 3383707) (lf 1071972169565454418) (lf 3383707) (lf 3383707))) (node (node (lf 1319071) (lf 1144027565989544014) (lf 1319071) (lf 1319071)) (node (lf 14564270277) (lf 8043618185729653817398) (lf 14564270277) (lf 14564270277)) (node (lf 17114587295) (lf 9530572922) (lf 17114587295) (lf 17114587295)) (node (lf 3539273) (lf 1098989367538040852) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10403029131) (lf 756694357259911184) (lf 945840589646413850) (lf 10403029131)) (node (lf 16174686377) (lf 9371648634557661675544) (lf 16174686377) (lf 16174686377)) (node (lf 5436448841) (lf 9529802785) (lf 5436448841) (lf 5436448841)) (node (lf 1657395039200722992) (lf 1108000966181830738) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 7674638256168252850316) (lf 878304192522305566) (lf 7748542328248197529636) (lf 7674638256168252850316)) (node (lf 67623924949019) (lf 7822257242551085383708) (lf 67623924949019) (lf 67623924949019)) (node (lf 119311441649815) (lf 141297579933722) (lf 119311441649815) (lf 119311441649815)) (node (lf 69827377979483) (lf 882790198889971738) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8043618172539944263818) (lf 954862087988478004) (lf 945864786552963140) (lf 8043618172539944263818)) (node (lf 1548473) (lf 9371765739143089799212) (lf 1548473) (lf 1548473)) (node (lf 999920078253867210) (lf 945866977925742625) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 135249997512724) (lf 3244315) (lf 3244315))) (node (node (lf 810742502000967812) (lf 1135026963804553306) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 129206375243915) (lf 9298077849736501100602) (lf 129206375243915) (lf 129206375243915)) (node (lf 1826977) (lf 10067443762) (lf 1826977) (lf 1826977)) (node (lf 3277139) (lf 90170020216868) (lf 3277139) (lf 3277139)))) (node (node (node (lf 112710479093899) (lf 878288798956634136) (lf 9076680874462378754074) (lf 112710479093899)) (node (lf 134702591025317) (lf 6641602569237720039448) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855378520966094717072) (lf 115454224113684) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8389566549) (lf 693631311247785996) (lf 8389566549) (lf 8389566549))) (node (node (lf 100615582834835) (lf 783718705078321192) (lf 111055640870954) (lf 100615582834835)) (node (lf 4094009373) (lf 9298140883638609985564) (lf 4094009373) (lf 4094009373)) (node (lf 9076798002144061472918) (lf 1098968479837356068) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980353213) (lf 90169483935780) (lf 16980353213) (lf 16980353213))) (node (node (lf 121506572230797) (lf 1080963977066709046) (lf 945866985710436426) (lf 121506572230797)) (node (lf 46734412161093) (lf 9150404811357684154414) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 1157559260625666158) (lf 8389369885) (lf 8389369885)) (node (lf 3326247) (lf 1071946878649925652) (lf 3326247) (lf 3326247))) (node (node (lf 828759099802157192) (lf 6862873421732043227152) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14027432139) (lf 9372026965513663807564) (lf 14027432139) (lf 14027432139)) (node (lf 958533) (lf 1098962980601495578) (lf 958533) (lf 958533)) (node (lf 3473761) (lf 10067329066) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335435) (lf 3473785) (lf 135253219000438) (lf 1335435)) (node (lf 4228243499) (lf 8043492064049366286352) (lf 4228243499) (lf 4228243499)) (node (lf 1504262754990161999) (lf 141301338144850) (lf 1504262754990161999) (lf 1504262754990161999)) (node (lf 16174915757) (lf 9127804970) (lf 16174915757) (lf 16174915757))) (node (node (lf 113809185431691) (lf 734173611149213724) (lf 108862657347620) (lf 113809185431691)) (node (lf 1515577) (lf 9372062965723380514840) (lf 1515577) (lf 1515577)) (node (lf 46734814781461) (lf 141303619960948) (lf 46734814781461) (lf 46734814781461)) (node (lf 1684415537855774774) (lf 882782500966400012) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 828750302635278472) (lf 900814494413422636) (lf 111058862293034) (lf 828750302635278472)) (node (lf 8523341879) (lf 7527055295275178770462) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 8187625505) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 1107993270003089476) (lf 1056889) (lf 1056889))) (node (node (lf 105014031999119) (lf 1117002669690388552) (lf 105014031999119) (lf 105014031999119)) (node (lf 1477229061658452036) (lf 9150666020136072118318) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 8523604047) (lf 9530572820) (lf 8523604047) (lf 8523604047)) (node (lf 3408193) (lf 909834881834975252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370117) (lf 3359103) (lf 738675004639838234) (lf 110511187370117)) (node (lf 7583703085) (lf 9372062961325334003728) (lf 7583703085) (lf 7583703085)) (node (lf 131406606491791) (lf 1157536164304470028) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735727) (lf 115462009585746) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1225023082331373585) (lf 1116982328255512604) (lf 7453367401470543560740) (lf 1225023082331373585)) (node (lf 16711622837) (lf 9371657643955939688476) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269854716114) (lf 1157536165243994138) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955258445950812216) (lf 90170020970532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102814874558611) (lf 954870335063883822) (lf 135253218738226) (lf 102814874558611)) (node (lf 499761) (lf 9298140884738121613342) (lf 499761) (lf 499761)) (node (lf 50033349713947) (lf 945863679390810145) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440913) (lf 1099009160492515438) (lf 3440913) (lf 3440913))) (node (node (lf 1351843) (lf 1080980469741125716) (lf 1351843) (lf 1351843)) (node (lf 14564270217) (lf 9371864823832450269238) (lf 14564270217) (lf 14564270217)) (node (lf 778321) (lf 9127149588) (lf 778321) (lf 778321)) (node (lf 3293515) (lf 134148606820372) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13624369291) (lf 819744752043212816) (lf 882790193923768346) (lf 13624369291)) (node (lf 168228903354419) (lf 6641539518842936737816) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436416017) (lf 141300398669892) (lf 5436416017) (lf 5436416017)) (node (lf 16175194321) (lf 1108019657879502964) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161207443) (lf 918841536971112478) (lf 909817292870205476) (lf 14161207443)) (node (lf 104466222637210) (lf 9297996768450533867548) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631447) (lf 90170758414372) (lf 122609976631447) (lf 122609976631447)) (node (lf 1702429936701104218) (lf 1071941383239876634) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 15944730714125) (lf 1116991674574110772) (lf 7748542345840383574084) (lf 15944730714125)) (node (lf 1515697) (lf 9298113870836938735660) (lf 1515697) (lf 1515697)) (node (lf 990912328639266970) (lf 1098989370558283850) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 882790193923571732) (lf 3375389) (lf 3375389))) (node (node (lf 450607) (lf 1144046257687216240) (lf 450607) (lf 450607)) (node (lf 8634004080183119200394) (lf 9371873833230728282170) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1810593) (lf 115458788360274) (lf 1810593) (lf 1810593)) (node (lf 3424597) (lf 945846091768283172) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112709673787525) (lf 783715955561054232) (lf 1071965573300994074) (lf 112709673787525)) (node (lf 134153036562613) (lf 7822194189957278826520) (lf 134153036562613) (lf 134153036562613)) (node (lf 185823505580115) (lf 141303619682324) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028053) (lf 738667308058443788) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782161559) (lf 837761900606865448) (lf 8187691050) (lf 118209782161559)) (node (lf 12685107373) (lf 9372080982320913285148) (lf 12685107373) (lf 12685107373)) (node (lf 5973401673) (lf 90170759004196) (lf 5973401673) (lf 5973401673)) (node (lf 69827243728991) (lf 111060204470314) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 990895282853224602) (lf 1144021519950659638) (lf 115462009471058) (lf 990895282853224602)) (node (lf 117111747322053) (lf 8043618181331607306286) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853149) (lf 1108019659557224564) (lf 14832853149) (lf 14832853149)) (node (lf 3195179) (lf 3355787284) (lf 3195179) (lf 3195179))) (node (node (lf 163831125213227) (lf 9297843639466133225488) (lf 163831125213227) (lf 163831125213227)) (node (lf 112713566560397) (lf 9372026969911710318676) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712081577) (lf 90169080692772) (lf 16712081577) (lf 16712081577)) (node (lf 3211631) (lf 115458787917874) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 873787397950750852) (lf 3219847) (lf 1098989369820086346) (lf 873787397950750852)) (node (lf 104465417232526) (lf 8043591143241168617488) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405666967751) (lf 135250735857782) (lf 131405666967751) (lf 131405666967751)) (node (lf 131957100478636) (lf 115457848393778) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 96217938911371) (lf 783715955829489692) (lf 1098968476816850980) (lf 96217938911371)) (node (lf 3825639465) (lf 6420178592157042720796) (lf 3825639465) (lf 3825639465)) (node (lf 64327135043605) (lf 738678859909857306) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775308983) (lf 108861047390220) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 972878685320454280) (lf 963864889196724268) (lf 1108016358136594474) (lf 972878685320454280)) (node (lf 12819325111) (lf 6863008537417445982238) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 13287964705) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 130855172423790) (lf 2105593) (lf 2105593))) (node (node (lf 8191210140627843104918) (lf 981896879892283468) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 9372080992216517935150) (lf 110514274869385) (lf 110514274869385)) (node (lf 14967070927) (lf 9530572850) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 107760327360532) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261177481) (lf 3473791) (lf 7748371185964799000602) (lf 110512261177481)) (node (lf 11879702701) (lf 6346382606463792283672) (lf 11879702701) (lf 11879702701)) (node (lf 8781650092566125297806) (lf 1098966829160628236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 13288669306) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114908697059469) (lf 878294296917508126) (lf 9076680879959936892964) (lf 114908697059469)) (node (lf 1531963) (lf 6862972507520915324956) (lf 1531963) (lf 1531963)) (node (lf 1761367) (lf 1157555956453589018) (lf 1761367) (lf 1761367)) (node (lf 136905775554777) (lf 13288784014) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073885339) (lf 1116988376039227438) (lf 111058862293042) (lf 120409073885339)) (node (lf 1056825) (lf 9371765736944066543656) (lf 1056825) (lf 1056825)) (node (lf 104576584825608357357961242) (lf 1098986072023400516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178773) (lf 90170020102164) (lf 3178773) (lf 3178773))) (node (node (lf 3557105701) (lf 981902377450422358) (lf 3557105701) (lf 3557105701)) (node (lf 1486237360290627659) (lf 9371900852629469298742) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 729169) (lf 111059801817108) (lf 729169) (lf 729169)) (node (lf 3457357) (lf 882790199426842650) (lf 3457357) (lf 3457357)))) (node (node (node (lf 42333143965709) (lf 954852740864573456) (lf 1098962979258777626) (lf 42333143965709)) (node (lf 31339638579221) (lf 7600770210677578252312) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948559) (lf 141303619895412) (lf 16174948559) (lf 16174948559)) (node (lf 16443662547) (lf 882783601685987340) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 963859941058854942) (lf 945846089889234980) (lf 46731190542357)) (node (lf 1548349) (lf 9298077833243826683932) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 108862657298465) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020102025499227619420) (lf 90169483345956) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51129237069837) (lf 900819991971561526) (lf 909834885056249924) (lf 51129237069837)) (node (lf 2105521) (lf 9372062976718496792620) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 141300801159242) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 1098962979258581012) (lf 3490077) (lf 3490077))) (node (node (lf 3825541157) (lf 1144052854756982908) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921869) (lf 9298140900131284402234) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105553) (lf 10067443834) (lf 2105553) (lf 2105553)) (node (lf 3473751) (lf 90170020806692) (lf 3473751) (lf 3473751)))) (node (node (node (lf 95118293049477) (lf 837759151089598488) (lf 7748542322750639390746) (lf 95118293049477)) (node (lf 1499191) (lf 6862972505321892069400) (lf 1499191) (lf 1499191)) (node (lf 118211795902611) (lf 141297580163098) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135043461982863572) (lf 9002749775282748817420) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 819742003801809042) (lf 954855490918711336) (lf 1098986069003108394) (lf 819742003801809042)) (node (lf 12685058205) (lf 9297915704756752678942) (lf 12685058205) (lf 12685058205)) (node (lf 8120901717) (lf 17247387690) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711701987074490430) (lf 135249460641834) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 52231030431771) (lf 954865386523361338) (lf 9003083075740035301450) (lf 52231030431771)) (node (lf 7822338331541218279556) (lf 9371783754641110941742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16980353229) (lf 141303753949302) (lf 16980353229) (lf 16980353229)) (node (lf 3326251) (lf 115454224187412) (lf 3326251) (lf 3326251))) (node (node (lf 33538124898341) (lf 8043483056850111528976) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432133) (lf 9372081014206750490710) (lf 14027432133) (lf 14027432133)) (node (lf 16644964520) (lf 945846090828759076) (lf 16644964520) (lf 16644964520)) (node (lf 3441009) (lf 10067329074) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 11074117765) (lf 3342715) (lf 1108000967121354834) (lf 11074117765)) (node (lf 130854635823246) (lf 9297996761853464100880) (lf 130854635823246) (lf 130854635823246)) (node (lf 131405532717255) (lf 82472767594508) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 108864805601348) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 783713206245908618) (lf 878304192388087836) (lf 108862657413156) (lf 783713206245908618)) (node (lf 8120639529) (lf 7526983236581629083676) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771155) (lf 88521021210650) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310192311) (lf 9529802772) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50031738724379) (lf 1135001675037114412) (lf 108864805044274) (lf 50031738724379)) (node (lf 12819292335) (lf 8043618172535514284062) (lf 12819292335) (lf 12819292335)) (node (lf 51133398212635) (lf 134151224066098) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 945866981952340042) (lf 3449251) (lf 3449251))) (node (node (lf 270367) (lf 1144026466477916236) (lf 270367) (lf 270367)) (node (lf 119310502125705) (lf 9371864822732938641460) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587351) (lf 115458251489362) (lf 17114587351) (lf 17114587351)) (node (lf 3342661) (lf 134153707094036) (lf 3342661) (lf 3342661)))) (node (node (node (lf 900812294115631236) (lf 878285499884830736) (lf 738675009471676442) (lf 900812294115631236)) (node (lf 11879686313) (lf 7600761203478323494936) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 17248206990) (lf 5436465229) (lf 5436465229)) (node (lf 1144046262788145326) (lf 1107996568135319626) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 97316510998665) (lf 878297595452440606) (lf 1071965573972082724) (lf 97316510998665)) (node (lf 34638576050203) (lf 9371756723147742019612) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441748167) (lf 1157560354500165658) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114361) (lf 135249997709430) (lf 16712114361) (lf 16712114361))) (node (node (lf 120409073901723) (lf 837768497676632116) (lf 1108019656671526962) (lf 120409073901723)) (node (lf 1564857) (lf 9372026945722454507560) (lf 1564857) (lf 1564857)) (node (lf 122610245066955) (lf 107762945048644) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 13288783892) (lf 3408153) (lf 3408153))) (node (node (lf 99517413499013) (lf 1135024764781297750) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410416455883) (lf 9372062982216054931510) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827037) (lf 9127804948) (lf 1827037) (lf 1827037)) (node (lf 3457359) (lf 1098962981541019674) (lf 3457359) (lf 3457359)))) (node (node (node (lf 86321394720907) (lf 1134996725959720976) (lf 7453367395972985421850) (lf 86321394720907)) (node (lf 64324987412517) (lf 9150296712871999160344) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 90170758299668) (lf 14027432081) (lf 14027432081)) (node (lf 8389599349) (lf 738667307118788620) (lf 8389599349) (lf 8389599349))) (node (node (lf 1243039678521868309) (lf 1116982328389730334) (lf 1098968477220110372) (lf 1243039678521868309)) (node (lf 8389107771) (lf 9298113862040845713436) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 945846087204503585) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025498824769596) (lf 945846091231412260) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736280084) (lf 954870335600754742) (lf 9003083072441500418116) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 9371756733043346669614) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 115456908869665) (lf 8389369941) (lf 8389369941)) (node (lf 3473695) (lf 882795691481792532) (lf 3473695) (lf 3473695))) (node (node (lf 12416524453) (lf 6198790635077291409424) (lf 12416524453) (lf 12416524453)) (node (lf 100344237589254090412032012) (lf 9372026963314640552008) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925315) (lf 882790198487318554) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 115458787917866) (lf 3318163) (lf 3318163)))) (node (node (node (lf 6346382602072256233604) (lf 927831143637172248) (lf 945840592331096090) (lf 6346382602072256233604)) (node (lf 135802102669463) (lf 6862999526919656341528) (lf 135802102669463) (lf 135802102669463)) (node (lf 8929206034056162730178) (lf 17248206898) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982617780) (lf 945832893065019404) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 963870386419851410) (lf 1080956280485314600) (lf 115462009143338) (lf 963870386419851410)) (node (lf 16980091037) (lf 7527046288075924013086) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 111055640805409) (lf 8120901657) (lf 8120901657)) (node (lf 1153061708850118878) (lf 111060204470322) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10551960982613844549658) (lf 1080966176089964602) (lf 1098989367941038154) (lf 10551960982613844549658)) (node (lf 118211393167559) (lf 9371873826633658515502) (lf 118211393167559) (lf 118211393167559)) (node (lf 1826911) (lf 76974941093900) (lf 1826911) (lf 1826911)) (node (lf 3195187) (lf 13287964692) (lf 3195187) (lf 3195187))) (node (node (lf 11068316686594672459788) (lf 6420178585559972954128) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793800333) (lf 9372081016405773746266) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958123) (lf 90169081282596) (lf 1958123) (lf 1958123)) (node (lf 3539313) (lf 1071964473520930884) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 1335429) (lf 3408249) (lf 115462009700434) (lf 1335429)) (node (lf 12684992653) (lf 7600770206279531741200) (lf 12684992653) (lf 12684992653)) (node (lf 61028331806795) (lf 17248092180) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980467917) (lf 115457848393770) (lf 16980467917) (lf 16980467917))) (node (node (lf 7527046286980976582788) (lf 1116982327987077144) (lf 1098962979661971482) (lf 7527046286980976582788)) (node (lf 135252279746710) (lf 8043618169236979400728) (lf 135252279746710) (lf 135252279746710)) (node (lf 1744981) (lf 111061480161354) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 76974001635340) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462601) (lf 810742501865848876) (lf 1071967769371164714) (lf 101715094462601)) (node (lf 8523341883) (lf 9371720695450234617886) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 134151224066090) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 945863683417456708) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031887) (lf 954873083104755784) (lf 1108016358405095534) (lf 105014032031887)) (node (lf 1646665) (lf 9150566940944269787182) (lf 1646665) (lf 1646665)) (node (lf 6376054863) (lf 945832896689225740) (lf 6376054863) (lf 6376054863)) (node (lf 3391797) (lf 135247849472020) (lf 3391797) (lf 3391797)))) (node (node (node (lf 92918464454789) (lf 3473789) (lf 134150485917812) (lf 92918464454789)) (node (lf 7583703087) (lf 9298140877041540218896) (lf 7583703087) (lf 7583703087)) (node (lf 131406606491847) (lf 141296639754252) (lf 131406606491847) (lf 131406606491847)) (node (lf 1648386740299874350) (lf 1107993269600436292) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1187857) (lf 981874339434151964) (lf 1107975676205875236) (lf 1187857)) (node (lf 16711622839) (lf 8855148809891132719132) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 108862456938522) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050111280234678) (lf 135249460641812) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 87421711769739) (lf 918829992434565166) (lf 111063962566706) (lf 87421711769739)) (node (lf 17114325151) (lf 8043699237328807100446) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 17247977522) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 1098993767329726546) (lf 3244301) (lf 3244301))) (node (node (lf 1319069) (lf 963886879429279828) (lf 1319069) (lf 1319069)) (node (lf 119310502109321) (lf 9297996782744185028662) (lf 119310502109321) (lf 119310502109321)) (node (lf 9371950412022486253726) (lf 10067443732) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3162443) (lf 1098993765584617492) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624254603) (lf 774708755769425936) (lf 1071941381091835930) (lf 13624254603)) (node (lf 16174686353) (lf 6198817661073102192664) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 17248141354) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 115457848721490) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 7674638256168252850312) (lf 900809546275553310) (lf 8781559996377811468324) (lf 7674638256168252850312)) (node (lf 67623924883483) (lf 8043618171436002656284) (lf 67623924883483) (lf 67623924883483)) (node (lf 135804250415255) (lf 90162772344865) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827377979451) (lf 108861987078170) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8043618171440365453450) (lf 963869287243235380) (lf 1098987173883838532) (lf 8043618171440365453450)) (node (lf 1548465) (lf 7527109346167288709164) (lf 1548465) (lf 1548465)) (node (lf 8191345281055680184474) (lf 1157540566511796298) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3277083) (lf 738675003700232212) (lf 3277083) (lf 3277083))) (node (node (lf 3691372585) (lf 1144034163059310682) (lf 3691372585) (lf 3691372585)) (node (lf 129207314800843) (lf 9371864826031473524794) (lf 129207314800843) (lf 129207314800843)) (node (lf 1810649) (lf 107762206965828) (lf 1810649) (lf 1810649)) (node (lf 3293523) (lf 882795696984981540) (lf 3293523) (lf 3293523)))) (node (node (node (lf 112711552835723) (lf 756694357796782104) (lf 882790197547794458) (lf 112711552835723)) (node (lf 134702859460773) (lf 7379472332187444281368) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 141301337702420) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 693631311784656908) (lf 8389566517) (lf 8389566517))) (node (node (lf 118207768879251) (lf 878297596123529256) (lf 115454224252970) (lf 118207768879251)) (node (lf 8389107757) (lf 9371927859933582409756) (lf 8389107757) (lf 8389107757)) (node (lf 9076798001593970114710) (lf 1098968477689872420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609204125884) (lf 9529868330) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 121508719730843) (lf 1116992774085738550) (lf 111063962959946) (lf 121508719730843)) (node (lf 5167980613) (lf 9297978763947629002798) (lf 5167980613) (lf 5167980613)) (node (lf 14832853205) (lf 1157560360137310318) (lf 14832853205) (lf 14832853205)) (node (lf 3424553) (lf 1098968476816801812) (lf 3424553) (lf 3424553))) (node (node (lf 32438747504683) (lf 7822104113566684741648) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 9372062994310682837068) (lf 114912724082829) (lf 114912724082829)) (node (lf 958501) (lf 1107970179856252954) (lf 958501) (lf 958501)) (node (lf 3490145) (lf 107762206408754) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597579) (lf 3506553) (lf 13288783994) (lf 1597579)) (node (lf 7449468971) (lf 9297870661063897497616) (lf 7449468971) (lf 7449468971)) (node (lf 114912858300615) (lf 130852689346670) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980222125) (lf 107761266884658) (lf 16980222125) (lf 16980222125))) (node (node (lf 96217938927759) (lf 878288799225069596) (lf 909817289648717860) (lf 96217938927759)) (node (lf 3825655861) (lf 9372080980121890029592) (lf 3825655861) (lf 3825655861)) (node (lf 64327135158293) (lf 141303754178678) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672243) (lf 909835985775837196) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 972865490711134344) (lf 918828892922937388) (lf 1071972167417741354) (lf 972865490711134344)) (node (lf 4228243487) (lf 7822203200455068467230) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 10805526570) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 107761669980228) (lf 1056881) (lf 1056881))) (node (node (lf 122606218043535) (lf 1135017068199903304) (lf 122606218043535) (lf 122606218043535)) (node (lf 114912455614661) (lf 9298239972726016966702) (lf 114912455614661) (lf 114912455614661)) (node (lf 6375989279) (lf 10067493000) (lf 6375989279) (lf 6375989279)) (node (lf 3440961) (lf 945863679390810132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 7231862351899992031258) (lf 110512261111941)) (node (lf 3288670225) (lf 9372080975723843518480) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297862) (lf 1157540562351046668) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 130855172374638) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 10035389090458612408332) (lf 1134996726765027356) (lf 7748515306650433257508) (lf 10035389090458612408332)) (node (lf 12416524441) (lf 6862963500321660567580) (lf 12416524441) (lf 12416524441)) (node (lf 1098997070630109380) (lf 945844442769276954) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13872528070710259286072) (lf 10067492906) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120407060603027) (lf 963865988708352046) (lf 13288554546) (lf 120407060603027)) (node (lf 499745) (lf 9371927861033094037534) (lf 499745) (lf 499745)) (node (lf 67626072694811) (lf 1157540566109143108) (lf 67626072694811) (lf 67626072694811)) (node (lf 3457297) (lf 1108016359747272814) (lf 3457297) (lf 3457297))) (node (node (lf 1351717) (lf 1117009266760155220) (lf 1351717) (lf 1351717)) (node (lf 7969930299079227113608) (lf 7822347328837284118582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 778273) (lf 9127215124) (lf 778273) (lf 778273)) (node (lf 3342667) (lf 738675011350724634) (lf 3342667) (lf 3342667)))) (node (node (node (lf 909811796654784651) (lf 837759150552727568) (lf 108861986324506) (lf 909811796654784651)) (node (lf 168229171789875) (lf 6862900447727854010392) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965201) (lf 13288718369) (lf 7583965201) (lf 7583965201)) (node (lf 16175194289) (lf 134149546393716) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161240211) (lf 927831144039825438) (lf 8781596025174830497828) (lf 14161240211)) (node (lf 104466222637210) (lf 9371783744745506291740) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804116164807) (lf 882795691481792545) (lf 135804116164807) (lf 135804116164807)) (node (lf 1702428837122097210) (lf 1098962981004148762) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 33537051025429) (lf 1135006073083625524) (lf 8781560013969997512772) (lf 33537051025429)) (node (lf 1515681) (lf 9298140892434703007788) (lf 1515681) (lf 1515681)) (node (lf 999919527894007962) (lf 1157559258209747018) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 108861986127892) (lf 3391773) (lf 3391773))) (node (node (lf 161631833538600) (lf 1144046259834699888) (lf 161631833538600) (lf 161631833538600)) (node (lf 8634058123378647646346) (lf 8043735281518988918842) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1777873) (lf 130851951149166) (lf 1777873) (lf 1777873)) (node (lf 3539285) (lf 1071946881334886436) (lf 3539285) (lf 3539285)))) (node (node (node (lf 95118293082253) (lf 878297595049787416) (lf 1098987171065266202) (lf 95118293082253)) (node (lf 134152768102564) (lf 8043555118842196099096) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823505596499) (lf 8187551764) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028021) (lf 7231862344203410636812) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615985488019) (lf 900812295390167080) (lf 108864805044266) (lf 100615985488019)) (node (lf 12685107357) (lf 6420223629252828135454) (lf 12685107357) (lf 12685107357)) (node (lf 8120901719) (lf 141298251022372) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634747966) (lf 115458251046954) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8117414157133615939724) (lf 900822190994817082) (lf 134153707143284) (lf 8117414157133615939724)) (node (lf 112713432342661) (lf 8855274920576303972398) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832804045) (lf 1157560360539963508) (lf 14832804045) (lf 14832804045)) (node (lf 3244331) (lf 107756703268884) (lf 3244331) (lf 3244331))) (node (node (lf 163831125229611) (lf 9371630615761105649680) (lf 163831125229611) (lf 163831125229611)) (node (lf 14832738507) (lf 9372062998708729348180) (lf 14832738507) (lf 14832738507)) (node (lf 16174882985) (lf 882795696045457444) (lf 16174882985) (lf 16174882985)) (node (lf 3285391) (lf 130851950936114) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 9463472261) (lf 3244411) (lf 1107996569074843722) (lf 9463472261)) (node (lf 130854635831471) (lf 9371765723749927010320) (lf 130854635831471) (lf 130854635831471)) (node (lf 114912858267791) (lf 10805641338) (lf 114912858267791) (lf 114912858267791)) (node (lf 138554170245292) (lf 130851011412018) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 113810124955787) (lf 810737553593761820) (lf 1107975676205809700) (lf 113810124955787)) (node (lf 3825639449) (lf 6641539521041959993372) (lf 3825639449) (lf 3825639449)) (node (lf 102762974726248130400632852) (lf 84665214181402) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310421719) (lf 9002920912068589207564) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1269787) (lf 981879287706239020) (lf 130850071887914) (lf 1269787)) (node (lf 12819325103) (lf 7379535385880762466334) (lf 12819325103) (lf 12819325103)) (node (lf 51133398278219) (lf 141301337702450) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105585) (lf 134153707307124) (lf 2105585) (lf 2105585))) (node (node (lf 8191210140627843104910) (lf 1080976071694614604) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399367) (lf 9371765743541136310324) (lf 14027399367) (lf 14027399367)) (node (lf 17114587355) (lf 107761670094916) (lf 17114587355) (lf 17114587355)) (node (lf 3547567) (lf 111063962566676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3506559) (lf 8781388854094412939290) (lf 110512261243017)) (node (lf 11879702697) (lf 6420169582758764707864) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125265038) (lf 1157559254048997388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788374734) (lf 945866981549686858) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 97316511015049) (lf 774708756708950046) (lf 882795695105933348) (lf 97316511015049)) (node (lf 67624059232283) (lf 9371729701549977747484) (lf 67624059232283) (lf 67624059232283)) (node (lf 1540282755513507922) (lf 1098966830100152346) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 16712130777) (lf 111060741898314) (lf 16712130777) (lf 16712130777))) (node (node (lf 102815008776339) (lf 1135002774548742190) (lf 1098993765584617522) (lf 102815008776339)) (node (lf 401441) (lf 8043618178033072422952) (lf 401441) (lf 401441)) (node (lf 121510733439179) (lf 1157559257807093828) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227925) (lf 10066673684) (lf 3227925) (lf 3227925))) (node (node (lf 3557138469) (lf 981902379597906006) (lf 3557138469) (lf 3557138469)) (node (lf 181424653697099) (lf 9371909859828724056118) (lf 181424653697099) (lf 181424653697099)) (node (lf 729121) (lf 130851011411988) (lf 729121) (lf 729121)) (node (lf 3490125) (lf 909811797191114778) (lf 3490125) (lf 3490125)))) (node (node (node (lf 42334217707533) (lf 981874338628845584) (lf 1107970178647736346) (lf 42334217707533)) (node (lf 33538661834789) (lf 7822131139562495524888) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 17248141434) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 1071934786035892236) (lf 16577880275) (lf 16577880275))) (node (node (lf 46732801155093) (lf 981874339568369694) (lf 9003083054849314373668) (lf 46732801155093)) (node (lf 4094124085) (lf 9371864809538799108124) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 141300533067812) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020102025499227619388) (lf 882795696448110628) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51131384569883) (lf 918834390481076278) (lf 8781596042767016542276) (lf 51131384569883)) (node (lf 2105505) (lf 9372080991117006307372) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 1157555960211685458) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 84670582833172) (lf 3359007) (lf 3359007))) (node (node (lf 1333096279248805924) (lf 1144052856904466556) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 42336231399437) (lf 9371927876426256826426) (lf 42336231399437) (lf 42336231399437)) (node (lf 1712289) (lf 738675010411200538) (lf 1712289) (lf 1712289)) (node (lf 3539287) (lf 10066739242) (lf 3539287) (lf 3539287)))) (node (node (node (lf 112710479093893) (lf 878304192119652376) (lf 9002920919765170602010) (lf 112710479093893)) (node (lf 3825655859) (lf 7379481339386699038744) (lf 3825655859) (lf 3825655859)) (node (lf 120410819158163) (lf 90170020102177) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135043461982863540) (lf 738667312890281996) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963857191877664914) (lf 954870334661230632) (lf 1107993268392067114) (lf 963857191877664914)) (node (lf 16980091061) (lf 6420241643651337650206) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 107756703268897) (lf 5973385241) (lf 5973385241)) (node (lf 140204310388959) (lf 9530458154) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1288063580436160538) (lf 963872585778118714) (lf 9076870052035007725642) (lf 1288063580436160538)) (node (lf 918844288368394372) (lf 9371864819434403758126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14832738461) (lf 78074721927180) (lf 14832738461) (lf 14832738461)) (node (lf 3391789) (lf 134148203560980) (lf 3391789) (lf 3391789))) (node (node (lf 24741897609229) (lf 9371648630159615164432) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 9298239996915272777818) (lf 114912724033677) (lf 114912724033677)) (node (lf 16107765928) (lf 1071946880395362340) (lf 16107765928) (lf 16107765928)) (node (lf 3457393) (lf 108864805716036) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 13221601413) (lf 3375485) (lf 1099009161029386350) (lf 13221601413)) (node (lf 1450033) (lf 9371783738148436525072) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 693631310643806220) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 909834885995774020) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394321764490) (lf 900809546141335580) (lf 909817289648783396) (lf 927828394321764490)) (node (lf 8120639513) (lf 7600770212876601507868) (lf 8120639513) (lf 8120639513)) (node (lf 121510330785989) (lf 84671052791834) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144050661371822294) (lf 9529868308) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 50031738740763) (lf 810743601377476654) (lf 909834881834975282) (lf 50031738740763)) (node (lf 12819292319) (lf 8855274911780210950174) (lf 12819292319) (lf 12819292319)) (node (lf 67626206978075) (lf 141303619682354) (lf 67626206978075) (lf 67626206978075)) (node (lf 3482023) (lf 1071967771518943306) (lf 3482023) (lf 3482023))) (node (node (lf 270365) (lf 1080977171206242382) (lf 270365) (lf 270365)) (node (lf 13490512009) (lf 9298113875234985246772) (lf 13490512009) (lf 13490512009)) (node (lf 14967038111) (lf 130851414278254) (lf 14967038111) (lf 14967038111)) (node (lf 3424585) (lf 135253218738196) (lf 3424585) (lf 3424585)))) (node (node (node (lf 900812294652502148) (lf 734172510832263184) (lf 882790193923702810) (lf 900812294652502148)) (node (lf 11879686289) (lf 7895909108658213191704) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 88521021964314) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712696787118) (lf 111059802210378) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 114908697043081) (lf 810737553727979550) (lf 1098987171736354852) (lf 114908697043081)) (node (lf 67624193450027) (lf 6863008536317934354460) (lf 67624193450027) (lf 67624193450027)) (node (lf 135804250415315) (lf 84670582890522) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 10067492986) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6862900449933387776138) (lf 900818892459933748) (lf 134148606820402) (lf 6862900449933387776138)) (node (lf 1564849) (lf 9372080988917983051816) (lf 1564849) (lf 1564849)) (node (lf 122610245066907) (lf 141300398506052) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 111060741341204) (lf 3424537) (lf 3424537))) (node (node (lf 6641602578041397330052) (lf 1144031964036055126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 113813212455051) (lf 9372080996614564446262) (lf 113813212455051) (lf 113813212455051)) (node (lf 1827033) (lf 84672462782490) (lf 1827033) (lf 1827033)) (node (lf 3162451) (lf 1107970180795777050) (lf 3162451) (lf 3162451)))) (node (node (node (lf 95117487743115) (lf 734172511369134104) (lf 7748515301152875118618) (lf 95117487743115)) (node (lf 64324987412501) (lf 9297870665461944008728) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948553) (lf 2818842644) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 76968632680460) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645553180693) (lf 1134996726899245086) (lf 1107975676474867748) (lf 10182981059645553180693)) (node (lf 4094074925) (lf 9371909845535072895004) (lf 4094074925) (lf 4094074925)) (node (lf 8191327264458147414166) (lf 1071946878649925665) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549853) (lf 1071946880798015524) (lf 16980549853) (lf 16980549853))) (node (node (lf 85837127663781805736280076) (lf 963870386754863158) (lf 9076870048736472842308) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 6863008546213539004462) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 115459526443090) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 108862657298452) (lf 3490079) (lf 3490079))) (node (node (lf 11342749833) (lf 6346364587667236257808) (lf 11342749833) (lf 11342749833)) (node (lf 12249052440094493458444) (lf 9372081006510169096264) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1925283) (lf 108861987029018) (lf 1925283) (lf 1925283)) (node (lf 3375457) (lf 130851950936106) (lf 3375457) (lf 3375457)))) (node (node (node (lf 7526974222789667537028) (lf 954852741401444376) (lf 9003083049351756234778) (lf 7526974222789667537028)) (node (lf 135802505322647) (lf 9371765728147973521432) (lf 135802505322647) (lf 135802505322647)) (node (lf 8043744303020015894674) (lf 107762206408737) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023543) (lf 76974001569804) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 1116985077504344104) (lf 134153707094058) (lf 1253401)) (node (lf 1564735) (lf 7822194193255813709854) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 141300800765994) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708850118846) (lf 130851414065202) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1288081174635479071) (lf 1116994973108994106) (lf 9076870056433054236754) (lf 1288081174635479071)) (node (lf 963883583378350274) (lf 9371900848231422787630) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 6376087639) (lf 76974941159436) (lf 6376087639) (lf 6376087639)) (node (lf 3227955) (lf 111055640870932) (lf 3227955) (lf 3227955))) (node (node (lf 11879686309) (lf 6641539514444890226704) (lf 11879686309) (lf 11879686309)) (node (lf 13758931085) (lf 9372063014101892137072) (lf 13758931085) (lf 13758931085)) (node (lf 1925323) (lf 9127215146) (lf 1925323) (lf 1925323)) (node (lf 3211639) (lf 1098986071285203012) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 1597573) (lf 3424633) (lf 130855172489326) (lf 1597573)) (node (lf 846773498580074636) (lf 7822131135164449013776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1504253957957607498) (lf 10805641266) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 16980517069) (lf 134149546344490) (lf 16980517069) (lf 16980517069))) (node (node (lf 87420906365067) (lf 1134996726496591896) (lf 1107970178916728858) (lf 87420906365067)) (node (lf 1107989974287310998) (lf 9371909843336049639448) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 48933972369429) (lf 141301338259538) (lf 48933972369429) (lf 48933972369429)) (node (lf 1684415537923153974) (lf 891820487754678284) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119307280507017) (lf 819749701120606252) (lf 1098989367538040874) (lf 119307280507017)) (node (lf 4228309039) (lf 6641611579735509680158) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 141303619682346) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 1071964472984059972) (lf 1056895) (lf 1056895))) (node (node (lf 122606218076303) (lf 981894680869027912) (lf 1108019656939978868) (lf 122606218076303)) (node (lf 180325813133380) (lf 9298140893534214635566) (lf 180325813133380) (lf 180325813133380)) (node (lf 8523604055) (lf 1071933686255829004) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 8187691028) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3506557) (lf 135249997545590) (lf 110510650499205)) (node (lf 3288703017) (lf 9371927853336512643088) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 882782497342234636) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735787) (lf 107761267327044) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1225023081257508876) (lf 981891931620196380) (lf 90168141168676) (lf 1225023081257508876)) (node (lf 12416622761) (lf 9150296715071022415900) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 909811792090505242) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2039929) (lf 9530458132) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 927837191689322542) (lf 115462009143346) (lf 102815008792731)) (node (lf 9371806279240076607646) (lf 8855419026968287068190) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626341195803) (lf 141300533329988) (lf 67626341195803) (lf 67626341195803)) (node (lf 3375377) (lf 1108000966584483922) (lf 3375377) (lf 3375377))) (node (node (lf 1319065) (lf 981901277938794580) (lf 1319065) (lf 1319065)) (node (lf 13490495625) (lf 9371783759039157452854) (lf 13490495625) (lf 13490495625)) (node (lf 778333) (lf 84671522357268) (lf 778333) (lf 778333)) (node (lf 3244363) (lf 1099009158747635732) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10403045515) (lf 783715955024183312) (lf 1098962979258712090) (lf 10403045515)) (node (lf 8855234388183685070992) (lf 6346391613663047041048) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448785) (lf 107761669537825) (lf 5436448785) (lf 5436448785)) (node (lf 1657395039200477232) (lf 1099009160089862254) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7674638256168252833928) (lf 900827138461597726) (lf 9002920925262728740900) (lf 7674638256168252833928)) (node (lf 104466222637210) (lf 8855274910680699322396) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631495) (lf 141298250367012) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727731871803) (lf 909811796654243866) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8043618172539877081226) (lf 981883685752750132) (lf 1107994373138595908) (lf 8043618172539877081226)) (node (lf 1548449) (lf 8043618180232095678508) (lf 1548449) (lf 1548449)) (node (lf 999920078253867162) (lf 1157555959674814538) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293467) (lf 84665214124052) (lf 3293467) (lf 3293467))) (node (node (lf 385065) (lf 1144034165206794330) (lf 385065) (lf 385065)) (node (lf 8634058124478226456770) (lf 8043708259921224646714) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1810641) (lf 13288784008) (lf 1810641) (lf 1810641)) (node (lf 3342675) (lf 108862658232356) (lf 3342675) (lf 3342675)))) (node (node (node (lf 86321394720901) (lf 774708756306296856) (lf 909835986715361306) (lf 86321394720901)) (node (lf 103366442524836) (lf 7527046284777389129752) (lf 103366442524836) (lf 103366442524836)) (node (lf 50033618231379) (lf 134148203487252) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 7231817308207136849932) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985504407) (lf 810740302842593320) (lf 134148203626538) (lf 100615985504407)) (node (lf 8389107741) (lf 9372026939125384740892) (lf 8389107741) (lf 8389107741)) (node (lf 1777753) (lf 1157559255659610148) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 107761669537834) (lf 2089087) (lf 2089087))) (node (node (lf 846764701413228684) (lf 1135007172595253302) (lf 1098993771087822930) (lf 846764701413228684)) (node (lf 5704884293) (lf 7600896323561772761134) (lf 5704884293) (lf 5704884293)) (node (lf 14832853197) (lf 130852689231982) (lf 14832853197) (lf 14832853197)) (node (lf 3457321) (lf 1107975676205760532) (lf 3457321) (lf 3457321))) (node (node (lf 1342104577880981547) (lf 7895891089861657165840) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 121509793849541) (lf 9372081008709192351820) (lf 121509793849541) (lf 121509793849541)) (node (lf 565285) (lf 84671523143706) (lf 565285) (lf 565285)) (node (lf 3514795) (lf 13288783922) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 945866982489210954) (lf 1335443)) (node (lf 131403519221903) (lf 9371702673355143708688) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 141303217193070) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554573144268) (lf 13288669234) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 113810124972175) (lf 756694358065217564) (lf 945846087204552740) (lf 113810124972175)) (node (lf 3825655833) (lf 6198817663272125448220) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610133) (lf 17248206970) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204444672215) (lf 945864782794866700) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 972878685320454294) (lf 927836092177694764) (lf 1098993765584617514) (lf 972878685320454294)) (node (lf 8523341871) (lf 6862999530218191224862) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 17247977514) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 111063963123786) (lf 2105599) (lf 2105599))) (node (node (lf 7010483411371519295630) (lf 1144024267454660680) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 119310502125765) (lf 9372026949020989390894) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523603999) (lf 90169484050468) (lf 8523603999) (lf 8523603999)) (node (lf 3473729) (lf 1098986069003108372) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 891802896507895834) (lf 92919001391241)) (node (lf 7583703081) (lf 5829873772398985314328) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 1071933684510367756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 134153707257972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 79724190736521) (lf 1144003926019784732) (lf 8781532974780047196196) (lf 79724190736521)) (node (lf 16711622825) (lf 8043555121041219354652) (lf 16711622825) (lf 16711622825)) (node (lf 1098999269653364932) (lf 1157540563290570778) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710125068344) (lf 10067492914) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 102814874558603) (lf 981880387217866798) (lf 945866977925742642) (lf 102814874558603)) (node (lf 466993) (lf 9372026940224896368670) (lf 466993) (lf 466993)) (node (lf 67626072629275) (lf 1157555959272161348) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490065) (lf 130851414163566) (lf 3490065) (lf 3490065))) (node (node (lf 29140078370853) (lf 1135023665269669972) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 8043735279319965663286) (lf 1663051) (lf 1663051)) (node (lf 761937) (lf 107761266884628) (lf 761937) (lf 761937)) (node (lf 3391821) (lf 84672462012442) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1155085) (lf 900809545336029200) (lf 909811792090644506) (lf 1155085)) (node (lf 168229171806259) (lf 7379409281792660979736) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027448525) (lf 111060204470305) (lf 14027448525) (lf 14027448525)) (node (lf 1974481) (lf 135249058021494) (lf 1974481) (lf 1974481))) (node (node (lf 115459056910483) (lf 954852741804097566) (lf 9002956954059747770404) (lf 115459056910483)) (node (lf 12617998490) (lf 7822338307344378200092) (lf 12617998490) (lf 12617998490)) (node (lf 118211661586583) (lf 882795697723179044) (lf 118211661586583) (lf 118211661586583)) (node (lf 1702429936633724986) (lf 84671925796890) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 51129237069845) (lf 1144013272338382900) (lf 9002920942854914785348) (lf 51129237069845)) (node (lf 2105529) (lf 9371927868729675431980) (lf 2105529) (lf 2105529)) (node (lf 1810525) (lf 1157560357721391178) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 909811792090447892) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 1135043456478969976) (lf 1384489) (lf 1384489)) (node (lf 8634058124478159274122) (lf 8855419042361449857082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2105561) (lf 134150486032500) (lf 2105561) (lf 2105561)) (node (lf 3359063) (lf 1098968479099158564) (lf 3359063) (lf 3359063)))) (node (node (node (lf 112710479126669) (lf 810737553325326360) (lf 1107994370320023578) (lf 112710479126669)) (node (lf 134153036538020) (lf 9150359763266782461976) (lf 134153036538020) (lf 134153036538020)) (node (lf 120410953392339) (lf 10805526548) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641074869) (lf 891802895568371724) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118208171532435) (lf 918826693899681832) (lf 909834881834975274) (lf 118208171532435)) (node (lf 16980091067) (lf 6862945487022662680606) (lf 16980091067) (lf 16980091067)) (node (lf 5973401625) (lf 3355787297) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634616894) (lf 130851414065194) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 990895282853224588) (lf 918836589504331834) (lf 135253218771062) (lf 990895282853224588)) (node (lf 117111747289221) (lf 9150422825756193669166) (lf 117111747289221) (lf 117111747289221)) (node (lf 16980353237) (lf 134151224115316) (lf 16980353237) (lf 16980353237)) (node (lf 3260715) (lf 13287899156) (lf 3260715) (lf 3260715))) (node (node (lf 1417261) (lf 5829873768000938803216) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 9372081013107238862932) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711753897) (lf 108862658117668) (lf 16711753897) (lf 16711753897)) (node (lf 3375473) (lf 134150485868594) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 11074084997) (lf 3277179) (lf 1071972170102325330) (lf 11074084997)) (node (lf 130853696299150) (lf 7822257235954015617040) (lf 130853696299150) (lf 130853696299150)) (node (lf 131405666967695) (lf 17248092282) (lf 131405666967695) (lf 131405666967695)) (node (lf 138554572898476) (lf 134149546344498) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113811198697611) (lf 819744752848519196) (lf 90168141103140) (lf 113811198697611)) (node (lf 8120639541) (lf 6862900449926877265948) (lf 8120639541) (lf 8120639541)) (node (lf 102762974726248130400518164) (lf 88521021145114) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421687) (lf 9076897039547911536652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 32437673631771) (lf 1080958479508570156) (lf 1108019656671526954) (lf 32437673631771)) (node (lf 12819325087) (lf 7527109338470707314718) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978131) (lf 141303216980018) (lf 67626206978131) (lf 67626206978131)) (node (lf 3350935) (lf 135253218934902) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843072142) (lf 1117004868713644108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614601) (lf 7822257255745224917044) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967070879) (lf 13288718472) (lf 14967070879) (lf 14967070879)) (node (lf 3178821) (lf 115462009143316) (lf 3178821) (lf 3178821)))) (node (node (node (lf 756688309946753156) (lf 3539327) (lf 9002749782979330211866) (lf 756688309946753156)) (node (lf 11879702673) (lf 6862891440528599253016) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092016033906830) (lf 88520082276364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788374702) (lf 1071967771116290122) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 114908697059465) (lf 878296495940796446) (lf 909835987386449956) (lf 114908697059465)) (node (lf 34638576115755) (lf 6862999529118679597084) (lf 34638576115755) (lf 34638576115755)) (node (lf 12618104422856315822162) (lf 1157559254988521498) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16712130745) (lf 130851951198318) (lf 16712130745) (lf 16712130745))) (node (node (lf 102815008776331) (lf 1144009973803499566) (lf 115456908869682) (lf 102815008776331)) (node (lf 96718788214909369626001440) (lf 9371783751342576058408) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733439131) (lf 1157560357318737988) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293461) (lf 10066739220) (lf 3293461) (lf 3293461))) (node (node (lf 99517413531813) (lf 1080981569252753494) (lf 99517413531813) (lf 99517413531813)) (node (lf 181425459003467) (lf 9298140897932261146678) (lf 181425459003467) (lf 181425459003467)) (node (lf 663585) (lf 134149546344468) (lf 663585) (lf 663585)) (node (lf 3359055) (lf 945840594210144282) (lf 3359055) (lf 3359055)))) (node (node (node (lf 42334217805837) (lf 1080953530431176720) (lf 84670583029786) (lf 42334217805837)) (node (lf 33538661834773) (lf 8043492068447412797464) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 88521021014036) (lf 14027432137) (lf 14027432137)) (node (lf 135256306770130) (lf 1098956383800164364) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 46732801187861) (lf 981891931754414110) (lf 9076870031144286797860) (lf 46732801187861)) (node (lf 4094124077) (lf 9371873816738053865500) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 909817295487451172) (lf 135804653068439) (lf 135804653068439)) (node (lf 114852675792889672658288700) (lf 108862658166820) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85835946946058649289785356) (lf 927841589735833654) (lf 9076743947946906239044) (lf 85835946946058649289785356)) (node (lf 9445588753034933305504) (lf 6862999539014284247086) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 1098993765584617505) (lf 6241869853) (lf 6241869853)) (node (lf 3408159) (lf 90162772344852) (lf 3408159) (lf 3408159))) (node (node (lf 11879653541) (lf 5756068777307456864272) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688525) (lf 9372026955618059157562) (lf 51132458688525) (lf 51132458688525)) (node (lf 9445732885817342951584) (lf 84671522488346) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3359067) (lf 107762206408746) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112711552835717) (lf 900809545872900120) (lf 8781596019677272358938) (lf 112711552835717)) (node (lf 4228309043) (lf 7527055291976643887128) (lf 4228309043) (lf 4228309043)) (node (lf 133604958691475) (lf 10066673697) (lf 133604958691475) (lf 133604958691475)) (node (lf 1117027414004367540) (lf 76969169731596) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 963870386017198226) (lf 963862690173468712) (lf 107760327360554) (lf 963870386017198226)) (node (lf 12684992669) (lf 6862963501421172195358) (lf 12684992669) (lf 12684992669)) (node (lf 8120901705) (lf 141300398063658) (lf 8120901705) (lf 8120901705)) (node (lf 140204310388927) (lf 107761669537842) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1288081172622204954) (lf 981886984287633466) (lf 1071967770176766026) (lf 1288081172622204954)) (node (lf 954873085387358340) (lf 9150512897748741242926) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16980353181) (lf 76974940913676) (lf 16980353181) (lf 16980353181)) (node (lf 3457325) (lf 8187625492) (lf 3457325) (lf 3457325))) (node (node (lf 26941055082509) (lf 6198817656675055681552) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027432077) (lf 9372026973210245202010) (lf 14027432077) (lf 14027432077)) (node (lf 16644636840) (lf 1098968478159634468) (lf 16644636840) (lf 16644636840)) (node (lf 3482023) (lf 909834886935298116) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 13221798021) (lf 3391869) (lf 1108016360284143726) (lf 13221798021)) (node (lf 3288719405) (lf 9371846788543219826704) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491851) (lf 725164211797442572) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856700463) (lf 945863683014803524) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837190414786698) (lf 918823944650850332) (lf 945846087204618276) (lf 927837190414786698)) (node (lf 12416639157) (lf 7822131141761518780444) (lf 12416639157) (lf 12416639157)) (node (lf 134705007206611) (lf 141297579343898) (lf 134705007206611) (lf 134705007206611)) (node (lf 1144050661371822262) (lf 115458251046932) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1270064576834273307) (lf 819750800632234030) (lf 945863679390810162) (lf 1270064576834273307)) (node (lf 17114325175) (lf 9150422816960100646942) (lf 17114325175) (lf 17114325175)) (node (lf 52232909905995) (lf 141303753916466) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 1098989369283215434) (lf 3514795) (lf 3514795))) (node (node (lf 270361) (lf 1117005968225271886) (lf 270361) (lf 270361)) (node (lf 14027399365) (lf 9372026952319524274228) (lf 14027399365) (lf 14027399365)) (node (lf 17114587343) (lf 134149949161588) (lf 17114587343) (lf 17114587343)) (node (lf 3457353) (lf 13288554516) (lf 3457353) (lf 3457353)))) (node (node (node (lf 900812294652559497) (lf 734173610343907344) (lf 108861986258970) (lf 900812294652559497)) (node (lf 16174686381) (lf 8043483061248158040088) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 141297580097562) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 1071972169162801234) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559497) (lf 819744752982736926) (lf 1107994370991112228) (lf 114910844559497)) (node (lf 32439015923739) (lf 9371765730346996776988) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441748119) (lf 88521021800474) (lf 119311441748119) (lf 119311441748119)) (node (lf 16711884985) (lf 738675010813853722) (lf 16711884985) (lf 16711884985))) (node (node (lf 8043492070650799079562) (lf 918833290969448500) (lf 135248118464562) (lf 8043492070650799079562)) (node (lf 1564833) (lf 6862999537914772619308) (lf 1564833) (lf 1564833)) (node (lf 122610245001371) (lf 111063962566689) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 115458787917844) (lf 3490073) (lf 3490073))) (node (node (lf 774711505958748292) (lf 1080983768276009050) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129207314784459) (lf 8043681238323460374586) (lf 129207314784459) (lf 129207314784459)) (node (lf 1827025) (lf 90170020921380) (lf 1827025) (lf 1827025)) (node (lf 3195219) (lf 84672462667802) (lf 3195219) (lf 3195219)))) (node (node (node (lf 112709673787531) (lf 878287699444989976) (lf 8781532969282489057306) (lf 112709673787531)) (node (lf 64324987297813) (lf 9371657641756916432920) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027399313) (lf 107756703195156) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 76969169551372) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039680132513813) (lf 1144003926154002462) (lf 107756703334442) (lf 1243039680132513813)) (node (lf 4094074909) (lf 8855419025868775440412) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061571222) (lf 1157555957124677668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549821) (lf 1098968478562287652) (lf 16980549821) (lf 16980549821))) (node (node (lf 85837127663781805736230924) (lf 981884785264377910) (lf 1071964471641882692) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 141301338030162) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 909817289648668692) (lf 3522847) (lf 3522847))) (node (node (lf 11879653513) (lf 6420151563962208682000) (lf 11879653513) (lf 11879653513)) (node (lf 12249052440094493409292) (lf 9298113888429124780108) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1990819) (lf 909811796251590682) (lf 1990819) (lf 1990819)) (node (lf 3408225) (lf 134150485868586) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7527046280383705464964) (lf 963859940656201752) (lf 9076870025646728658970) (lf 7527046280383705464964)) (node (lf 104465954168982) (lf 7379535382582227583000) (lf 104465954168982) (lf 104465954168982)) (node (lf 8929188018558074372242) (lf 13288874134) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511255) (lf 882782497342373900) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330573028833030774804) (lf 1134999476013858856) (lf 135253218738218) (lf 10330573028833030774804)) (node (lf 4228341815) (lf 7895981169550786134046) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 115454224187425) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708849987774) (lf 134149948997682) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 87421577519247) (lf 1135009371618508858) (lf 1098993765987549266) (lf 87421577519247)) (node (lf 113263121064130) (lf 9150548926545760272430) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087631) (lf 882782501905924108) (lf 6376087631) (lf 6376087631)) (node (lf 3277107) (lf 115454224252948) (lf 3277107) (lf 3277107))) (node (node (lf 11879686285) (lf 6862900443329807499280) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 9372081028500401651824) (lf 14832738445) (lf 14832738445)) (node (lf 16040943819) (lf 107761266884650) (lf 16040943819) (lf 16040943819)) (node (lf 3252619) (lf 1107993270539960388) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p36351 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ece0258012975301940094b438bce07524b5c231089a02b2197cb430e1e1c4c5dd87150e22173c2e4860f12d60cbc27984f717662ea41b584a8966714bc6a24abf846211343234a7d85c21b6a197c96b0e2a1c445a1860f0c221c3c2e48355069233541978abf00f205ba197c70f0e262eec38a8bb90e222ef438285cf06aa0d3c2b182e70db6314c40f832f05360a7438c8b3314fa1fc40898647006a11245d44cd58e1e1c4c5dd8711177a173c2e486590cba472a629c2e70ac61abc36d8bb5900a2856410881e92d71c543888b430c1e1844387871317762ee45de87050b920d541a4896b16660a6c1178cd5176a1abc40288070e321c6c40f87f30c8e16bc22686db142a0b9c038926c976b314c0d687150e222d0c307870f0e262eec2e785c909da13cc27b8bb517662ea4238836b236212c2629ccd50e1e1c545dc896b166608bc3898bbb05361c1462986af0b66191c673c7f30e361d940ea4cd58e221c3c3898bbb0cb62ef2629c70f0e2a2ee4117871317760a6c40587678e3a1d9c0ea47c98cba13cc2ad86af092a1f244024b9599aa179c69347998fb61e624b5c7150e222d0c308870f0e262eec5de896912d60d3c1a48341186a480c5ca865f1a3a49d261ac6530bc12eae390874096870d245a1834f0e26176438891af19cd00b6016801296871c3c3898bbb0e222ef432d8bab035a1c3c38a8bb90e222ef4382804f04062d0c11582e503f61dd43bb87190e3a1fc441286db0b5e191a5d5cc350bfa176438787130e2a2ee43888bbd0e0a174c2e48355069205bc55f856305ce1b6c40f87190fe2314c3399199246a185c5d581b7088a2ccc65bc22f0c8d314e1a4834f04d530d62ec870f0e262eec3888bbd0b920d541a48b950cea197c9358c6b186a05bc6298abf2366052c65b5279836e17ca93bc7150be149d61648ba6a4e7046c938c6c7198534766b88d0705823472935c04f0e1e1c4c5dd871517721c445de87050b9e172467381ad04062d0c30b822b05ca07ec1fe877709621c745d988250cba156c36d4ce78e1e1c4c5dd8711177a0d3c1a48271172a197c673926b18d5314e38783490b920d540b78abf186a31ac0a58c53196d49be2e48355069205ba936c16f157d46ce38785cf06aa0d3c1a480c904d6043c6358b9501a229f2629c70f12d225ac2e48355069e0d24635816f157e314c00991b319ce09c45ca926b84b234728d9c70f0b9e0d541a791b3002e2ecc08980d314f9314e0238c52a4d30b048dd5267808e051a932c7150e2217ec30752638592051a930c17f027d497e0f6876d0f8149761608bcca4b7133c9265259819a011c00952578a5211aa66fc5e719bd4956387859f0bad494e18b81370329494611d81b703c52ac692882db05ae2ac2928caad05ca2b2a927d2170f1949361ad8382a49748540af5249868217040ca412b825e04ac0095247808601fa922c2f3248706940b552138b72484c24b52418b7247a490587dca47f0bcc0d2812d02d5486619b92190f1920ae415882d103948f60d282ed06260d5a916c31b04fd15169168544a4770d2c91cc33b0425050e28284aa8283050c0048140a46f0d6422885932466488c2eb83bb0a0a0de291ac36b0ada1002919c5650ace0de2918c3bb085d48be3c58336a447114491185d6a45b152423e522b86b20dda906d20d066d48a60d581e2a44f0d641bc52258ca21a7a911c38f085d48861ad8012a43f010c03d521d8e0e1c2c545521b8582093a3f4c7210fd1486635692178e36201a90ac5b90e9a20843ef4157a402055a909c7df0f9320843e447e58e3e1f942dc52118b7a10ba3dac7e70f69483e3bb87f7104948363c4920b905a20aa904d0d30a56432a3c2c8210f0933463e087438ffe1d0a667ccd1199e0d5a903c2c321bd296e52e865f14b5481611d82f1036e081a675cceb19da0d5a901c1b705e209a2085c1a70215063e0d1818ea4031d4c19b91ff8e3e1e428feccf319e20d5a8fdc313058d47e63f6876ea3ef0f441da51a1876a46840f54111834e143408851f5834e04428f9c3590bc147c63d387c0a3df1d1c8f6c7db1031479e17391e68de71c1c2c386f286fb0d6c1be51eb8e0e162c37951e98e0e1bca8f3c7090ac60cdc0af878b23cb20843a651e38e1a19148f0c3370fea1fdc3c751df90421fc28eec7c1102b1ffc40a47cf905a1f3a8edc82d0f6d47668d083b6988b083462251b5808246d238bc7170ee5475e1dc91d5a34207b23b1c7170ec5474e26780faa3a31c5438786348f4f1ffc3d351cf8bce339a8e6c279049d472e2558bb2a37b1c5438891bc90230d7400e83eb06f11cce4088732a393052c08f51c78cbe19748e2c24d238746e423547c58fb61f123e1c7ed0f8547061c885f0a37f08340f451bd87d2183a8ddc46d049e46e63e287db0f0146de13c8c8ca36b007400951b38b9e172400f84b09a9b17946a651b18e261c441a78349235f099c33a51ad84b609328d5c7ed0efd46a6020809ea34f1a145c851a5a33e0ee28d1c34906820b1a8d0c771233f1f6c3d5479790221e5a8cec7130e1e133434e519b808202bc04f51998e2a1c4c2f851978e2a1c3c5c18b890c360ee28cac015232701040095191839e17ca3b6c7ff0ed9463e2ed85d9231b133c241476190261d8263ccc89041a31e28c5c20d03d94626224822f0c89) (ReplayFast.packedGroup 6 0x49e419780e1046211340d085c906920d540b683530682086456b8ae70e221c3c0e28c4516722cf459b86c71ad12b9e388870f17262e249398b7295ab1c54389871115ce2b5430b92050be52b5e07087130e221c3c5748aeb159a2b5c55a829105b60bfc30f91e295cf012c2e980010e2a1c4c57392350be12b9e2e485d308021c7e1ad839106ed038638a870f0b920d541a480e10e3e05bc5734b3b833a040c510815a965f081c3084a8985220c1c19b4a2985ce158c36b89cd976a1aaa3c5c7150e22185a38fc71f0e32207c388870f0e2a2ffc17385630e262ff4382834f069229f436d8b9f0cb209aa38fc70f0e2a06743898bfd0e761c7c54484fb053a040238fc5cf06aa0d3c08780e10e1e1c4c38a85d306aa0d4c38f8a29018e00bc01885f88e3f1c3c389871517fa32ec5cf8b510e3e0a6c5ed8b3a8e3f1c3c38a8cbb173e33545f8878b033a1c44387871517fe0b9c38288050e262ff42768b51066e1f7c2e78355069e0d240898bdb0e3e005c13886590d5d1c7e1aa834f0b9e044c052870f0e261c545fe84ed13962734382834900761c7c009922504d61964355471f8e1e1c4c38a8bfd09da1c445ff8563033a038438285d30b822f5c5978589061a16e45c7844708821c7c5f4929b012e0ef41c9842e97af1c5438785c106aa039c19782ff060e2f5c5c7809324a52f6e1aa834f0b9e044c38787150e52067401a8bdb089602aa66ac70f0e2a1e2c3888bff05ce06743898bfd0e0a03a40758b2f065e0a4418483370e1e1c5465d8b9f0e26173c1aa834f022633545a88a29005e17e25a8c0e10e2a1c3c1168229167648145a84cd58e2a1c3c0188035145208b459d4cbb8eae1cec3878715033a1c4c5fe8cbb151233542d484ed17e24a7407480eb165e0cbc184817c99ab1c3c38a871317fa0a5c3888bff0cbe3352912c70f0e261c545fe80e501c62fc4341832e99770a5c0ce84fb01a203fa640c11924e131560cf928098771c4c387922497ef1c4c38884a10ca619ca5f5c0c917cb010c009478d866e04043c6873d90121cf255dc78d066d1d362e483550692048c0b540e18e2a1c3c4e589cd0e262ff46408c3b18aa004c06480e1165e03b4077832f17e21a8c3418cbb1a3e468c6b982c317ad03863878715187632044e689cb18aa004c0708a89157619643898bfd053a13ec382874d0e322f923a6c7110e1e1c545ff8349187632044e689cb18aa004c06485c906aa05ac57382e70ac6038454480cb033e013c2e0874d02ba04642a38bf695771c44387871517fe1c4c5fe85cf0b920d541a783490196032413584ab02d62e7c5f58abb0cbe31aa640c7150e260d4c1a7801b002a078c2f94c558e221c3c38a8bff0b9217041a483410082010c02282cd0a9231545eb86c717ed31e61ce85f09877320438a870f18764a8c5c78c79085218ea951cc3b0e1e1c541a98341042a4a86214929f8bf618d2927d24f066d05e639e88090e55038694e81790e2a1c3c3898bfd01c24a7c07280e301922cbc5738bf1065e1a8c34192a7197505e6950929d009e1c5438789cb139a0d541a483410026010402180451a8a49245738b2f25520cbc0758bf10b124a94388870f0e2a2ffc1738563033a0d241a0815d0e961c8c3aa817906064a8a954c7110e1e1c545ff82e70ac606742e485c106124aa40ae874b0e461d540bc85830a922fda954c70f0e2a4a9e1a48341254b045c951c2c717ad4a862e78355069e0054089529f8b920d541a4929d019205aa6a2c5c906aa0d246a2529d86aa0d3c2e7810ea42b067408c8583242a057294dc7150e1e174c2e48355069210041e0804900962fdc0b6924915ce2cbc61fc119187d4a6614e86ab02064a5e40692958fce1cfa67bccf7041a34ba949c04900254a4607591f4a51f0b9c0af4a7d8cbe29f2946c7150e261c4433985d90c214a2e38a87110c214a262dc80a90e3a1f8a943d2830fb91cb639e88090fc11c7638e872ca50b1fbc941c82d0ea94a060818a2102bd49fe3bd87fd90261ff293ec7130e221c3c328869d0d3e19d4259827304a249ee23491b9049549d6389870f24e949e6389870f069e0d0413f82810ca249d626c869ca4db1c4c38885df0ce949ae02e8012838306ac0e0526595161a0c54351df8e261c443878c010d062fca8e5c5b90d5e485c3f051b3853a314a8d8c3a706e9358e38981cf0e2a17ca3bac7130e22173c2e486750cf6194c254422b84560b940fd864723be1dd26a2c04302d51c6e19b878d0e36201c3574cd58e0a2f9640286ae97c7174c1aa83530066031a5f0c7150e2617ca5cdc28116eb09e4197471f96ea1c7c38887150c2e1c4c93c8bc496eb1c44387871317ca2f9c5cd8ad50cbe49946b18d070e1e0d4c1a08215041a2dd25e2c7110e2a335430b4ad58e2a1c4c38886750bb2183a510c74d10421cea38fc7130e1e2f943888be70e3e197c6a28b9a8e3f1c4438a8617009e1c3c5f187050c1e17f45e28ad500da28840d08231089a191c3fc871f0e5e02a25e2c70f0e222f9c38285c90b820d241a0819d0ac60b9c36d88270e3e1d4c0ae8115059a15245e2811b17c146be38e87f49a8b1c4438a861704060d3c1a4865904e1349e27d8c5299ab0d4c1a4820697771c5438985f3006a17c25dcc7130e1e1a7a3cfc80b0fee1e7a55dc0d501a62aea3b4c7210ed1)) (q (ReplayFast.packedGroup 6 0xd3c2e78113151a1e2c3898c0101c202b46088a7118091cc6387871106aa0d3c2e78113151a17241a4816f180a2bac0688ba1180601445aa81b717c11c8e3c587110e1e0d542e785c9069e0d243918731022605bc5468aeb180a034450fc26b17411cc6391870f0e22174c1a98355018a28b45448aeb15aa173c07087131802013c1a78113151a0d840568bdd15161c546028a1f0be502b627d844d04620684056838b0e622b5e3ca87a295ab1c3c3888355069e173c0898a8d0f1617242588bef01a63012545c78b003a006c5158d4095131c4438789d313aa2a2c6a2801300ea01cc5448b5495171c8c001878b0e221c3c4e989d506aa173c2e485c1069205ac5f580cd025a12ac26e8bfb18162fbc2338bf282871e2c388870f13a627541aa85cf0b920d3c1a4811302d62a340218013019a050c1358bef01aa2e82543c0cd17c9287e3c587110e1e0d3c1a48aeb01a603445f78ba106d609c40db80848e471c443878713180246643919199150e0e9c50f870f0e222a2c3fa87f710161c4c60087051ac62cf401a81dd151a13ec51586ae95170384382864695131c4438a81ef0c2d287e3c587110e1e1c4c60080e106aa174c2e785c906a616cc2d7844d088a28b45f380c3006600c4038806f009e2cf45468b5515d60a6c1718c5501a6287a543c0e10e221c3c1178231167a00cc5164a718f161c4438785cf0b920d842498a1e94571e2c388870f0e2630042e785c9069e0d2413884b1174219845f74a1f89622fba4e6c7f9100f1f9c397478b8cb21c44387871318021c543829199139a1e2c546829d09f61abc40388090fe6287c5f185f2943f0384388870f0e0a2afc516478b97761e2a4e6c78b0e221c3c4e68bbb1519273602786590e221c3c3898c0101c21c140cf829d09f61abc40388090e5627344b58a2c939b1c4c3c591990e2a00cc2f9478b8e221c3c3898c0106aa0d3c2e78113151a13ec14e86590e0a1abc39fc80d0fce1cfc080c19f02011d7e389870f0d390f0e388870f069e0d041e1472385360a7459e803515190f0e14189cd177906ee2b1928f13da1b6a026c1bb078601341ad87150e221c8c06486170ebe1c4c388834f06921e2c009836f003e099c33d478b869e0d240d5826724d91c8e0dd878b0e460cbc1a783410ebe0a0c32887130e2219cc1b59276903f0d6c00c839306e91c8e0dd872317ee1c4438a86170ebf174c2e484010bfa4a2a391c27318760d542e783490b9205bc389870f0b82137c3918ae915ba1a0c646472384e630ec2e785c109be19640dd83490b920d540b7834f021e1d7c4e6819f078604541ad87150e261c443878705103e27d40698bed09521c8c30b49cda3be323240fc705103d1d7e38987110e1e1c145388a4315162a34543875f05ca158c14884ed139a1b6a0ddc3c3009a0d6c1a48353040e06ac0dd8013019a03243898711069e0d0463d8c87143e31ec1398c3b236d287e19782830ca249f42428672941f067c14e84fb01fe4a5c35749f58ac60b9c36d815b13db209c3a9c7e70ea5207e14e8d268f6f19442f0475f8e261c3c932472386d60e020ddc1bb003e1dd21e1d1a30785148e2918ae5159a0474555452395ae2c8c08c8bd488eb0d6c2f043c38b9201341ad87130e221c3c2e083c30a92151c166865313021c8c33a867308ea004c0dd85230f151c8e1a48353040e2f14291c3bf25150f0e2e4834906aa05b438783c3059a2f542919249187e2c8a291c70f059a2f542e4834906aa05b41e1804d0a46330c3918cab0a5232bc1e08c728e470d6c20e85fd079d148e387871117b20b9c2b18bd50cb2038438285c106aa0d0408c8b2303260f043af8d5f0dae14ac291881d1aa61c8c20e87b7179610fc203475f8a5a30b40a58c6487830d6c065865323190b361e082cd05860b1467943c38e221c3c5758ae5159a1b1c1e082cd9a1e0afc692404d8cb217241aa834915aa05b40268049059a283c1a48341058e012439087110e1e025404b8ab507862bac5558ae5159a1b1c08e8cc28e4317242e0854887870d241a082c707860674388870f0e0a2f645ea8b230ac60b9c36d8583061a0464414817b0e331c843af43c38e1e2b5c1e0cc9919860b0464f42cd809a01242e4834906aa2b540b680010cb20d6c38a87130e221c3c2e985c106824a2c2ec86730c2e100491a8549059a2fdc1bf83810116025404b8ab50e320f0c1e08c2b184a308461681e50a562f521e0c7130e221c3c38285cf06aa0d3c1e0811300a228ac5168a1f13da13dc8d943c38e221c3c5aa8b05169e32045a443c1833a038411287130e221c3c38285cf06aa0d3c01c810f01d60cbc1e0844d00a202ac5aa8b530e5e0b9c8ff8a8887831c4c388870f0e0a28ac5168a1f052213dc629404d95aa1c5438883c1009a1e2c1e186108e330384388870f0e0a27d4558844d04622cb440f87190fe2191a596c7110e1e2bac38285c90b821b6c2aa854915c92b9e8f0864695af046c08b8b2c941f0d6c38a87130be60dfc1c885d30b9210045e281b70ee90f0656a85c906920d540b6834106a60b1c02687150e2217f430783c1077a474410c8ab524f20cbc0e28ad5009a17f48de87750ba60d4c1aa80c30e1e481456b8a0e956b1c3c5738ab4966f0b140f54ad786820d2456a804d0bfa1c54388860f077a47441e082c7240a) (ReplayFast.packedGroup 6 0x5660ce815882bf06740af46ef8e0e1bba378c7070de11bb638386ec814f068405346ab8e161aaa36ac7090da902a60d080a88c871c3432146418e1a1902323c70d0c8d03fe0cf80fe8daf1c2436b46db8e121b6a369c7090da51b6638486d88f431f9c3ec47878fce1e823aec7e70eb91e0e3c387828e931e1c3a447478fb61d1a39bc7db0e6d1eee3fb87ba8f671fdc3d947778fee1dda3e8c8090fa11f2e40487ca8f3b20243ce47af90421eba3ebc82d0fad1d163f687448e4b1ffc39245b98fc616e23efc7e10b711f763ef85b88f231f742dc43378f220cda3c7c78f066d2d3e1ac91b482ef066c0bb417b833605ea0bac19b02e902ae0d080aa82fb066c0be4b3d88922cf23aac1a50ea901ce0398b4e9647164c5914ae98e222ba259cc1a916712bae0d48aea8287069c0a14377803e0dda0b5c35d02d511de170847692d706844b5474d8aae1d3255fc70d157d2ffe1ac923297fb068c9294bfb854e49425fac2a72405031e0d480c6818306a406040c5835203121bac35906e9030e0d480c282d306940b44167834a059a0b6c1a502d90f2e1ae83ca832f068c0cb41938346064a1b9c35906e511fe1af847e88fb0d7c23e447b86be11ea5f9c70d23110dc61ac837087030d6c1c0437f86b60dfa240c35f0901120e1af8482878f0d741e343cf86ba0f3a089c1a7022504360d3810c821f069c08743c986ba0f221e6c35d07992fc62fe91bc8e071c3c38146c18e261b020dfc1ab037d2fbe065918e837b06ac0de41c38356070a0c8c1a3032106560d181948e031c3c38046ff8e1e1bfa37ec70f0df91bee38786fa8dcb1c443724b2d83522cb2545c359151529c60d38a7097db15ac91f476590121d923f4c24f0efe07aa3c9c3370b721fa43c947898f120cda3cac3370f2a1e4a5f4c24f17cf07b43bfd1f90efd2f760bf809c97b70104057807e87070d6c1c14bd9819205fc933438388520e0a1bcc359076e11ac1e8848506f12e7e0238b9e97af14a421bc3b9086347c4236421b886e16fc2184217842e0cf410d47f5889a16e43f187f70fea2afa5e5c0cb05051eae36791ed0f552f2668b82791ac92f1600a8bea976f14b42354b7b8a5a11b25b3c7110e1e2d9c5bd8b790d8a323a3e9c7bb0fee1f4a5c9c541079d2df632e8b7c902f1fb440b4b5d859a2d721aac3550b820d040ca80c9032d2cce5c98b33195d2e4e296852919552e3e5c98b8f0e220cbc5c986c5176d038638a871101c22fd43628bce97871ba43674bbd8a5e0ee25ddc1f503d52ed636791dd08d92e86064817f01f5206e5a987150e1e2f2430e8bca8ee71dcc367878710352d7638a87130e1e2d9c5b98b6f16da2d74340861b1ac92e6e646827918f52e06684835306820d3c1a48b9b23f92d8636191d696631c4c3878b3117021a0433f8b6097031c3c3898b31065e1a0c5c04b9f82fe028a409c1ef0c211fae40987ea97271c441978ba30d862e925c7c6c90d8e02b25bfc6c30d922f0a5a6cb470d8a2d325aad1d903d52d4e310861f01c12d46659852f1ad12b5e65982c51ad1040e0ce80d30532040a3a0c10307122b5c3a04b4f85ee2b9259ec70d196d05be2e885c505e605ba59cc23d01852cc65b191a716fd2cb6230824501892c8e22792308eab00540b4432b82f61d5441687270e9602a4195815c960b115c2b385d68c8b1c343224aeb88be030a574c6710ade1b92572c1a502dd2b7617386d895ab4a0c39c4a8da5062072545c019236129c607582a3028528ae27f859908a2175a50fc5fb0c7927562f485eb00751e2e1b1844307bd1d7e2dc928702f91d360ce82d90236056a397c4ef01fd1cb60d080530ac2057a382c19d05c601440af44778e12156c33386da88e7096c12f8f7a878716e439680fe82d701141e441438a06043a056c47308ee02b402087110e1e274c4ea80e106aa17241a48143015e004c51683c3034208c422680ab15d61c9c0b5812b0e9a04b4416811517b22cc45fd87550606160c0bd41438f160d3c1a4870f0e22173c0a185c909622fbc3898c0115161e2c60844778286005400d8a2a88e71c44387926f15d60f0e0a1878b0e221c3c2e785c9069e0d242588bef0786035c50f43c38e221c3c3c585cf028617242588bef0e2630041a78349151631aa0a1c0ad0e221c3c07087150e261c141aa85d30b920d4c1a483c302860104023816d15d6067423980c7145a08c42268abf0ff21f9c39780aa88e70e9c2f843c38f161c4438783550b9e17241a783490032007400f816f04e2044c5758ba1151a034460241438e221c3c4e989d50026050c3c587110e1e1c4c600834f069231ac1e18ad482871c4438783550b9e17241a7834923320e9c0898a8d07862fbc0698aeb028605ba1e1c78b0b9e1724255847708e6032c3af83c28e47081c2008616815b02b43919199073a0e44515c78b0e221c3c1aa85cf0b920d3c1a48271022628ac2588ba1151a31ac06a8bee8e630e448cc40ad8e461c4438787130e2a0d542e98353015a28b463c80c4815b1c8c056839d015a005c05281dd007502b6391878b0e221c3c3898c010b9e17241a783490e62013c00d80ad17ba29c4635839109622b565f78a8b8cc2287a544c655233929c6388870f009e02b45ee8355069e173c0898a8d0e461e2c2e4814315d6034c5f78391096102b6387871106aa))) (q (q (ReplayFast.packedGroup 6 0x6e493c8283050209fc544924d0702195c1b68d111a6a11e420e8c4888f334b42e485c11a52150c2948b8886db1c4438a85d90c1e177c391835b254e174c2e485c106920d041f4836d0866150c60182cb16662dac238c6c5170d06e60328723037211e426c84710caf1cc469e44798e460194389870f16621a8c16644719ad2019439186e9059b1cc469b41b980ca35a438887150bb2183c39187130e1e17242e081b9151219443518c8b191e11c45c68b8b0d860b345c18d1107d2150a238cc8f0e2a1c4c388861b08e2341c5bc44718c361c4c2e485c10d86196c5c28b77077b0eec2a142cd8d86471c64341b98e2a1c4c38885cf0b822e6c5b18b65191a1ba45988d3d09be11c45fb8d71176218745af4065988a1a6438887150bb2183c03283f10eea0d846b486110bbe1c8c1ad92a70e1e173c2e4834906820b245f08bf517c606e423c867d1512129c166924d09b22d9c95883551a3a0ef4056865f16b50ef638a87110c362e343328b5886ab1c543878b6d16e50b361a4834105921c4c38883bb077a004c937835502822ad41668b6b16ae2da45b88b6f15660a5c33084f30d8620b223cc5df0bb20d6c32b8b5d07020dfc23c8bfa96bb0d241a082c906b60d3c1408b5d07760ef41bd80131662032c6b98b9b171d2d761a4834105921f8c5ae4c458eea31e234cc7110e2a1764307806507e235a43918be117c63112141c6990506133c32b4c798bc6473a5f1c049083a027c5f1837e97e32f8438a871306a60d3c63c81e29037343c3748d0880cb4a9c39183610e221c542ec860f0ba61724200861100e201dc03292b506b6177c009807904061dd46b481ef07a217041a48341256e150c16491c317e210cc0cb8141059a206c5b38ab516db186c5b64bf1a352100c66c8d4d23422fc26a6c5e31a3933666a68cd8a3871c4c38785d30b821364351924d01da470a95bd2a70e460d8438887150bb2183c2e985c908021844038807700ca4ad43ba8656a56b0d6c2ef80130ba617041a08a8708f2032c0c9924d2387026c2194bfb877a004a3bac7110e2a17641b086110e461c4c5f085f1073a2fec3ba4d698e2a1c442ec861103de4a9c8e18d171a064aa46b451c3a54e1c8c5e4c2730e261c3c5e48c8909b21a8a5fcc7130e1e02b45fc865f0cba470c12543b388060eca5c4c7130e221c3c5c48b85170e471e36291c685070d3c1a082829a0f0dec2f84cc78a5210c25f8ccc70bca341a391c7150e2617c495a8bf10e4630261d38c088e471c4c38a85f30be2174c2e783ad03ba1c8a95ac7130e2a17cc2f892b503ba0e9c5ca4d718cba35c295ac7150e22174c2e78353069e0eb40f183fd0406185a959d1af10652cbe38a871106a60d240d585dd165d4ac65a987150e261c3c5c5861b17214abe38a871107a20f5430b820318611c8e38a87110ba617241a983490e454ab62fe804507e20f2a955c7bb10652fc65f885fd0e2a1c4c38885d30b9e0d4c1a485f10c22183c2f983ad07e2077410352a985821fa2953c7150e1e17ec31b52a58bfa0f2a951c23701862f1406245458b8a16f428485030a894a762b28548a537007c1ba52998a0217c2947c3210329312e01a82ad022531266248c4b0bad4a2e18d928785460a02940c0a3013a49f611b80c6a4ef0834939c2bf1a4d49c650a922ea4db06ac2f04c21984207aa543c35f150d49661af9258a4cb064c0514caf85e208cc1ab4cad995e32b41ab525384f20732928c27904951dfe125877f03d1492e15492498a12043a91fd2170d5d48d60f781bea41b483437842638c72091404f41db83b6098c0e04c81803e3204919c7710f023092918c01b232548b60ee839d0be948961c2921589660e02901c28101e547fe1e89226a3f312848d34d41874e3502042c015018502060428001010147b62098d62a3cf005401e51e1854a1b028efc41323b30e541bf51d183d60a263bf824c850b0a2419d8284a37b0afc8e651b784f2370a8dac0d101fd46ce2fa85f1055e1b028d8c1e10d81469e8c78480a34700741ba519d8942466623f918f8006489a8c6c3b9231347c42354d459a8a0ed26b2c13f034a058c2eb4d63871a0dfa6afc39106e1354e1c8837e9a8b1ea43e184689a8300649154d2784f22fa2218c431076d34963ae833699e7144c5ec4cd58f7616e2661c391070132ee00e922b06ea13f42b685d6996f14043604cab942a1fc264fc281054603d264cc0af0075320600f87c5233e0de6295837898f70f44242922698e705fc04d4c6b8aee319617d8ae498ab201450a86d687f70fec9134c53877230fe2598403249930ee295837f0702100c25983b923e228a2616c48d04ba49ea615c40306fd309615f824d03d60944610c1ef0385304600f922694fb0d6c0d58a7c9817100c1da4c05803e070a601c0470192004a600c35b17d52e4e29582bf0772093c56ec7830f5929f600d8bea945314ac2364a0f8c8a46bc2dc432b833a0caa3a0c4f90e8127d60ce924a82af06740ab482d8e1228a20ddc19d037520863848c5290131c2c94c47ff8aae48523fbc2a124591fb60ce89f484571c2411547c98e121f223f3c19d23cd1f8e0258b92820713d408147e18e16283a397c19f0e5d1e2e2ac878a8fb71c2456e47d98e1629f2357c70b0d5d1ab638586ac8d531c2c354415d833a05720adc19d02b5) (ReplayFast.packedGroup 6 0x49e60d181a5034e28dc08c8a4c965325ac0a580fe95c32b8408b8b289657045c2b18b2aa4eb068c0d281a714ae045c51f526f851e34940be52618346069436486c50e2148f60d181a50d862b5e56b8b2096ff068c0d28b7f151148de1c88c3a8b830fac00e85c1079a321c5998374a4470b0c2978bbd0dd21eaa8fecc8f06ad47de2b59242a3c347847b2848b2161479e2b58b80a3c312242468f5a953306740d0819b13de00c454c51dd855214240894c658ade31928eac129239f15ac0b651c781e216740c951c38186479c06251ad80f22fda252c4a3094a0d5a8d4c3e9079946961c084512499468e1788266a32f0be41198206a31b0f3422783ce9ae700641b94d7186be194c9364d6d87260e026b4c7ad07713596001800124c135562d186fe9a9f176424143fb803a0fea6a6c3eb0791351e24c922a9a7b122c2354d378bfe0f3a1bbc35906ed34d623591dd0d9934be5b98d2d8b260f32694c3910be9338e2f38ce29a3f06a40d1841d0139347612c824c9a2f056c0bd92830e952aee39e8aba9a2b163c188817a9a230b9c36b4c1788aa305a687c5d905e20bd430a4d098036080c0e14d07808e05fc5ec80c91a0704f4680c56b15c933f61ce837e99ef0a7c0e04ced807a00dc27f845f06ad1396118844d0c8905e614e84fb020205e405544e189ca16f42704cdf86be0d6c66cc4ff09b532ee22385590fbd32ce14e86aa995f168c0cb4c8f8a0a13f41c04c8d898e4932645c5bb0b8e10ca100c20103fa0b42644c2f515d1321e024841d079531e62ff84230795314622f80c4989313fc26f4c45864a168c0ca4c31863e1c0260bc2370122030a607c2390c21302618f86fe97f70dfc9268bb58b222ed25fcc52923192fde2ba8ae497eb15c457241d9802e07640e047498e921eb25f8c56d06ad2f8e0df82f103812f86294846c97bb113c2194bdb8b3e1c025e4c5930b32120a5dcc5950dfd2ed627f8b04976310043094b9b85da04cc9214b95873a37aa5c8c31d01e216740cb4b8f8b42168c31e4b8d84760bac1684b8b859204f25c4c59d03212e1e2cc8356970b0c5c2cb813b03252e0e02080af002a195c03e8b8185ee490a5bec635012218da5bcc69323c12dde06584d10caa11fa5bac0d10e5d1a6e2cd831f0d361bfa5b9c3e925492dc628782b102252dbe12280c696db13fc28680f696d3143c0874b67802a2b925b2c4d924992d8e1fe91a296c319245af83230c692d7e324863896bb159c2b6848096b7020c03e823d01892d662fd83ff16af1924309404d809a32ba5a9c04d19752d460268d64960b01345824a2b809a28aa599c04d246d2cc6026923c8baf01349114357809a175a168c04d06ad0b3e16082c51e9109be167833905a109b6137834304d92cbe3e2846a8e231c445954ad782322b2a55acb7116e61b0c5b54a8995a22c9408b8bc0905b2a44580811b15ed206e05780388eeb05744b5871d0ea11dce14e84fb0d5a1cc632291af10151c8e00f81be8e430b140f647158c8a27340554713808e2f72388cbd3022e2b8a387c2c117d11a8e26784828d3314bc16291d68caf00545ed45d38a5611aa2e7c6e9176917260258541079901ae03580c68b8301141f583ca88f32b9409e435384460d4a238c01906e90db68ea83b486a705ec055871d0eb5013638a8713009a1cc460485f0809b1c5438985d30b9e17cc2f8804d075a07745ca434f88de150a1a4c78323590d062fd85e0809b013438a870f06a60d0410a92a104250a0e20e92ac80cb1dcc0f6404d809a17f4032872306b61c5438885e10c1e0fc459740ad926e186c498404d809a0a0c69e80ad0bce33b2056c04d17c2077460b404d85064a9c0268d2f19be174c95385c1015a10cc1b68041080601346a38d03050634bc957801b04060ed43d48745069232cc56b8b51023e052403d80af181d0d2600d8203038606ac2e785c9069e0d2492c826b09524a321b6c5d3254e02b42018283009a34bc6818d470e2a1c442e48c3108020f5430b81ef06da4682056c04d254e31442e485c1015a15245cf8c88815b01349538d47254e340c391834f06920d041648bc9015a0a045c7436d8582345a1aad19f076d0b3601380c6837328543ee40e1957e27344b54067808e04f4033809a809b0134070881b170103861a08349069e0d4c02691fd19fa0b2403287230e261c4438785c90b822a245dc869d0a86340413984b30a5203848dd846d0f8e1e0c1258251059a2fe40dc42cd8c3a11c2026c34906820b2414182cd009a1c441b68d1f1a9e0b04106835516c22dc2197d1a50ee101361b68d37009a0cba1b6c0650e460d3c1a08bb924ea09fa197c5e31ad90b36141867d0dd2013416685e306d9013603287230e261c443399279065e2e6c026847917e21c8a23cc5cf0b9229f439083c109510b36374834906820b243878d1d041a2dca0dcc6751a3902b6032872317721c3c389869d096609cc54492a70e2a1c440568d551a2a0b045f487e9049e2d4c0f787810c2e467c8fb40ad8a5249a468b846d0f821e9c1dc8b53232d01960568065254e0a0c67b40ad80ca1c8c389870f0b9e17240dc80ad17220b345448651050611e2166c0650e460b340dc80650e461cc41b644799a6a129c5be436d869e0d041408b751a210a0e39887228373019439185d30b9e17242e0834f0682)) (q (ReplayFast.packedGroup 6 0x1c0434685fb24da47cc1af84a7135116a61a685d10d8219f41a385cb0dca17542d587090c62178c05085c30346069419f8d3b1032007c38085a90a4516ae05081a3034a1c422d4c305014249d40d481a303320b6c417811716561f6c505881d104a482c8d786ef157e16a42d58b27157617ac578482f814206a40d181a513e62a8c2c786ef105e20cc50a91af0db22afc2af8adf151217ac30581be8bab18c42f185e5068e172c37280a10ba2170c1a681a3034a0d4419f85d5251a046c08e8ceb1a762aa416d85550cb61b64553881d0d82482c33e88190e02148c2c083050ddd175631885e30bca0d1c2e586e5014217441a68351067e2b5c32d8b1f0d8217546758d3b068e172c372834d0ba21b0440c8a0f15163052507cd0d1ace06941a8833f07fa30dc10a820d18de052c559481986b217ec324926d0c1e19541f48d231aba34346408d508bab02842e1834d034606941a38351067e14bc91e85230e021a342fd86490c22183c2ea8cd707d2333a2eac5d50b9606ac936820323e60d7420046319ade0d1c2e586e50142170c0d481a3034a0cfc31885fd0bf6352c68287010a5e0b142918ac514322f4c17385630db620948d78abf179e180c3008b4d0102014461946319ade0d1c2e586e50142170c0d181a5067e346c16186310c32192430788190a5e14b491e8d4b1ab2148c1f486ff06ba34cc32a926d19c520660d481a5158a28645e98bcf05ce158c36d8231089a32ac32246319ade028468d82c3068e172c37285c30352068c0d2833f034e1c046b085230dd248f46b58979158a2a1450c8bd312ee178417385630db619544128827235e1d4c55f8bcf0c621c143968b470c162dfa318c5d1069a0d1c2e580d301a209ac2558b968657068c0d28ae0828309e44a840a1834606940a080a1192d03e632991f881430cac0d181a5028203e465f86310bf6283c4f681a3034a05043738c9b05821b3c40c80a1187a467c5e38423077232a2507c1a3034a050495d8b6a81f30cac31881a3034a050465f85c3067e287437f81a3034a050451180f9034606940a08a0f068103e60d181a70d2a1a5c07c8c70944706a40d1800b013630f250ec5fb13db192431b432b8c62068c0d28141197e170c1a385cb067e1c0419586e513d9284632a84cd090527b60d181a5028232c464d82c1041a2ad23a8c4231a6d18c60d181a5028232fc64d82c10c620cac0d181a50282326c65a820917ce093412e8c568c630d4419f82130b860cfc38086330c6206a40d1800b013918c60d181a50282170c19f86ff0e0227b431987510c6217824f6c695070632923a8c1a903461d42195ca11034606940a08cbf0cb20cac50e8651193632e41608b1b17aa27b4188858f0dd22f3c2268a170fde4a0c0bd4a17846219124f6c1a5158a285c5a386090c162f4c5e0856305ce014c4f64a17834a2b140d18141142e0b8c028860717a6158c4f6c6db13da057250ec32b1422068c0d28141144625dc4bc8a1d0bc218043018a17168d288e0d181a502824aec65f4a1d834606940a0897717aa2f3c4bc85e10bfa17ec6548cb10c3a186c8eb4a0f869a0d1c1a8833f06ba0d7c9584751801a0272334c231089a283a195c1a3034a05041958c9a8a331ba4345432b834606940a08cbf142219a41a6834706a20cfc28c832b0ea232a42948cad18e20f04652475185820d742fe926d009e06941a383511926081c5568053168a0fa495a432b8582068c0d28141183e0cac10187511925286e2fe804507e20f323a8c2c103d61dbc8d58d1d18ad0cae60f81a9034606945a48aad15ee02042c783110aae0f441f88ca9234211041954519834606940a08cbf058228440f78229142e286c60f83f107fa32a46518519143a0b8c0ae87510eee179c0fd4a1d834606940a08c57197e0d341a38acd0d862b2c50e8c9304ce096455b4a1b834606940a08a170cd2014444c8acd11361b0c56586050bc1285e0f781a9034a020460f805500a22b02334c1a3034a05041a681a9068e0d4419f85d90ca2194c64d8cad058214a46548a1703de286c0408615079a307c00081f5192619a40e14a1b867e0d1c1a68351195a17440d285cb07e20fa460f8ca300a212a462b848b1585285e0d181a5028232e4509c279255128460d181a5028232fc5098c9b0352068c0d28141034e0b044f189f118aa2842509c347034606940a08cbf0352284c50d81a715d2326c16089e313e24abc50b4a13834606940a08cbf03520d1c0d389f313d2286451386c5144a284c57492af1445284e0d381a913d206944f981a3028231545094a1d868e172c37281a3034a050465f834d03520d4419f80811a12006c1f88ae90cd201ec65480090a5212046564a1b94361b1c3618a1c9437286c3648a2ca5770b0464d52b983ba06fa95bc6b10be14ad62f38ca2a4330a7427d9218a56332b42948ca8814308240d481a308060282957c0d318ad02860508c3c98ab034462b4b29901a1aba3c9cc550d5d05ce0b9844d04621e4c19b8153100e25aa0b9c23102e60cdc403929516514a960d18b1b034a0c441848523255e2e8a55dc299045a0cdc55d880725494abe2e1833f0d221bfa953c6590d5d4a960a580a8957708b455d80fea5431f7c3e884b6a51b068c0d2811d02361b1c5544b1f8346069458f811915912b5e0d181a515ad) (q (ReplayFast.packedGroup 6 0x143462540738ae201ca2e8c2ad021d16ae22a80c28aab19242f9454d88a20dd22a5c4a108fe000c9154527867a0d2c13f4523889a02a44e68a168a3b15342dd854a892f13dc356432b8ad21b9215ac23304250a3600d8203037d098616a828d0f1d08a630f864483f308d40dcc31b042506de1a5834504cd06a62ca870082e70a743564155868e172c2ea86e482a713ec14e878c82a3179c1ef40a18ac61b6a040c0a10352068c0cc81a5034e06dc32c815102a60cac3858261010225e44bb8b1b150a28642ea84fb0a46163c0b982e305be05540a682e7168e2e645e986710c1a2f345e0836719761f2c24b417382a6068c0408b1b034a02840db897912ee1754291831102a20cac0d38a85053a13ec0d48a190e1619640cc8173168e08a438d417382a602040cc80a103462c6c0d48a1904c2069c542815106561c2c14e81a5036e25e44bb85d50a460c4427d8173179e163c32c86090c1616ac5e085630db6111c0dc408184c205440a9832b036e1964050927509f60a7404088210b550206050815303320544195826105b249d414e81a90346045c50581a5036e235c46a85d50a460c1415a865b0e16181c3048b25105a02040298229186e1e3c162877703f10ad6385827184621134573426182a2054c195870b036e196405081a9034606640d281a7114e229456289f3147e2a8c27d829d0baa148c2c7826105ae0b6c16a8aaf15c62ae4306867115a22b6491f8cba84c309c40d181a502a62a8c05081b7114e22942ea85230b1e2b1418181510656069c51f829d09f606a44f9870b0cb2066415a822904620984557865b0b56182c36a8ad1142a111c2af87dc856b1c2c0cc871a84e3068c0d280a1036e054c45388a50baa148c5628aa30606054419581a7147e0a7427d870b0cb2066415a92610e3609860d281a913e62b14050822904622abc304865a82a706dc05085c30346069419f815302360474445888d04c21b242e8852284c302840a9811b0346069c0d2811d145e0544553829d09f61c2c0d489ef036e19642e18199067e098454d84470aa61abc405880d235e1f9455f8581154a148c324870084c3068c0d381a5145e2a9c14e84fb0cb21abc0d281a9034627bc402880b142a46bc24a8aa90c0e2afc552415382a206dc32c80a10352069493c8b1f09f60a740a989f104c209c456086af100a202c50a91af157e2b1c3038ad7092b155436942718346069454b8583035227c493c829d09f61c2c0cc84470aa6472a130c1a3034a054c54b8583035227c4050927902a22c7c14e84fb0e1606dc32c81990a3a0984560844723950986050851d034606940a98a970b0606a44f8927902a22c7c27d870b036e19640cc8261100a203450a87e5089a2b1c303860b15ae2ac436d4261814249e40a88b1f053a13ec95381b682a7028493c8151163e0a7427d870b0352068c0cc81190aae27fc0a98ad704c214bc2938271162e181c3fa8b1c84e3111c02987dd0f5e0f72130c1a3035227fc0db865901420694357880b235e2afc58e86070c12020458b882d00aa30da0a9c0a124f2054458f829d09f606dc32c882082a306dc05081a3034a05440a9927904c2046446088c30baa148c138923d092a2c640698c6e892b068c3378b0f01a231ba138c1a30142054c13081190aae49e432c866b0cda2c6458784f501a60a5413842618142054c93c86590346069444c889b0baa148c130866b0cda2b0c55b855109ea0a5406a827198de14b424a87cd175603fa130c1a3034a2a5c1888583035227c40d38ad7247a1554369881d104a482c8d786ef0de219f430c8abf0c622b1a0a9c659014206a40d181a5034e046c08e89ef111622342ea85230d921604182815315520b6c36a881d104a482c8d786ef0de219f430c8abf0c622a920a9c1a3034e0694517866b0cda2a7c54a80d518dd05460db80a10b8606a40d181a5067e054493a81530cb61c3413886ff0a460c143b389f304622afc13087fb0fe2285438882db05aa1a3457147678e1a028493a86590352068c0cc811705b2282c1188abf0ff61fc43ca8a15052a2c4433685ab16561b6a388c6590332069436a879515c60a54346c66d157109860d181a50142229c45285d50a462a8c18192750cb2066415a9261058619ac3368ad915720a5406a922f0f0a09820a9c1b70d62054a32dc1a3034a2b7c08b8b2682a7068c0d280a10b860cfc37f865b0a4505460db80a1034606944bc89770baa148c0a88bcf0d62196a0a8c1a31636069405081b712f225dc2ea85230b1e1c1c95281a91432069c5428ac5033208c42268abf0ff21fec4038151166a17bc5df84f90152054c3f24151853202a40a887948cb706a40d386490c6317ac2f4803f182a304c3748c0c8bab170c19f85d18e021bfc2d4c5fb0f6d09c635881b7869a0d1c2e58351067e1b9431885e50baa16ac32d8665065606dc67585a904e22e622d4c0a10586332a195c0a106562f420dbc631068e172c37285d50b56198c33287090bca02840d481a3033206940d385d10a4616a45628a8514324a945cc82e70d1a2cd40ee81b718291a36116829904571d9c3c741b7835228640d28ac50b5617bc2f581b7177e2f3c5a6844b00a208aa2d4c1a3034a02842ea8631068e172c37285ab0cc6174429192610b5117461a685d10d8206ac2e185cb067e) (ReplayFast.packedGroup 6 0x12bc064851d152a2d7c161852d1956122c69e89f10f82094412e87430f4e47245de8e951a12431a655c52d058632ac7d1848904de2f32655c0030bc62ef47b287a90f5a46ac38b8c251ee92d7e5af8ca90bc645ea5afc5e31f552a560648a9516be32946554b5f81923d3c5af8529091209bc92e8f46952b178c84244ad8bfa27cc2ec8a2316ca100c26c80c906c2147454a85fb04de321c2858d69091632a47aa82c30a5a2f3435884ac9eab0e7471e4d699ad21ac42f18fa29ad3000c29583b90f5a1c5c6b49219073a36aa6b4c7ad0e2e1ea48d58f69184a3dda54ac4030bb217ec6b48f55194a2a54655c5e320e92a566528ec70d6232ac54a4f55873a379a6b4cf551e9e3f042948d689f831c5c7aa92191e8d27ce4f98fcb1a46372a4f9c9f30022003c7e085e10ca246b400780110bc2194465191cb8bc63ae28d6d1c7239646b438b92192449472e2f18b5ea38f178c8124fc18022003c2ec83410bfa471c8e5923d186e3f048fc8b4ca47b348c6e48d230a5234f43e087c70eda48646e052258bc63f7a90cc7830582093c0e581eca3f314a410682c124be34f28e5cb611a463a7a8e3cfd31a46374a66bc25119ad32962948ca493e7045406742cb867e172c1a382cb13e546b63e38d3d0bc614a480951a984ba27c28d0d24f0d5545de2cd87009aa31ac46a886750ade12a25afcb5f1e8141de9128468990f321c34e4fcda07203247e84b5b8ae22d6a7ddc6b10d3d3a7e6d280c91b4d35be12889f09ad740a40648fc09acf3f4c064903a9ac347a46aec17d0e331c6441b4d599fe6032482b4d559d6e03247654d518d6219da6a6c40316c9352e5db8ce38f82338c3e34d47a2ee10a479043b38a520b041d94c5b875e316a1d9c24f23761e04259919f0766493269dc6b10d39348e0ee839d1a462b82699c52f076d34be25983829a47196c2fb4d1f885233f268dc1c117c609aa688c41d19f93436350869d1902493262dc00918b63d7c5568f629a0b37840648dca955b17fc5564ce38eda1e0c61246d18da2338a67bc2bf19d70b0c84b4ce384a219e266bc6d10ce9333e17b816699973cec0658f96997f097485e4cbb89b20e0a65cc3230c662f6a61ecc3d1f9d32d665a80c9019641da65acfb9019a405a58ec2ed02cd1e7e356879f07110fde1fb8b1c9967124c7b94cb18686043a657c4cd249932b6213841506ad32ae269842724992e1e5c3824e945314ac3e387ad18a628a2654c52b194b0ee48f88d3c994700244d44c9b815e01f264bc39d187520063e2880099270afc8c54ae3879e2b8c1e6439b87360e024d4c711135132361619100990f1a84640c31f17b526a6643841d06fe26a49264c719fca032c88f4c6f9fca03248254c5798ae03340658fac98af40cc0648fca98ab42b40658fc498970f4432b4c3d819240da61bcfc9019240c2619c0cd01923fe2618cf3501963dca60fcf3901963e325e9cbd301963eea60acfdf0196443a609cfd7019643c2606d05d01963eca3d8c38b0f3a1ec25fdc2c103d92fb60ce819f01b12f9e7d080cb1e792f5690b817297a74064064907897a316840c94bcf8aea05a25bccb790d492f1e7f780c920a51de63998778978309042d54bbf806e2bac01e4b9789162e5a3d0c7a1104d2eae12d82591ee92e5e2448f74970f04843a3878096ff43dc83282bf22452de6373862496eb02bc01b4b6f815e01ea5b5cf3701923d225b4c2bf03d52d8679980c91e892d7e0648f5296a340ac0648fc2969b3f3406490349693122c6d445d18ba200ea5a3c5bb0b8e10b25a2c23705a12cd6244848b1f352cae19081928217042c087850d00752c9e27e84a8964b16ec2e284dc963f01ec03f857524852c761ff83569637164c94e4b11899e0e02574c04507ca0d5c20683ca95cf0f3c1e585910ace151a571c41907c92b86001839d00792b5e17982f115ae0d1417982f1018a01ea56fcbed01052b661d4803a95af020c22d807a87df0c4c16843e587ca0fba46bc4191919226e44d88d695a30bb49214acb8976323c23f4ac7879e46345c344b18b7616f42584ac18b2e064255fceaf1d5a0afc7544abb8546043a55cc07d05ee01fa55bc321032d2ac65588ea304b23bfa55ac4bb07320e02559c3230e01203e38c880e83ff08140ff82d09563096c12f8e9c955f14ac1db4aad88360f3c5fd83ca95470b148c54a958d3a30c43504a89841a3bb2542c39909860e02516c5650ada0f32513c279237528961ce8380944713641c044af895e17142564a198d6a1a7250bc24f0d9e09cc37386a4941f0b0c29691ba87df0fbc1ab49f38a8e02024f8c2c30a5a47124d4cbb5079d235e74f84931e49229e11c8212913712242458ea2905f067c9374153833e054a138c1a104e119a60d08668905b067c90c482180862d423a0c19f0e81098617f82608b8301142e041bb85ce06ea404c19f10111536227854c8a97194c2a545238462148a114c2250451206e1508cf690330fa4697480b852a2dd23fac01510351fb638487ec82e713ec0b947f18ac634423f1c5fd23511f761d18d468fb713ec65946a381961a8a3e6c0451a991f2e2fd8b5e8f1b17ec5b0478586be1f8a3bbc5630fb51d9e18e91c68e370bdc8d647118092347a36ac3251aa91b4e1928cae8d1b14045bc467188c22dba32dc2b116d118c618c8bb88bab))))) (q (q (q (ReplayFast.packedGroup 6 0x5341a89100829f285436d414d86a205347bd874306a2053c0a680030bce2cd47b78f5d16c23e7413c87e916be36c25b0c011001e16a259ac35100063dbc7ae8b351a952d7e0ee92348e870d440a68f7b06a2053c0a68f6f1f3214b41a89277041a3e742f18be900ca3e6c13986e70ca23eea390c48503f51b4632886b10ce507ee8d58817049a1b44366414d8a5a34f43e0874306a2053c8e4848b0bce178c0a690e121162f4c73c414f85860b14870414d8a5a2edc16287c11a6a1d0c3b691c9023e1c840f5814f029a087c36d920f03f52d660ee828c96a314ac8854b4d8a5a14ac8b24b2f8a5a45921a8c46506a12b862f38adf8bc640da3dfc3d517cd1e962f390a28f37286c1f8820315be34223bcc24101891d8e2cd86fa8d0f17f45af44ad8ca21ac468643b38a5234f21a8c35102aa179c25685fd19463b4c0728d9286a305541a883b309161a1c08a852b1952178c5f38c3b019e34f420183d107aa1f04926876d09fe13542f38763211233c487387a51ced1d8e1ce8e1523160b1470c46878bce2d440728dc3019237621d9c35102aa3dac7c0815516d614ac08a820d1f0e0b1434c8065019e100c3748b651f090d462f3815507660d44256d09d01ca38421a8c5fb00122ab420d8ca3067e0d4410987ca876705541d98b51172a30ea1d9c1550d0e12b408a8ca91876033c201924d09fe03946c98c07076512b62f185fb0022003c5e386490f6e12b4201924d0d971e3431a859b0dfd1a1e0aa8b6b022a17ec008800f0bc63e0c3db80cf1a463a72256cca9194a356215cc6490be9055615c8155182a0ae40aa80e51c0905562f382b902aa12b43659277219a039471f44ad857212b486880e51c850556008800f23be1a1c13c85fb0c921d8c08a82bf24e6033c3f48209150a07bc50e87cb0c22184c2cf857302aa0d5a3b1c2b90d97315c0728d048d0f0ae4256901b1a463c9a1d9d1df001210a41c187cb09aa03bc1078357013a2d64063436987a22f9a15cc763057212b42f3877907661a1c1b48781237a33ac8e6436989161f141b48bb721951a1e13c8c3f192e37a21d9c68704f235ac1d98b4d041a1c3c6b343b384f219246b382c10766473461b87830f351a1e13c85e30d0e1b2c93b90970bfa0b0c72b908c8d9717ec8488c3f0bfa4312343c5d904f230f42fd85fd169a30dc6b385290dd234f43df87c10f8e1ff440a87830d0e1b2c92886a719ad1de624590951f9a0afc3bc8ae12192328c7704ae1857e14ac61f8d3d0396497a3bcc5fb21ae43743bc918a8ec7179c3b14a0f85420a023ccc367165d1d8e25682b91eae2d847b382bf237a09e43be8c3f0eda3d7c8c58c5a86d3122c00487990f8a34f4234851309660e041c2836907a217f41e643b385820ecc3f483d103de184a38bccd123910ae615c8717141e1d8c2fe8ca30f361e0c8de91cd10030b0c77a4763800617f4651879b0ec61e0c92882510382073c92982091002355410680e51b21283e38b82b915c217f46518e9b24e649dc1048ea11003106c3e54717857212b400185fd194620043cd87170f063a7c6128ef290030ae425685fd19463a923cdc48b00121f1c3cd8d3d08d2144c25983cd07020f441c283688ef32f343b8468b8a521464400846c85730ae474a848b095a1a2c3bc910922160b0c5db91b923991de62458779237a49dc3c087c508d22edc2598d4724991de60728e3a8d17039434580c91bbd1a2e0728dc885733a5424584ad00061de4654852b17ce100c21d8d3d249a1efc3e087c709661d843fe876d0f0630945d6827924a24734507868b04a20ae42c581c1039e494c31086f12556102a5d6c0e51c111e961ca835704060a3436e87978bda185a3bcce95095a3a7c3bc80c901ca375c0018c211bcd1de613c84ad050a2eb4201848b000600243cb83d107aa1e941018d09010609440a492510ef2037a3d2c0e51af11e5e24583b50f4a1ea43cb87c320ee0da25d6c48b06c20dfc9268385096613fc26f84690b7616443de84a90f2e2eb45d783b106d13a7e0728dd10192379274ac4ad1d2a03946d94e9595c230ec74a8279187e03946d54c3f8a560afc5c98c3f2375395e2959223187e173a691c5fb0c92395a570ce9f01cb348c51281dd01ca2b8274ac39d1b71395e21483830f1a18d426a86fe9adf17f43db4d518ca235426b4c5e3218d32d62f18ede96f317ec5bc4c21891614a41608d3d238a1f04128876d18412d661018b5899571de41254c318bce430a60ac5e7211d2f9e2959189155d2f4e6b78d08979b1f145db4b7988520e0c32486950c692d7e206841906ae0fb429c83cc952b0f540fa8b5493e7188436749f18a520b048eb44ad8bce12b23d6c7cf097112b61b08011001e27cc0648b65080612b44f885e10ca212bc54a8b790f5a328c2f18f248f5b1474161826f0f5a2d7c8818c150a5e124c5e647ad97ce1eb46184b798bc645fa54ac5e317a527c62fe89f3019213645b28403095a27c42ec85fb190e2a543588b5f0bc630525afc7ad0bc645c23d6cbbd0f5a1c5c90c4a95944a39124f8c5d920f617ec8218cb5058208340f68be90ed609cc3f58b78895b27cc5b284030022003c25685e10ca22a546518b5f19560b0c29685e31d46122c69e89f10f8209443a191c91dbe342472b4cab8bc63cc25afcca30192178c7664a9586c2) (ReplayFast.packedGroup 6 0x2ec0cd833904262bb45838c41835e31025e5c47d08f619545e54c9182ce05a41a285c70185018e69581a10336018c538816702d2282417682fb0ae215ac4ff8a0d140e070c5058ad188ce1b1c6ad40638342066c6488a0300c615d400a806113f200b458f8ad106720d144ff81e5042627ea648c1a1033632448bf89fe9923018400a8d2b005a066c0d089f903ca27ec0fc89f7054633bc17989fd037a3242677c3d10332352c677924280c334ac15181a103360bdc698883f1082059c00a8061248617141d2810e9a57067c0d0819b13b234ac698c2f700da33ec2e3816c9a5706840cd819f13b200b4523917f149a0794524831b19ff08dc1094c91835e324415f8cc899f701b459c4cf983ca292267ac06f1ad533be2bb8616998b16ec0b44085815e02ec0424cab802a009c0128a3d0be9325618e81290b2e15ac0c98755235131de01b82a122e1318e33d847d01ba2792042c31d031e065407685bf010a004a62fd23f104531762bb8ae483b30a7c0ec4c43863a308e073827e97db0c7413f4a3d88c2356239ac1a1033615d42b58a0314161c961b184671a550e960718012838729c415181690b8a15ac08780e308f9037606e8d2b18c6124c6ab40dd81ba317c2468d3081bb12242458c6681b706bc798405985e6099a016c1a103362fb467f8c7700b2121406d802d14e2039c62e848b19ea0d6400c922b244e0e140188a99107e28242ba801308ce018c505813102d100b65f68cff18ee016424280db033e06740cc8c5d091633d400c922b244e0e841d280dd063a03c40168a3d08ce28fc2cb8b04805b067c0cc81a10aea0d5c0c1816900de20e4016803681bb067c0ce81a1033628bc4ec857500de1c6c0199165037e291c5228a4b035e331206dc19f033a06840cd8003029a032407680e319ea28bc4ec92270aea01bc0b4405984e633bc655819f033a09cc677805904a2092c06e8c5c80b345b46218c23033a06840e181ef18ba036c02c87250e69310e6218cee805b067c0d0819b0072276441d802d178a46540228c95032a33ec2cb852b13d132ae6628cab18b9310e8b68c7704e6462c0718c5d195633140d58cf9175e310a8c5d18b22da46740578c42a35303b4009519d833e06840cd89d9006e464e18e8a0ea31745b463b827304f609f4677918b18b945c617b82d1047645c28c5ccab198a036c0cc87370f02092c1288201038532ae12c8cab01b54626093917f85da47ea06ec7810e6e03728b8c23d006d45b600c801719ea179c6624bed98ee2fb46778c5d04b233140d5801722da4964621516d97da33bc62e8259198a005c1af80cb0356004c8b681d9038607040cf819d0342066c8b8917b13de00bc517517b85ee01840b3517183320c741004bed99de09cc5f6516d99de09cc1288bed98ba32ac5f64a5b833e066c52d8a4aa2cb0bcc57250d1893e355283bc19f033a06840cd8a2f004627ba7e6c2a325210fbe14f83ee85130afc1448b689f830afc3b8878116d206d41264fbb891a46a27ccc5650b2a0d5a7b3cec91e3614bc7944f4f9e9e3d567aa852b0a5a454a7aad1590a5e452a7a7d06520ba14a482d4f319e4e40ec819852920613c9e904852f0a5a430a769d1fd086933c65168cf09d4b159c1dd85489d3f159c2a44e9589c2137c27f837e97a3026c5e8809e9caf15c49214d6b8aea05b26b3c2930f11356612280c29aab194c2404d4b863608e41684603802e48b40ee8603037d351e0a4813c9a6b1924691c6130c1e0be42b786e49a0b194c250847e99e313f45634ceb8aca13f42c8835698b7316c3394c3d987a48aa66bc45119a3114c2f84cb387aa0eda654c45908ae17c2652c1070212328e2fb8c998be2090c9144c5b85ea099a35ec6bd0a1e03dc07a8c57863a0a0261fc26f05920c5c09f4c3da44e2ed42404c3b800a0fe49134c37854e0aac2fb4bf1a4560dd427e8bf0986704f42cb8144984b0fac1ba4c21891232ca606c2c11bcd20be184882e95c7010c571468780961a1a334c70d0cd109c6386827080cf000c0334c07986630320ddc709037508a621f8228903317f440c4bd38ca64672574c01519312b8e574853f15c52ba6571853915d12f3629f83ce978f179c8454baf86b6464a5d6c74724652e5620d924c96d717f44d44b6183ba005c0e04b5f8b321a9259ac35d25252b3620e924c935301244d44ac98c9217c23cdc00300121e6a561c5e520110d862f3909a86a319e433982510d4e092c93f8688829b0d840a683510c4b41c4064900c86c305341a88361209a03247f340db833a067c06d43618c4a0d84245814d06a22b2416085fd159a14a456191c504b22d32561c0031841189659a8361029a0d4400185e7169a18946108acc8c4b0d440a68361166a0b04008800f0012178c56180c920da1edc83791cd0c4a3b12561c35105820044007800920121edc80591cd1d6618963bd87810fd61f1469e8513079e100c2118ac30dd208343124b4da05e03247e34b35829a0d445644acda00603248334ac9a07e03247ec4ac3a00e0324835474389fa1a821b0c14d06a23d340648f3a829b04543a1826f029a0d44008800f000600242328361225a0afc7cf848b0bce178c860916d19c634f42348513169a286c2fe8e930f6e0f340a5916f07da05a456184a90b7a1ae4564867f0d062b346048abc8e87)) (q (ReplayFast.packedGroup 6 0x15c49134165870a00f2097c2f7040d018e0cd819f034227640128a45004e293c00c80030002066458583a502ca0bb41798a4d028e292c0f281af149231640978c1714b211840318a5519d60df466940638342066c0cf89d906c6122c5288cdb0a82018a1d2c19f033606844ec8027149e2d9c5fb83a486e706840cd819f005227640168345047a08dc5238a4903ca29341b98019004e2d9c5858bf7149e0e962b88a5106c629521b9c0610336067c014886310c204aa098c23b040d04be19a833119ce2cf204bc31b1689018e22d84008053018c6358029005e008c0318061012e04bc1b981c102610dce151819b0a1215c40878ae501c60d1417b8d57008e070e0618a3d037b116c30b4131812e00a4018802300c601849158a710546066c0988ae506720bdc17688b5116e2bfc5818afd15ee04b45e58ad1160104c653882a30b8a15d42b58165021e038c23e813102df08f4103413183362bfc57c8afb16021c9457e412f805200bc011806305460184179916502de171c0878267033206fc67d82010626341a04bc029005e008c15181ef012e0bcc0df8266812f07bc0148031005e008c0318a7100c200b40cd81bd025e0bb40988b0f03ca025c583412f805200bc01181ef037a00c403182a300c200b40cd8ae517ee17142e38571021e35cc0718b0b0a62002c006812f008e4a8c5848a0506c62bd2098c1ef037a066c176813115e60dcc590413185da07bc0de819b04e604c457781af1992071c5f4413183de06f40f2802b026206bc674413183362bb404bcc1706fa30a40fa8cd2805707bc0de819b05821b1c66481af116222cc0968af08053018c53882a300c200b40d0819b141200ac4fd8097068a0bdc17682fb05e627e44ff89fd0262142408781c3002e00a44fb8373835e33a41608cc88387066c0d0831b108220fc60182128263066c0d089fd141a210441f81150b620cb45038667038604b450586c702161e8436b412d826204b400941c3833606844fe8a0d140e199c00c801700522c2c4fb81af18b233842458cdb0ca619e2085c5b10b5a1b1c2338532812f0c6c0cc8ae517ee352c16885770466185a015c06314e20a8c030802d0342066c0e18ae50b8a043c071810b140200ac01a809682172b942b88bf7070a35cc08541c385ee0bb44fc81e513fd042e0cd81a114122b946808571140e11f439a4097833606845388a09108220fc15181150b620cb42d6812b021627fc07181e5038627e409882f714162b942b88577140e283423386c70a661f5c40e86d880c701841518a7100c6025c00a802d0342066c1b9883f10822fac095810b13fe1fdc0f289fa86e701841518a7100c6025c0b0802d0332066c0578031017601bc59882d106360dcc46181e511750dce0cd802d16122814021801505460dcc57a8509021e038c5e28cef03ca22e21b9c48506c60dcc6234097808600540d0819b13f222d445b8aff006201bc5e28a8700262be457d812d24922c0457e83730e49018e0308015054606840cd807900da280c41f8841178a043c286850914020dcc503836318f901860d0819b00c2018c04b88c9074a0054057809b13f2082411982f71a610e96031809711920a8c0d0819b02ce05a417b85c513f222d445b810f00460e92464c097033e06840cd89d9148e01b4667409780c207bc04b82f32486059c2ba8656812f018c030819f0342066c04b8015015e276404d81c30546038c3fb810a812f025c0b441c38342066c41f88410025025e2ba85710b8a025c1518063005a06840cd8a710386043c0718531107e21045038a09002600640158735140114c60f7819b004600bc01881bd06e62c2c29888c706c623244658012918f234446780128a6323144638012812f018c030802d033e06840cd89d9149602d458e8a4d03ca292418d8c17012e05a42b8857514aa29440cd819f05f6297423b881d104a1f5c3d9816907a2066c0cf82fb14ba294c2db85b10b5a15ac1e48a5707621b1c630853109160f6204bc19b033e294c0d089d9033233d48e7816d05a229441e48a570ae215dc15283b10cf6296c6a4406380c200b40cf81a103360104031809713b2022452481e5163a293204bc06303de01840208001005a066c1518097016a0224017803116622f3c502816702d20bcc2b881bd06e62bd4585836316132c540f28b089617309c0fa8ccc95eb2c640f28b0c940b2c2c0f28b16812f018402081a10336025c5e78a02812f066c0d0806100c600b4020816705da27fc0f289fb012e28140248a7102d228242b8856b140e070c50584670762350a031c061008206840cd8063199e27e2031d17b00c2022c05a8041033e066c52382a300622cc45e7819b15ee067c523806100920104000802d15f62bd415f806301d60df46894af5983a329c1ea83751941018e60d8c8307aa0dd463e40619a56018c017802300c20a8c016819b1922016c05d8b3115ea310419c92430b8a043c0718cef03ca355e45a88b7002533be46088c3002531061518b310332066c16882f3037a33bc0f28aef18822c3a677c2a3033622d445b801301c609fa57ac063192202ec02d8d2b004601840cd8d3106720bcc677821315e933be0318c911a56008c02d80bb19de34c615181990336490c16885c50636043c45d88b9074933be0308d2b00c600bc01181bd1922) (ReplayFast.packedGroup 6 0x75410686450ff21e1c2f3838a80bb1d943f9822917e62a7430c861d19022aaa015c025005200b42db8335033a06840cd802b00ba27bc54c802f147a2a3c5528063153a16ac11e8a9100e602163b287f30c8d01ce19a833103aa07d460c40638342066c0ce89ef0b6e16d40318aab063e01cc1148bf31526186411b821880e71fe43c3838880c716dc2da83350662186c32287f90ff61e1c3b48b430715018695986f0805700940158061063a039c2d0819680c30674014819b004a06844f7802f151e02ec0dc81c71525017e02280128057017c0ce819b005200940158a711541017e259924d18990176012802b863a039c0428196804b00a4016819f033a06840cd8a2f13ae0c74012802b00ba065c36985bf0b2e168451f8a3b00be01845198071147205ac1d88c8280c3067c014819d033628bc012831d00ba063c016802b0da6065c2df85a100be010c0d089d7017601841098a3480c300ac0cf819d10ba066c517885f03ca28dc09a801280bf06740cf8a3b148606844eb8a3d01862ce45208241046e28cc30d863b185e07d40df8cdc80bb00a4012819d033e066c5178b9100560c7442e81a113ae217c076801300be28cc11e805d018616ac57585bf08b628ec1be81951472012c09c8d3f076228fa02fc19f033a00a442e885f033628bc076802d004a00ac00981a113ae018422f805f01860d1411b8a3503ca28dc09b91fa80bf06740cf81a10052275c42e885f033628bc07680250056004c18e8bc500be01140ca8a390b2e168451f8a3b0762313a030c19f033a00a442e885f033628bc076802d004a2e4401580130342275c01e824103f228d40f28a3717fa16fc2cb85a1018628fc51d837d00be01140308a38805706740cf81a11956275a012c19d033e00a442e81a113ae066c517885f011a021c51a802b01da004c01281c7146100ae0ce819f0052066c517831d04fe06740cf80290342275c0cd8a2f011a28d4016802b1466079451b831d00b70d0c164402b833a067c0d0802913ae02bc015834303b100ae0ce819f0052066c5f68a2e805300a418e805b005603b40918372805700a418e805b00560bcc0cc829f05a201cc05a8093024a025c11e802d231204ac0cf80630709024e0ca85bb02d901ce039812b00520bcc0cf81a1005a462418e8199053e0b442ed9171021501ce179829f00c7005c133402b80b600a418e83a5038600ac0b3817f04fd00ae0e183a500e604ac014831d005a067c0d082ed05f609fc078817f005620ec41c810b0126325400987550ae211f439a402b80e604ac02d8029005a067c046808f010e0e1400280070032005c0128755004e15c42ba837d005632541e480628057067c015853114e5070e039812b00b600b40cf81a10a660d1417682fb0372070c085453380522e441d280730256016c18e802d033e06648ea853302ce0b44092872516ce2fdc2b8857708fa1cd412286168e6b067c0d089e913c6279c4f28ad113d51c960968165046e176e11a8036874b01cc095805b005200b40cf81a106960d0c15282a123aa0e945c88bbf00322d9c2e385710aee030c63143a582ce14cc0bf83a48a67049c0b343a5a3aa0e94046808f010e067c2998385825a05960b28385002514ce0cf8019002e2d9c0138bf70ae215dc1e4867b0a662c2c2988a7f15020d8c541453394da298c5348a6f14ca299c53583b10cc20d8c8a74531833e2c2c0f28a7714ea0d8c53c43a5833e06844f089db13ba00dc0d7801718e9042e4ef89dd03ca278a039c12b00b600a418e819905ee07648b8819900520c7402d812b05ee07648ea819f03420b4411e89e90b620cb40398b6702ce27942bb8115024e27ac13f89e30d8e1b64078881d13ce1f5c08541d986960764103412b80520c740954373998a064a02dc029063a016c095c2a31845021607385bd1575016e00a8029063a067c0d0805b015e010441d80371072004c0768123032616843fb919a80b70054014831d005a067c0cc812b00da016c05d806f23120e94168816105f6063c076812d0a62021443381b906e514c62ed8614874b00b4014812b0176462402d806d002a0c740cf83a5024604b4298801304260592298d23b07090e9605d8015063a00b40cf818f01da06e40968165010a0e16433837383ca21aa0b2c86903ca21b2096c87310ea004a095c01500520c74016819f0332068463b803713ba07e44ef81e52312278a031c19f14da29a45338061876234fa015c19f03ca298453d81af19a500a60cf8029033606844ec802b00da291c05d80af00c200544318861005a04ac52681e503722922015c1a10336067c01489d910c6218403081990056005c40d8063148e0bdc11e82d116620c7c5268a5f06e605945278aeb025a496452b86c915ca2fdc2b88c1114aa34e46ad848b18d90dce0ee802a80c700ac00b819b033e00a4431886100c200b4031812b149a0e9467c406383de00ac00b81be8057066c0cf802910c62184030802d06e604bc5238063070a0bb417d82f3149a297452581e514920e9452281af005633a21d2c1f918061fda1c2c02d00c200a40cd819f06e604bc523806310c62184095802d00c200a40cd819f06e604bc5238063034227644318861033229340f28a49012e0a7c1508a4b148a06bc0b28a4f15d604b492c926719b605345728bf71616))) (q (q (ReplayFast.packedGroup 6 0x2206820852920851fc625a8a070ace279c24a89e511021b1c36287f1138922064fe8a070ace24544f3849513ca25dc36189810fe31b4436a44b5916a0b94005800f13fa281c2b38915028a177c4f3849513ca19cc155865905e217142dd854f03561fc440e88270f9e1d4c0ae815f01a6099c19c84b512ee220408b811311aa06545048a0b940639f2504c00500162dba25ac00f000a002c08d8119025a33bc32d80e912ea15f423384e9096922d650385670bbe003c5ae89fd13ca19644f382f1092a246c45a8910922b003c0058914916b003c00588b5121224561748c3e916b2454448800f00160acc08d86c7028a1fc482b907b2092207441382b708ce4a0c3a989130e9a3efc069886701d222d42c1817a940f279c1788a058bba1852501ca011d0a0afc7344a01858a0b0473249ff8f0628a24fec5df13ce12544f28673055627ee0d5805893f30cdc3a9815a93ef046c4f584890faf1f5c82149ef92fe25f432e897293d7046c84290470582414a4f4d07520f214a484249e783561b7413649e38bce3cc201ac0352451277e488805713212776028805312190bc64f286dd05e212542ef81ab0ce60aac13349db8bba06ac4ee44958bba06ac2b6856f092a013c4ed82f113bb183c11f8206892b15944ef89dd0ae215bc2b685dd001628b40d589e50c2a196433791a305e20cec14582a705520a7c4f388a5115a217445589e309f6317c24a49e78cb2153c4f389eb139e1c2c164896711fe270c0ce854f001e002c0d5814512fe27a479882d905fe05740e8920093d719642dd854f05ce1b6c4118827242e1d4c0ae89e912be27043ed867d0d021bfc4e249e983563c9c2f38f5493cf003c002800b1102221c17386db104e1d4c0ae811502360b1c09649e5835609b24f1c6c7059222624f0c62d0429277e00781ab21a209b24eec5c70b7606ac252826c93b717742b7856d0c2927662f38f4e836f06ac0db429b85361ab24ebc231015523462c9924c919749348d2859306ad0e2607a80fb0a120e22464c17f01e9230e09f82ed059122ee92d86a3099e2a142c9886d234a14dc1ab40658dd20b141068064916f15dc17d9242916722346f58df704ba36a2446c88d1c2e097c6d6488d84b609646db488b8b3221d61ba844f0f7121b623f8b1b090521a6160904a90c71b7433c485f8ca621062508080907f0d6c00a81ab03f20774072926b1075189e1fa862690770e7401d482b8bc643ba3f0d08f0bce43c23ebd07b058241420b2c165025a1f844be41658fae05940f287e112311f5e43587e11265020623f80811879025e04080968f7302045f841238102048a3d1c0811a951e860408cf08f2f0204563478781023e623b2c08119d50fbe04083ee8eab02047694751810245c239ac08115c50fde04083f68d0f02043434725810232b21f2c08107c91c460408aac83ff02040ff44a5810212922e0c0810b81080604082008de30204676464581022ed231dc08117190136040804c8c4f02045a945db81022c122ebc0811455172e0408b328b87020492a45b78102175a1abc08106ad0b4604082d08b6b0f842da8001079516d61c683e106e916c61f48d5e8b5b01243a845ab803e06fc94d860b0be914ce02488188a6332243cb44df808e061c940446d802a2f921d2c17f17420e2e07a83898546044a1bec39316210dbe136893a868f0f44605433f80322cd2196c25118090b2e29483b6834b000c0d24219899a330a0fcc0172571069e0248c7883472eb48e44081810230e404081a7190a1c440d141a7868e0cfc0fc83af043202042e185cb065a150a0bacad502e9068e63f80818102032c0d181a70596134407a434d87d20dd2165c08101960d340d1833f034e480a0d2c36f0901020604080c90595020616581a3034a0d1c19f80810592012c09e42cb8b860b2a1b9c39114450cd634f86270be10cc61e88b54865f17ec93640818b860d1c2e5833f0592150c040432d865a011c61c432d834606941a3833f019a2e2a143c3a716c507a619781e88433170c2e58549043101de03b8ba8847b078c2fb421981020d1c19f82c883f30b2404041d98f8a467c629846c83870ab40a141998a1204320b6c56d0955059e2cc84de8273141c23f41378a06142423f41358482031a095c2c5024b0b04815412389fa15bc1ab410b867603b619c826681c70c7407b8190816b0bd4372409381ee064a044c6a10dfd021e154810e80e7161c36286ef10561b5a031c375095100b60169067165e458a016c02b22d614bc834402b8a5614a4838402986ba2eca012c0250546310c0158025005206740d0819b13de41dc446888b005a022400980e306360176151827e805b0674014819b004a06844f7802f151e00ac0578a9920ee00b42db85b5066a0cc42d68a9300e61ee402e867d1116223415183890f461da40ea820d035a102c54e808b0026038c1438339062605bc54b81e515210176039882303360674014802d004a00ac83b8a99034227bc0178a8f00ba2a94445888d054616dc2da85b106620cb40438a9d0116004c0719249153e018c1c583631536196c55386071552197436d406381c61e1c4068062810f01cc3dc8029033a066c549802d0b6e16b4106840a80e700a40128a990b6e16d43ce838880c71ab432d8aa680bb06740cd8a930b6e16d419a833100ba) (ReplayFast.packedGroup 6 0x6bc149889105f2074c0a2889905aa074415d860911521c3429091af0f1e1b7406e4521888a191a15dc2b70575055e290856902ae003c2b4800b028a00142b78573244e17740058569079a177c00784810dba1b5c3a582cf0db225cc4bb89e91e9612247a8474b9f0e096c7d546d9859e25dc297852d1f411b5e12c825f01ae44c489e90530a5e269a290c0050ade15cc91380ed001e17740058569079a177c2408943128e14840a2893b1e9e1b744fb45218ad2055e17781d28207055c08184b58aca15b419b449583ee185219bca0503ef0bac0e9c00f001630fa0abc1030aca03b4007800b028a055c47388ff111e23ac47c811b0d8e415c12c825b03ed055e2ee856d0c2a074c0e8856501da153c0ab81b3129a225449d82e7092a0adc005800f028a0aec19b8709092a229436386d91a4249c224ac709033a48bc50a91e50eee0b140ad4337915a270c0ce811b0e9a327490041578ada15940e881d302ae002c00781450bba28b40768337129a22b44bf89c304b2097c08d904f20ae27ac294849f20a10cde0e981d10016003c2b281450ada03b42a78709066e067417384951276251c08d86c70eee415c41482b70f29125638481d303a2096412f86db103a209441491db235e1e5410582bb12ee25bc490835104661864321897b13c225c42bf82bd88760ec420442bb85760af482b43378016003c2b281450bba28b407688951132229412c825f0d8e44cc82b913d0a56127c89b415781da153c17e833913b6013c0ab83370e12125444a8899114a0b8412c825f0d8e348493886da892b1c24076854f033a0b9c9178a1523ca1b6c3bb815d04be0b1449d43378016003c0a280ed0a9e2534456897f13860b7c12c819d02363274900815c82af002c007814501da0cdc4a688ad12fe270c16f811b02ae33041608c9c866f002c007814501da153c38487e7112a226445282e10d8e1b6441487951a420afc65e41038bca040a0f3d1fb058e256418a81c51251040e076810303ce239c44780d711e5079e07681d103a6079c19b894d01ae26ba19bc19d01da153c38482e70db6209441491af0f2a0bf410584950bba0cdc10a8351181d125648e80d712510d461198214866f186432486431292035c4d541e783a60744076800f0bbe19e42ee8895115a22840d782e104b222343848477112234644148d410f2a448417e820b0916224c89a8233042a2d74324860e820703b400285df0cf217142dd800b0356319c7c18c6903ee07440e98db70206225445688a1035e095423b889110521e5417e820b056e224c44c82b504660bac10383f71935040e07685df0cf236dc0e981d118d23e0c633854f0356079c4a689af035e095448d835102b61d3c3a9873d066e040c17e827704160adc4438967126a25fc151823305d607fc1034351822a0afc4bf82eb058e47ec18a8967038a24d20f3cc6918ce1fb40dd82e7057e07d436d88290f2a082c0f3876f235647347cd8f411f520bc61ce8a2283ef06ac47f888f03ee06ec08a82bf009e07d447588e105d60b1c19e820683ef23fc3f6888e81db281c2b389fd096a03b41a881f70d8e229417882c3058a052c7b542f1940e159c24a80ed06a207dc36389a713fa229425a800b001e24540a288b50bbe2d744f2865903561f5c1fc87ed091640f40fa902c83ef0d444fe8a070ace22d448a84b501da07dc178800b001e05142ef8b5d12ee2264028884d0a420fb40d58f3103ea2202290c977001e001400585dd0a5e14b40a5811919de311404783cf1f410d464fe8a070ace22d448a84b501da07dc178800b001e05142ef8b5d000a17740d5852106a225dc44c8051029604644268cef188a3ddc04781f5079e3cc21a8c8b50016003c4fe8a070ace24540a284b50a4206ac3a5909707f2179c87b42f18016003c0a288af138a260408d86c70a4107de07689fd140e159c48a81f70d8a1b0c4bb41f7916a03b41728709096a002c00789fd140e159c48a81450bbe2d744f3849513ca1964178854f03561b5c40e8829241614840fb89771132052c7bb81f507da3cc20fbc5df0ce617740d583050e96342c8759097222207dc1a8879503a618442f588f886a30c142ef858102361bbc450827908ce0d423a5c1ab03ea0afc853452183561482076c4b50016003c4fe8a070ace24540a288b513ce06ac456897f1386046c07689d30d92148682481f5207503b64f38495135e281c2b389c30016003c4fe8915028a177c5ae897f115a046c3eb84671376279433982ab0b7606ac34780ed0dfd12d6005800f13fa281c2b38915028a22d42ef8b5d13ce12544f286730b76153c25a88ad135e25fc4e182e3023605743eb87f10e96148423386c9250626ec4e9868f0dfe1b5417e817b11b912d64fe8a070ace245424a8a09096a25cc4d3811b0d8e1fc2504c00b001e27f45038567122a05142e285bb1132229436383f7141523065a891108fe3002c00789fd140e159c48a81450b8a16ec1fb8e68896b22d41728a070ace177c4f3849513ca19cc15585bb0a9e06ac25a87f104ce0ce446086c70d8a23544e28303022e1bfc0ae868f0e9626cc941858902f523060d585df13ce12544f28673055612d43f88267067222d417289fd140e159c48a85bb0a9e25dc46086c30b0604644c0815d0dfe1d2c33e868f0f9e25d423384e9096d)) (q (ReplayFast.packedGroup 6 0x148424a8991134e0f542d986c78a4a39ca2d9c5dd001615ac2ba83cd006a06ac0b18f308a4b04bc01a81ab1cb6097473545218bba002c2b58575079a177c0768679093f04bc01a81ab213a431c12e8f5e847f177c0768679025e00d40d59089212609747ab412f893e08fc097449f806a03b42ef800f000a002c2ee81ab0ae615a42b78577244e0f344a384811286125437084479e62074c0a2423f806a03b42ef800f000a06ac11f86791286111c2ba856b244e120424a4447847e111c076800f1286177c33c8035035609bc24f84810af212d61fc8494893f00d400281ab17fe14dc24a444781da001411f89430bbe19e401a81ab1276111c5ff84950a6e04ae0958476892b478485690cf09263d8223bc1ab214e33dc81d444781da24ec44a894d006a003c00581ab128e051408d86c7207508fe01a80ed001e002c0d585650ae2111c49d823f028a0afc160903a888f15c425a43dd801e002c0d581451e610aee3148bda847f24ec44a894d001e002c4a3814502361b1c82b41bb8a5e0b144bb4035847e15942b8856f0ada17740058a2d090a00d409785c70b76185415d825904b62eac7b884a5093e3db47b983dd13b6013c0dd85291eed06ee45281bb13850f76007800b05d608140a28e5d0f7e3d1a15dc23f006a04bc2e385bb1ed6097c87384a50bce437a11fc035025e04d45d581d1a1ce097c7b5413581da177c431412f81da04d42ef81d110c604ba0e8c0ed026a250c2ef800f000a074424080810a6e09bc49d823f09263d1c7bb82c31ed508fe86f90f7058640f20e8c0ed026a250c61d8157984243c42468f6c826b03b42ee856d0ade15c42b28495128e22544a6800f001624ec0a2811b0d8e4122097c5df001e04bc8878b5d02ae12042b8813482af439c076853704de446482382c3127504d60768895001e002c2ee856f0aca18544a381f7127605144f5412f81da002c2ee812f145a159488389470a524462097c0ed128630ec081cb9721e500d6076854f0bbe003c002800b0bba06ac01a81490ae215d42b585770cf2489c24083cd0c1e185411f81ef025e013c03681630206250c4a3813502ae07442458fa30a563d4a0e8d14f0a5641820abd135051241e209ac0350aea03b42a781490ae215ac2bb85df0cf2177430a81ef0356183c11f812f009e01b40b18103127e21242238943129a19744a585eb11ce074405487290f5e1e2c2f4893c8207177400583cd0bbe003c2408005244e040c12f825b1efe3de47be8f490a5612244d341038bba002c1e685df001e120409a814f020644d412c8fa4820714ac081414f9ea6096482941359f46096489841039386269c4c9885505c21b6c22388250f660f7c2458f831ea62da415f80dd8ee21d1c08f40358206055c06e80ed0bbe177409a856d0aca183c30a81f7006a17ac33a403581da00d408181350aca251c005800f127605142f289ea826b040c0ab80ed006a253406e85df0bba06ac33c8c3b1286053c11d83dd040e0aec19c81350c1e24fc2f585ed0c92252c49e82150cba0d8c48e820d22b504d607685df001e2d742b383ed02690f760768943129a17142dd85dd009e0fdc30781510bd60f720a7c0ed006a250c0818157129a03742ee8611120a053c2f581f507bb21bc4a580d30cba06ea15dc1ab04760aea0a7c0ed006a03742ea893d0b8a0ab4089802f1092112c4a1810302ae2534173854f0bba184448285eb03ea07c44a580a90cba053c394433783560aee1758206826b251c007800b127605144fb8f4e806b040c0ab80dd01da17142dd85df001e002c2ee81ab006a183c308856d0ace0fdc1f6823b040e19e41758135028a1b5a0a8c2ad000a002c041807d047600bc91441358b8a16ec2ef800f001617740d5860f0c2215b45ae856707ee0fb411d820705d605143a582cf0db225fc4b989770cce27a201ac10302ae037407685df000a002c121813502a20ab401a9229131a00bc2f5885b139e19d427b82bb04b2097c06b89af0ada266403e80531d050aee14b885b05be153c15d86af100a479439687051332182c48d42bb90b60014005825b0cc226bc2b6899900fa014c72f41518206055c09a80dd110e0a5406885eb139e13ec07f9295101a179435741358e120374121810305be055c076854f0bbe17ac2f686750576262c0a8833710462094413873d0f661d4c09a89970ada26b430580d7123207d40af41358ea60b7c0ce85c70a9e110c3f2813507ba05743c58525135a15944e04135809e014c42c8135005e221414a91b4866f177423b8777135a15b42b289c10d8e12544be41518206055c06e85c70a9e16cc27584f109f226e44d688850eca15b415689c1132e48a4017885902a21ddc363833712f9054602988250f66054215dc2df0a9e001400587d90cbe148441384f709f613cc3a98877130a0ab42b69229130600bc03e884f00a61cb412c8e8282070374076854f112a0aec08188ad0bd617b4455889d09ee148614b87d90cbe317a15dc0ed112a03742e285bb0bbe003c00585dd0356040c456860f0c2215b45ae856707da0fdc11d867911422294103866705d6051444c89e90d8e0afc89e4103800a15bc2b99227001e15a445285dd00160f342ef84810dc6074c0a289d881bb03b42ef800f000a002c08185690ade15cc240922702ae2254450888f113e) (q (ReplayFast.packedGroup 6 0xd5c2bd88630bd223ec386843f111a03dc47b84ef103a040434287390e7a240494187df0b2a168c1e788f91162210c28d830902f5223647d88f111d2003c2ee81ab0b361674480863501e6186c7f682791039218e00281ab007a22ca412c82705560abc47386bb054a0ac442d8824904f0aac15788e70d76001415282b10a02142c01e882690b7114442ac4530be9210e8098fc904b63fa2414c25b1c8d209e00781ab01ee1fbe6df8dc304b6373a130c3d70b7e21940cf88e9001e17741a1833b0c32477c325863909c623ec8d9923b01e61c3422f817f10860b1c11884e511d646bc13043d791e216fc21c8865033e23a400781ab067603dc47b858509de207434289010e06186432588fb23661c3422f8457108623bc11884e50fde1fe48ed88070fca10241eb80a8904b00d41ab85df0b862d7c4748035001e06ac1ab85c30b42166448080f311ee208e342881d9fe23f4412d90229027257c4a3824912ed201612c82791b711fc616182bf1c151f9e6e98dc91b8206ec6de47d989ea13e44c247bf91c606bc48147b384f23d0a3c7c59d09b51dde06a80d111410b660078005001621c4437887910fa2184096885d0ab2094c18482d9022e345a3a7c967129a221c4e188dd12fe22b42ab830905b2045c0688d168e9b024491d40db835623a439680db12bd1d2e43281c510d51cb6483806d112d1c66481806d112505764488895111e22940d7815c85c70b6417182df167d0ade15b858f057e0b040bd87190ddd1b6633082970d551b1e0d58266888f00d400785bd088e16842cc86d90e4a1b1c371c0fb20151b1e22386d90856164c2d085990d8e177c0078483080615dc0058273050a1b8c07a820d054645f41408b930626051c83f46d9888e164c2d085990d8e15dc00786d90dc603ec382c49f0702402a371c00f00160a1407a852505460a041898921028e0afc16090868d8f003c3638ff10dc303ec07a8313250d1b661068f17084a3cb2223c5b30dc2063436c84468dc31b6492685b30016028c292900a8dbb493489546c7801e002c0a386c68db3002c2d9859d014616742c88577001e002c36c86db801e002c137831511851b660a386d9037641bc26a8fbc8db345bc26a90268d8f15dc89f81bb20a916ce2d98f1706fe135424f45b3a49a3c5a24ac4951fa115e645386348aef15dc2d990f5198643fa2bbc6c70aee06ac84a803509fe1b641ab8cd9071a15e236cd0ff09aa3f8236bc71923d11b1e2bb86c721fd153e2ef800f0a9d1b1e01a85df001e12d43638acb06ad1b1e1cb8e088aef43fc2bb8ef31fc2182e01a838109861c92085c1b70356042c10a45b38356179c84a45798bce43d22bbc37f21fd15ce11a82128adf1404564454f8a0a13fc23f453988260d5a292c00f01ea4a2c07d449f893e402a290c5df001e11fc2c88480896b177c00784c7249a164c241449f83563f442f383911ffd12562f38ffe888f05c47f08ff103563f442ef800f0b2e061c2418fbd203614ac15f81210e8e3f021eec20d0a45094e06b80d510b908fe4e789af0cc22532102c5df035609b41548c5a83cf003c002800b12ee046467741518a1a0ab464c4135847648a2071c0e3032904be007800b030e028c09e831501db0bbc16440358bba03b42b6856f006a054430a403581da159401a81ab026a079c0978205037614bc8448cf712ed081600780ed0aca43442ee800b145a127a097c00f01da159409a90d1025e00d40d590a71ed2097486d41f79302188449041e7801e03b42b2813521a2002c2b88145025e00d40d5902b206e09747a2419d8daa0c94268819282a303b42b8856503ed04d62ee800b01da28b42b88565006a003c0d5814507ba25dc095847721120b0c81440ed806a177c0078005001617740d580ed0ae615a42bb9227079a120409a8495134e054448882f902bb003c00581ab088d05460768573035600d40029227001e15dc2ef8569090204d424a89911142002c0f7805701061b1a076c03501da177c0d5867902a2057461d849482bb04bc0d580ed001e14842ef8679006a06747b2815101ae08fc240853704de04ac44c415182a207bc12981ab01da003c29085df0cf200d40ce88a10b8e002c2ee86150ace2d741ff83ed134e433c73990c70a56014481b8853027e0914061817f1f9d0546129812f035603b429085df0cf200d40ce8f651142034443e89af2146095c11f854f12221b6c61d860b104e42c42bc89910ea60544739814b07aa40dc29c90c682a32284027820502a205744798115057e079c4b94253806a177c0768679033a26bc25a89110356428c00785211eca04bc129825719ca338411f854f0bba1b6c30783ed1052159c5ae83ff134e0f7415983370fd2087413b8794896b1774409422b8bc642620cec12f035600d411580ed0bbe19e40ce83fb092a16ca115c23f025e00d42ef800f090214dc137812b12fe199c4b9412b835604aa0cec0ed000a148429285df0cf204bc01a85dd035612d42b38bff092a26bc45089df0e120b8432f819d13b6183c4d6833905d617ac4b988f30c920a4c1a889290602088411544b581da14842ef8679025e15e425a85b38cca26ba25ac035035612d2290c5df01da19e40978035000a06ac2ba92270a424264858825d1eb514862ef800f0ad612040028575244e03b433c80350356) (ReplayFast.packedGroup 6 0x28ae2998049094a10445b94a298d421a7c18c91769443120c2408a1b898e12741ab4a1580fa479c03f4a0d88a2117c04e4a0b88220f2a504c38111160dfa0b3c38102ce0dfa503c01d18490696250865306e206949154a058ed22f641768ae4940314f435f49fd88b60dd24fbc50906ad14e6212853893e700d41c091a516da0d5a4f5c41d1aa527a62598a2493cf0d741ad8e2893cb16442a449e1858247424efcb2d018a075e22d8612837f075c0df49db8a5a14bc88149d98b9a4842152d24d1ac60a924ebc233255a081a4e9c597251d27360b884b301f5270e00189a7899a2666241880b88fe159692691a50b26159464783568f9b143428485cd0b8a48ac20043ef80621f3216fc2e907dd056e06882df101628840ad49978b26113c1ab49918a161b023e0c019144a350440f8cfd09fa15b42cc854d06ad1d0e283874281432a340504369890a0da23d3c7c10f4e30ac1dc498586720d1410949838caa120423f8535097a0d5a493c147027e0bb45fb491b991e48aa48cca1b255a164c1f8801d069a1534913850517fe0d5a48bc2352472078a3e8c7d11061240e042827b0d4106f623081bc91ff0ea401c48fb827e1fec0a2439b89860e6a3d0c7a1090123e605b809c8b8f164c21785c70a851f3611b8c508b5f0c943e645a781ce065a1a9c30d0b4e16bc1a9440b887a102a1e1c19f0aba034c1e142978cc20a5a479c08f0da523be2c786211ac1239e15681e291c30c242c6817c9187164c21948b586461bfa454ce63140239a2338c49d06e222a4608837b07f6489c8d380010032176432a83cd168e19c431688b18c1e465c30948af9a2a4a1427246718b8e0dec2dd8b47085e22bc33880c70c6e0cf437f48af81361b5450e48ad8bca44a2454d18f08f9229e1e48001244d0abe8e08d29055e32dc66148a589fe0d5a44ec2ef05a1049609290288e5716542a1471d80a603446bb471989ca273438c45b9802216842cc80f486671cac38e873d0b720ccc080488f855e0b42050c2e701412236278836324250a5e14b86ae90cb1ad41ab485ba2920b0487648438d720d5a417c4a906d62a2a181c30302f520a633586c08db30a3c08044f389e61b622bec4670afa4a82411c11306ae0a8c2cc80fa8fff0d5c39284d524990ac6158850f23e91fee18b81968fdf039c3e6c5a303251da66b28c028eab15b43a9c45706ad1d3e00a80410cae0bdc03e474d8a1e0ac4360440b8b0a102a3a5c19f09f61f92396c68f196d0c1638683050c361b142c5920c8e3311344eb46cf8a060d5a35fc6550992120a2e5c20d1de9129e174831505a111ae324929e87af109492642d996e61f8c2e5834c858f12641ab42a590221d943e64261a31a133c388841d083211f4516875484531b3c0f686e70412287a0afc52905822fe423587c10eda20544f981ec810b057c2de86bb054a02142cf85df0b321a94007859309060ac44138261006a00142ee82af055608a401b803d074e1d342f484a70c6e0b1c4af896912ba247c4b189590c3a119c80b42c78bbe1a940d581c5123a24dc411892c845305740d587ef12710756285845106ad057e0428035055e1afc42d8356810b0f5c35d8035000a06ac15782ab054a0ac435f86b706ae209c04285e9007a036e0ae88b31271021615882a507ae00d435f8357104e0b1c35b82610d760abc155808501b605768db8dd081b70d2c1eb82c705620a9415582af0d76098435f86b7010a0314063803506ae0a2c1a188711272255c4b1815f011a036a042d1b3006a0d5c413857b0bbe003c00585dd03560a2c1a1834b06760e9c1ce80850c3218e431a923b0b3616542d180af09060f3c37282c9040e129c20081472486057416c874f05c61c2411481d51272257c4aa88430762255a114c22f044e245a0eac829105e2362042c2150e961ffc0af81c5126208bc21f8229010a0752114c1c5123a06ac3df81af040e1c6405780d10f663be20afc1ab1272258c48f822f04521fe43fd87530ed207540d78907040e01c4027872d12aa0b7c068856102bd218e493899d0c3a268a409c8131df10e16007800500160e12413c00f01e6167407b42c785620014157803707ae00d435f8357001617741a1833b104e02740c681870b2e0b1c1e787e6904f0a94130923b05620abc00280370d7606ac15588271272367c6c7825b1b25209e0d588b3104d1ffe4ab81c5124d1d2e3a588708e2b134c92640db8c7e1c54130822f0e1a15ec02786bb006a177c007800b0bba0abc152828b06860d2c19d80a3042a186431a85950dca0b241e78483028e2094414895712ba22fc4af80db087e13bc3ff4829833e1c340078005001620bc4668cef087e0bfc8f1482585aa0b844bf4715801617741a5833b0b36167431a821501450f5e15882ab055e20941eb8715054a24e4130834b0676209c3ef82148e2b0ac415582af104a0f5c15289390872098422f845d109225241168715104f071448e471586960cec10a86190e292096002803708be00f2115c22b21451f7e32585f48e071774325863887af1aec0d588b284c31aec01a800503560abc15582a505620d2c19d88e70d6e209c41288f10fbe16fc1eb82610de2085438188e3120218846fa88291c291f7e157882511e21adc35d8827056221940cf82ab11ce0a944748035001e002c2ee81ab0516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b25c5cd41074e2e2a5c6c2670ced2e2e33585f690cf241443380d51221199e0cd819f10c11976333823f0cba252a2b9c3150ae528d60d5826d146a3daa5b4c4811d292d9e384870b139d199e333823e953f16642cd86349527001401d8a93016e2a7a5afc44f0c252d4e4a086211239233e2c7817c85bb244449488cf12b221f44d689b105ba087c18486810e1620b25a8c00f01e62d2e2e28942968b024410b46f1835608d40f1833b04291b3e01d86f108aa1b3a5a1c59906ae130421641d788c2075a59ecb3d1e0d2cbe0d58b2f1db92d0627f845f06ad2cfe28085030d3e03cc74a4b21964204d259ec20d1dcd2ce61068ee8966f179c7834b338bca43f2597c20d1da1046e04e842b02352cae2278435159f13041ab48a18f72100239dcacf0be11ca678385e71db90a5e394860e82b31cec94a91e5101a056444a88ab052e2282586c3570a062c323d2c7a522412c8604285f0961b030c06082410de128d60d58f5702062eac4a1472983560be40b740e1961a28d448840a7814e03843948989135626543d7878a963b21240708948963730dc6514b199c1a178c70b4b17800a002c304860700fd2b3e0428ace962b177c0d5867304d92c3e1ab85010bed2c360d58e5f1eb207d47b54b0b89f615fc15e4253844a08c442340d184a6034444a4b0986420852583c6930bed2c1620a837e96070c7435a828088e729b4894847321351cfe0d5826d110a21bc443865f14da44a2354c6a9053a1cfa049c3250a1e1a440494b0192ae247c310896895ff143c0a84afb83422bea57ec6290be12bee0cf883895f3315c07b49f9843e27e257bc50d0be1098e00585dd041e098a57ac25b1ec515f62a8857c81a3094c068886e95e719dc5754af1801e03dc5b6850f19492bbe0d58fa72272096486a40d790de21f442e80d7110d2bb630385f095d7003c07b85df0d422bac442886f10fa19841298f4095d72bac4b2893912b2198406a8fa895d706ac51b881d01a22252571d24d15b72a048054ad5811e470a3bbcad106ad094e129877710f92b4e34e828495a314142fb490d950224e202ac34504290146028805512192b3e09a85f49533177431b8635082e0c842288213046a17d2533c099042d294e18e928693a3294c4e889b894a7299c4de868112b9227e1908a9891230a74529484584fe20f615085f282cb003c002800b02c9015e09a861280ab014402b889080a30154028884480ab20f402a889e9597212c124884c93bb258c4bd894904923be2422c85100af277402b8844958f08ec2fa477593ba1dd255dc1ab048200bc0f14aad810a0d1491485f49207177c481423984720852555c0550a452aa60d588b0954f0ab453c4aa58e621aba550c64b0be617c411a84510e052a7e2ee845519fe18e215ec2bd0aa6335254ec4170016177404f84610c7102e620b800b041e02e404f4a9b8c9606ac2f985f10752078a47cc00b035608d40f188f904252a6611a8214952f3ab41068eb693ab118400289d495270014230845d00752a46005809b08aa028a2abc5570aa6227a547c5dd089e114c3074a8d8bbe143c350800f026e0e040028509245606ac7f88fd120363ffc79d8205091609644a14a83840a19da540c2791fcd29fe80d82791fd529ee0058215042e08dc04e415182a217da53cc5f708ba17ca53bcee5041a3bf253ac2791fc129ce13c8fbc8cff24dc33f893294e3260433f897c94df00bc2fa4a6d94da096412d8f9a94db32fc7ae4a6b929e19fc4a54a69920219fc47e4a678cfe1a0c4b449d193a21a144b248638702142c4314a658bce3f0a46ac9bd1362119c4e24447888e4052465c3810a1a218e01a88ca8f5b103c20882168abb15742ac889e8f2313ac21e87ad0f21187e22a803a83cf218c056c0ad0c42187c4e5411b882e0d5a08bc1e70236045c46a4a638e1a1c2c4e44a618016177421a8d2d043501c60d5807102dd297e1898280809b0c540264a5d864a028a376c58f1aba1bb2446c58f1119296e2b3859106ad296600680a3013a08dc253437786ee099a52bc5e71fe92956287865b01f6165c1ab47d18d0a1f441724a5382e613ec94b80fe94a32884527c53d06ad29361f4834d0a0a489a525c691181129260ea8380948f195424147178a5a1c5c5db4a45966e0b1406e403f951635041d381f916c20774038924b007d1e6e022801b03561e6c0094a43808202bc5e845ab83ba0e9c2d54a0987222822520c5e71cd528fe04e8b2b013d28ee1af865506811fb6004800110bd1bce867825d213d17162e28f411ffa122c80c45c589123cfc2498ff88ac33f3c7e1825d1e65122624684891e710f662ac83d885cb1a1437942e185c22d2c16e8b9c85c30b941708b40877b16f42e283bc87b3110c1ec40d78cce035c3f6455f8abe15842ad855d15a515862af8acf0ac62f7a2afc5590abe158456d43d986c60f6251cc25904be3fba336c2f50cd923be48e830d11dd034606880d3128528de3d98f36911b110c2ac888c82af0834756410382ae040c8874a359efe3e0c2448f788de70c2c37947d18fa212da035c7070b0e1a149204027804e01aa336c2ab0cda09a2313c6450b22189a2b7c4ff0add13762df85cd09b90f861f083569467164c2cb80a294631ac495b85f70486078a33dc6df0ce6343c33d4a2f894235522dac40d0b69) (ReplayFast.packedGroup 6 0x1d4e12f8361058e30bc1378035103e25dc1f08c3f0bae22a458284130ea522a661782c7103e097c1b08035187e175c13789771152310400287b91887179c4344c3f84de097c1b0897707c222a451cc035073122a612f8361058e30bc13785df001e1664241881f12ee0f8421384250ea729dc10b892e86c300d42c98548858f00d48928361096a15243a9425f84be0b1c28e8a3886c31474137904f06c222a44bb4a398bce31023a9c5df224a1a8c7f44361985e413c16290e2858f0b1c62085e704bd0b1e01a8549096a097c0d5836084bf097c617826f006a412c88e90df037614742a484b52235097e12f82c6859f00d4002922b244e13fc3a941d1916630bc0e882c518b20b3a459c1ab025642221b7c1ab04da24ec79b8a391f850b1e617826f006a003c0d58dd91bfa38440dd82c50a3a15242c88d0511660dba12fcc2f04de310c6298c5104be207c1638976903f14a42979050858f310c6298c5104be30bc13782c70376439461f84b3198e0f4440f83e0987f35b41f042c784be30bc82882c7096635b482642c7998e0f4440f904c84bf30bc2ef800f000a06ac0408a2f090630fc1368c5b04be251c4a086c90762253c49f859b059a0b1a12fcc3f185e09bc12f90e70376053a62dcc2f04de25dc49d852f18b3097c8294c51985e09bc00781ab209e438c1628977115228bc7be826d18a244c2629c035001e14742a48591096a34146274c5184be24ea627c1ab04da09bc1f08c4d88e624ea623c5e520a5310e01a81ab188214742a484b521353106617826f035640ac84481bb213930fe617826f1e9206ec7b54c3d8bbe003c09b84bf1877038c07a4c3994560b62617cc2f224644b40028a08985f06ac2f390a68d2f167c34b4c2b87a212141db8c29a3e2495a613ccc31aa63096259840317ad293e0c18356942b133c065838a8b93044c08682a3149d0e361c6840d06fd0dee1bd85c8930719544c1853b090101160228a1498470c643804c21819a353c2e44c1d89422f4c2eb837098370b0c1264c19873e0dc25d6c5fd1a4510462088bac982f08347754c0f88c2027a527c0cb23a5229e00e804505b116ee2dd85bd095514d629a8671114d0e3e2ff83cb079a103c3c3438b871603ea1b5c0cd1816115c1b5838f149e11f22b6c0cb07110b1e2b682c69817159c2b6847c980b006492c4bff811a4a3a1f0c3e121c2323481f43e197fe0f84162912c97ff413416090708b6b052c522447b8942194c23d44b1890611f432984b087cb023c01c43e185860afc880437b8bb21202152c2a5098e12ec1f0840d06f6286c1b842a59ac6131c25d83e114361e1c453405f854a007402f43c980921e1c1ab83c907ca2d7406685b497fb0cec0f143fb86ae12741fd4bf9871a0dc42278d6297ef49dc8774acf89a62b3a5f9d2270c8a48aa505c391034916d651f80c724fa0cf493243e187ce0f82238c5fd00961a1c1e543c78bfa0fb41f18a5b0f2d0d362fe85b107d216d43b287e3078e00041bd834c8743012450542cd87e60e8423842379806011c5cf809d046e0b325f8c4c306ad2fb61d0837497d717ec2e087cb0c921e3410088b089bb1b4c26e4399a34a0e641c046978d2e30225f2c5e71ce12f7e37f82130c791e1e29d8786979f0fb41f1835696ff2dfc434cbcf058a21a25e7d20720791bce12f86f2837f06fc168469586fe493426a87528837106c3e5846b0c922f3c34a88b487330e641ab4695883611ac1ae8711172a002c34a8340979f17fc54f8b94949b0e44592474f815e1d3a515c04907d229343f1922717fe28ac2554aa589ee2a925e5c29d02012efe360874d0a0203da447c5e71f1d05b6915816d06e908ee11d888e834f01240d385ad0846159c5cf80a3031a151a516ca2d0a0a0d5a5dbc59901392ed600a805e97671674074819296b7140c52d489d862a22725abc50111cb116c52d406b89d601aa471c8e511c6004a503c58d02f51cae02380a2868f1f2c1a385c18bf62d5a02fc35d00bd0cc603d807d03de0cc21e2c6d5027a051c2b5872a854b000c00483eb1022281c152816b103e323c1c6841d08322d6c1ab42a58b820f141524bad88420d5a58fc38f09760e02501cb890322168492648a9915244dc297912e915314ac29691328f0f14d41ab41a98d622ea4350831f035119362d080e28afb19342f9454d8a0a1e1a27aca03115239dc1618e7c80c301842724233846608dc58f43c38a9a358a182c4f507850b6e16d83048667067c19944e989d215f2130c0cb04c101ce16d8072946b12bc51a46ed86221bb23e8c5870fa1246e1c7891a874b03241d244df8b7e137a550c5fb1a691976242865c95372a8454d48bb819622ea0cec5a30339233e18888ce8f370d743cd43bd877a265a013c457004d2ea63288d3a8b4f0c742d347ef863a1fba414c5071051232606488c8973b164c7524b2588520dfa4e1c6551385265e2b389968eab14143aa47798d42166c34f4723819203d2298c3fd040614c4684403388be00cc3bc45318e46007c9138531253527f60018a08911b000c00480a3013a22344fe927c89bb1a9434f8b2509ba16745cbc50106ad22360048a0d2501222612c8edc90f30c8418d80f290c3001401c8b450c5a17c2333c66710c221dc43e921d1112223443c4b93851e0a744b241f383e61e5206ec2bf01ba)) (q (ReplayFast.packedGroup 6 0x18f42b2881f118223941618ec091cb41242e5811d125d230602282bf11670b04767481f808a207c15f82c121011e8e2ee8217130a48ec3d186348acb09bc4b885dd0c7a07dc7658f1d1e5e06ec77744b582ae09bc01a8565157e22cc4bb8549096a3aca3e8c7d112a122ce4598ef51d8214bc77548b384de144c75e8ea903763ad244ad2431131220601a89e490c740841608fdc903f011482282c3222906e629381b88e3b177c0078ac11712120a2b2c1570ac91c46137867f952e24822b2c51d04de07444bb85650cfe14bc296900e8cff3c842958f288acb09bc28e89771f7e3edc2948fb48a770dbc440904886df276c46041d1808a07441b782c31fc50dbe7d781d1808a0afc1608fbe82af0dbc00585dd03a22b9c00783cf006a151c2cb80f502ad13d631e838e82af002c2ee8ae7249a0f3c01a85470b2a177c0ab8217130a48ec31a87a30bd21a941ddc9d11d75055e13785dd0c7a3c4c0ab83e112410dbe00585dd03a22b9c1e780350a8e49342ca836f0c6a085c1c7c1e71e250dbe00585dd079e00d40e8854706de2b9c007859701ea49342ca85df0bd61a7414289d1001e03d4805436f800a00f400585dd03a22b9c00783cf006a151c2cb80f51b19097e0f38d9c83a3177400583cf079614ec5e7854f06fe177400583cf0a7630f41f080818a9e0dfc005826f001e00140968c4f0b9a011413785df001e126c23f898312e61404142867312a222dc3d9805381a62262022c26f006a177c007800b0bba097c388808104120eec0228a7700a60f2c31c863d08b216541ab85470aca30f423f849b06dd014e040804514ee1c4412f80350016164c5ce8547071e30f4757404581020824388825f006a177c007867b0a8e19fc208813703560eec38880350102082433d854704be19fc208800f0bbe11fc24d826d0f422e7413780050016207c1f2808f008a05a4029896f025a213449d871d1131014e01a83bb0e220204104867b0a8e097c33f8411173a001402281690356003c2ef847f093609b40e884f5127e22540298848903f0eec38880350102082433d854704be19fc208800f0bbe11fc2838423190e1bec07a828513a23fc233fc3bb001e177c38880350102082433d854708fe097c2ee89a900160f2c04f845b06ae126c627467b801628ca1ddc08104121c4412f8035001617740d585910a8e11bc33d83bb0cfe028c04f819d08b6239431e8b5b097e064c19c833b19ea099c49a467f84be1c4433d83bb010200d42c8854708de082400785dd035629dc31c863d08b22d6c4c186ff06720cec133871123ee034474e467b84be1c4401a85910a8e020433d800b0bba0f2c2eb867f15911d56433820903ca0e1436ec97301aa24ea33dc25f0e2200d42c8854708de003c04086dd13060d5c25f82850976177c09b800b0bba0f2c2eb867f041209bc0d58a610ec6207c43185f71166023c1938b57148607840b482d10cf609b43aa4b5784be1c4404080350b22151c33f800b0bba0f2c2eb881f04121b741ab84bf0976298443185f70bbe003c09b846f03562c6c0f1834323ee24d60688f6b041a3e02459c005001606ac5e8803917f9218e005833d048a2f4240fc25f0e2200d42c885470102002c2ee83cb0bae19fc2f8475581a23dea36ec00b0bba0f2c1d0840f14ed19fe2c880350016177428083570cfe0e3c1d08a768cff00d42c8850106ae082400585dd07762d5c22c809f0c7229da040c25f0016177436e8081079619fc28083c68cff19fc13787110dba002c12f85dd01020f2c4be87551952296a3aac0810e221b74005825f0bba0f2c322837f006a16442a3826f0cfe248425e84bf116a0a144c089510d0244aa040c26f0cfe1c4436e80350b22151c23789730bbe003c00280811242097c5ce85d70f5a25bc4b6835706c612ec88d46dd84de19fc490871104be00d42ef800f0dba1d542c987ad0a8e04e609c83568eab002c12f85dd07961c4436e88630356426c2f383e922351b76137867f12421c4412f80350bbe003c00585dd0dba165465c8ab30c56151c1e5847f0eaa17c236ec26f0cfe25d4490871104be00d42ef800f0d3a29c436e85930f5a151c1ab854f026e2bda33fc8b30cfe49341f0467f9166207c388825f185e00d42ef800f0b262e742a3847f187e24dc36289350cfe141c335835708a62eb233fc8b3125a207c61785df0d3a19fc82a82c521d130fe388825f0b26003c2ef80350a8e11fc3d087ad06ae04dc2838af7800a17c42fb862d0de22d1401c48b3806a1c442c888b3185e177c2a3800f000a11bc0408c42903f30bc2ef8711006a16542a3800f000a207c237808110d22bdc005825f0bba0f2c3228b0586fe0f8257bc0350b2a151c2378b9d1972175c516c92512520d8c491481f8e2216542b247a1801617742288a2c8acb1c4401a85470e22003c2ef847f0aca0f82388c25f185e09bc388881f0f4122a62878af6903f177400583cf006a177c4d48b9508320e0453b821703aa24bc4908c870d921bec49b471184be002c2ee918d185e09bc01a87a113521c44567881e8f43097c1638c2f04de41341f091270ea714b44bb42c78bbe003c00585dd0f42120a12fcc2f04de177c007825f058e0d843a9886d115241340dd90e09153177c007848109fa00d450887250a72207e3b18a77042e24dc49786c91241) (ReplayFast.packedGroup 6 0x11413785df001e038c2d080f503721a940e881418282111a071c157023a32e40308035001e10bc0dd80e30702149414281d513a2127a08ec06102ae00d4007811d03220dbc1eec64d01e90dbe2cc8bf1085d06ee01a85df085e2b3c524869c8323055c1b0826f03a225dc75a8ea90a5e3af208ec15706c2018422a8451023a24fc002803904de1f9a08ec15708a20014227837508a611541b0804504de177c00785dd0c6e086c0c886a314220a140dd811d14e622cc4a841bb82ae1774229863704360d840c885df0d4609bc0e885dd0c6e24844c0897b0c3a3bba0c8c06102ae1154002845100720d84022826f032214ec76087f112ed06460ab8451000a113c1ba845308aa0d84137811d0376248410689da823b011413782bf12f60f744b7406182ae003c2ee80610b42311494781910b4e03a44f9811d13a6086c2298636823b01840ab85a1251e04741b7418f9246249408bc36516fd018608b8061031e3b02030c06102ae00d410b87ad0c5a107c4548356831f018408ec11702ae011413780351d9e0b04490820d1d96107c207856506ae0b1c4bb85030a123b244ba846712e5018608b815704de01840c7892106de0834765811d1d890dbe08b8ec0831f045c0c741bb800a0dd45bf81bb1d81063e0c78ec08377179c095406182ae085c03083e1023b109420989d280c3085c30c81570c5a32e41b0826f001e001400585dd035633bc4bb898112f6066c188806103760f442a98445023a213427287f90f6a0f7c0f9c04f116106ee137815706c225dc1048117080625bc22789d303e214ec1b68ec680c309bc0ab836112ee003c005800519de06ac030896f089e274c0f889e280c309bc0ab8cb913020c440cd82170c5a25ec1b089770aa6111408e80611099047665c8981042e186491d898508aa0fbc04b89d312da25442cc806b12e90186137821702ae18b44bd836112ee154c1e88cb913020c442c18619247600d42ef800f023a21b424085d712da19a403084f70d8625f44bf8aa1256e20a208ec26f02ae0d844bb81ab13c5045e13781f3008a0afc08e815706c206ec4e9845508a625ec2288005089e0dd44b7836f07ba186408b8899109a00d45558b8112110f76426821712422cf450183d507b90dbe0ab81bb023a274c229800f0bba311494781910b4e18dc07489f30435047602281f3057e09bc0ab80350376177c007811d026e0d5c228896d058e2e744b7840f000a0dd43d684b4823b06ec02281f3057e055c13780350bbe151c38e897706ae139c28185090a1a143c4ba8973070225f423384350c320dbc08b8899248a047433b86611e490dbe0dd804503e60afc1378c450b4e1f444c041bb808a07cc15f815704de00d400585dd0b7a16642c985a103e225d44bb8117113206ec20f83cd042e24841b7846712e612a41f5816886df2a2479141bb84de011415f81570b2625dc0f8836f037614b478d436f82ae07c41378045057e164c4bb8f210a563d9a0f9c04502ae09bc0f9888106c20dbc400897693a700d41ab842f0a0614341c04881808a200444048cb8bce2dfa440c15703e61c742b2826f006a25dc4408357083e085c49088cb0a5a172c88a48cb95124432440c1f304de140c284897512e6119c77645658b26159238ec035001617742df8547231907ce0ab826f006a177c0078005026e07c41ab8451089e0dd40f985490f5a103c20683e112da25bc25ac92106ca2cf20f9c157006a177c007813703e20d5c137800b0bba463424084b50e3a07cc08e8c89151d047649d88bd023a251a38ec04504de06ac67b9097211a14bc4bb41f3808a09bc12c8f77058625dc2978f7083e3177c0078bc8831f22cc022415782ae01140c782bf1001063e76080451166055e0ab800b0bba063c1e583cf03e20f8c2b241f184de055c4b8818f001617741e583cf03e207cc92685950c7a07dc7894565806a177c0078547026e0d5a0f9c00b0a060f1a0f8c5dd0016063c1e783cb02ae085c0f9863503e211645ad41f3801e00d42ef85950a8e04dc5e741f184de25d4007800b000a17740c783cf13a633bc0cd81ab130a275c48482170c3201142ef89810f461c1c18889510d4a03ec34282e514ea3f4441b81f104ea07ca0c7c26f02ae00d42ef800f031e15942a48881119616544ba89810e3a1e8c4a886a5112b03ec342900a8e3b159401a85490b2a220428e800f04de25c42ee89210c7a07dc59785e50bce3cac6828f068acb09bc0c7897102ae00d44bb871d0a0615942cd8357112a24844f286fb0d1e280c1d88ca912dd280e60b8f1c93cb00d4281870306ad22562cd923b116a0c8c34788f914f11596137897712e2003c0058005031e33bc2c689810aca0c4410b87a30c32254447288350eba2252472c04504f247a244ac985062209bc01a8a070232225238ec26f001e177c241871d12ed063e13781570bbe260c25a88e51406063c18e895109ba2b6a472c26f130625dc0ab84b501d21c76926802c896b177c007871d01d2120a0abc26f001e001400585dd02ae12d4472893f0af218f4460897119de07dc4c1897713b64454882852f2089276e1378ecb1e3a06ec7974983806a165c2a44579801e177410b88790af124fe0078c4501ea24d634d80f29183011446088011d81239625a8157008a003c2ee817101ea03cc440869b0f46))) (q (q (ReplayFast.packedGroup 6 0x1a1404084210b4203ec223408184de014c4ba815312a209c44c086850b0e1c1c12d80fd00c200d40ea896d09d60b8c208835706c2064421c845508a6113c4bb8921109a25ec4b78081034208c42a9928885c709bc4a88053008a00d42ef800f0a1e141c07b847f14e6409c80d85470ea509c62cf86fa84b70bf41858bdb130103f6137815312fa03f4439805312ea2544341829109da01840228035001e09c407d8099011e248442681a104b60644111825508220b8c49d419184de0d840c8897685c71424102425b8356435c106909484ab1c2c12d8255234109c6137805312ea054c4a886830522100c02281ab14e63f4453a901f204e2a8c106876b0ede24843f591ab168a188c126884d04aa09c207ec26f00a625d44a8868309da011400781ab01fa03dc5398fd114ea407c8138aa30ede17948d58d1d1011054e137805312ea0184022800f000a002c0d582e30132023c18e80e3124221345ed80e7044626040968707061e0ccc1408a0f010a0a7c01b897d14e224ec0a982551bf10cce137805312ea0014005800f05c6038c073812d09de018404c8921063a2f6c4c0830f0b0e023c42682230b4200d42ef867d190e07544b6844b01561c9c199920b0f9e1bbc25b84650a2e151c4bb42e384de014c03080350bbe003c1718407190e021413f80f50a1e1044392836110da00b44bb4407801e327c14242e384de014c4ba800f00160014677858900c2177c17e833906760c7c18d817d12422a4404d92830eba20d4171828501ea159455d848312ee101c212c50d083f143c2fb440780c200d4208872500590b8e4c0870712ea16240cd80350bbe06ac33e8c8723d218744bd85eb175223ac13486e5044224ec4128d6681c70a142ef85af063a1a74042827e80e3002c051831b14f5014e13780710b362604007800b000a167467788cf0eba20d43ad87bb0b32014c4908a7b12e2038c30d897b06362544188859112ee15ec02282790dde1b0c4bf860712de10ec1d8840681c709bc029892100e216642ce8a7b063625442cd8981001e002c0028cef062215ec05bc8e5106a1d74467407184de014c4908061006a01c41ab80e308c2117c05b86f10be9038e13780e312e2014c4908ab3130201840058a3f013a21340c5823903e725ec30d871881c700d4038835704de014c4908ab31302003c002800b08aa114c2278a67109a25ec677808112d61c9c94188ce810317740d581f280e309bc02989210a06140427f8af704de003c281805312422acc4c0807112a204742ef85010d3e13f401a8e95090202042a4407184de014c490831b0ece107c53d405380c209bc01a800f000a002c2ee820901c61a6c3b3898101462a4404d8cef0372175c2cc84e70a0613f4280812d12e625f414e841f067201c4142860b097e233c21685470eb20f3439e8cf500a603fa038c0e300c208240058767014606e420f833b067209bc002800f0a0604b4280897d053a13f44b98cef0336166434d8981061e1c1c04d8a91006a17740d584bd1686151c1e6897719ea01c42a888991212099c08c80d305c627e220fc501006a175c20f823d04fd107e28080350bae13141eeca0f0bed06e601a800b01462a442cc83568323055c2bb820d230a14bc83f4157a21208348ba411d84de00d426184c5097e14042a3897d12ee1a04837916f0a5a45a2071c26f0396254205ac5df001e0014420406184de04744608061042e19fa030c06104de230408e8191016a25440ab80350bae166407185df081e0d5c28081b9124232e4430869f02b906e613788c1032200d40ab859901c6103c1ab85010bae00140058061001e04b408e80b512a225b402281b904f23aea0dcc97d0c32177c33e869f0c5225ec11283ee816b018413780050016003c460812d02ae00d40c885d712da13e408e8b8919de1664071869b03720a143498981124219f44be830f0b1e0a741ee8619081e47a41ab883109fa485c4b986ab09e619644f780b512750f76460826f023a06e4490828502ae00d40c885d712da166407180050016177459583cd06ea25bc2a3846f167a0d8c4b94191823a07440ab80e30322107c10b811d0e21064608e80e302ae09bc2ef800f000a0f74163847f173a1e841ba819112de25b41b28eb0832306441f04413808a1f5c15f82c322210f7608e8157032200d4071871d06ae0f741ef800b0a8e10d413781d10fc6177c1f5869d0c521bdc42243ef88921dca1f5c5070d6617144b943df8bbe1ad435043dd806a151c08e804504de0a140e8897712a229cc53f82790a5a409a0c8c11d01c6055c01a85df172a0e040ea8d0d0df60a141dd411d80c2055c00783dd02ae00d41ef85d710aa0f7c0ab859900c2003c0c880f3032a0cf419d80350bae0d5c56a850102390f7e0ab859900c2003c0c880f3032a0cf419d80350bae00140d581e3007211541ab84c30a020dbe56484348323055c01a85d701c60184002819108aa114c38e803909a217d41509229067a283a0c8c1570b3200d42eb8357098613142808191047b0a842fb419182ae166401a83570a0213f42ef81ab05020ce41338677189d04760308005035600e411e40e380c2055c007811d01c616fc947819101ea48ec007887901e60a043498cd681c7047410b81570c5a00d407185d70b3206ee94c835681c7055c08e8cb900c2) (ReplayFast.packedGroup 6 0x33bc04e819b0b1a0c245a0896d092e13dc401880d23b64a0c3f2840902f60ebc28d854912ed038e137806b01021a3c4be80530c6625c4315897b087e1bdc33e8619001e0014005811d17661dcc096408184de02dc4a8806b0cfa014c30c80610bbe003c002800b0bba2604352869f0e0e020418580851242083c10882d105a6038c0468bb30132213409689710c6a47ac2f588eb15f60a3c41b822d0f29038e13789810102248405b85df00d61a7c352850112a20c2c33e80530c32018401a800f000a002c677811b0b1e02448f48971106a1d7447040b780d619f4029861904de003c002800b02020ca405b897d01c61a6c3b3898119de163c6b040b780d609bc34880b71301038e080806b00a609bc2ef86a70d3a038c65c8629124208944bd40e380d6014c2ef86a70d3a1bdc080806104de002c0a080e304fe028c150862b11d608bc4bd414184de25c403580530bbe1a9c34e86f512ea13b4080867d0c32018401a800f001605cc4b68141023a03d4506850d06ad05062ee89210c7208842f688ea823b014c030826f0c5602344bd823110990406035867d00a61864137800f000a002c08089810d361a444ba897d023a1fbc2d7812d04f6050414e819f0b5e1c2c276806b00a61bdc37a867d0c320184137803512422a741ab815312e2098c2c282d105a605cc4b6854f0a0a151c0d3897312ee119c29d84b704161e543ea41738b0a102c3e984b882a7067c385806b0cfa014c30c806104de108c314808f06c225ec4268977089a0fbc274896d0a0a25ca08ec26f00d604044c0869112fa1a6c4ba84ed00c2014c37b800f0016047413f80f502a6028c04d8629157617ca0a9c06b0cfa014c30c806104de002c319862b12e202744bd8abb087e23ac398829a823b003c005826f000a33bc035810113021a444be870b0d3625d433e80530c32011414582a3053e04b449d811d061a24840a0c6330c5625c44bd843f0ee504762c4819b02fa1d64941873d0f12095c397410180d619f4029861904de177c007800500161b9c05b869d0ece33bc2c78100816f014c030826f01022484108806b0cfa1864007800500160214349827f12ea161c05b818d19de04061888d60816f1b9c0298061006a177c007800b0bba02dc241847f0a92141c20883cb0f0e116431a40b780c2014c1c1826f006a151c4bb85ad00590206373806b0cfa014c30c806104de00d42ee8209061e2a7431e842308560d841ab89770b0247a441892170d6a09bc0298061006a10ac1ab806b0cfa177c0078005001625f434e850302e604b2035c05300c2011413780350bbe003c2ee81ab01021b544c0806b12422e3c54e863d061e0d5c211808f09ce0d8442689770342088c05b89510ece315c4ba886d0516021414f8f3112fa29c412a893a816f09bc04086d51302014c2ee806b0c7a0184211836112ee16044908035171e2a741ab84e7061e18dc30c804504f209d40e291e911d620c42f592170d5a25f2035c26f0102018404c8971011a2134220800f000a002c0358a5318ae464c096808511d625f4116817880d709bc0408061013225c404686d51302014c30c8035001e002c4a880b7147e01ac1ab8b6d12da04044ba82e52556102a080c26f01021b5408e898080d709bc04086d513020c2c030809912e2023442684410342162c02985dd0c6a1c1c30c800b08ba11644b683cb12de260c4bb8553057a01ac27c897501d221ca05bc26f01021b544c0805300c2002c2ce8597031a25d469b8685088d0206029804504de002c0408981016e18cc45a83230b36165420385251a6e050205bc26f01022604007800b000a33bc0298061006a028c04d8a91084610ac2e1836118121bfc27389770676160c05ac26f12a224841868045001e0014005817d0eb21cf413a81c511d62aec080812c8103003c005826f00a6018401a86e7010202d44a88285016e028c548842b06ae054c4ba80f50a1e29c20a9c03500a60184215835704de108c1b08977085212fc01640b7801e002c137800519de02d44a88285119e1d6439e831b0a4a0a040758085025a25f427d8bca816b003c005826f000a33bc188858f00a6186405b4081801e002c137800519de0c442c780530c323582029c06104de003c0298975010249340a981910df6260405a8071112a254205ac26f02a6064437d898100a625d405a8a710d0a021462b8950816b05c40a981910df60204137897100c201140d58193031607cc83f918521ae444c2f38fc10bca45743a39181016a0484296917c83e726040fb861b047225ea0c9c15303221bec137808112e2407c0c9832103ed06460a9808104de014c4ba8061008a177c007819112a207cc4c0868504b6165c0c6848312ee29cc813852d2035096e137805312ea02040c8895100c2054c0f989810d0a493400786e283e7002c2d186fd0646028a0a9c08100a601842ef800b02a6064435285a30df229ec051419180c201c40c680e282a719f4137808112e2014c03085df01fa2604352869d00e20c740a98bff047207cc426415384de018404080fd1302014c4ba89710b0a00d40058921013e07dc18791e910661eec205896d08be142c1ab40fd80161c045598a5c8103014c03080350bbe054c04086a51972167c5ed832515220f7c1ab408184de054c4a8805312ea018400782711302)) (q (ReplayFast.packedGroup 6 0x140c28084e7008a04542ef800f000a002c33b8ae50dca04fc068817908ca150445081a1172603fc0c8873901324a0c68a8968832700d42cc817506ae140c002803d025a077c3fa83e509fa14042738045001e002c37f82d105a6064c17482ef05da04fc068817908ca1504450855f033a068643e865d0ccd067602281151726064459d8099112d064e01a859902ea0d5c28180050dfe0f940298209008a003c933817900c2150450e842c8323003c002800b11b622f446388dd01aa1f220bcc0350bba13844d48542825b014c1048599008a00d4007800500160cec1a1808500b604b40bc817506ae140c0c7c3e50fea11e20bcc599008a00d42ef800f000a1a7c5ed8a9d08460d5c28184bd07ca150c933412d810a04b42fb41758b32173420a84e2825b021419d80530412166401a85df054e17c405a82bb06ae1a7c27384fd022f057401a8343010a177c33b86e500b60a2c4b28951127225a44ac896705aa1984362855b0f2502de36e80b71272253c4a682790d8a409a05bc24901aa256204cc30902ea1b62035c1ab046a2bdc04281e280c312ec392405380a602dc2cc8045022a00140308921124601ac43583e509f206e445c850109fa24cc494829d0ade308c49b8d150eb2485c39e879d0d5e03fc249838680d716640228115006a001428183570372114c2278455030a04ec09389310076211c164892f1126155c156863b05a61dd2030c005012200e40e1803a80a7014c20a8dc680a7045c2cc80350bba0d5c096806b135212ec03085430132014a02dc33b00b5026604c86da80d700d42cc835709fa140c28085df035601aa096c0350b320d5c2808117016e177c34f8cb912422bf45144117850a1a4c66b811702570c4c1648125868609fa08bc1170a4e0a1434980fd0d36166401a835709ce13f425e812515ee0a1433e8923126621ac423829d08961e7a092c045022a00d4007800b0122023c0638923126e22e44949267027a013c0378d150a8624945168757075e110c2ac87af07b5045e142869301fa19f434d8045022a003c00283e5007a00e493387f708aa1d94499886b126e22e43ec829d1a2a203c35640fd8b3200d428180e399a20d5a05bc2b300c2024e7f38fd905824032035cb1b15ee247433b847280c316640228035001e00142ee89a90e4a105425d8acf0a86140c142926701320f94029c15d123d011602981d100d60184022809900a600d400780b70bae03d42868092816f018402280530c160f82022c053160a014c05b83a716fe179c0298045035633dc0928476816f014c02287f1181a375a056c5dd0c6a17c435a86fe8103117c3ef406b80a6018400585dd010201ac051863901c6207c07e81e680d7014c03080350bba045c03580ad016e151c497853b13520f8205bc0ad00d6045c030867b084214ec49740ad80a60f84029812b00c200d400287251236232a035c05300c201ac0298117082602b404080350bbe207c30e820d025a05e42a380b708a207541ab8c870a0a09c446a4179822e018433d8178816f02dc02941798b3e108429d89c4825b014c01a80050bae1664096887516fd04b601a85990a8e175c096844f037504b600585dd079a14ec4c383651325045e056805300c200d42ef800f000a07c408b836110da12042eb84fd06ae06e420b844f033a207c1ba8b7f025a18744cd8365131d04b6029800506ea063a08bc053015a018401a800508220b1c2a78b9d06ea2dfc08b892306ca249208bc05300c2108c40f80350822177c007861d041a045c23f84bf03a1045e0308423058e00d420885df035611bc24d850704da05e46438271129d02b6040805300c200d400281ab126202b4096811708220b1c211854f173a207c4c4899506ea08345bf83631356126c13681791291045e02980ad025a07c404080350bbe003c002836110da12042eb84fd13120d5c227899506ea045a096c0ad010224c402980610bba0f844d4842906c2207c09689be815b02040298061001617740518639133a038c40f80fd015905e6029804503562eac67b90288213003c8c980f702122aea0a0c2f5162904065a9894e810304040a0808082a7464c2fb4081806a0204029414180a601840e88035016a04041ab84c307c104b6106853a823b2aec2fb410180c2014c00580e30146109c1f040e380c2014c0c681d0816f0e041f040b58016114c60740a58d6a2be2049c72507c102061cc83e080d710a41f0405380c209bc01a85df001e002c029806b016e020437a86f701c62a741ab80a512f618a405185af098a024c04440a584de01ac2ef80b7006a014c04086f500c2038c54e83570e8625cc273895112420c1c33e800f000a002c2ee863f0c72108c1b08977038a23ac052884d011e33bc2c1817d016a1d6404282a7242e25f4279893a814b09bc05b805300c2038c2ee863f0c72108c2ef806b006a020437a8a9d06ae1d0c1b089770e1a25cc37b867d001602940d0844d17a213a4262897481c709bc0298061010218ac4bd80e3011a213430c871881c709bc02980810c6625c407189750b0a01ac37a85df016e1bdc04489510c32018401a800f000a002c677830902fa1d6c3dd840b12da142c506835681c709bc02980810c6625c4315897b087e1c3403586f5016e254433e861900c200d4007800500161a3c4be829101c6) (q (ReplayFast.packedGroup 6 0x127c029409183560cec19e809080af014c22880350bae177c0d58057137a167c2e181d50d4202240c8833b067a464447b80918756078a02bc03500a6175c4ae86e700ae034c47b809113a205640ea4091806a014c2eb80d311ee015c2ef86e70d4a0244087415981ae168436d81c51259043e4d98045001e002c0d58145122a074c4a282eb05de244c4dd81af0d864372069c057006a014c2eb86e700d617bc4e880919366177c37386a5012225d43649026812326cc2c085df0dce1a944ae830b008a045409386db11a63f840bd892d041a1b5a035c451008a00d4007800b035605140e9813f00b60d142d081e307560d5a02bc5df006a014c2eb86e70d4a2574228859303aa0d5c4e8850d0a0a21fc4d280571146034c3d98f8480af177c37386a5008a04cc094897511a63f8415b8ff080a7056402b8091055a01ac029810f0a1e2744546415980ae01ac02985df025b0a1432d869c81b70f641b187b0812317dc32d805680d7015c035841f00a6015c2cf806b01220cec01a800506ae187c8fa40918bbe1c04048805d0111024601a850f05622a4c1ab406b8b3e015c02980350bbe0ab403585c30a1e024413f80888123167c2ef831f0d4206442f8406b80ae0ab42e6810e80af014c06d806b08aa024402b859f063204b202bc0910356056406d806b0482078c0228035001e002c02b85930b4204fc176819d0fea2b920cec0910256014c02b85a10b261b6c0058045001e04fc2ef86a500d611540ac83810bba2f0403783cd14c218dc2f5818f93a2111a02bc09100a605640358455070200d42ee835700ae10d42b989ec80af024409585df00a61a9406d8159035601ac12081e300ae0e0400283e5034205d64e8900a8123036c0ac81ab00d609040f1845500ae014c0228035001e001400585dd01ae0d5c0c7819d050a0244168817507ca051c09e83bd0ea20bec30a41a1833a0a1400281ab0a0e1ae4915826d034105d606b8241032e2f041098174833b177c50c4091831e01ac22a80d701b605640d5824103c6014c1c08045050a024443085f1064e0614324843481230a1419c818f006a01ac22a80d706ae036c0ac81ab00ae014c1c080050bd6141c35c922b04d206740488ab703432d442e2881d134a256434289b0833b035c02285dd064e18dc0c28434831f00d4035845501ae0d5c06d81ab00ae014c1c08045001e001400588f3028e0ef41ba812d06720c7c1ef81910be2141c35c82690b8a2d444ac8a81103904b62ef827f011204b437f406b81b6015c0ac8053070201142ef800f000a002c01c806b2452326419e83450a4e0b2406b818f0d4a04b43808a9d081e065c2e38146831f036c0ac8005007248a419e83450592035c2938243043a01ac37f8179036e04e20bcc0050072057457d891f12a621c44a889691096258c225829506020b5430e91e28273001401c815d1271036e0ac8053010a0a8419d805b01ae177c35086ff13a20a9c0d581e11c123d0c7f890271fa209640bc405780ae334402b85df00a6056409c82a10d420a9c0078483008a150423f81f1070200d40d5842f06ae126c06d805b0686011401a800f000a002c0c7413980ae003c02985df090601142a081f102b20e040028c99007217c422a819c80af056402980050bba02142f58139089e115401c8056833b192421641939ffe178c8114179858224ea0acc053000a00f41c08dc6827300d42ef800f03e204e2096c0350bbe1a9435a85c2822f00f46c640ff82561a9206bc045001e002c2c985a1028d014e01a859900a62c3c42a80538386014c0028599008a00d4007800b0356035c1ab8453089e115401c8b210be201fc04281e3067a0d140cb82c901fb340c0a340d7825a13f428084e70b9a03f40298005111616640228115006a177c007800b0356045c64c803910c217c4586804f0322064c3fd819705fa0ce413386770dca067447d80d102f2157c0ac80ff01ad06765b385df0cee0114007812919f601bc240819d10ce03540818929136226b443e895905c2087c340882c81ab1d541c2892901aa24720ceca35146e0e144a989551726110c3a041938b3204b42808117193217c40c88035000a014c2e68039161a013c0ef886109fa03f444585df001e06ac0ba81930672099c33b86e5033a2e6c67d848116a2171416e419d89fa14042738045022a003c005813f01a205e42af81a102b203fe5c980fe83270114007800500160b4431d82ed027e020c0bccb2309760ef20bac045001e002c09e83270325045e09684fd09ce03f42cc833b054e1bfc0f08116825b14042e680fd00a616642ef84c10d3e2bf421a40fd80a6166401a82850d2617c42298acf06dd014e022800f000a002c0d58053050a149c349812b01fa04b415081e304fe0f943fa819c825b014c583828480a7166401a800502f21b3c0bc817500a608242cc8045006a177c0078005001604b405a85eb06ae1a7c281862905760f943fa8a29033b0ce46819266825b166401a81bb02f204b400285cd08aa043c01c4179825a166401a85dd02f214041ab8453089e015c2fa4179825a328a0bac12d0b3200d40ba83570a0205e4651419382c20b420bcc0350b3205d41ab85030a0204b40298209000a0f942f8819302f20c9c0c8c6290df505e619c803506ae140c3fa81ab0632099c01a835709fa) (ReplayFast.packedGroup 6 0x9042f58135067a487c30982c9080214fc0a2408f800a002c2fa8b2d0c12181c03e80511aed01fe0298045006a003c00582fb05de04f40a285971085014e0d5866d0066011401a85df001e001400585dd0dca0ce41a282fb05de0be409e81450b2e0d5c28585010a1e141c23f922b01a2150c1e592ad0c0e038405686b50dfa08540f381b715ea3e9a019c045006a003c0298033010a023c053807f02ca02a406d83570a02035c1c088c90e4603dc3728435130a315c3488a1c81b7036c2ee845316bd036e04780a7000a01fc0548165006a182417c86e501ae0d5c22a80390e75035e0198053001e140435986bc81532a3c03f8165011e029c019808500a6011401a800f06ae1404052872280ff01fc04780a7000a00d40548599006614041ab84550072114c556407f811e029c002803501521664019850106ae115401c844f08a6002c572873b00fd02a604780a7006602140298045006a003c00585dd0e4603dc0c1812918ae02a48c68864815300cc042808f014e014c0228723001e03dc62b8691030623241c0842f0436114c54c408f806600d42eb808f03a9029e019850f00a6011401a800f000a002c2ee80d70b3203a41ab8453089e1154053807d027a2a3c30982ef02b1029e01a80330a1e035c2cc8357089e114c2ee80a705ee184a053c033010a1b1c01a850f01ae16641ab844f08a617740d58613014e2b1c10340a78bba00d4019850f01ae16641ab8453089e184c0f780e3001e011402980e9001604c40a3851308aa10e407580051116100c02780a7109e214c42b885110922b2c27880a906c6036c10481e921bd04c601a80330a1e035c2cc835708aa113c229843900a603a4002888b008a002c2ee82ed02660b243cb86db05fa0c6431b8a910436133c5938ae5009e02a44d589cb131226fc46c84f10aa21c1c2c0819b0ebd035e019850f006a04c41ab808f81ae023c1768164826304c400281b908aa00ec227837508a610e402980330a1e011408a80350bbe003c2ee81ab151e184c07182fb18d619b423f86e50476013c6a882fd0302149407d831f004a02a44db89cb13122364498885709d61c1c2c383530ebd02a612986470ff2201c3da80a9109e214c3c58850826300140dc84550076113c229800b0bba06ac03e8a8f0c260be409841b996e200ca0b2c053008a003c00581830b2604fa071c44f08a600cc2ee8a8f0cd6348a047c053008a003c0c180d701f601ae18982c8806705940198005011e00f40f0806b00a6023c1cd80330b7a173402280e302fe0dba0a9c65d0322250a071c15300a60014019808f007a06ac430806b0736011401a85df001e002c39180f3111613f426284bf141e297c19c813d0d8e19dc572806d08e606da047c15301c600cc029800f165a023c07985f7033b0a8464c415380d616f42e6803300a60114007800502a6140c2618039033a326415080f302fe15bc21a41b7928624ec48e890503ca040a0cec0330bed054e071806b0b7a17340198053008a177c007838102ca232439180f7086a18a434e815282cb01ac0198ca500a5038e01985f080d7014c0198035008a01ac0c180e280d700cc01a806b00b60592035c033006a01ac0b2c0d701c501ae019803500d61664071415b867a0d141644159866e0cf4164406b80a600d42ef800f01f6297c34e8c871536170a019c053008a00d42ef800f0bae114401985c306ae1a740c186e101ad00ce01a85d700a6011408a85df001e0014005850d0a0a153c5b688c90e4606040ce81590542283c019867d0d3a2bec15d806b137222144d681b9077a04ec094807d0aba073c455920502b6252a035c04500a600d42eb850d119205640dd89d90e46003c5b682a10302283c33e85df0d3a0aec0ce81d100d604ec1d585050a1a48a409a8165036e21f4068889083a3298c282850d008a002c2ee812702520f3438d81cf135625cc494887d1222089418082d71059073e1d581658a9e141428680350bbe48a41d18345036e19dc37281030cba03540b241bb8b7a28e20dcca63137226b44e489c110b21134274415980a6003c5b685050356056414f81af8282099a0d3c2e90591056601a85d7001e014c5b680450a1a23243918181033a177c0ac805b14be1a7415d85f2833b177c65c923b0d3a0a020acc5050bbe19dc0298045006a175c28687230302003c5b688c90be60aec34e8c5706861b9402b819102b202440398a6911ed064632e823f0cbe26b2048c5df0cee034c04881598bbe1a7433b897514e221cc36e8fa881a706ac7ba90e704b2424a048ceff03560b040d990da80e744ec8c382c1222d015e4a2893b12862474535894f129a1974180855b00e5014e01a8057050a177c02985d70256035c0ea869d063e09fc64386291079015e01a80530bae177c02b86a50d42167c0ea405780a600d42eb8091039e034c02b85bd0a1627440c885f280af00d402984510b8617742eb80d313a217a41ab80d70b42164c36d86370122015c0ac896312d2247c30e8dcd144a401a0acc0d70b42164c36d8685038a24da087c0450bbe04ec093891515e5024602980350bae043c47485ef01222744069409188a200d42cf85c301221bfa087c057006a014c2eb810f0b3e034c4e886850bde2402087c05700a6114401a85d703aa0d5c06989d10d061bfc04888fc81a7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a7c0d5867701a228dc23989388283050413382a70bed04d62ef802f01321a7c4e8813502b20596098844682b304d404c802f13a2048c2ef869f006a0d5c0ac849f0a2105664e8850d151904d604c8087008a00d40c18af106ad048e04c8087008a00d40078123026a060c4fb80f6826b0264017808702462744019924d0bbe1a7c80540ab806649340d589391f3a44ac12c90be8133021c03f802f008a00d42ef80ab05420264091869d050a060c3bb41238b3a048a055c5df050209fc078869c813300d42ef8343053e19dc372408780fe03b40178045006a177c007800b027a0bec372808706ae02ac091867701320a7c14084c504fd026601a800b001e0114076813d05f61b9405582cf0a06139c32c8033026a05640b281790132267c34089a282f3236c34088de81330bfc0228115140e203c04c416592fa1a044c04099808a04540b280991109059614886ae82b300d4005800f008a03b409e82fb0dca1964019811512ae21c44b2895112d222fc2c58b93060648fc3ac4135801e03cc2ef869f03561252055c6590066011408a85df001e0014005869d080e03ec4e880a7204e3f847f882c112fa21cc4ba895119de25c43ed858504ee203c0bd4087806a002c007804500fe03b409e82fb0dca02a401785df0b7a164429e869d0176101c07d89d1010e19dc0cc8c6509522d8c01880db018902a6022800f001604fc0a382fb059101fe017803500fe02a40558357027204d20abca9701c102ee02285df0e461a7414280ba82730114007800b0b2a0c640a34135867a0cec19c80450bbe003c00581350626051c2c8872315a504d601980450bbe003c00581ab0ef202ec2c88147113a099c0518a1f018a038453b812f84f2038e019800b014606ac49c8b010271038649b89330d02247a062c0330b6502ee2ef8779104e04c40c740ab815201fc01a83390dca00bc01980450bbe003c00585bd0156323c27e849b0e4602ec9568543028e0c4c18c874302e902ee03f80a9008a02ac27e8723006a0ce419e833b005e00cc2ef800f00162b9409e889d06260c640518743077502ae01a83390dca0cec01785df03562e32054c03506721b9419d802f008a177c0d5818906ae02a418e802f064a02ec4e88033249a02ac01a83390642287c022818906ae177c34f8181062e061403f86e5067a001428880391912126c0618aed255a150c409803315c6255c48f89550762055a05dc035008a062419c86e5067600bc2ef81ab02462e32055c035067201140c48357005e1b9419e833b0356078c2ef85f7015314145c6407f806a0ce4372802f008a01fc0c480a706ad01fe01a83390dca00bc022800f001601fc0538357015202ac09e814718ba14f414384a881570cec0549249006a0ce437280a7008a003c005831301f6132c2c884a9027e0a1c62e40a9806a0ce437285df1505029e2ef8509150501fe19e833b006a06ac0f1807f084a0d5a03fc33b0b7a044a029c0450306003c0058164805f029c01a802f0a160d5c03f80530cd600cc022800f000a002c05485970b3a062492682c9075a051491383fd18b902a607080530cd601fc01a802f0bde142c1ab81310a4217a40428033008a003c00580ab05920b441e2813d253e317453d81ff0152091a055c0a7005e038401a850b06ae04c4029866b0a4217a4019833d0f1a056405580db042e097a055c0a7006a00bc28583570bd200cc02280c5018e02a409740a7805e021407081ab0cda014c335807f006a17bc2858357026217a4022800f000a002c1ce8b8b015600dc07180bb067a04d405480d1014d02ee022800f00160b2416880bb0279038e022800f0016165c0c482c905a2051405dc0bb18b902ae042839d006a142c1ab8033008a00c406d80e30b46315c0c18189253e0b24168821713ba087477c81e70c8616cc3fc890d100e2b2c22680aa81c7036c0988085006600d42ee81ab01c6100409a88b1067a18e477c82c905021bf44ee81e70e322b2c42440e381b604c42908085008a003c005804f0cb6038c0b2c2c90502051c2c880fa81c700cc0d5878d02b2085c0f38ef902722c72017c0530d6200ba047c1e70e5100be01a808f0a1e0d5c09880530cd61484002922b00660dfc03f81ab0cda021402280e3005e00ec2fa82b9048a182430382d102b2059451e8c5d025d0596002922b00660dfc0d58ae9042e3be439480330202001491581ab02ca2cbc5168ed482cb09643df820d1d350566022800f00160562017c0350a1e0d5c0988521010a00cc022800f001606ac01785eb03be036c168878d042e3be409a804f163a04e40f3815986320f1209cc8891d4104d601a85dd0356081c5d841318066011400585dd1799038e5b8808f806600d403f8053035619b40428045001e00142ee808f18ba038435c835701c601bc03680a90b8217ac122803d05a2277c0c4807101e603ae019837f1b8d038e01980050bba06ac01c8b1701b617d448b92290c720cf410e82c905021bf4413817902710386358805281b700cc022800b01af061c04e40a98bba01bc0368612811f06ac33680530cd60344007800500660dfc01a807f010a011400586b906ae023c01e81df05a20624053c13f0b2201143918f3a811f01140198035035619b4029866b01a21ae41ab812f010a003c002922b00fe002c2ee808f2452) (ReplayFast.packedGroup 6 0x15e402d829f15a2177c33a80330bba18f400780050016015c0a9809115de23c4480862111c501ce03c802f0066011401a85df001e17740d58093030605fc07b835709fa131426186730daa09b42bc81530c7a02640938ef91d4604d403980e1016e172c8c140998356177c339826d02a60344751409380f200bc02280350bbe024c094859706ae026433a80d5013201e4049804502522e1401786d501521d9406880ba813300d403c80930b2e0d5c01785df035609b458a84a50eca1d0c36a89d10929024e03c802f008a00d42ef800f001606ac049826d0ce602641ab8505015624540a240ab986e27ea04cc0450bbe06242d18779034e0262049c079005e00d42ef800f0cea024c2de85a30b3a1de424189d1013212ac087409380f202ac190803506ae024c01985df0d3e1a848bb84ff0c5602b2055c02f0bbe19d403c8035015603141ab809301ab1d0c0a980d11e81031602285df0b4616740c3877913a20312055c079008a177c09380ab0b461de404c40ab80f20114093802f0bbe19d4019803500160d5c049869f0d421d0c56784bd0da6054c167809f00da034c7cd406d83560bdc036816e81271b5407689d100662b8c05540798066011401a85df001e002c03c813f028e1b6c17680a305920c64189869f01e6024c062835701da1c12049c0330bba18f400580a302ad01e60178033008a00d42ef8005001617740d5851300f216443b28bf302460d5c339826d02a6024c09b80d10266050426284bf0a860f2c38d80d306360f72069c1ab04da06dc06a80d2828306ac2ef802f00f21d94339826d0a26001401a81230b220d5c0a98093026e0344019800b0bba0a1429385f7097a1fdc0ce8543014600e41e5806f018504de1398033096601147ba8fab1f0649a47d285f71d4612fc3fb872a812701e43b2802f0356177c339826d02a600145f98093111e3d92049c02f00f21d9401a81230b220d5c049800f01e6177c33981ab000a2fcc13681530066011400585dd01a204cc09a8137097a150c5a883cb01a61c6c06a8ab30c56184209bc073204a3fbc05bc1ab04da09e416080d31271024e00780f30356177c339826d02a6139c0028bf30b222d9c01980450bba1a7c59f8785012602ec05b81358dba21ca05bc1ab00e602dc3d241258bce448205bc279016e21c205dc5df0d3e06ac339826d146e25944b3895112d224e432f86c51f55024e0d5826d0a260114159813301a2024c0278a370066255c4b3896912a6225c17385630b1610f44fa409383563cf47998f351cb22a5479c4079805e00cc02285df249a1c8c03c809301761a840ba85df0d420114007800b0c62165409e808906722fd205dc0450bbe003c005812b050a04f434e812517e9024e0178079008a1c8c2ef800f0016024c09582850a4e04f434e8161063e153411e82d0812701143918033249a177c007800b0d42024c09e863102e9024e2ef802f008a1c8c019924d035604cc0b080bb0b2a022419d82670cea024c62640bb8bbe1a840228723015300cc926817480f3011439180350bbe003c0d5867308fe09b405480790d4204d409b80bb13a2150c80d881d204620442448942826f011409981ab04da00cc007800b0b2a0f1445a881101462d44558856080f306ac2ef867304da003c23f8033008a00d400585dd02560a14293813d0d3a05842ca831f0a860b441e5881100f201bc04e923b036e06445588ede8153011439185df001e002c054812b050a04f434e8d01024b0c7c09240a9808a1c8c2ef86a1026a3404099833905ee02a209ac5df0d4206ac1368045001e002c09e8aeb0c622742054c0a917722742091c591114903060198045018249f439540ed8066177c00784fd16d102a60d590271fc23fc47e88e61058207d44844099850a003c022800b028e177401983cf0b3a063a043c045001e002c619407f835606ba017c08700fe0264076802f008a003c00581ab0152051417d812304ce1c041538554824700d4007807f01da011400580a9028a0bec372802f010e02641ab87010bbe19dc2828ac88153048c03f8087013200d40548542824700bc03f8087013200d41ab87010a9e2b22054c02f00fe021c04c803506ae1bfc38080a9008a177c0918343026a05fc13f856f011104d60918345001600cc2ee83cb00fe021c04c87010426181c31c412380fe021c04c8701001600cc2ee83cb005e181c31c8123006601fc04380990e0200d4372802f0bbe098c16881350cee15345644135854e17ca054c0ed0066011401a800f001602a409e82fb0dca04d42a192ad18b904d62ef800f0a9e12f409b849b0a21048e10982350af902662d185950151021e0178033008a00d42ef808701321a7c09181350b3a0b3c1ab84ff0a0605040bf857902b23c2c2ef802f01321a7c01985dd026a00d4043859d06ae140c022812309fe05040bf85790c7a0b3c0ac81ab02f2179c86b41798bbe00bc04c869f026a021c2ce8123059e00cc01a835709fe0114281814102fe15e40ac8179145a08342bb4179826a00d4043859d06ae00bc27f8aec82b300cc2ee863d01c229dc59e8279006600d44ab887112ca25a44ac8953160210f45c9870b0b160c141b1889712aa0bec30686070dca241c4b18659043e2a920a0c0330b3a177c34f8045001e06ac74a848102520504019837f0bbe)) (q (ReplayFast.packedGroup 6 0x15e01a8025001e2952012c02f0bba06ac012808500b201e42f5815b03c617bc02b87f5066e184202bc1ab004a021403c805902b6078c00285ef007200cc67e85eb00ae011401a800f001617742b986390122140405b80c306ae16742cd8ef9027e079c176806f1662099c54580e304f216cc03f86b100c62bbc0354091812200cc926802500f217ac052409180b2009404280790bd61774017863b0c2101e6012803500f20d5c35a800f004a00d403c83570a0201640428a5f01ee024203cc059004a021403c8a5f104e02460028091015501e602c8025010a00cc02280350bbe01e4056872b01320c5436d8a7b0c5602dc39180fe815b00940028091007a015c3588d9e8123016401280350a160d5c2f48091013300cc022800b0bba061c04e872b062a1b6c53d859516f9024604c802500b217a401785dd014a024416440a580b200cc2ee8319062a13d204cc0250bd200d4285835700b200cc00585dd249a13542ce85910b362a7c36d81e701463ada048c2eb0c21016602b8025010a00bc0198045006a003c002800b0122051c02c80a5015a0d5c0c481870b46167403c827f249a02ec01e85e9013102ee0128057012201640568085001e01140058147006a0d5c0c38189028a00142f781df00720b440b080c2815b003c022800b028e051401985df000a177428585010a0e00e401e8483245601b435c86b50bd61b5431a889f01a60312052c059001e01140058091028e009401a800503060d5c2858501007200f435a810880b3003c022800b0122051c0198025010a00d402c8357030606242d1859d00f209fc926815d12d2257c4a886c91c65026601985dd0c6a085c77c85b304f2255c438896712d225444748963123e067c14c822505b501660078045001602440a28025005e177c2808483013202140d580590a16141c019837f0bbe06ac33c8473000a48ac5a54099801e1404022800b028e02140524091804a021401a80b70122165c1ab809916062bc204cc045012204a40028025006a165c1ab85070a16015c01780bb015a2adc046810b00720262056c02f004a015c01a8091008a04a42cb835701760014283850b006606ac056803d0d721ad42f5826d0daa0344062c1e71f4d02b6017802500ae00d404880450252165c1ab8507035602b205dc0330bba02ec31e86b50da902ee00285070a1606ac55b808d007202b604c86b904d902662ef867901a236da048c035004a02dc01980450bba1c8c06280910b2a02b2048c035004a02dc02287230132015c1ab850b0a0e024405d86ff0341031601a8025016e0114391809901aa0d5c38080c481ab002c04c8035004a02dc0228723010a09fc007813d005e177c0d585bd0262165435286c1088e035402c867881ab01143918025010a09fc0198a7b249a002c0518ef90cde04ba04cc0450016003c09e8033005e177419c8099013a01b40548d00818b142c2838091034102660228035004a02dc3918057006600142ee80990b2a0c8c1ab850b0a0e024405d86fb0c7217ac08b40bb800a142c283922b0d660fac8128fdf05823fba04cc045006a009405b8723006649342ee8099042e02b60568634816f16445cb40ad804a17ac00285e9015700f407540a980de185204cc0330bba18f47898033004a00140f385eb0bd200f46cb407383563b5a02bc0250cb2015c039409386921f1a03cc07f00661c5402285df00f101fe022800f140101e60c18189030e09fc26e407380e601e2035c1ab04da011409382ed00d62d4203cc1ab0cb209b4017894d035619641368663128501ce01280850cb206ac0028073006600d42f185e51eb648ac285899106ae1c5423940738cb2009401781ab04da015c03989af0cca250a039c0250cb2015c04881ab04da01cc2488493091a123c37980250122021403c807f0d81024602280350bbe003c240853d172e11fa03fc02f129a1c244378025006a177c03c8357104e01fc2c885950d4901fe33e803312820214022800f001601fc2ce872d028e22f44a786db11dd01fe0198941128e15fc2ee800b079e19f40cf85df128a1a9495086f5201e101480b407980660014285837f2456450a039c659004a021402280350d1a01cc3918c570306219202bc085006a003c283805706ae12ac35f86c080e706ac32c826d004a02140198045001e002c346812b050a09fc9268691063a0c6c0a380a300ae04d477c80330bba18f40d5865904da0974080886280af011401a850706ae14f42554025805e011401a807900e60c74012812b050a09fc1a182a1053e015c0c3835700fe2b440a9407f89ce177c33a867d01222b4403f40919f063dd47d582c112fa2024439407f806a034409a8ae500fe00145ba407f9fde39341608e0680af0a142ef8b910da61a72012c07300f200bc02285df02fe015c13d80250ce601fc0a98d9f004a01cc01a804500f2060c1ab80f107561442012c07900e601140c180f100ae09ec33e803506ae139c019802f16ce06ac282809104da27ec32c8b1b004a0264354887f10f621dc443809310b902665b38033133e22ac4dc898b139e024e2c285630f210246019807300f203c4926802f0bbe19d439f80570cfa00d4022818306ae139c0d58473006625044a5893d053a10f43cf4057806a011403c818306ae01cc078817f005e00cc36a919318ae) (q (ReplayFast.packedGroup 6 0xd4007800b0bba014c02b84590796016c268854300b1016e00580330bba009422c83cb00b6118422e85cd1f9a192c0058033013a0dfc3b18f1300660dfc10b8ef9000a0dd4580805d145a09e4785405d80660dfc02e405b804a16fc01a834f004a1734022800f0016016202bc051004a016c2e6845700a60114007800b00c6051c1e3805680c706ac0ad88e70be9016e02880250b9a00cc022800f001617741e5805700b3051c02d811280af016402b8217004a014c2df8033006a150c92d84d10ec60e3a02bc051004a00cc0228b9f0e2629ec02b80b30672341a02cc05300a200942df8033008a00d4007800b0bba18d431c83230dfe1344031871308b60f2c2a1805880c700cc2ee86350c720c8c01285bf0dfe1a3c91d8a9a80bb2ce47894053801e014401285cd0715014601285cd00a2014c1a5811280a700cc07480450302039c0bf80250b7e177c10980530d4a1c0c3804053808a06040bf821300a203a407386d500d600cc9268d9d16023be413c8f1680a300cc074924d008a0604073817f004a177c02886a500a6084c035805d13a227541c7405d80660094796864f03cd014e01280bf000a077c56c4051806600942df85df0bba022438089d50c72084c15a8235152600be22b8612804b011401a800f004a018c029802f00a203ec0838a4e80a300bc0198063249a014401280350356196c03886d300ba0d5c28480a700de0814239890c80bb16f4658805c80e3018c01780250cb62744037c0630bbe00bc012865b0d421c12036c27920290176022800f001604e42ca9262805f018c01285df00ba04b4019805d00a21e8c01282a300a6018c926802f008a00d42ef800f001606ac08380e706ae169429e8ef900da0ce41898267027a2b9403c8101050e12a433c8a6c80db009402280e7054600bc2ef800f001601bc09e807113f601b203cc0510066018c92685dd00ba1e8c31e8f1280e30094073804500c6177c02e82a305021a74019803500a6041c1ab85a50a7a01c2037c0630bbe017401282a305021a74019803500a6041c1ab804501ce169429e815b05be01bc038c6b10b7501be2ef802f00db19e401985dd00ba01443d1863d00c649340398ab102023c4a02ec0250546014c0228035001e002c18f827f020e039c1ab8595028e04fc0ad8b3080a7018c01285df00a601b4158869d0d420c7c02e406d80a6018c012890302260094287850d02a1014e0318025008a00d400780530a120d5c036819880a70094029806f23ea044457f406f8bbe00bc0128053056219cc14280630676016c154807f02a62744725405380c6003c0128045006a014c286835700db060c1c54053804a00d4036833d068a0d2c0298aff06ad01b601281ab11ce2dc42fb406b806601142ee818303022f7a031c025005e011401a85df001e002c0d5850306ae16742c88147027e016c0ad82ed16621b1c031806f0cf201ac47391f509ae2efc2fb406b800a018c037806b006a00942818357007601b426b81c280df018c01a80250a060d5c2c8859d001e01140058147027e0bb402d814315ca132c5b18b2680db0144019806306fe01bc039406b806a0094281835700a216442ce800f008a002c0a385dd027e056c01780c300da02a2031c035004a140c1ab85910b3a003c022800b028e016c0898051006a0094281835700d6135403984cb00c620bc037c00f008a00d4012850306ae16740058591028e016c09f82ed0d8e00cc2ee859b0db618f4028802f0bbe19e43a68ab102a60404795406b804a003c02280350a060d5c2ce800b0b22051c02d814280c7003c0228035004a140c1ab859d001616440a3805b027e00cc2ee859b0db618f40ad8b3100a2177c0d584d7145247d41d385e9011d01460128033008a00d4007800b00a2140c1ab859d0b221cac02cc6db028d01460128045006a003c028850d06ae061c06d803107160432028c025005e00cc0228035001e002c028806b010a143c1ab857b010e061c06d81470e562aec2ca80590a4a196a02cc033008a1cac03685df0cfa1a9403880970c320b4c17980630e1201bc03c8059118a263c4b686c50dd901ae02880250066011401a85df001e002c03586a10d3a0a8c18f827f17b205fc5cf87130b2a04f404b835702c2041c060406b80660114005808d00d60614051406b811a0c6c191806a811b0144012807f00d60a8c62b840680d72744035407f808a003c00586d50dfe16540a3406b808a2e840128035151a05941ab405180d6014402b406b80b600940198045006a002c051809f030e2aec20f835680af056c0198315161229ea028c05702b6016c012802f0066011401a85df000a002c2ee806b02561a8403f863d13a20c5425382c90cea0bb417580910276061c04683cf06ae487c28487cd02a6014474b40918066015c02d80250016047404e407f8066011436a86310db61caa035c05700b600cc01280450bbe05fc5cf85250e261a7455d862b0be9015e0ad805b004a00bc0198045022a00d428783570af602640c385eb0e560c5436d8a7b0c56129c164861905a60bac02b8a5f0cfa018c384806f00f2016449e88c5131e23b4035890a80f300cc0228115134623344a088f100d6243a037c045022a234c4de8945122623dc035c19b02ee0c4414982271a49018e01989a1131a26ec02cc4eb02e5) (ReplayFast.packedGroup 6 0x325c88f411d8bca179c8a741178bca3ff2088ca8b06d23502087c5e31e3d042e13989cc8213179c70f410186b6029a07fc5e7228103c62f28f1e81db17948a74075812201d405d40eb996a3b52074c0c900f1039e0008a0881c73b5c20d8edc81c3178c85e40db8676065206ac5e70bca3c22069c019145503462f28e2e818b179c78040978bce3a1a042c5e5228901e600c801280e317a48d1861680df178c82940538ca6014a031c7ab077101761ab83950065014626684ac805701bc031803100ba01440158031018a09bc232851d010a14a41368c47058217940a78b98805700ec3288359014e00ac838903f20d641341f0807102be1c843b7406f80de018e028805d00c601e201ec3a7007900ee3e08391007501e67db837320d1018e0318097043201e204bc655012e128404486d107460e7c3028045234e15a409140c58bca411a031d033043240ba028c05d00a240b403190591f6601ce358865101a20312028c07300a20172068c65100a62d9426c862f175103165b284d9190d01462f38031205e40ec028865115bd0146815835b00a217ec81a9029041a27c46a68fac80e341c48358071209900160028c0480bf001402f40c3800a08da060c005186902fe0028a3a817b001450240bb800a1da203bc00500ed02e6002846c816f001419f4029800a00a205ac005246102ce0028bae815b001459a40ab800a16a2054c0052329029e0028340814b00145e2409f800a2a1a04cc00524b1025e00291f281230014601408f800a3002046c0050f6d0206002922080d700145a74013800a004a02ec06b00ba37943e0906e80d70174040806b00620234838904d1e9a377412c92511a821e0424287c524ad02363e083911bce37646d3825924a21e043e2921517c1022e6a08c2b151501ae040805d00d6022c03c4089894206942a583710b223a7a035c7c1011201aa045d069094235046ee40898f823784043c3910942282c6a98b9d06e102162f29084810301746ea87c1205d01fe15c91b1159101e62f2906c80d717946f1405d806201ac03984650a3a41640029063209609e4832852906b601e41a0904b20ca40f4137886917d22e8c104805c80f3418c825827920ca417c34584b3144a376a039c06b205a417482c85e520c2194c45d8fb280d7179c0354071841a2fea035c06b00df11940188f31205e37545128cfd0966100c21b406b95c2179c0354039899e00e2035d0330ca63eb4030902e806700cc1c040638bca4182030c4cf0d46032c405405d943a1a5c3e5405b87f20dc202cc0190726016201ec019007a041c0b6405987020f0c26987b8807700141ac86510d621edc51885f706760a843bc869f066a1c02018cddf00621f048334031a0b6377c01d9067000a0d6c00b8031029a004c02bc01703ba33f441f922d1076022c51e403b8076416a029c00508e9014600285e0808b11ec2a58bd3175216542ed403b8bce40c2018c03120cd00e632980cb10160f02019c06106fd00c601890310066416c01ac01f141100ce83980312062178c83a8d710c06377a018d073006212ec2f285e720ea416c4fe84a1145e0e446a9899706e100c62f2907320ea179c82d89fd1a0900be32a89a6804b00141ae8d6e801f00145da400b899e032c23e4005801600940178457000a116c01c800f0b9a1742017c057006617740058025075200c4231400b804a00d432580350c3200942df843900660114002800b0bba06ac31c8635116a19f40178917046a014c9148085195217c422f8a0d15f600ec027807d0252014402c86410a461fcc41c8bd510b101665318025087200cc441899d13922c2c4df4051932a148c428403b804a17746548aa8805f00d401280810066177401a86350c720c8c01d82b5004a00bc2fa403b804a17d422b8025006a02e401985dd0c7218d41918005001617cc04282d115722faa01ac0250066011400585dd00ae00d42fa845f08ae00ec10b809d030a0d44309403b801600cc0128057006a17d422f800f013e363201ac05700a60094378803508be016201ac0351262003c01285bf0066011408a800b0076211c04f81970e0222e40f388af126d00d6028802500160824019809f016a00d202cc02508c209042f880852451014e00780250b9a47d41588aa680a300cc10480250e062a5c007c0250c9e003c01ac5dd004a117c0d585f50be2090404281e3006302f40eb802508b6177414b400f8066003c0228713042e00d40f38031000a014401c8d9c80a300941ca83a91c5900ee012800506760cf447f9228806b00942df8701064a00d2007c031004a16fc0198045001e177431a8639116a0c8c01a817f042608d401d80f70d1e29e201dc0250b7e292c53c40358062011400789350e4500c60128033000a17740288053020a00c422b845908b600ec01a86350c720c8c47c4035804a00c41f180250062116c02880330016027410b80590b9a00d434a845900b9016601282cd00a500c60298025000a2fb4028805300ae002c01985dd0796009402c8a0d00620e5c02d821700bb01cc02e81e7166d017602880250b7e011401a800f00161bec3808c2304fa051c07d84d10a85016e0198045001e001400585dd0c6a18e44c2832305920ad40a3813d248e340202cc033004a29bc23140578c9e0092029c051004a17342df8033008a)))) (q (q (ReplayFast.packedGroup 6 0x15ac64d40398052002c0934029992e015c0148d1f007233f4201800b0bce4334847820d0d32434a01cc00b215a3d5467e84030772467c7e090f08053015c0144033801600be2f3909e805300a464b800b0bce3b6a014cc971e0a002e01c84cf00522b34017806f001600c2017c05300cd002e029803901960d6c08a8033005e007c0058095002500be029806f00c200bc043c087223900be0148039019600bc267838300de014c03080510bc645e48b99277220d00ce019805300c201bc05185e30bce431a051c06f01da42aa037c3af0146014c0338061018e01bc0518053018e00a401c84cf0706032c01783af00c2178c89e913b227214bc03290e6818f00a401c80cb005e0ebc051805300c2019c26783830bc6031c83e9083210a09e40789046818f028c2f183af00a6018401c80cb005e392c13c80a30bc600a401c83af00a6018403384cf0706002c0b88125230649dc88c40a38072133c66180a300a63832051c039099e330c0514095807200a404a925a801700e406584cf06b603d450a856d0a8a002a051c05300ce00a401c80cb005e133c1c180a320c6419482f827901e240f2051c0530072032c0178e2500a6019c0148039099e0e0c92d840316fe47343c0919f177a457c93b90f680cf00a401c80cb005e133c1ad817f008e02444648ba105460a0419e831b0626028c04d8067082a031a078c20d0e1d03ae0bf8047012223245d0810500460a0418d809a80c300e406584cf0052194c1e0847f02c24a740bf838880a704ec01c4051a2a22fdc8a640398052014c2668655195e270c1c18381190e00e402880ea807300a402984cd159a018410c803881d717bc07540618052014c26683810706270c6578655190e014435b85ef1a3600a402984cd195e19541c18051144a08644e1809908062b340158dc514ca05cc0a28fd280bb35a4855405380a601847f84053805203c40308fd500a63fa47f68ff300663f942f18fef00ba053c7d8406180520184078c383098e10a4050c7cb116a11aa030c0611fc2407c106902717f61dc43b7919f2356028402e80330325028681382c100a640547de80330a5e3ffc1268cb30bce09447308d091fa1018613c80610142017401980f1041a055c7fd40f18e1e471c80040a180c203c40298279050a09bc0198101021a3ee481082bf237a49cc2f18ba70f021df410586eb0e8e2054050852f202102865c3817d023e0284366410d84f249dc7df82c10dd22e9a080cffb24ee3eca030c279050a3f740788fe30dd2040402e803300c104067f181011f5d00ce0198028820309bc1618ba681e31d8c138924c81b7085400a816e806704dc1c88cc30066059402d4053956a00a420e89a9159a014c67e85d9098e0f22030d2251fad0176066805d005100e60a88fc8805303c401c80db0196133c0148057150a01848d28b1111ae1e1c61d800b23ba17540e040f1822e00a206dc54100962fbc0b64039807200a406d81168073040475a8f030072043a075c1c117c61adc13540878bc644c2014c02901d600a40808ed9010e03c2075c41b0271014e20691d8805300a420d8152805300a400180eb01aa00e402940eb8202051c75a405380a6044a030c0030002133c03091a51622496c2ec841902da15040ba8786805300a40a980eb00a717f4029402982a604340718eab019600a40178ed11d7e49dc770410d821a032c0bc410d82a600a401785e7021905de0fa87e882a7054c0808ed882a704040a8c5e701db3fdc01c80ec829f14bc032410d9e163b0c7738b3d24e5036e06d810c8277133c5124087810e04ea092c2c30a5e2e1a080c1010ca60ebc45d8125022f015c6c64101824a00d408083af029e05da080c153024a040432981510202194c2fd811702ef472c75840db899e0f5c06d410d86fa032c26791a524b6036c58f8c8b0b42043407a41538caa0d6c1978124810f194c0434151803e05da043c087163e054a092c1250072054475583af027600e40bcc5e71d610546092835b0283194c0534125875e05e426788bb1986176408b925b075e133c0a84117a4b62a1406584cf0c9214e460585c11542183c17c832b0015044e08985e7022d044e7e785e31f8903ae092822a81ab035407540dba4b62c4406584cf06fa2c7c0a08c3b0b92036c08941799d72179475541398272330a0bbc2af0e3e330c325816482a747b40a941758a1a30ea0b9c52f177a0b0c3d491ab102e285a072c7810ee20b040f5824d03de0cb202bc0e506b6005c02b801282730a9409c416f868a08ca0b6c26124b5059624c8a1a82c31644468415d8e161d2a0adc541184105661f3853481830d7c060410d904604320a9c0cd02a501763298143133212ec02e4139843204e20a3c4cf028e49320abc5e32039054e5288537144105460658147a34a051a0a0c4cf06fa2c7c1b58a150b4205020a7c4cf234a496c66180cb028f230c2588432828b17948124143819a14dc86841418b6e14dc338413b9986354c25084c717f210ca09ccd53098e322c5ee843308a630741574137882a358a03ed2271cae01f209ace7b00d643c2099cd8100d6386a061ca0d018504c60fa828880f3011c03c412f9f2e05547c6405d898e0172096c0bb0ae202f2061c17f018504ae1598cf28253007450440e986b203a2092c5e5024901e61ac8078824f) (ReplayFast.packedGroup 6 0xc12691c50f0212148cf80c682530b045dd412787aa331a05dcb470175049612c80b882430b0490d87810efa467c3b688150772100c1144037815e005401b411d83ea16d208bc2591835044e01090ba81db128c1b840d3a3e232ca02fc41d0f82017c4464065819603b2010c02102260084005909b2182034c8178065022e422a011c52f0045045e161800b1eba0d7c93b8c931f8e42fc3b880cb01da1d1c0548513239239ba069c02101a6044e0058ed681d3006442f40d38042002c860909b2116002c160820d17d23f1c13982791742134485f40658042002c6f7402399661d248e440218046034c01080e91eb2429c844902b213e14b40328aa3214a1dc43e280591a7a4262074c0d3004200bc0748113022e1f0476d8ed502aa003c74c848b0072394208bcee30227034c024802081d3034c01080231d7e0126688802e8043363c6f580d30042012403790c2809337ec01080e9022637c2010c0e901a6012420e8021022e42b2010c0d3083a03a46fd8023023a14b495682c3083a01240108081019e05545b28f5b1cda42cc8e491ef1785047620e8049205a045e0aa811c81d3034c074806f13d6430a074c0231bf6034c4f58f311b5200ac1618fbb198648dc25990c70b9e00ec86440d38046426c8608def1dae40bc16190b91eba422c06990a9029a122c0af8717216e003c73740d3a05e42e40698111216d02ee2c985428047008c05d83af00523d7484d90c12172422c0af848b1dae42a402380e91f8d02ee6f78023017637ac0378dfb022737a40af8b491bd902ee6f78023022602ec6fd4113a13e309c853402380463b640898ed71d5633f45428686822737ac0898ed71b1a3b540aa804b06ba004c0108a850bfa1cd2089ced7021b0d346614023821a044c011841d19fa008c20e8047022e427c84c814d023b02049568020822f008c08b80c902aa3f1208bc023008e0204141802080470d740238115213643048458b4d21520b041068fc7012237bc5f485e304e617f485e808d004504360868113a16e043e0178df0821b045408689fd1699043603c89eb1bdd01860308b9e82170d7c065810a8213041c26288c880eb0d7c08580750211042e0248012821301241af854102fe249c096837a80eb0d7c2a08d6500ea058c0ad816b097e1042079c10b0241008e0bf80f301f6041c0118bb709b5040622d89970e2503d6562848502d215d491340ed89a2291a031c2c10dd2018a075c111005501f61ac801901220ff402080af0e9e01f206cc52d239102f600180091871024e1f484a10fda056460e8b7280c349f4389405b80de024c1c883af00c20d6c6618d53141248dc2598403003a00ac5eb84371b46374c28980bd025a016a063d1ff076d02ee613806e817307d48e8409593fe306a049c5e7075e0184712806f04f20ebc0308e271bfe14a407892691b2a34bc710406f80160ebc0308df300cf019c03783af00c202540058e450126361416081f50fd247441b98804814b0b0412c91d0812b04a403340938016372a037c00b075e01847024067875e01840058108805f015c0338029213a00a403385e70f824472014c7c100ae019c014806f005e0534637402f80ce00ba037c067005200ac017806f144a33f4259840301260f542f38cc7214d024e5eb912280df0d6c05c8a411cfd00be005802f223d019e02b87c100c2024c0378067219101be0308093215600a4018809500de0d6c76c8f5f091619f413c8fc901d612cc23487c70f06486c86540938bce01840499151023a01cc7fb409580c242342f3806121dd024e0308f8b04b2454c13c92510ef628941ce87fd09661464344914d0d4e2b22037c00b1862452a030c7c100ae025402b806f001601840aa8093014a0f542f390d3058233f4201836d041a3b6c68f90cc814b002c5f2409380520d6c05c809280df015c037809580c202541ad800b02aa02e42f380a507aa02ec4f48cc681773da42458a2519fa12cc2018d44814b179c73a80a5073a14a43d340a59cb60ecc73a406f80ae002c60a806180ae025405d835b014a036416080ed018e01bc08080f500c203aa07acf0b1ca609e40bb40ed801642b47448a2503ea07ac7fc876f09b246ac8e6915681b3002c8ac8a2519fa12cc2018f0d086e400468f851309b2457c5ec9161041a0acc69340a586b60294080800b1ff102ee02b80bb018f031c5128cfd0966136407a40c78016289426c8ff88177025406380ed017601be03790b4817703b4080835b144a33f4259840317ae10dc8b08e8b1f26144c28a851f04f20964616925124f63c343bd8781090e02ec3fe8737233e052434483b501b20a741e9815d165104065128cfd096603d62018bd7200103b600590f0818f0d6c04a80a5001628941ce8cfd02ce16642e685010a0617c43fa86490865028e12c9250812b00a4049c057005501be5128061984a33f2019c04700161c4c926809d030e3a52014c7c1005200cc88e85e700ae4272028c48b00730b0c38b4033805200cc01c806100a2015c014806785e23f22030d27700ae431468f8ed880a3015c8644039805200e2019c5e7006600a408a915316fe2894259805116f6024c8a7405180523c0c7fb8d1f00e6014201cc057211900ce3e080290016452c014800b0bce015c86140298f82015c64b8039005200ca029c0410ace)) (q (ReplayFast.packedGroup 6 0x8c000801700bf3be40858fe6809b00f43cd8001004616ac88d403d807a0134883807b105500fe1af803e809b01ec01e80630132006c01e807b00be34241468203054e09ac17982e9009a020c2f18ef08107026400d803d00f6017c684828d04060a9c13582f305d23b9c026c1030082020c1e880870bc6443c7ef804d027a411a043d0f11fae2f9c09e903c80f714c404c4077a23a0534897403d813201dc01e828d00f607746cc407b9a120a34153826b05e6080c00d80c3010e38740728e28807f032c05a403d813201ec01e807b007e026203dc0770132006c5048e2880ef017c04c8077051a0774684828d054e09ac298801b00f62b5c0218d950bc6226c792817b1d9901ee684828d054e09ac17a853105d20bcc101801b008201ec04181bd07a20ffc06985e301b204f4072906d0312459a072c1550165036680c9009029a02ca069c0d32466467c5578e1e81a7371409e9059150a1ffa03bc099051a077403b40c380822dba03bc5311631017e02f8b59013100fe1af803f03f22a2c065807680bf002c04c853100bd026604c8023000244c42d585e32239026604c80290001026600080230b56058a048c099209901d62d5800080c73dd42f18f6c80bf017c70d403d807a00fa02fc5e31c5d00c600085ab0002008c0188017223600d6893814d015a3be2018c0231d0200042d58023223644b47bd912701e24492011c00100ae00042d58023006a000400b8fd9006243ec0858ee8806300d487680230002005c0a680ad1dd1008e00085ab006200d48768f6f1cf243e481f83e100464402026c48b17cd00c600085ab0062000401a8ee906ba005c0488fd88063000400b8031013200d47744031806a3ba401a8001002e011c0268103095e07740fc8b6100622f8c0fe826b0676206c10a805f002643b42f1814d221d017e47a895b038a24aa026c04d019243b40a68fda809b011c00b801303ba07e45b081db17c608040c280fd009a0c6452c8a1d01762d1c8b2813e806b000402b800116c209440fc81ef002e07745f1828923a20acc160900d20e2341c78c4031802e07745b08be304d60aac2aa40018062000470680350002383a028cdc71bba02446cb400180a200040058e00800300c400080511c02007c6e08d911c0a35ec6d58e0b06b2024402f8dd704de14743f880390a5a052c07a405180620004028800b1b02002c719800b003e0b0407287471b2e36c46e38099021637740b28e2880a300c4000803500a1017e056805f01de2b32028cd810002007c1ac8db11c6638ac6e382c101ca365c3a3809101b23772000cdff0002002c70d40019afe389c1608dc51b5e365470f8e1b06b600040488ddb0a5a068a000ce1f1c4e36541608dc50002000c0288e21041a2fa40f6827304f21dbc71280f3144613646ed8b6d0749014670f841b1976030c1c18e251e9e12cc513404b8002002c2148b250706030c26f8c48806300c470c8d7d1b5a383c0058e1301e206042fe89a91b2500c6025800b006238147058dab1af601442458dd700c606646e040639c16380c29480d324ad00c602580310bc6018c5b58da280c70b04031802500ea08345f4827916d6368203ac41b16d63672031cb6b1b3d00c6025800b006236146bb8d891b06122c0c8819d02be07bc1e885c11b0d00c603a85e3006236ec6d98db7024e14a46c584b31b4a49341c18073080636d40318db88063178c0c9813b025638f471d82c100a209e45f480311b3237241068047018638da095c48b02aa0f540ce8be71c9e379c13c8da31ba6011c0bf8a8501860e2c72484b3041a10c40958be8832738e40788e4c827701cc6e98dc901e30f540ce40758016391471a82c10bc639046e580731c8609e48e692a901e21c3c3c081ef027638fa025cdb11c6638046c08d971b8e064c4f38e29009638ac03a8ddd0bc638bc3298025014e38c493b8e2c8097360416080511bba012c2118e2d041a178c5f48e2f04f2009471841939c66371c1ea85e31c5e0674715835f0196194c0538e2d032e064c078419d891630a416540c382fe0d6c59284290185065e268819683332a140cc419ba1f63dbc88083b321f10666238868707da1a520cbc65302e2120a025c5fd0096065c1e541958bfa012c0ca83ce80c3018422d8712832f0f8c03041958a7e02820c9c2791c61064629482c103d62d543cc8770831f14a4160824d238a1e048cf8367059506260bd92330a560d9c1aa4187858a14bc5aa41839b3200bc787416382c6446a0c0c02f1c2105f68a5841b22a9003e007802e82f7338c2e94179840206fa0bbcd3315ba306a0bac7a902e70b0c0fd403d83ba00f20a8c01d02a105c632881a8827b032409e41018b9a040202dc1ad00b501d6064807480a700540294029875e00a20acc49d02b1055600581548277082409d40e39dae0084071802f1b1d05b61ad808c811714a4045416b8caa002c1af80a7022505a67e5800b1f8d059e4538d7482cb14bc8e441638bc644a2079c745235603ca0b0c7710f0209340da81ea825f04bc0a68f8882bb309c70840f38f860b0c2968b7b01e6093a0adc01d10bd055e788814d1e010476297811c827b05fc09e415387e2195a0a8c7dd07f5053e01090a0828f00848624145a33e1f1400183788277467c1a34139804242ba09bc02121b104b662583b6818f) (q (ReplayFast.packedGroup 6 0x1f474640458002053401b8043002e00240658045017a04ba022c14d01960114854825902620a2470d81571d0e07bc0a94045819602f2021c0090192032c0214037829a002406480cb006e010e82c80bd0012032401e4037829a43b400480cb017a43e4000908b002b005402b912c802b00d4295801504b2031a01acf9f011636c200ac2c3022238ca004c001002a002401a814d006d00d67fa802f1b8900560008015000628240678115001200440019003200a18940458050802b1194005802d158605a2004c0350006002405e801505b100d601a814d0083000401bc5e702d100d67fa8b6b1d6100b601a8037012600b432984a100860224322848101960102021c037005a002c06680e9145e371c25f83f314b500d62508d41000200dc1e88093005a00d432984a1009a007404f815b07ea189c137802b019605443ee80450586166c2ce8285008601b45d18b13174e04643618abd116e2e92021c52f008501360058dc7009a00dc049802d0ca6002c06584cb097e28bc5ae89970a920184774404d806e024c01686530016013406584cb097e28bc5ae89970a9201846cb404d806a0b040058fc7001636c40928d80806f00b4250837101f23044329839f009a048a016c653094211ec8cc802d006d010e0ba8d328083002c7f340379a0a033401a84a10ca6466423d83d10a26032c00580010056400c69987a902e63f9a01ac00b09423504719402d877e0302011c0011b76393c0518dfa802b17f41f48159074214cc1ab83a3004500360548b59002e02d4057809b06b600341ae8037005a00d403d800d002a010c13e8040808702bc008835b001a0d74021818b10f2027407d8107168e135c1fb8b828087003406d404182de085201ac0af06be0d6c006835d18e61c4c05d805517b100b601b80b501360d7c008835b06ba00d4020802b04de024404c80430059024604d80b5002200dc020835d005602442f3835f00220d641ae804f229604d403891588123004404d80b5006e0244020c109008102461af90d306ba430c0158071211d00de05a80af01360d7c1ad8037020a041c04880b30f1e0d7c0bf835d06b20d6c06186d50a3a3d3c4da89c712c21a148a340c386ba0d7c1ad851d0bce3cc44b08279217d02ce1af801106b6003404e80fb0b32136a01bc0af002200dc3fa80c319be03dc059809181220a02061c00d031a16e404e40b581c6179c1ac835b1e0102ce0088105054203da04dc35b06b2295c7e34055862a0154164402d805a25e204cc26f06ba0d7c28e835b0a560f844bc4095978e43b2048c00d06360c7404d407f883600ba029cf1500a61f046cf405380020352021c2bf0586442a011c3e900450106057804102fe1c4c021811b082e014c41040779a820e9c564850700fd00c6000841b006200bc6fd403180ee02440188f0c81230004047c5e701c501de20d802f1c7a374c70c8cbb00b500c6000808f00760e4401880e70f8201dc71e805b1c3101de1c68076811f0e4401887c10bca3932018c00100622c940714087800247343c081451699020e0fa8a13002d00fe8cf87c5007d01ee04d919b031a2d1c216844f170501de40c84a50b6101d620e841b19fa354c71040639afe29346c3401780c6179c00b4071815e0054020852f058a01c200bc0751dee01d400b80491c1901d600b87c11b26005c3e0801713d6005c03a815d1c3101d600b800b0f82384a031c001029e000400b841b005e37aa018c001026d005e00b85e70061017e0788f5c802f3be400b806300be02f488d405fa236017c00b912680e30cc40a4811f148a1d140f787a90259018e00b911b224e017c05b8e0e80bf44b489280578116383a01ec001005500d628e80530086150a00dc0012171005e00b801b006a446c0498a2f1a0a16442508653000200f42a4808916ba01362b486730cf21aec038403d8942194c0a1803d07461ae407686730cee1b7c3038377054e17e201ec59106ae138c0808c18806b22b4018c0012135008e24c83708037446c00d84a116ee3f9a00dc0bf000222b4089401781963f9a000c01b0f36013401180310002005c02f801b807a015c017803500c6006c2988daf01ca362a031c057005e00d46d64057806a00f41018056807b01d4011803c80af07e46d8403d9ef600d601a803d00f6006c298805700f614c400d8035007a00bc0c180e51c39015e005807701663bea01ec07b1a120944298801b006a00bc01e805700c603946c8801b01ca06240c78ecf011e3af202bc5310036002c70f80e51b3500f603d8531003600d4017803d00ae05340598d92807b002c01e407b806a01d6017800080c7389c6e28a7d012a376a01ac063006a0a340ee8e28808b01142648150806b018c5ac8034807f0b2c63d9256806b365c0318b591c66018c00d803503b601d403d803f1a1209940bc82510082020c87d90ed0a52122c0a6819b238a1ef415983e10e6606146a380de807f00fc6e340839c36063c715407b8a62018a03ace0f16b2018a021c043015e10ac06b406380c601ec03a80231d02446c89680f1224d01ee011807500f63a0489683d521c2000400b81f903de3be40c3809080f7008c88d40638046449202bd11b0052383201ed1270052384a01ac03d0f3600d4026c057000100d601e879b0046000400b8063006a0132031c03d0f36) (ReplayFast.packedGroup 6 0xb8001001200340018279000a001c3e08f0a800f00340248005800e005c0048001000609e4006805b1b4238944f58e3a8007000400b8005000e0024005800d00b6004c00a877b0ec20734106800f0252000c00c806300ea004470e40198002001c00280170012000c009800b002a1dec3b081cd041a003c094800d00b636540b381828007001c00280170012004c00580150ef61d840e6820d001e04a4006802f000601fc03a8e54801f00240068031001e392200ac001002e001c00280090026003490d824b004609640da802f1d4e46fc03a4013800a005c0008009001600343b5876f0ec246ac0e6921b041a008c018800f9e5e01d4017400b800e001400b81c9038e06c40d9877e8013179c0034001800e005c004800d00ce0002004c00900030034005802f00b23444000400b800e00342f2800b16d637240398e388003000400380510bce0094781400b800e179402980251b310026004800d0006002c003800d0bca179c0078dc48017001c0028017001a000c00e8011007e368a004c00700120ebc00685e7005e35e41b98d7e8013005c003800904b2002a007c0731c45002e00383af001a179c0178dbb184e36ba004c007000a005c00481f5075e179c4f0800d005e393401d8e2680131794003c007001a002407180210f8229346fa4009800e003c00380e70019001e000800701c62dac0064007800e051c006800701c6002c1ad8009005e2c94214805d015600cc02180b1004e01a42e0400b801a001400b80e3001600f420d841d20763eb481a8b65041a40e413c870e8017038c005841b083a33f401a8b65000a37d400d8df88017043c003c0e3075e01540068383005e10a46df8cbb09aa0282002c00d0002001c00280e3008a42340148de8800f001c002800101c6008484880a70c9217ec006838308522de43654005800a179c6ff8013000a179c01b800c800b002c0028013805e0032002c00b000a38047018c271c15002e086800c800b00148888eed001600b48728e05009a011c3e0803d002a440a005c1ad0015003600080132182001400c8001002642e40068041003e017c854401f800a004c0008def003242e429483af2116005c071800d008201347ae8113005604840a581cb01b9004e00980198032007c7144013801a00e400b804f000a0034020803903ea005c009916b014a3e5a009c001001a010401c83af00263c640258e328027005c0fa89e1007e09640094039800a43ec88080390bce43b40458e00801b018400682871c010036002806500c2007402b801700d600fc788800d1c5500fe160803f02c101ae03080111e31019603080010022038a030c00100c2038c0068dee80c3179c780800d1c35015e000801f216e3c3c00880fe8083010400f8e8c808300147498e8f0082022c6c040418002025c737401f8032000401c8def06ba38cc2f28e2f0bfa007c0418d810bce246470d40399c02006601c800101c600640624039802e00640008095000a0004006801900820d7402790b92152044c7ae8e6f218217fc2f18423091600e485e902f011a0652027c0970bce216c0928f888083000402b40198032013c0228041009a005c87c8001005642dc09882591f29013e54583e91e1d012e02680ea80833a340068e28807705b41c8803b2536180495b402d800a3dca005c7e1000b0004002800b012a0104016804b00ca134405f81710bce002c070404b86be002c01680170bce430485f82790e1e178c10690bd028242ea016c02d000a002c8a48e872152020c0359146805b0014005804f005a0184006804a80d70014005804100ca134405f8171010900b6047800b001a179c6f7400580d600b40058b33001600b403581ad00da005c239806f07c20b040028f1880df002c01680b90bca0a1c748406d80d600b400580d080d701ac016800b000205ac03b811280d7002c0008dee80c3002c780404180160184804802d1fea1194020406188ca00042f2816880a30144071405781fe42da02ac021022600a46fa40518bca014a00fc08d1c61004e00c8db0801f0d6400f80128007000c007404d800601e2025c0030265011e00180b6808b000c056400d80060032009c0030025010e0258008806b00046df401ba4ee005a008c00300d5002600180470101000e00480cb00060044000801b18e2301c60f8c5522b2045c3be876d228601bc0be8aa31825006e00080030012032c2f3909f02aa42e2008c009019602f44fe80030012032c00d80030012032c4fe91270006002406481ad005627f40088ccb13fa000c00480cb22d6005612c817707a22a2c71540118006002406589fd22c5000e0018011141200440048017006a0004017814d1bda03240a680010056032c7a78014806b0024064814d16fe0004008841b027200d481e8f4b04b202e476182831ccd00d60a68011083600dc01a8b6b1e0d00de5b58ee6806b00240a680010022106c09c80c916fe179493b8c930ede46ac12682591f2200947c74015805e053470e81d90f0236bc08b8e268023053400480cb006e005c02180450002004409790a92292450408e8e1b1d0e01c40ab4011808a053401b8043002e002400880351f2900460008015216e14ac0008113057e004404380c7217e02ac2394015802a096409881831c52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36351 : (runProg 6 (evenMask 217) (s36351,get4 s36351 0) p36351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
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
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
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
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h19 h50 h74 h83 h85 h89 h115 h116 h118 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u19 := posOk (f:=f) (i:=19) ((cell (p:=z) (x:=18) (s:=0) (by decide) (by decide)).mpr h19)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u19 (R u3 (R u1 Z91 1) 3) 19)
  have u7 := (R u19 (R u3 (R u1 Z100 1) 3) 19)
  have u11 := (R u19 (R u3 (R u1 Z102 1) 3) 19)
  have u35 := (R u19 (R u3 (R u1 Z104 1) 3) 19)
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
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s36351 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3856,(R (R Z7361 u11 11) u125 125),(R u65 Z20 65)⟩,⟨(R u118 Z1139 118),Z4774,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1972,Z5872,Z1972,Z1972⟩,⟨(R u118 Z2763 118),(R (R (R Z6820 u4 4) u35 35) u85 85),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z297,Z4102,(R Z7485 u125 125),Z297⟩,⟨(R (R Z1408 u83 83) u89 89),Z5003,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2134,(R (R Z6260 u11 11) u35 35),Z2134,Z2134⟩,⟨Z3006,(R (R Z6983 u35 35) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4310,(R (R (R Z7659 u35 35) u85 85) u125 125),(R (R Z590 u4 4) u11 11)⟩,⟨(R u32 Z1574 32),Z5217,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),(R Z6468 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3261 u125 125),(R (R Z7128 u7 7) u35 35),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z762,Z4550,Z7849,Z762⟩,⟨(R (R Z1815 u67 67) u115 115),Z5576,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2404 48),(R (R Z6722 u4 4) u35 35),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3560,(R (R Z7244 u74 74) u89 89),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3875,(R (R Z7394 u11 11) u125 125),(R Z87 u74 74)⟩,⟨(R u32 Z1206 32),Z4875,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2018,Z6044,Z2018,Z2018⟩,⟨Z2807,(R Z6844 u4 4),Z2807,Z2807⟩⟩,⟨⟨(R Z351 u67 67),Z4162,(R Z7518 u89 89),(R Z351 u67 67)⟩,⟨(R u96 Z1444 96),Z5067,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2170,Z6309,Z2170,Z2170⟩,⟨(R Z3049 u115 115),(R (R Z7049 u7 7) u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4378,(R Z7694 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1606 96),Z5266,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2307,(R (R Z6529 u89 89) u125 125),Z2307,Z2307⟩,⟨Z3339,(R (R Z7151 u7 7) u125 125),Z3339,Z3339⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4642,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨(R u112 Z2436 112),(R (R Z6746 u4 4) u7 7),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3658,(R Z7265 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3984,(R Z7426 u85 85),(R u65 Z221 65)⟩,⟨(R u96 Z1244 96),Z4917,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),(R Z6113 u7 7),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z6866 u4 4),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z401,Z4210,(R (R Z7538 u35 35) u125 125),Z401⟩,⟨Z1484,Z5139,Z1484,Z1484⟩,⟨Z2223,(R Z6347 u125 125),Z2223,Z2223⟩,⟨Z3101,(R (R Z7070 u7 7) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z667,Z4438,(R Z7733 u35 35),Z667⟩,⟨(R u96 Z1647 96),Z5436,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,(R Z6592 u35 35),Z2339,Z2339⟩,⟨Z3439,(R (R Z7185 u11 11) u74 74),Z3439,Z3439⟩⟩,⟨⟨(R Z933 u114 114),Z4698,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1906,Z5720,Z1906,Z1906⟩,⟨(R u112 Z2475 112),(R (R (R Z6767 u4 4) u11 11) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3701,(R (R Z7308 u11 11) u85 85),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z281,Z4054,Z7450,Z281⟩,⟨Z1330,Z4941,Z1330,Z1330⟩,⟨(R u112 Z2076 112),(R Z6201 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,(R Z6930 u11 11),Z2962,Z2962⟩⟩,⟨⟨Z539,Z4254,(R (R (R Z7634 u35 35) u85 85) u89 89),Z539⟩,⟨(R u32 Z1532 32),Z5184,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2239,Z6389,Z2239,Z2239⟩,⟨Z3203,(R Z7093 u7 7),Z3203,Z3203⟩⟩,⟨⟨Z705,Z4496,(R Z7768 u125 125),Z705⟩,⟨Z1712,Z5526,Z1712,Z1712⟩,⟨(R u48 Z2363 48),Z6690,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3500,(R Z7208 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R u116 Z1035 116),Z4738,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1951,Z5810,Z1951,Z1951⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z6786 u4 4),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3760,(R (R Z7341 u11 11) u85 85),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7367 u11 11) u35 35),(R u65 Z28 65)⟩,⟨Z1148,Z4778,Z1148,Z1148⟩,⟨(R Z2001 u7 7),(R (R Z5996 u4 4) u35 35),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u118 Z2775 118),(R (R Z6827 u4 4) u85 85),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z329,Z4118,(R (R Z7501 u85 85) u89 89),Z329⟩,⟨(R (R Z1412 u83 83) u89 89),Z5053,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2144,(R Z6280 u11 11),Z2144,Z2144⟩,⟨(R (R Z3023 u51 51) u57 57),Z6994,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z601,Z4326,(R Z7665 u85 85),Z601⟩,⟨(R u32 Z1578 32),Z5225,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),(R Z6488 u85 85),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7134 u7 7),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z766,Z4574,Z766,Z766⟩,⟨(R (R (R Z1843 u4 4) u35 35) u52 52),Z5580,(R (R (R Z1843 u4 4) u35 35) u52 52),(R (R (R Z1843 u4 4) u35 35) u52 52)⟩,⟨(R u48 Z2408 48),(R (R Z6730 u4 4) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3614,(R (R Z7248 u35 35) u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z181,Z3879,(R Z7399 u85 85),Z181⟩,⟨(R u32 Z1215 32),Z4900,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2022,(R Z6065 u35 35),Z2022,Z2022⟩,⟨Z2821,(R (R Z6848 u4 4) u35 35),Z2821,Z2821⟩⟩,⟨⟨(R Z377 u7 7),Z4174,(R Z7522 u35 35),(R Z377 u7 7)⟩,⟨(R u96 Z1451 96),Z5071,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2184 u74 74),Z6318,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3073 u52 52),(R (R Z7053 u7 7) u11 11),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z648,Z4394,(R (R Z7702 u35 35) u89 89),Z648⟩,⟨(R u32 Z1629 32),Z5304,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2312,Z6540,Z2312,Z2312⟩,⟨Z3393,(R (R Z7157 u7 7) u125 125),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4656,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u116 Z1863 116),Z5671,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u48 Z2457 48),(R (R Z6750 u4 4) u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3666,(R Z7290 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3998,(R (R Z7433 u85 85) u125 125),(R u65 Z233 65)⟩,⟨Z1255,Z4923,Z1255,Z1255⟩,⟨(R u48 Z2047 48),(R Z6130 u7 7),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z6880 u4 4) u125 125),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R u65 Z443 65),Z4218,Z7544,(R u65 Z443 65)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5145,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2227,(R Z6357 u89 89),Z2227,Z2227⟩,⟨Z3121,(R Z7075 u7 7),Z3121,Z3121⟩⟩,⟨⟨Z671,Z4454,(R (R Z7740 u35 35) u125 125),Z671⟩,⟨(R u96 Z1651 96),Z5463,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2345 u125 125),Z6617,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3449,(R (R Z7191 u74 74) u89 89),Z3449,Z3449⟩⟩,⟨⟨(R u19 (R u3 Z944 3) 19),Z4710,(R u19 (R u3 Z944 3) 19),(R u19 (R u3 Z944 3) 19)⟩,⟨Z1919,Z5728,Z1919,Z1919⟩,⟨(R u112 Z2479 112),(R (R Z6771 u4 4) u11 11),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3708,(R Z7312 u11 11),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z285,Z4064,(R Z7454 u35 35),Z285⟩,⟨(R Z1355 u89 89),Z4958,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6223 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2979,(R Z6945 u125 125),Z2979,Z2979⟩⟩,⟨⟨Z545,Z4266,(R (R Z7641 u85 85) u89 89),Z545⟩,⟨(R u96 Z1546 96),Z5191,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2243 48),(R Z6397 u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3222,(R (R (R Z7109 u7 7) u35 35) u85 85),Z3222,Z3222⟩⟩,⟨⟨(R Z719 u74 74),Z4510,(R Z7780 u35 35),(R Z719 u74 74)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5535,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2377 112),(R Z6700 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3515,(R (R Z7214 u74 74) u125 125),Z3515,Z3515⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4746,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1956 118),Z5834,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u116 Z2671 116),(R (R Z6794 u4 4) u85 85),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3764,(R (R Z7345 u11 11) u89 89),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7373 u11 11),(R u65 Z32 65)⟩,⟨Z1194,Z4827,Z1194,Z1194⟩,⟨Z2007,(R Z6020 u4 4),Z2007,Z2007⟩,⟨(R u118 (R Z2782 u114 114) 118),(R (R Z6831 u4 4) u89 89),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z336,Z4130,(R Z7508 u85 85),Z336⟩,⟨(R u32 Z1420 32),Z5058,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2155,Z6293,Z2155,Z2155⟩,⟨Z3032,(R Z7006 u35 35),Z3032,Z3032⟩⟩,⟨⟨Z616,Z4342,(R (R Z7672 u85 85) u125 125),Z616⟩,⟨(R u32 Z1582 32),Z5242,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2292,(R Z6496 u89 89),Z2292,Z2292⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7138 u7 7) u35 35),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z772,Z4594,Z772,Z772⟩,⟨(R u116 Z1847 116),Z5585,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2428 112),(R (R (R Z6736 u4 4) u7 7) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3618,(R Z7255 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z185,Z3883,Z7403,Z185⟩,⟨(R u32 Z1221 32),Z4905,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2026,Z6088,Z2026,Z2026⟩,⟨Z2828,(R (R Z6854 u4 4) u35 35),Z2828,Z2828⟩⟩,⟨⟨Z382,Z4190,Z7528,Z382⟩,⟨(R u96 Z1458 96),Z5100,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2188 u74 74),Z6334,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u116 Z3080 116),(R (R Z7058 u7 7) u11 11),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z653,Z4406,(R Z7709 u89 89),Z653⟩,⟨(R u32 Z1637 32),Z5312,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2316,Z6557,Z2316,Z2316⟩,⟨Z3399,(R (R Z7171 u7 7) u125 125),Z3399,Z3399⟩⟩,⟨⟨(R u50 Z896 50),Z4670,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1873,Z5689,Z1873,Z1873⟩,⟨(R u48 Z2464 48),(R (R (R Z6755 u4 4) u35 35) u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3674,(R (R Z7296 u11 11) u89 89),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z261,Z4014,(R Z7437 u89 89),Z261⟩,⟨Z1307,Z4928,Z1307,Z1307⟩,⟨(R u112 Z2061 112),(R Z6156 u7 7),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),(R Z6887 u7 7),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z4228,Z7550,Z471⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5160,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2231,Z6364,Z2231,Z2231⟩,⟨Z3158,(R (R Z7083 u7 7) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z679,Z4470,Z7746,Z679⟩,⟨(R u96 Z1655 96),Z5505,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),(R Z6626 u125 125),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3455,(R Z7195 u74 74),Z3455,Z3455⟩⟩,⟨⟨(R u19 Z990 19),Z4726,(R u19 Z990 19),(R u19 Z990 19)⟩,⟨Z1924,Z5744,Z1924,Z1924⟩,⟨(R u112 Z2483 112),(R (R Z6777 u4 4) u11 11),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3719,(R Z7318 u11 11),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z289,Z4074,(R (R Z7460 u35 35) u125 125),Z289⟩,⟨(R Z1359 u74 74),Z4965,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2112,(R Z6234 u11 11),Z2112,Z2112⟩,⟨Z2991,Z6952,Z2991,Z2991⟩⟩,⟨⟨Z557,Z4282,(R Z7645 u85 85),Z557⟩,⟨(R u96 Z1556 96),Z5203,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2253 48),(R (R Z6450 u85 85) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3235,(R (R Z7115 u7 7) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z724,Z4522,Z7800,Z724⟩,⟨(R Z1759 u114 114),Z5540,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2387 112),(R Z6708 u125 125),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3524,(R (R Z7230 u74 74) u85 85),Z3524,Z3524⟩⟩,⟨⟨Z1096,Z4757,Z1096,Z1096⟩,⟨(R u118 Z1960 118),Z5859,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6798 u4 4),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3827,(R (R Z7351 u11 11) u89 89),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3871,(R Z7380 u11 11),(R u65 Z65 65)⟩,⟨(R Z1198 u85 85),Z4854,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2014,(R Z6029 u7 7),Z2014,Z2014⟩,⟨Z2787,(R (R (R Z6838 u4 4) u89 89) u125 125),Z2787,Z2787⟩⟩,⟨⟨Z346,Z4146,(R Z7512 u89 89),Z346⟩,⟨(R u32 Z1430 32),Z5063,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2164,(R Z6304 u85 85),Z2164,Z2164⟩,⟨Z3041,(R (R Z7039 u7 7) u74 74),Z3041,Z3041⟩⟩,⟨⟨Z622,Z4358,(R (R Z7686 u85 85) u125 125),Z622⟩,⟨(R u96 Z1602 96),Z5261,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2303,(R Z6521 u89 89),Z2303,Z2303⟩,⟨Z3331,(R (R (R Z7144 u7 7) u35 35) u125 125),Z3331,Z3331⟩⟩,⟨⟨Z777,Z4614,Z777,Z777⟩,⟨(R u116 Z1852 116),Z5603,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2432 112),(R (R Z6740 u4 4) u7 7),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3639,(R (R Z7261 u35 35) u74 74),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3974,Z7409,(R Z189 u67 67)⟩,⟨(R u96 Z1236 96),Z4912,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,(R (R Z6106 u7 7) u11 11),Z2030,Z2030⟩,⟨(R Z2836 u115 115),(R Z6860 u4 4),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z389,Z4198,(R Z7532 u35 35),Z389⟩,⟨Z1478,Z5122,Z1478,Z1478⟩,⟨(R (R Z2214 u11 11) u35 35),Z6342,(R (R Z2214 u11 11) u35 35),(R (R Z2214 u11 11) u35 35)⟩,⟨(R u116 Z3092 116),(R (R Z7065 u7 7) u11 11),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z659,Z4422,(R Z7727 u89 89),Z659⟩,⟨(R u96 Z1643 96),Z5411,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,(R Z6565 u125 125),Z2330,Z2330⟩,⟨Z3432,(R (R Z7178 u11 11) u74 74),Z3432,Z3432⟩⟩,⟨⟨Z921,Z4682,Z921,Z921⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5704,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2471 48),(R (R Z6762 u4 4) u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3683,(R Z7303 u11 11),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4038,(R Z7444 u35 35),(R (R Z268 u2 2) u5 5)⟩,⟨Z1315,Z4933,Z1315,Z1315⟩,⟨(R u112 Z2070 112),(R Z6177 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,(R (R Z6901 u11 11) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4238,(R Z7563 u125 125),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5173,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2235,Z6372,Z2235,Z2235⟩,⟨(R Z3182 u54 54),(R Z7087 u7 7),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z693,Z4486,(R Z7753 u125 125),Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5517,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2359 48),Z6642,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3463,(R (R Z7204 u74 74) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z1029,Z4734,Z1029,Z1029⟩,⟨(R Z1945 u54 54),Z5752,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2515 113),(R (R Z6782 u4 4) u89 89),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3739,(R (R (R Z7334 u11 11) u35 35) u85 85),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z293,Z4086,Z7471,Z293⟩,⟨(R u19 Z1375 19),Z4972,(R u19 Z1375 19),(R u19 Z1375 19)⟩,⟨Z2125,(R (R Z6248 u11 11) u85 85),Z2125,Z2125⟩,⟨(R Z2997 u114 114),(R (R Z6973 u35 35) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4294,(R (R Z7652 u35 35) u85 85),(R Z563 u67 67)⟩,⟨(R u96 Z1560 96),Z5212,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2260 48),(R (R Z6457 u35 35) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3256,(R (R (R Z7119 u7 7) u35 35) u89 89),Z3256,Z3256⟩⟩,⟨⟨(R Z747 u11 11),Z4536,Z7815,(R Z747 u11 11)⟩,⟨(R Z1763 u114 114),Z5564,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2399,(R (R Z6715 u4 4) u11 11),Z2399,Z2399⟩,⟨Z3553,(R (R Z7238 u74 74) u89 89),Z3553,Z3553⟩⟩,⟨⟨(R Z1119 u54 54),Z4769,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1967 118),Z5867,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6804 u4 4),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3831,(R Z7355 u11 11),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R (R Z7362 u11 11) u35 35),(R u65 Z21 65)⟩,⟨(R u118 Z1140 118),Z4775,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1977,(R Z5956 u4 4),Z1977,Z1977⟩,⟨(R u118 Z2764 118),(R (R Z6821 u4 4) u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z298,Z4106,Z7486,Z298⟩,⟨(R Z1409 u89 89),Z5005,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2135,(R Z6261 u11 11),Z2135,Z2135⟩,⟨Z3009,(R Z6989 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R Z591 u4 4),Z4314,(R Z7660 u85 85),(R Z591 u4 4)⟩,⟨(R u32 Z1575 32),Z5220,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),(R Z6480 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3262,(R Z7129 u7 7),Z3262,Z3262⟩⟩,⟨⟨Z763,Z4554,(R Z7850 u125 125),Z763⟩,⟨(R (R Z1817 u67 67) u115 115),Z5577,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),(R Z6723 u4 4),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3561,(R (R Z7245 u74 74) u89 89),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z178,Z3876,(R Z7395 u11 11),Z178⟩,⟨(R u32 Z1209 32),Z4884,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2019,(R Z6053 u85 85),Z2019,Z2019⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6845 u4 4),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z4166,(R Z7519 u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1445 96),Z5068,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2176,Z6310,Z2176,Z2176⟩,⟨(R Z3050 u115 115),(R (R Z7050 u7 7) u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z645,Z4382,(R (R Z7696 u89 89) u125 125),Z645⟩,⟨(R u96 Z1607 96),Z5267,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2308,(R (R Z6530 u89 89) u125 125),Z2308,Z2308⟩,⟨Z3341,(R Z7154 u7 7),Z3341,Z3341⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4646,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1858 116),Z5658,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u112 Z2437 112),(R (R (R Z6747 u4 4) u7 7) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3660,(R Z7269 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3986,(R Z7427 u85 85),(R u65 Z225 65)⟩,⟨(R u96 Z1245 96),Z4920,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2041 48),(R (R Z6121 u7 7) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z6867 u4 4),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z403,Z4212,Z7539,Z403⟩,⟨Z1485,Z5141,Z1485,Z1485⟩,⟨Z2224,(R Z6348 u125 125),Z2224,Z2224⟩,⟨Z3108,(R Z7072 u7 7),Z3108,Z3108⟩⟩,⟨⟨Z668,Z4442,(R Z7734 u35 35),Z668⟩,⟨(R u96 Z1648 96),Z5453,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2342 u125 125),Z6601,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,(R (R Z7186 u11 11) u74 74),Z3445,Z3445⟩⟩,⟨⟨(R Z934 u114 114),Z4702,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1907,Z5723,Z1907,Z1907⟩,⟨(R u112 Z2476 112),(R (R (R Z6768 u4 4) u11 11) u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3703,(R (R Z7309 u11 11) u89 89),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z282,Z4056,Z7451,Z282⟩,⟨Z1348,Z4953,Z1348,Z1348⟩,⟨Z2079,(R Z6205 u74 74),Z2079,Z2079⟩,⟨(R u50 Z2963 50),(R Z6934 u85 85),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z541,Z4258,(R (R Z7635 u85 85) u89 89),Z541⟩,⟨(R u32 Z1533 32),Z5185,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2240,Z6390,Z2240,Z2240⟩,⟨(R u118 Z3204 118),(R (R Z7094 u7 7) u125 125),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z706,Z4498,(R Z7769 u35 35),Z706⟩,⟨Z1723,Z5529,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z6692,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3506,(R Z7211 u74 74),Z3506,Z3506⟩⟩,⟨⟨(R Z1036 u83 83),Z4740,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u118 Z1953 118),Z5813,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6790 u4 4),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3761,(R (R (R Z7342 u11 11) u85 85) u125 125),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3862,(R (R Z7368 u11 11) u35 35),(R u65 Z29 65)⟩,⟨(R u19 Z1159 19),Z4779,(R u19 Z1159 19),(R u19 Z1159 19)⟩,⟨(R (R Z2002 u7 7) u35 35),(R Z6004 u4 4),(R (R Z2002 u7 7) u35 35),(R (R Z2002 u7 7) u35 35)⟩,⟨(R u118 Z2776 118),(R (R (R Z6828 u4 4) u85 85) u125 125),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z330,Z4122,(R (R Z7503 u35 35) u85 85),Z330⟩,⟨Z1413,Z5055,Z1413,Z1413⟩,⟨Z2145,(R Z6284 u11 11),Z2145,Z2145⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7000 u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z612 u74 74),Z4330,(R (R Z7666 u85 85) u125 125),(R Z612 u74 74)⟩,⟨(R u32 Z1579 32),Z5226,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),(R (R Z6489 u85 85) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7135 u7 7),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z767,Z4578,Z767,Z767⟩,⟨(R (R Z1844 u4 4) u52 52),Z5581,(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R u48 Z2409 48),(R (R (R Z6731 u4 4) u7 7) u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3615,(R Z7249 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z182,Z3880,(R Z7400 u89 89),Z182⟩,⟨(R u32 Z1216 32),Z4902,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2023,Z6072,Z2023,Z2023⟩,⟨Z2822,(R (R Z6849 u4 4) u35 35),Z2822,Z2822⟩⟩,⟨⟨(R (R Z378 u4 4) u7 7),Z4178,Z7523,(R (R Z378 u4 4) u7 7)⟩,⟨(R u96 Z1452 96),Z5072,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2185 u74 74),Z6320,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3075,(R (R Z7054 u7 7) u11 11),Z3075,Z3075⟩⟩,⟨⟨Z650,Z4396,(R (R Z7703 u35 35) u89 89),Z650⟩,⟨(R u32 Z1633 32),Z5305,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2313,Z6541,Z2313,Z2313⟩,⟨Z3394,(R Z7167 u7 7),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4658,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u116 Z1864 116),Z5679,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u48 Z2458 48),(R (R (R Z6752 u4 4) u74 74) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3668,(R (R Z7291 u74 74) u125 125),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4002,(R Z7434 u89 89),(R u65 Z238 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4924,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2048 48),(R Z6132 u7 7),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2872 116),(R Z6881 u4 4),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4220,(R Z7545 u125 125),(R u65 Z447 65)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5146,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2228,(R Z6358 u89 89),Z2228,Z2228⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7078 u7 7),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z676,Z4458,Z7741,Z676⟩,⟨(R u96 Z1652 96),Z5492,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2346 u125 125),Z6618,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,(R Z7192 u74 74),Z3451,Z3451⟩⟩,⟨⟨(R u19 (R u3 Z953 3) 19),Z4718,(R u19 (R u3 Z953 3) 19),(R u19 (R u3 Z953 3) 19)⟩,⟨Z1920,Z5731,Z1920,Z1920⟩,⟨(R u112 Z2480 112),(R (R Z6772 u4 4) u11 11),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3710,(R Z7313 u11 11),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z286,Z4066,(R Z7457 u35 35),Z286⟩,⟨(R (R Z1356 u74 74) u89 89),Z4959,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6224 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R Z6948 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z548,Z4270,(R (R (R Z7642 u85 85) u89 89) u125 125),Z548⟩,⟨(R u96 Z1547 96),Z5192,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2247 48),(R Z6398 u125 125),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3223,(R (R Z7110 u7 7) u85 85),Z3223,Z3223⟩⟩,⟨⟨(R Z720 u74 74),Z4512,(R (R Z7781 u35 35) u125 125),(R Z720 u74 74)⟩,⟨Z1749,Z5537,Z1749,Z1749⟩,⟨(R u112 Z2378 112),Z6702,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3519,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4749,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1957,Z5849,Z1957,Z1957⟩,⟨(R u116 Z2672 116),(R (R Z6795 u4 4) u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3820,(R (R Z7346 u11 11) u89 89),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3868,(R Z7374 u11 11),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4833,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2009,(R Z6022 u4 4),Z2009,Z2009⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R Z6832 u4 4) u89 89),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z340,Z4134,(R Z7509 u85 85),Z340⟩,⟨(R u32 Z1424 32),Z5059,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2156,Z6294,Z2156,Z2156⟩,⟨Z3035,(R (R Z7008 u35 35) u125 125),Z3035,Z3035⟩⟩,⟨⟨(R Z617 u74 74),Z4346,(R Z7683 u85 85),(R Z617 u74 74)⟩,⟨(R u96 Z1599 96),Z5247,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,(R (R Z6497 u35 35) u89 89),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7141 u7 7) u35 35),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z773,Z4602,Z773,Z773⟩,⟨Z1848,Z5586,Z1848,Z1848⟩,⟨(R u112 Z2429 112),(R (R (R Z6737 u4 4) u7 7) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3619,(R (R Z7256 u74 74) u125 125),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z186,Z3884,Z7404,Z186⟩,⟨(R u96 Z1229 96),Z4906,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2027,Z6090,Z2027,Z2027⟩,⟨Z2833,(R (R (R Z6855 u4 4) u35 35) u125 125),Z2833,Z2833⟩⟩,⟨⟨Z383,Z4192,Z7529,Z383⟩,⟨Z1466,Z5104,Z1466,Z1466⟩,⟨Z2189,Z6336,Z2189,Z2189⟩,⟨Z3081,(R (R (R Z7059 u7 7) u11 11) u35 35),Z3081,Z3081⟩⟩,⟨⟨Z654,Z4410,(R (R Z7711 u89 89) u125 125),Z654⟩,⟨(R u32 Z1638 32),Z5362,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2318,Z6558,Z2318,Z2318⟩,⟨Z3412,(R (R Z7174 u11 11) u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u50 Z898 50),Z4674,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5692,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2465 48),(R (R Z6756 u4 4) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3675,(R Z7297 u11 11),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z262,Z4022,(R Z7441 u89 89),Z262⟩,⟨Z1310,Z4929,Z1310,Z1310⟩,⟨(R u112 Z2064 112),(R Z6160 u7 7),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2927 113),(R Z6891 u7 7),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,Z4230,(R Z7551 u125 125),Z472⟩,⟨Z1519,Z5163,Z1519,Z1519⟩,⟨Z2232,(R Z6365 u35 35),Z2232,Z2232⟩,⟨(R Z3179 u54 54),(R (R Z7084 u7 7) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z680,Z4474,(R Z7747 u125 125),Z680⟩,⟨(R u96 Z1656 96),Z5507,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),(R Z6628 u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3456,(R Z7199 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u19 Z991 19),Z4730,(R u19 Z991 19),(R u19 Z991 19)⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨(R u112 Z2484 112),(R (R (R Z6778 u4 4) u11 11) u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3721,(R (R Z7319 u11 11) u125 125),Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z290,Z4078,Z7461,Z290⟩,⟨Z1360,Z4968,Z1360,Z1360⟩,⟨Z2113,(R Z6236 u11 11),Z2113,Z2113⟩,⟨(R Z2993 u114 114),Z6956,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z559 u67 67),Z4286,(R Z7649 u85 85),(R Z559 u67 67)⟩,⟨(R u96 Z1557 96),Z5206,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2254 48),(R (R Z6452 u85 85) u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3236,(R (R Z7116 u7 7) u85 85),Z3236,Z3236⟩⟩,⟨⟨Z740,Z4526,Z7812,Z740⟩,⟨Z1760,Z5541,Z1760,Z1760⟩,⟨(R u112 Z2388 112),(R Z6712 u125 125),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3525,(R (R Z7231 u74 74) u85 85),Z3525,Z3525⟩⟩,⟨⟨Z1100,Z4763,Z1100,Z1100⟩,⟨(R u118 Z1962 118),Z5862,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R Z6799 u4 4),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3828,(R (R (R Z7352 u11 11) u89 89) u125 125),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3872,(R Z7381 u11 11),(R u65 Z67 65)⟩,⟨(R (R Z1200 u83 83) u85 85),Z4857,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2015,(R Z6037 u11 11),Z2015,Z2015⟩,⟨Z2795,(R (R Z6839 u4 4) u35 35),Z2795,Z2795⟩⟩,⟨⟨(R Z347 u67 67),Z4148,(R (R Z7513 u35 35) u89 89),(R Z347 u67 67)⟩,⟨(R u32 Z1431 32),Z5064,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2165,(R Z6306 u89 89),Z2165,Z2165⟩,⟨Z3044,(R (R (R Z7041 u7 7) u74 74) u85 85),Z3044,Z3044⟩⟩,⟨⟨Z628,Z4362,(R (R Z7688 u35 35) u89 89),Z628⟩,⟨(R u96 Z1603 96),Z5263,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2304,(R Z6522 u89 89),Z2304,Z2304⟩,⟨Z3333,(R Z7145 u7 7),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4618,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1853,Z5624,Z1853,Z1853⟩,⟨(R u112 Z2433 112),(R (R Z6741 u4 4) u7 7),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3641,(R (R Z7262 u35 35) u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3976,(R Z7410 u125 125),(R Z190 u67 67)⟩,⟨(R u96 Z1238 96),Z4913,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R (R Z6108 u7 7) u11 11),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2838 u115 115),(R Z6861 u4 4),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z391,Z4200,(R Z7535 u35 35),Z391⟩,⟨Z1480,Z5126,Z1480,Z1480⟩,⟨Z2217,Z6344,Z2217,Z2217⟩,⟨(R u116 Z3093 116),(R (R Z7066 u7 7) u11 11),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z660,Z4426,(R Z7730 u89 89),Z660⟩,⟨(R u96 Z1644 96),Z5414,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,(R Z6566 u125 125),Z2332,Z2332⟩,⟨Z3433,(R (R (R Z7179 u11 11) u35 35) u74 74),Z3433,Z3433⟩⟩,⟨⟨Z926,Z4686,Z926,Z926⟩,⟨Z1899,Z5706,Z1899,Z1899⟩,⟨(R u112 Z2472 112),(R (R (R Z6763 u4 4) u74 74) u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3684,(R Z7304 u11 11),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z275,Z4042,Z7445,Z275⟩,⟨Z1316,Z4934,Z1316,Z1316⟩,⟨(R u112 Z2071 112),(R Z6178 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u50 Z2957 50),(R Z6903 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4242,(R Z7565 u125 125),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5176,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2236,Z6373,Z2236,Z2236⟩,⟨(R Z3184 u54 54),(R Z7088 u7 7),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z694,Z4488,Z7763,Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5520,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2360 48),(R Z6649 u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3464,(R Z7205 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R u116 Z1030 116),Z4735,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1946,Z5785,Z1946,Z1946⟩,⟨(R u113 Z2516 113),(R Z6783 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3756,(R (R Z7336 u11 11) u85 85),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z294,Z4090,(R Z7473 u125 125),Z294⟩,⟨Z1396,Z4980,Z1396,Z1396⟩,⟨Z2130,(R (R Z6252 u11 11) u89 89),Z2130,Z2130⟩,⟨(R Z2998 u114 114),(R Z6975 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z564 u67 67),Z4298,(R (R Z7653 u35 35) u85 85),(R Z564 u67 67)⟩,⟨(R u96 Z1561 96),Z5213,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),(R Z6461 u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3258 u125 125),(R (R Z7120 u7 7) u89 89),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R Z748 u7 7),Z4538,(R Z7816 u125 125),(R Z748 u7 7)⟩,⟨Z1796,Z5565,Z1796,Z1796⟩,⟨Z2401,(R (R Z6719 u4 4) u85 85),Z2401,Z2401⟩,⟨Z3555,(R (R (R Z7239 u35 35) u74 74) u89 89),Z3555,Z3555⟩⟩,⟨⟨(R Z1121 u54 54),Z4770,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1968,Z5868,Z1968,Z1968⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z6805 u4 4) u125 125),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3832,(R Z7358 u11 11),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R (R Z7363 u11 11) u35 35),(R u65 Z22 65)⟩,⟨(R u118 Z1141 118),Z4776,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1980,(R (R Z5964 u4 4) u74 74),Z1980,Z1980⟩,⟨(R u118 Z2768 118),(R (R Z6822 u4 4) u85 85),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z299,Z4110,(R Z7487 u125 125),Z299⟩,⟨(R (R Z1410 u83 83) u89 89),Z5007,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2136,(R Z6262 u11 11),Z2136,Z2136⟩,⟨Z3018,(R (R Z6991 u89 89) u125 125),Z3018,Z3018⟩⟩,⟨⟨Z599,Z4318,(R Z7663 u85 85),Z599⟩,⟨(R u32 Z1576 32),Z5221,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),(R Z6482 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,(R Z7130 u7 7),Z3264,Z3264⟩⟩,⟨⟨Z764,Z4562,(R Z7851 u125 125),Z764⟩,⟨Z1818,Z5578,Z1818,Z1818⟩,⟨(R u48 Z2406 48),(R Z6724 u4 4),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3564,(R (R Z7246 u74 74) u89 89),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z179,Z3877,(R (R Z7396 u11 11) u125 125),Z179⟩,⟨(R u32 Z1210 32),Z4896,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2020,(R Z6056 u85 85),Z2020,Z2020⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6846 u4 4),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z353,Z4170,(R Z7520 u89 89),Z353⟩,⟨(R u96 Z1446 96),Z5069,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,(R Z6314 u35 35),Z2179,Z2179⟩,⟨(R Z3051 u115 115),(R (R Z7051 u7 7) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z646,Z4386,(R (R Z7697 u35 35) u89 89),Z646⟩,⟨(R u96 Z1608 96),Z5280,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2310,(R (R Z6532 u89 89) u125 125),Z2310,Z2310⟩,⟨Z3375,(R Z7155 u7 7),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4650,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1859,Z5661,Z1859,Z1859⟩,⟨Z2453,(R (R (R Z6748 u4 4) u11 11) u74 74),Z2453,Z2453⟩,⟨Z3661,(R Z7275 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3990,(R Z7430 u85 85),(R u65 Z227 65)⟩,⟨(R u96 Z1247 96),Z4921,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),(R (R Z6124 u7 7) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u52 52),(R (R Z6868 u4 4) u125 125),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z404,Z4214,Z7542,Z404⟩,⟨Z1486,Z5143,Z1486,Z1486⟩,⟨Z2225,(R Z6353 u85 85),Z2225,Z2225⟩,⟨Z3109,(R (R Z7073 u7 7) u35 35),Z3109,Z3109⟩⟩,⟨⟨Z669,Z4446,(R Z7738 u35 35),Z669⟩,⟨(R u96 Z1649 96),Z5455,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2343,Z6604,Z2343,Z2343⟩,⟨Z3446,(R Z7188 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u19 Z941 19),Z4706,(R u19 Z941 19),(R u19 Z941 19)⟩,⟨Z1911,Z5724,Z1911,Z1911⟩,⟨(R u112 Z2477 112),(R (R Z6769 u4 4) u11 11),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3704,(R Z7310 u11 11),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z283,Z4058,(R Z7452 u125 125),Z283⟩,⟨Z1351,Z4956,Z1351,Z1351⟩,⟨Z2083,(R Z6208 u74 74),Z2083,Z2083⟩,⟨(R u50 Z2964 50),(R Z6935 u89 89),(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z542,Z4260,(R (R Z7636 u85 85) u89 89),Z542⟩,⟨(R u32 Z1534 32),Z5186,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2241,Z6391,Z2241,Z2241⟩,⟨(R Z3207 u125 125),(R (R (R Z7107 u7 7) u85 85) u89 89),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z707,Z4502,(R (R Z7775 u35 35) u125 125),Z707⟩,⟨(R u50 Z1724 50),Z5530,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u112 Z2375 112),Z6696,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3510,(R Z7212 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z1044,Z4744,Z1044,Z1044⟩,⟨Z1954,Z5815,Z1954,Z1954⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6791 u4 4),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3762,(R (R Z7343 u11 11) u89 89),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3863,(R (R (R Z7369 u11 11) u35 35) u125 125),(R u65 Z30 65)⟩,⟨(R u19 Z1161 19),Z4782,(R u19 Z1161 19),(R u19 Z1161 19)⟩,⟨Z2004,(R Z6014 u4 4),Z2004,Z2004⟩,⟨(R u118 Z2780 118),(R (R Z6829 u4 4) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z334,Z4124,(R Z7504 u85 85),Z334⟩,⟨(R u32 Z1414 32),Z5056,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2146,(R Z6288 u11 11),Z2146,Z2146⟩,⟨Z3026,(R Z7001 u35 35),Z3026,Z3026⟩⟩,⟨⟨(R Z613 u74 74),Z4334,(R Z7669 u85 85),(R Z613 u74 74)⟩,⟨(R u32 Z1580 32),Z5228,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),(R (R Z6490 u85 85) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7136 u7 7) u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z768,Z4582,Z768,Z768⟩,⟨Z1845,Z5582,Z1845,Z1845⟩,⟨(R u48 Z2410 48),(R (R (R Z6732 u4 4) u7 7) u11 11),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3616,(R Z7250 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z183,Z3881,Z7401,Z183⟩,⟨(R u32 Z1218 32),Z4903,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2024,Z6076,Z2024,Z2024⟩,⟨Z2823,(R (R Z6852 u4 4) u35 35),Z2823,Z2823⟩⟩,⟨⟨(R Z379 u4 4),Z4182,Z7524,(R Z379 u4 4)⟩,⟨(R u96 Z1456 96),Z5091,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2186 u74 74),Z6322,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3077 u52 52),(R (R (R Z7056 u7 7) u11 11) u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z651,Z4398,(R (R (R Z7704 u35 35) u89 89) u125 125),Z651⟩,⟨(R u32 Z1634 32),Z5306,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2314,Z6544,Z2314,Z2314⟩,⟨Z3395,(R Z7168 u7 7),Z3395,Z3395⟩⟩,⟨⟨Z883,Z4662,Z883,Z883⟩,⟨Z1866,Z5680,Z1866,Z1866⟩,⟨(R u48 Z2460 48),(R (R (R Z6753 u4 4) u74 74) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3670,(R Z7293 u11 11),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4006,(R (R Z7435 u35 35) u89 89),(R Z244 u85 85)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4926,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2050 48),(R (R Z6133 u7 7) u35 35),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z2873 116),(R (R Z6882 u4 4) u125 125),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4222,Z7548,(R u65 Z450 65)⟩,⟨(R (R Z1516 u85 85) u125 125),Z5147,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨Z2229,Z6361,Z2229,Z2229⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7079 u7 7),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z677,Z4462,Z7744,Z677⟩,⟨(R u96 Z1653 96),Z5501,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R Z2347 u125 125),Z6620,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,(R (R Z7193 u35 35) u74 74),Z3452,Z3452⟩⟩,⟨⟨(R (R u19 (R Z958 u17 17) 19) u51 51),Z4720,(R (R u19 (R Z958 u17 17) 19) u51 51),(R (R u19 (R Z958 u17 17) 19) u51 51)⟩,⟨Z1922,Z5733,Z1922,Z1922⟩,⟨(R u112 Z2481 112),(R (R Z6775 u4 4) u11 11),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3715,(R Z7316 u11 11),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z287,Z4068,(R Z7458 u35 35),Z287⟩,⟨(R (R Z1357 u74 74) u89 89),Z4961,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6229 u74 74) u125 125),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2985,Z6949,Z2985,Z2985⟩⟩,⟨⟨Z550,Z4274,(R (R Z7643 u35 35) u85 85),Z550⟩,⟨(R u96 Z1548 96),Z5194,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2248 48),(R Z6400 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3233,(R (R Z7111 u7 7) u85 85),Z3233,Z3233⟩⟩,⟨⟨Z721,Z4514,(R (R Z7795 u35 35) u125 125),Z721⟩,⟨Z1751,Z5538,Z1751,Z1751⟩,⟨(R u112 Z2385 112),Z6704,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3521,(R (R Z7228 u74 74) u85 85),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4750,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1958 118),Z5851,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 Z2673 116),(R Z6796 u4 4),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3823,(R (R Z7349 u11 11) u89 89),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3869,(R Z7375 u11 11),(R u65 Z62 65)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4848,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2010,(R (R Z6026 u4 4) u125 125),Z2010,Z2010⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6835 u4 4) u89 89),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z341,Z4138,(R Z7510 u85 85),Z341⟩,⟨(R u32 Z1425 32),Z5060,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2159,(R Z6301 u85 85),Z2159,Z2159⟩,⟨Z3037,Z7013,Z3037,Z3037⟩⟩,⟨⟨Z618,Z4350,(R (R Z7684 u85 85) u125 125),Z618⟩,⟨(R u96 Z1600 96),Z5258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2300,(R Z6508 u89 89),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7142 u7 7) u35 35),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z774,Z4606,Z774,Z774⟩,⟨(R u116 Z1850 116),Z5597,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2430 112),(R (R Z6738 u4 4) u7 7),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3620,(R (R Z7257 u35 35) u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z187,Z3885,Z7407,Z187⟩,⟨(R u96 Z1232 96),Z4907,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2028,Z6092,Z2028,Z2028⟩,⟨(R Z2834 u115 115),(R Z6856 u4 4),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z385,Z4194,(R Z7530 u125 125),Z385⟩,⟨Z1476,Z5114,Z1476,Z1476⟩,⟨(R (R Z2211 u11 11) u35 35),Z6338,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨(R u116 Z3086 116),(R (R Z7060 u7 7) u11 11),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z656,Z4414,(R Z7715 u89 89),Z656⟩,⟨(R u32 Z1639 32),Z5368,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2326,Z6560,Z2326,Z2326⟩,⟨Z3415,(R (R (R Z7176 u11 11) u74 74) u85 85),Z3415,Z3415⟩⟩,⟨⟨(R u50 Z901 50),Z4676,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5697,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2467 48),(R (R Z6760 u4 4) u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3677,(R Z7299 u11 11),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z263,Z4030,(R Z7442 u89 89),Z263⟩,⟨Z1312,Z4930,Z1312,Z1312⟩,⟨(R u112 Z2065 112),(R (R Z6168 u7 7) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2933 113),(R Z6897 u7 7),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z475,Z4234,Z7561,Z475⟩,⟨(R u32 Z1520 32),Z5164,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2233,(R Z6368 u35 35),Z2233,Z2233⟩,⟨(R Z3180 u54 54),(R Z7085 u7 7),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z681,Z4478,Z7750,Z681⟩,⟨(R u96 Z1657 96),Z5508,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),Z6640,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R (R Z7201 u74 74) u125 125),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4732,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨Z1931,Z5746,Z1931,Z1931⟩,⟨(R u112 Z2485 112),(R Z6779 u4 4),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3724,(R (R (R Z7332 u11 11) u85 85) u89 89),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z291,Z4080,Z7465,Z291⟩,⟨(R u19 Z1362 19),Z4969,(R u19 Z1362 19),(R u19 Z1362 19)⟩,⟨Z2116,(R Z6237 u11 11),Z2116,Z2116⟩,⟨(R Z2994 u114 114),(R Z6958 u125 125),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z560 u67 67),Z4288,(R Z7650 u85 85),(R Z560 u67 67)⟩,⟨(R u96 Z1558 96),Z5208,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),(R Z6453 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3254,(R (R (R Z7117 u7 7) u85 85) u125 125),Z3254,Z3254⟩⟩,⟨⟨(R (R Z745 u7 7) u11 11),Z4530,Z7813,(R (R Z745 u7 7) u11 11)⟩,⟨(R Z1761 u114 114),Z5558,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2389 112),(R (R Z6713 u4 4) u7 7),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3528,(R (R Z7235 u74 74) u85 85),Z3528,Z3528⟩⟩,⟨⟨Z1101,Z4767,Z1101,Z1101⟩,⟨Z1963,Z5864,Z1963,Z1963⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6802 u4 4),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3829,(R (R Z7353 u11 11) u35 35),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3873,(R Z7392 u11 11),(R u65 Z68 65)⟩,⟨Z1201,Z4858,Z1201,Z1201⟩,⟨Z2016,Z6041,Z2016,Z2016⟩,⟨Z2796,(R Z6840 u4 4),Z2796,Z2796⟩⟩,⟨⟨(R Z348 u67 67),Z4150,(R Z7514 u89 89),(R Z348 u67 67)⟩,⟨(R u32 Z1432 32),Z5065,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2167,(R Z6307 u89 89),Z2167,Z2167⟩,⟨(R Z3046 u115 115),(R (R (R Z7042 u7 7) u74 74) u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z634,Z4370,(R Z7689 u89 89),Z634⟩,⟨(R u96 Z1604 96),Z5264,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2305,(R Z6524 u89 89),Z2305,Z2305⟩,⟨Z3335,(R Z7148 u7 7),Z3335,Z3335⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4634,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1854 116),Z5636,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2434 112),(R (R Z6744 u4 4) u7 7),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3654,(R (R Z7263 u35 35) u74 74),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3978,(R Z7424 u85 85),(R Z191 u67 67)⟩,⟨(R u96 Z1241 96),Z4915,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),(R Z6110 u7 7),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2839 u115 115),(R (R Z6862 u4 4) u125 125),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z392,Z4202,(R Z7536 u35 35),Z392⟩,⟨Z1481,Z5127,Z1481,Z1481⟩,⟨Z2218,(R Z6345 u125 125),Z2218,Z2218⟩,⟨Z3094,(R (R (R Z7067 u7 7) u11 11) u125 125),Z3094,Z3094⟩⟩,⟨⟨Z665,Z4430,(R (R Z7731 u89 89) u125 125),Z665⟩,⟨(R u96 Z1645 96),Z5417,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2334,(R Z6568 u125 125),Z2334,Z2334⟩,⟨Z3434,(R (R Z7180 u11 11) u74 74),Z3434,Z3434⟩⟩,⟨⟨Z930,Z4690,Z930,Z930⟩,⟨Z1901,Z5707,Z1901,Z1901⟩,⟨(R u112 Z2473 112),(R (R Z6764 u4 4) u11 11),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3697,(R Z7305 u11 11),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z276,Z4050,Z7446,Z276⟩,⟨Z1317,Z4935,Z1317,Z1317⟩,⟨(R u112 Z2073 112),(R (R Z6185 u74 74) u85 85),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,(R (R Z6905 u74 74) u85 85),Z2958,Z2958⟩⟩,⟨⟨(R Z482 u9 9),Z4246,(R Z7566 u125 125),(R Z482 u9 9)⟩,⟨(R u32 Z1530 32),Z5182,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2237,Z6385,Z2237,Z2237⟩,⟨(R u118 Z3201 118),(R Z7091 u7 7),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z695,Z4490,Z7764,Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5521,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2361 48),(R Z6650 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,(R (R Z7206 u35 35) u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u116 Z1031 116),Z4736,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1948 u54 54),Z5788,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2517 113),(R (R Z6784 u4 4) u35 35),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3758,(R (R Z7339 u11 11) u85 85),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z295,Z4094,Z7483,Z295⟩,⟨Z1405,Z5001,Z1405,Z1405⟩,⟨Z2131,(R Z6253 u11 11),Z2131,Z2131⟩,⟨Z2999,(R (R Z6981 u85 85) u125 125),Z2999,Z2999⟩⟩,⟨⟨Z565,Z4302,(R (R Z7657 u35 35) u85 85),Z565⟩,⟨Z1572,Z5215,Z1572,Z1572⟩,⟨(R u112 Z2269 112),(R Z6464 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3259 u125 125),(R (R Z7124 u7 7) u89 89),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z749 u7 7) u11 11),Z4542,Z7828,(R (R Z749 u7 7) u11 11)⟩,⟨(R Z1812 u115 115),Z5571,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2402 48),(R (R Z6720 u4 4) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3557,(R (R Z7240 u74 74) u89 89),Z3557,Z3557⟩⟩,⟨⟨(R u118 Z1134 118),Z4771,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1969 118),Z5870,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R (R Z6818 u4 4) u85 85) u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3852,(R Z7359 u11 11),Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R (R Z7366 u11 11) u35 35),(R u65 Z23 65)⟩,⟨(R Z1142 u85 85),Z4777,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1999 u7 7) u35 35),(R (R Z5986 u4 4) u89 89),(R (R Z1999 u7 7) u35 35),(R (R Z1999 u7 7) u35 35)⟩,⟨(R u118 Z2774 118),(R (R Z6826 u4 4) u85 85),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z328,Z4114,(R Z7488 u125 125),Z328⟩,⟨(R Z1411 u83 83),Z5046,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2140,(R Z6268 u11 11),Z2140,Z2140⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6992 u35 35),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z600,Z4322,(R Z7664 u85 85),Z600⟩,⟨(R u32 Z1577 32),Z5222,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),(R Z6484 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7133 u7 7),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z765,Z4570,(R Z7852 u125 125),Z765⟩,⟨(R (R (R Z1842 u4 4) u35 35) u52 52),Z5579,(R (R (R Z1842 u4 4) u35 35) u52 52),(R (R (R Z1842 u4 4) u35 35) u52 52)⟩,⟨(R u48 Z2407 48),(R Z6727 u4 4),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3613,(R (R (R Z7247 u74 74) u89 89) u125 125),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,Z3878,(R (R Z7397 u11 11) u125 125),Z180⟩,⟨(R u32 Z1212 32),Z4897,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2021,Z6061,Z2021,Z2021⟩,⟨Z2815,(R (R Z6847 u4 4) u125 125),Z2815,Z2815⟩⟩,⟨⟨(R (R Z375 u4 4) u7 7),Z4172,(R (R Z7521 u89 89) u125 125),(R (R Z375 u4 4) u7 7)⟩,⟨(R u96 Z1450 96),Z5070,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2183,Z6317,Z2183,Z2183⟩,⟨Z3052,(R (R (R Z7052 u7 7) u74 74) u125 125),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4390,(R (R Z7698 u35 35) u89 89),Z647⟩,⟨Z1624,Z5303,Z1624,Z1624⟩,⟨Z2311,(R Z6536 u35 35),Z2311,Z2311⟩,⟨Z3392,(R Z7156 u7 7),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4654,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1860 116),Z5662,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u48 Z2456 48),(R (R Z6749 u4 4) u74 74),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3665,(R Z7287 u74 74),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R Z7431 u85 85),(R u65 Z231 65)⟩,⟨Z1250,Z4922,Z1250,Z1250⟩,⟨(R u48 Z2045 48),(R Z6129 u7 7),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6878 u4 4),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z405,Z4216,Z7543,Z405⟩,⟨(R (R Z1513 u85 85) u89 89),Z5144,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2226,(R Z6356 u85 85),Z2226,Z2226⟩,⟨Z3115,(R Z7074 u7 7),Z3115,Z3115⟩⟩,⟨⟨Z670,Z4450,(R Z7739 u35 35),Z670⟩,⟨(R u96 Z1650 96),Z5459,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R Z2344 u125 125),Z6616,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3447,(R (R Z7190 u74 74) u85 85),Z3447,Z3447⟩⟩,⟨⟨(R u19 (R u3 Z942 3) 19),Z4708,(R u19 (R u3 Z942 3) 19),(R u19 (R u3 Z942 3) 19)⟩,⟨Z1918,Z5727,Z1918,Z1918⟩,⟨(R u112 Z2478 112),(R (R (R Z6770 u4 4) u11 11) u35 35),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3706,(R (R Z7311 u11 11) u35 35),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z284,Z4062,(R Z7453 u35 35),Z284⟩,⟨(R (R Z1354 u74 74) u89 89),Z4957,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2084,(R Z6221 u74 74),Z2084,Z2084⟩,⟨Z2965,Z6936,Z2965,Z2965⟩⟩,⟨⟨Z544,Z4262,(R (R Z7640 u85 85) u89 89),Z544⟩,⟨(R u32 Z1535 32),Z5189,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2242,Z6392,Z2242,Z2242⟩,⟨Z3211,(R (R Z7108 u7 7) u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z718 u74 74),Z4506,(R Z7779 u35 35),(R Z718 u74 74)⟩,⟨(R u50 Z1729 50),Z5534,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2376 112),(R Z6698 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3512,(R Z7213 u74 74),Z3512,Z3512⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4745,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1955,Z5816,Z1955,Z1955⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z6792 u4 4) u125 125),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3763,(R (R (R Z7344 u11 11) u35 35) u89 89),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R Z7370 u11 11),(R u65 Z31 65)⟩,⟨Z1184,Z4798,Z1184,Z1184⟩,⟨Z2006,(R Z6016 u4 4),Z2006,Z2006⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R (R Z6830 u4 4) u35 35) u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z335,Z4126,(R Z7505 u85 85),Z335⟩,⟨(R u32 Z1419 32),Z5057,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2152,(R (R Z6292 u11 11) u125 125),Z2152,Z2152⟩,⟨Z3031,(R Z7002 u35 35),Z3031,Z3031⟩⟩,⟨⟨(R Z614 u74 74),Z4338,(R Z7670 u85 85),(R Z614 u74 74)⟩,⟨(R u32 Z1581 32),Z5236,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),(R (R Z6492 u85 85) u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7137 u7 7) u35 35),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z771,Z4586,Z771,Z771⟩,⟨Z1846,Z5583,Z1846,Z1846⟩,⟨(R u48 Z2411 48),(R (R Z6734 u4 4) u7 7),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3617,(R Z7254 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z184,Z3882,(R Z7402 u35 35),Z184⟩,⟨(R u32 Z1219 32),Z4904,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z6085,Z2025,Z2025⟩,⟨Z2827,(R (R Z6853 u4 4) u35 35),Z2827,Z2827⟩⟩,⟨⟨Z380,Z4186,Z7527,Z380⟩,⟨(R u96 Z1457 96),Z5097,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2187 u74 74),Z6324,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3078 u52 52),(R (R (R Z7057 u7 7) u11 11) u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z652,Z4402,(R Z7705 u89 89),Z652⟩,⟨(R u32 Z1636 32),Z5309,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2315,Z6556,Z2315,Z2315⟩,⟨Z3397,(R (R Z7169 u7 7) u125 125),Z3397,Z3397⟩⟩,⟨⟨Z894,Z4666,Z894,Z894⟩,⟨Z1871,Z5688,Z1871,Z1871⟩,⟨(R u48 Z2462 48),(R (R Z6754 u4 4) u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3672,(R (R Z7295 u11 11) u85 85),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z247,Z4010,(R Z7436 u89 89),Z247⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4927,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z6137 u7 7),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z6883 u4 4) u125 125),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4226,Z7549,(R (R Z455 u74 74) u89 89)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5158,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨Z2230,Z6362,Z2230,Z2230⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7081 u7 7) u125 125),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z678,Z4466,Z7745,Z678⟩,⟨(R u96 Z1654 96),Z5502,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨Z3454,(R Z7194 u74 74),Z3454,Z3454⟩⟩,⟨⟨Z989,Z4722,Z989,Z989⟩,⟨Z1923,Z5743,Z1923,Z1923⟩,⟨(R u112 Z2482 112),(R (R Z6776 u4 4) u11 11),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3716,(R Z7317 u11 11),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z288,Z4070,(R Z7459 u35 35),Z288⟩,⟨(R (R Z1358 u74 74) u89 89),Z4963,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2110,(R (R Z6230 u74 74) u125 125),Z2110,Z2110⟩,⟨Z2988,(R Z6950 u35 35),Z2988,Z2988⟩⟩,⟨⟨Z551,Z4278,(R Z7644 u85 85),Z551⟩,⟨(R u96 Z1549 96),Z5197,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2249 48),(R (R Z6449 u85 85) u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3234,(R (R Z7114 u7 7) u85 85),Z3234,Z3234⟩⟩,⟨⟨(R Z723 u74 74),Z4518,(R (R Z7796 u35 35) u125 125),(R Z723 u74 74)⟩,⟨Z1756,Z5539,Z1756,Z1756⟩,⟨(R u112 Z2386 112),(R Z6706 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3522,(R (R (R Z7229 u35 35) u74 74) u85 85),Z3522,Z3522⟩⟩,⟨⟨Z1095,Z4751,Z1095,Z1095⟩,⟨Z1959,Z5852,Z1959,Z1959⟩,⟨(R u116 Z2674 116),(R (R Z6797 u4 4) u35 35),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3826,(R (R Z7350 u11 11) u89 89),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3870,(R Z7379 u11 11),(R u65 Z64 65)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4852,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2013,(R (R Z6028 u4 4) u125 125),Z2013,Z2013⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6836 u4 4) u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z342,Z4142,(R (R Z7511 u85 85) u125 125),Z342⟩,⟨(R u32 Z1426 32),Z5062,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2162,(R Z6302 u85 85),Z2162,Z2162⟩,⟨Z3038,Z7034,Z3038,Z3038⟩⟩,⟨⟨Z621,Z4354,(R Z7685 u85 85),Z621⟩,⟨(R u96 Z1601 96),Z5259,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2301,(R Z6520 u89 89),Z2301,Z2301⟩,⟨Z3328,(R (R Z7143 u7 7) u35 35),Z3328,Z3328⟩⟩,⟨⟨Z775,Z4610,Z775,Z775⟩,⟨Z1851,Z5601,Z1851,Z1851⟩,⟨(R u112 Z2431 112),(R (R (R Z6739 u4 4) u7 7) u35 35),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3632,(R (R Z7258 u35 35) u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3886,Z7408,(R Z188 u67 67)⟩,⟨(R u96 Z1235 96),Z4910,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2029,(R Z6098 u125 125),Z2029,Z2029⟩,⟨(R Z2835 u115 115),(R Z6859 u4 4),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z386,Z4196,(R Z7531 u35 35),Z386⟩,⟨Z1477,Z5116,Z1477,Z1477⟩,⟨(R Z2212 u11 11),Z6340,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u116 Z3087 116),(R (R Z7064 u7 7) u11 11),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z658,Z4418,(R (R Z7717 u89 89) u125 125),Z658⟩,⟨(R u32 Z1642 32),Z5372,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2328,Z6564,Z2328,Z2328⟩,⟨Z3418,(R (R (R Z7177 u11 11) u74 74) u89 89),Z3418,Z3418⟩⟩,⟨⟨Z920,Z4678,Z920,Z920⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5700,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u48 Z2469 48),(R (R Z6761 u4 4) u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3680,(R Z7300 u11 11),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z267,Z4034,(R (R Z7443 u89 89) u125 125),Z267⟩,⟨Z1313,Z4932,Z1313,Z1313⟩,⟨(R u112 Z2067 112),(R Z6174 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z6898 u7 7),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z478,Z4236,Z7562,Z478⟩,⟨(R u32 Z1521 32),Z5171,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2234,Z6370,Z2234,Z2234⟩,⟨Z3181,(R (R Z7086 u7 7) u35 35),Z3181,Z3181⟩⟩,⟨⟨Z692,Z4482,Z7752,Z692⟩,⟨(R u96 Z1658 96),Z5510,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),Z6641,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3462,(R (R Z7203 u74 74) u85 85),Z3462,Z3462⟩⟩,⟨⟨(R u116 Z1028 116),Z4733,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1933,Z5749,Z1933,Z1933⟩,⟨(R u112 Z2487 112),(R (R Z6781 u4 4) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3733,(R (R Z7333 u11 11) u85 85),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z292,Z4082,Z7470,Z292⟩,⟨(R u19 Z1371 19),Z4970,(R u19 Z1371 19),(R u19 Z1371 19)⟩,⟨Z2119,(R (R Z6245 u11 11) u85 85),Z2119,Z2119⟩,⟨(R Z2996 u114 114),(R (R Z6971 u85 85) u89 89),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z562 u67 67),Z4290,(R (R Z7651 u85 85) u125 125),(R Z562 u67 67)⟩,⟨(R u96 Z1559 96),Z5211,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2259 48),(R Z6456 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3255,(R (R Z7118 u7 7) u89 89),Z3255,Z3255⟩⟩,⟨⟨(R (R Z746 u7 7) u11 11),Z4534,(R Z7814 u125 125),(R (R Z746 u7 7) u11 11)⟩,⟨(R Z1762 u114 114),Z5563,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2390 112),(R (R Z6714 u4 4) u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3531,(R (R (R Z7237 u74 74) u85 85) u125 125),Z3531,Z3531⟩⟩,⟨⟨Z1107,Z4768,Z1107,Z1107⟩,⟨(R u118 Z1966 118),Z5865,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6803 u4 4),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3830,(R Z7354 u11 11),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3874,(R Z7393 u11 11),(R u65 Z71 65)⟩,⟨(R u32 Z1203 32),Z4867,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2017,Z6042,Z2017,Z2017⟩,⟨Z2797,(R Z6841 u4 4),Z2797,Z2797⟩⟩,⟨⟨(R Z349 u67 67),Z4154,(R Z7515 u89 89),(R Z349 u67 67)⟩,⟨(R u96 Z1440 96),Z5066,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2168,(R Z6308 u89 89),Z2168,Z2168⟩,⟨(R Z3047 u115 115),(R (R Z7046 u7 7) u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4374,(R Z7690 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1605 96),Z5265,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2306,(R Z6528 u89 89),Z2306,Z2306⟩,⟨Z3337,(R Z7149 u7 7),Z3337,Z3337⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4638,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1856 116),Z5649,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u112 Z2435 112),(R (R Z6745 u4 4) u7 7),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3656,(R (R (R Z7264 u35 35) u74 74) u125 125),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3982,(R (R Z7425 u35 35) u85 85),(R Z192 u67 67)⟩,⟨(R u96 Z1242 96),Z4916,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),(R Z6112 u7 7),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2840,(R Z6865 u4 4),Z2840,Z2840⟩⟩,⟨⟨Z398,Z4206,(R Z7537 u35 35),Z398⟩,⟨Z1483,Z5137,Z1483,Z1483⟩,⟨Z2219,(R Z6346 u125 125),Z2219,Z2219⟩,⟨(R u116 Z3098 116),(R Z7068 u7 7),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z666,Z4434,(R (R Z7732 u89 89) u125 125),Z666⟩,⟨(R u96 Z1646 96),Z5432,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2336,(R Z6569 u35 35),Z2336,Z2336⟩,⟨Z3437,(R (R Z7181 u11 11) u74 74),Z3437,Z3437⟩⟩,⟨⟨(R Z932 u114 114),Z4694,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1905,Z5712,Z1905,Z1905⟩,⟨(R u112 Z2474 112),(R (R Z6765 u4 4) u11 11),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3699,(R (R Z7306 u11 11) u125 125),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z277,Z4052,Z7449,Z277⟩,⟨Z1327,Z4936,Z1327,Z1327⟩,⟨(R u112 Z2074 112),(R Z6193 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,(R (R Z6906 u74 74) u89 89),Z2959,Z2959⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4250,(R (R Z7633 u85 85) u89 89),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5183,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2238,Z6388,Z2238,Z2238⟩,⟨(R u118 Z3202 118),(R Z7092 u7 7),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z697,Z4494,(R Z7765 u125 125),Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5525,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2362 48),(R Z6652 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R Z7207 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u116 Z1034 116),Z4737,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1950 u54 54),Z5800,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u113 Z2519 113),(R Z6785 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3759,(R (R Z7340 u11 11) u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z296,Z4098,Z7484,Z296⟩,⟨(R (R Z1407 u83 83) u89 89),Z5002,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2133,(R (R Z6258 u11 11) u35 35),Z2133,Z2133⟩,⟨Z3005,(R Z6982 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R Z588 u11 11),Z4306,(R (R Z7658 u35 35) u85 85),(R Z588 u11 11)⟩,⟨(R u32 Z1573 32),Z5216,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),(R Z6465 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3260 u125 125),(R (R Z7125 u7 7) u89 89),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z761,Z4546,(R Z7831 u125 125),Z761⟩,⟨(R (R Z1814 u67 67) u115 115),Z5574,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2403 48),(R Z6721 u4 4),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3559,(R (R Z7241 u74 74) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u118 Z1137 118),Z4773,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1970 118),Z5871,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2719 113),(R (R Z6819 u4 4) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3854,(R Z7360 u11 11),Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36351 ok36351)
