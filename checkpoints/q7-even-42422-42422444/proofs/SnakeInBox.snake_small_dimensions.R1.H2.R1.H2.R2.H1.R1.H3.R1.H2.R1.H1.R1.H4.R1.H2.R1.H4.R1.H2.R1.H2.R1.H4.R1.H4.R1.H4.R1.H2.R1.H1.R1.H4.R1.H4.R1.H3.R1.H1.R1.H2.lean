import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s18554 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 1157554856941944858) (lf 1155209) (lf 1155209)) (node (lf 16174686353) (lf 1044928579018047530) (lf 16174686353) (lf 16174686353)) (lf 14832853205) (lf 3440961)) (node (node (lf 82209907429036952849072136) (lf 693629112761401352) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228341807) (lf 15906726091) (lf 3383707)) (node (node (lf 105014032031887) (lf 1071933684510769164) (lf 105014032031887) (lf 105014032031887)) (lf 7969930299079227113608) (lf 138555109834932) (lf 8855220874082240544808)) (node (node (lf 1417261) (lf 909811792090644506) (lf 1417261) (lf 1417261)) (lf 14027448525) (lf 2105473) (lf 8043699252721969889338))) (node (node (node (lf 1122313) (lf 1157552658723962918) (lf 1122313) (lf 1122313)) (node (lf 12416639143) (lf 1044942872669356082) (lf 12416639143) (lf 12416639143)) (lf 14967070927) (lf 3391821)) (node (node (lf 12147990677) (lf 1044909887320375304) (lf 12147990677) (lf 12147990677)) (lf 1056829) (lf 132507057873069) (lf 9297870667660967264284)) (node (node (lf 160532187676709) (lf 78070828908558) (lf 160532187676709) (lf 160532187676709)) (lf 59928551710789) (lf 136354878636214) (lf 7527091331768779194412)) (node (node (lf 8707709976289488486564) (lf 747687703600218148) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12544200349672429617172) (lf 3178765) (lf 9372026965513663807564))) (node (node (node (lf 900812294652559497) (lf 141303082745906) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622761) (lf 129749620506674) (lf 12416622761) (lf 12416622761)) (lf 9445732885817342951584) (lf 3309929)) (node (node (lf 10268876937) (lf 8559928838321111941132) (lf 10268876937) (lf 10268876937)) (lf 178126521434181) (lf 132507192090799) (lf 7896134290838605381660)) (node (node (lf 57727112241189) (lf 738671706104954900) (lf 57727112241189) (lf 57727112241189)) (lf 8117504253868195217548) (lf 8389615675) (lf 8855337970971087274030)) (node (node (lf 97318524477583) (lf 8707755005684329529380) (lf 97318524477583) (lf 97318524477583)) (lf 8120901717) (lf 3359007) (lf 9372081028500401651824))) (node (node (node (lf 3154255887) (lf 1157562559026380908) (lf 3154255887) (lf 3154255887)) (node (lf 1126004373065261226) (lf 9224281872839343685702) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 62129453998121) (lf 3252619)) (node (node (lf 1286173) (lf 7305676342096147333132) (lf 1286173) (lf 1286173)) (lf 57729259986953) (lf 132507192107241) (lf 7896107270340352737310)) (node (node (lf 8560118009301034123428) (lf 891794095583313940) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 113813078204559) (lf 14020102025499227422780) (lf 9372062977818008420398)) (node (node (lf 3288719377) (lf 91264968441894) (lf 3288719377) (lf 3288719377)) (lf 50033349713947) (lf 3522857) (lf 78070828769294)))) (node (node (node (node (lf 1220749) (lf 1157554857613033508) (lf 1220749) (lf 1220749)) (node (lf 1378133375436881971) (lf 882798990956462122) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 14832804045) (lf 3178821)) (node (node (lf 7674638256168252850312) (lf 738665109035188232) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8523341855) (lf 16040943787) (lf 3539327)) (node (node (lf 270365) (lf 666610815679496206) (lf 270365) (lf 270365)) (lf 8560262142083443753096) (lf 17114800359) (lf 9371765736944066543656)) (node (node (lf 59926403915789) (lf 1125984577425653786) (lf 59926403915789) (lf 59926403915789)) (lf 14027432137) (lf 2105599) (lf 8855364999165921312826))) (node (node (node (lf 40133852274697) (lf 141298653085738) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292327) (lf 909835981346619442) (lf 12819292327) (lf 12819292327)) (lf 17114587351) (lf 3391829)) (node (node (lf 12282224793) (lf 882780299258789896) (lf 12282224793) (lf 12282224793)) (lf 1564857) (lf 1135039063399415980) (lf 6420241642551826022428)) (node (node (lf 12148121765) (lf 1125977980355887118) (lf 12148121765) (lf 12148121765)) (lf 100344237589254090412032012) (lf 1693423836756377656) (lf 9371864818334892130348)) (node (node (lf 1433647) (lf 8781415881189735350308) (lf 1433647) (lf 1433647)) (lf 14832803989) (lf 3408145) (lf 9371909873022863589454))) (node (node (node (lf 42334217805837) (lf 141304022384690) (lf 42334217805837) (lf 42334217805837)) (node (lf 32439015923739) (lf 1071984262045827122) (lf 32439015923739) (lf 32439015923739)) (lf 1908967) (lf 3342701)) (node (node (lf 1269787) (lf 7305604284502109274124) (lf 1269787) (lf 1269787)) (lf 14295867589) (lf 140203773485263) (lf 8855401011470265925660)) (node (node (lf 89464347826477860678582280) (lf 8560036929110215540756) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1695823) (lf 8255135803) (lf 8855364992568851546158)) (node (node (lf 105015105904783) (lf 1062939679261343780) (lf 105015105904783) (lf 105015105904783)) (lf 14564384969) (lf 3522847) (lf 1157506477221642248))) (node (node (node (lf 95668115996815) (lf 630578720125583368) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107765) (lf 1126008766681727046) (lf 8389107765) (lf 8389107765)) (lf 1621361843598065704) (lf 3473785)) (node (node (lf 85837127663781805736230924) (lf 909804095509250060) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 114912455614661) (lf 132507057856689) (lf 9371873817837565493278)) (node (node (lf 8560118009301034107016) (lf 1125981278891032596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 122609439662223) (lf 16980598973) (lf 9372026952319524274228)) (node (node (lf 3288670225) (lf 1125991174495420454) (lf 3288670225) (lf 3288670225)) (lf 121510733373595) (lf 3309867) (lf 1157555955648282638)))) (node (node (node (node (lf 1613973) (lf 91270270042150) (lf 1613973) (lf 1613973)) (node (lf 12416622757) (lf 909820588720734250) (lf 12416622757) (lf 12416622757)) (lf 1826911) (lf 3342661)) (node (node (lf 46731190542357) (lf 747672310437429256) (lf 46731190542357) (lf 46731190542357)) (lf 17114325179) (lf 1941613) (lf 9372080975723843518480)) (node (node (lf 1319069) (lf 738668409717555214) (lf 1319069) (lf 1319069)) (lf 181424653697099) (lf 16711868599) (lf 7822347321140702724136)) (node (node (lf 130304812884139) (lf 909811792627712026) (lf 130304812884139) (lf 130304812884139)) (lf 14027399313) (lf 3219847) (lf 9298140900131284402234))) (node (node (node (lf 13490069641) (lf 1157554858015686698) (lf 13490069641) (lf 13490069641)) (node (lf 3825639465) (lf 1071965570347876402) (lf 3825639465) (lf 3825639465)) (lf 106390194915959185433296928) (lf 3318163)) (node (node (lf 12215107736) (lf 1044909887320637448) (lf 12215107736) (lf 12215107736)) (lf 2105533) (lf 1957999) (lf 9297942725255005323292)) (node (node (lf 3154452519) (lf 8707745986390446866446) (lf 3154452519) (lf 3154452519)) (lf 114912724082829) (lf 2040025) (lf 7822239238048180518958)) (node (node (lf 34637770743823) (lf 909817289648783396) (lf 34637770743823) (lf 34637770743823)) (lf 1540282755513507910) (lf 3293461) (lf 9372081009808703979598))) (node (node (node (lf 11611021453) (lf 1157554859894734918) (lf 11611021453) (lf 11611021453)) (node (lf 94905178124558541550665754) (lf 1126030756914511922) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040911047) (lf 3309935)) (node (node (lf 102815008792731) (lf 7305649320498383061004) (lf 102815008792731) (lf 102815008792731)) (lf 5302198343) (lf 9372026984762097385646) (lf 9372080982320913285148)) (node (node (lf 128104447402149) (lf 891794094777843732) (lf 128104447402149) (lf 128104447402149)) (lf 61028197556239) (lf 1144052860663447770) (lf 9371900848231422787630)) (node (node (lf 131404458746023) (lf 7231889380094826070054) (lf 131404458746023) (lf 131404458746023)) (lf 14564368537) (lf 3260709) (lf 1157552656979132428))) (node (node (node (lf 113261375897743) (lf 7231763262812585050120) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685107373) (lf 1071967769371230282) (lf 12685107373) (lf 12685107373)) (lf 136904835670185) (lf 3219847)) (node (node (lf 8117414157133615890572) (lf 1071933684510507020) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 128107132035271) (lf 9445818464107209818288) (lf 9298122870339612098590)) (node (node (lf 163831125213227) (lf 747682203894595610) (lf 163831125213227) (lf 163831125213227)) (lf 1712209) (lf 14093889002893577273406) (lf 7822347328837284118582)) (node (node (lf 11879702697) (lf 1044926379995054118) (lf 11879702697) (lf 11879702697)) (lf 138003407790235) (lf 3277107) (lf 1157518573057687578)))) (node (node (node (node (lf 581641) (lf 91264968343585) (lf 581641) (lf 581641)) (node (lf 12148056213) (lf 1125993373518938154) (lf 12148056213) (lf 12148056213)) (lf 8523604047) (lf 3244363)) (node (node (lf 10537345173) (lf 882780298319118344) (lf 10537345173) (lf 10537345173)) (lf 12819226783) (lf 68726792233005) (lf 9372080980121890029592)) (node (node (lf 29140078370853) (lf 765690007481827342) (lf 29140078370853) (lf 29140078370853)) (lf 128656686547147) (lf 15503909047) (lf 9371909852132142661672)) (node (node (lf 130304812884133) (lf 1125984577425915930) (lf 130304812884133) (lf 130304812884133)) (lf 1744981) (lf 3449251) (lf 9298122893429356281928))) (node (node (node (lf 92919001391241) (lf 108862456250418) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639157) (lf 1062960569982206002) (lf 12416639157) (lf 12416639157)) (lf 2105565) (lf 3490145)) (node (node (lf 1253401) (lf 8707908112678497615880) (lf 1253401) (lf 1253401)) (lf 2105505) (lf 69826438094895) (lf 9297978754052024352796)) (node (node (lf 126456052383911) (lf 1062927584633438222) (lf 126456052383911) (lf 126456052383911)) (lf 121509793849485) (lf 16711884985) (lf 8855274920576303972398)) (node (node (lf 91277957943850287122137102) (lf 1071946878650040356) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1761479) (lf 3293467) (lf 9372026971011221946454))) (node (node (node (lf 11611119757) (lf 141302814277714) (lf 11611119757) (lf 11611119757)) (node (lf 138001528610987) (lf 1062957271447388228) (lf 138001528610987) (lf 138001528610987)) (lf 15503777959) (lf 3441009)) (node (node (lf 119857371906203) (lf 7231871351402665394188) (lf 119857371906203) (lf 119857371906203)) (lf 126458200178887) (lf 111225898279995991999184944) (lf 7600878300367170224158)) (node (node (lf 128105521160359) (lf 1062930883168059412) (lf 128105521160359) (lf 128105521160359)) (lf 131405666967751) (lf 1144052309766652090) (lf 9371927869829187059758)) (node (node (lf 8781505959783715651726) (lf 8781415882289246978086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 51133398278219) (lf 3408169) (lf 1157518572252381198))) (node (node (node (lf 44531361898509) (lf 8559928836122088685576) (lf 44531361898509) (lf 44531361898509)) (node (lf 16980091061) (lf 1126027458379579474) (lf 16980091061) (lf 16980091061)) (lf 1117020816129196200) (lf 3441021)) (node (node (lf 10551960982613844549658) (lf 8707754992490189996044) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 128106595147913) (lf 1007667) (lf 9372080983420424912926)) (node (node (lf 102266259734699) (lf 7305676349792728727578) (lf 102266259734699) (lf 102266259734699)) (lf 5436448785) (lf 17114816735) (lf 9371900852629469298742)) (node (node (lf 11879686289) (lf 882798990016790570) (lf 11879686289) (lf 11879686289)) (lf 8389369941) (lf 3359035) (lf 1157533966220705818))))) (node (node (node (node (node (lf 1220745) (lf 1157555956453589018) (lf 1220745) (lf 1220745)) (node (lf 3691421747) (lf 1062942977795964970) (lf 3691421747) (lf 3691421747)) (lf 14832853197) (lf 3473729)) (node (node (lf 82209907429036952849055752) (lf 7305604282303086018568) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228309023) (lf 15906726059) (lf 3408255)) (node (node (lf 14966579343) (lf 1125976880844521484) (lf 14966579343) (lf 14966579343)) (lf 8560226109437932765320) (lf 16644735156) (lf 9150368779262130241576)) (node (node (lf 24741897609229) (lf 84667898675226) (lf 24741897609229) (lf 24741897609229)) (lf 14027448521) (lf 1056895) (lf 9298077849736501100602))) (node (node (node (lf 4899086345) (lf 1157554857747251238) (lf 4899086345) (lf 4899086345)) (node (lf 12416639143) (lf 1062957271447273522) (lf 12416639143) (lf 12416639143)) (lf 17114587355) (lf 3490125)) (node (node (lf 14295474325) (lf 1062924286098292744) (lf 14295474325) (lf 14295474325)) (lf 466993) (lf 132507057627309) (lf 9371657643955939688476)) (node (node (lf 99517413531813) (lf 1044913185855258638) (lf 99517413531813) (lf 99517413531813)) (lf 42336231399437) (lf 2039929) (lf 9371765739143089799212)) (node (node (lf 8707655931444491223180) (lf 765702099962249252) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14564368581) (lf 3244301) (lf 9372062994310682837068))) (node (node (node (lf 1155085) (lf 130849266090017) (lf 1155085) (lf 1155085)) (node (lf 16711622837) (lf 130849266352178) (lf 16711622837) (lf 16711622837)) (lf 1925351) (lf 3178861)) (node (node (lf 14563877013) (lf 666609714020384780) (lf 14563877013) (lf 14563877013)) (lf 178126521466949) (lf 140203907735783) (lf 9298086840443081441308)) (node (node (lf 57727649128485) (lf 747678905359712276) (lf 57727649128485) (lf 57727649128485)) (lf 8707800064226900869260) (lf 68727731871803) (lf 9150485876150976970798)) (node (node (lf 105015105904807) (lf 9224263839749136498724) (lf 105015105904807) (lf 105015105904807)) (lf 8120901705) (lf 3408159) (lf 9372081032898448162936))) (node (node (node (lf 43433863667727) (lf 1157562559160598638) (lf 43433863667727) (lf 43433863667727)) (node (lf 9224227824150619963546) (lf 1044943972181098566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 66527500509225) (lf 3408249)) (node (node (lf 15944730714125) (lf 765688907970199564) (lf 15944730714125) (lf 15944730714125)) (lf 57729259970569) (lf 132507192107217) (lf 9298059819944828796958)) (node (node (lf 8560081976655523119240) (lf 909808494092828692) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122609439694991) (lf 114852675792889672121417788) (lf 9372080992216517935150)) (node (node (lf 7583703087) (lf 1044926379994791974) (lf 7583703087) (lf 7583703087)) (lf 67626072694811) (lf 3162411) (lf 78073983287310)))) (node (node (node (node (lf 1351821) (lf 765703206922960934) (lf 1351821) (lf 1351821)) (node (lf 1482805) (lf 891806190211219498) (lf 1482805) (lf 1482805)) (lf 14832803997) (lf 3195205)) (node (node (lf 7674638256168252833928) (lf 738665111182671880) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325111) (lf 16846250187) (lf 9371765723749927010320)) (node (node (lf 270361) (lf 693632411296284686) (lf 270361) (lf 270361)) (lf 1663051) (lf 17114800343) (lf 8855337967672552390696)) (node (node (lf 90673421238059478307602444) (lf 7453376403172240179226) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 16174948557) (lf 2105597) (lf 9298086856935755857978))) (node (node (node (lf 40134926016521) (lf 1157533967294447658) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499303) (lf 108857154650162) (lf 1499303) (lf 1499303)) (lf 17114587343) (lf 3424597)) (node (node (lf 14429708441) (lf 891787498513547272) (lf 14429708441) (lf 14429708441)) (lf 1564849) (lf 1080994218401956012) (lf 7822203199355556839452)) (node (node (lf 98967590600869) (lf 7305793436785970806798) (lf 98967590600869) (lf 98967590600869)) (lf 100344827939109294114897932) (lf 13872528070709319761976) (lf 8855364991469339918380)) (node (node (lf 26941189349391) (lf 9224137738959569895460) (lf 26941189349391) (lf 26941189349391)) (lf 14295802005) (lf 3440913) (lf 9298140911126400680014))) (node (node (node (lf 1207006484530069517) (lf 1157552660737228868) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 67623924949035) (lf 1126027458379579442) (lf 67623924949035) (lf 67623924949035)) (lf 15638257863) (lf 3211631)) (node (node (lf 50031738724379) (lf 693631313932140556) (lf 50031738724379) (lf 50031738724379)) (lf 116561924391109) (lf 9372026984762366017710) (lf 9298122869240100470812)) (node (node (lf 89464347826477860678565896) (lf 765693303869227028) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 44535523106831) (lf 140204713140459) (lf 9298086850338686091310)) (node (node (lf 131404458746027) (lf 1071946878650302500) (lf 131404458746027) (lf 131404458746027)) (lf 14564384921) (lf 3178789) (lf 1157552656710696968))) (node (node (node (lf 113260302041231) (lf 8559919828922833928200) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107757) (lf 8781713137456840015942) (lf 8389107757) (lf 8389107757)) (lf 136905372803303) (lf 3506553)) (node (node (lf 103914386186389) (lf 76971317280780) (lf 103914386186389) (lf 103914386186389)) (lf 119310502125765) (lf 132507057660081) (lf 7896161313535881281566)) (node (node (lf 1400875) (lf 738675004639838234) (lf 1400875) (lf 1400875)) (lf 131405532684431) (lf 139105067180221) (lf 9372080995515052818484)) (node (node (lf 7583703081) (lf 882796791933206566) (lf 7583703081) (lf 7583703081)) (lf 138003542139035) (lf 3326251) (lf 1157562552718147598)))) (node (node (node (node (lf 1613989) (lf 91268122558502) (lf 1613989) (lf 1613989)) (node (lf 12416622741) (lf 1044928579018309674) (lf 12416622741) (lf 12416622741)) (lf 6376054863) (lf 3490121)) (node (node (lf 46732801187861) (lf 8560036922513145774088) (lf 46732801187861) (lf 46732801187861)) (lf 12819292335) (lf 68727060930637) (lf 9371765728147973521432)) (node (node (lf 1319065) (lf 747675606824828942) (lf 1319065) (lf 1319065)) (lf 181425459003467) (lf 17114652887) (lf 9298086847040151207976)) (node (node (lf 130303739125901) (lf 1044919782925287450) (lf 130303739125901) (lf 130303739125901)) (lf 16174948497) (lf 3252619) (lf 9371927876426256826426))) (node (node (node (lf 11342651529) (lf 1157555957527330858) (lf 11342651529) (lf 11342651529)) (node (lf 8120639541) (lf 1126008766681628722) (lf 8120639541) (lf 8120639541)) (lf 2105567) (lf 3375457)) (node (node (lf 14362591384) (lf 1062924286098554888) (lf 14362591384) (lf 14362591384)) (lf 1515697) (lf 69826572574799) (lf 9371729701549977747484)) (node (node (lf 3691372583) (lf 891790797048430606) (lf 3691372583) (lf 3691372583)) (lf 121509793849541) (lf 2039993) (lf 9297978763947629002798)) (node (node (lf 61026049810447) (lf 90165456814116) (lf 61026049810447) (lf 61026049810447)) (lf 14564384967) (lf 3326229) (lf 9298122900026426048596))) (node (node (node (lf 13758505101) (lf 1157562556476244038) (lf 13758505101) (lf 13758505101)) (node (lf 103916399583387) (lf 891820483862380612) (lf 103916399583387) (lf 103916399583387)) (lf 16040911015) (lf 3342703)) (node (node (lf 120409073885339) (lf 738667310205927436) (lf 120409073885339) (lf 120409073885339)) (lf 118211393167559) (lf 9372022478413690945710) (lf 7822176178857304195102)) (node (node (lf 97318121824393) (lf 909808493555761172) (lf 97318121824393) (lf 97318121824393)) (lf 61028197523471) (lf 1144052860663447738) (lf 9298122879135705120814)) (node (node (lf 131403384938639) (lf 765703201621360678) (lf 131403384938639) (lf 131403384938639)) (lf 16711885001) (lf 3309861) (lf 1157554856002420748))) (node (node (node (lf 1187857) (lf 7305550239107557474312) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 1126010965704982602) (lf 12685107357) (lf 12685107357)) (lf 1117024664621465800) (lf 3375485)) (node (node (lf 1302559) (lf 1125976880844259340) (lf 1302559) (lf 1302559)) (lf 114912455614601) (lf 9445818464106941382832) (lf 9371909846634584522782)) (node (node (lf 163831125229611) (lf 7231871359099246788634) (lf 163831125229611) (lf 163831125229611)) (lf 5436465225) (lf 115457138711704186097745982) (lf 9298086854736732602422)) (node (node (lf 11879702673) (lf 1062940778772971558) (lf 11879702673) (lf 11879702673)) (lf 999920078253801626) (lf 3359031) (lf 84665751052314)))) (node (node (node (node (lf 319503) (lf 91270270304294) (lf 319503) (lf 319503)) (node (lf 846777897163456660) (lf 891820483057057842) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989279) (lf 3260747)) (node (node (lf 99516339658901) (lf 891787497708077064) (lf 99516339658901) (lf 99516339658901)) (lf 17114325167) (lf 1639378441600868428) (lf 6715326497336932417564)) (node (node (lf 1315079681447624741) (lf 882783596854001678) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 128657491853515) (lf 139654621610198) (lf 9372026945722454507560)) (node (node (lf 130303739076749) (lf 6272640672762163413028) (lf 130303739076749) (lf 130303739076749)) (lf 46734814781461) (lf 3482023) (lf 9372026963314640552008))) (node (node (node (lf 110511187435657) (lf 108860308766770) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416639145) (lf 1071967769371164722) (lf 12416639145) (lf 12416639145)) (lf 1777873) (lf 3514795)) (node (node (lf 10330573028833030774804) (lf 639588116256112652) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 9445588753034933305504) (lf 1648379043718479918) (lf 9371765730346996776988)) (node (node (lf 126456052433063) (lf 1071934784022396942) (lf 126456052433063) (lf 126456052433063)) (lf 130305886871693) (lf 2056315) (lf 9150422825756193669166)) (node (node (lf 97318524510375) (lf 1125990074983792676) (lf 97318524510375) (lf 97318524510375)) (lf 5973401685) (lf 3375389) (lf 9372081014206750490710))) (node (node (node (lf 112711552966797) (lf 1157554862176436328) (lf 112711552966797) (lf 112711552966797)) (node (lf 138001528610971) (lf 1071964470836346948) (lf 138001528610971) (lf 138001528610971)) (lf 1908841) (lf 3482023)) (node (node (lf 981886983952629915) (lf 747674509460684812) (lf 981886983952629915) (lf 981886983952629915)) (lf 1646665) (lf 111225898279995991998988336) (lf 7822239229252087496734)) (node (node (lf 128104447402121) (lf 1071938082557018132) (lf 128104447402121) (lf 128104447402121)) (lf 114912858267791) (lf 2072701) (lf 9150666020136072118318)) (node (node (lf 8781505959783715618958) (lf 882796790993535014) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 51133398212635) (lf 3424553) (lf 141296774037518))) (node (node (node (lf 26939175854089) (lf 8707502788712033533960) (lf 26939175854089) (lf 26939175854089)) (node (lf 12684992669) (lf 1071986461069115474) (lf 12684992669) (lf 12684992669)) (lf 1117024664621220008) (lf 3473789)) (node (node (lf 10551960982613844549646) (lf 909804096046317580) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 128106595131529) (lf 679987) (lf 6862972514117985091624)) (node (node (lf 128654538801323) (lf 765696604551594010) (lf 128654538801323) (lf 128654538801323)) (lf 7583965257) (lf 17114816703) (lf 9372026953419035902006)) (node (node (lf 16174686381) (lf 891806189405749290) (lf 16174686381) (lf 16174686381)) (lf 6241820701) (lf 3350935) (lf 1157536165243994138))))) (node (node (node (node (node (lf 1351817) (lf 1157562553523453978) (lf 1351817) (lf 1351817)) (node (lf 3959857203) (lf 1071950177184923690) (lf 3959857203) (lf 3959857203)) (lf 16980353243) (lf 3522881)) (node (node (lf 79724190736521) (lf 693629114908885000) (lf 79724190736521) (lf 79724190736521)) (lf 8523341879) (lf 16846282987) (lf 3441023)) (node (node (lf 8191210140627843104910) (lf 666610813532012558) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8560262138234951729288) (lf 16913170612) (lf 9297942731852075089960)) (node (node (lf 59926403964965) (lf 1044919782925025306) (lf 59926403964965) (lf 59926403964965)) (lf 16174948559) (lf 1056893) (lf 9371864826031473524794))) (node (node (node (lf 4899282953) (lf 1157555957258895398) (lf 4899282953) (lf 4899282953)) (node (lf 1515703) (lf 1071964470836232242) (lf 1515703) (lf 1515703)) (lf 14967070879) (lf 3227987)) (node (node (lf 117110136348821) (lf 1071931485487251464) (lf 117110136348821) (lf 117110136348821)) (lf 96718788214909369626001440) (lf 139104127393965) (lf 7895963154052764991516)) (node (node (lf 11611218085) (lf 1062927584633176078) (lf 11611218085) (lf 11611218085)) (lf 59928551710733) (lf 1693423836756508760) (lf 8043618180232095678508)) (node (node (lf 8707709974640019669132) (lf 7305676355290286866468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14564368533) (lf 3293453) (lf 9372081008709192351820))) (node (node (node (lf 24740957921293) (lf 130850541649970) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416524441) (lf 137447141425202) (lf 12416524441) (lf 12416524441)) (lf 1917158) (lf 3244397)) (node (node (lf 14563877001) (lf 666609716167868428) (lf 14563877001) (lf 14563877001)) (lf 117111747322053) (lf 132507192058063) (lf 7896161312436369653788)) (node (node (lf 57728185999397) (lf 7231871355800711905300) (lf 57728185999397) (lf 57728185999397)) (lf 8707854107422429315212) (lf 8523833435) (lf 9371846805035894243374)) (node (node (lf 96218744414351) (lf 909817290185850916) (lf 96218744414351) (lf 96218744414351)) (lf 8120901657) (lf 3440927) (lf 141296371245064))) (node (node (node (lf 113811198713999) (lf 5239505895649074839560) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 1062958370959016006) (lf 4094124085) (lf 4094124085)) (lf 1621361844068098120) (lf 3424633)) (node (node (lf 85837127663781805736280084) (lf 882782497342373900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 99135754527527676485877768) (lf 132507192107185) (lf 7896134291938117009438)) (node (node (lf 8560118005452542083208) (lf 1044916484390404116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 131405532717199) (lf 14020102025498287898684) (lf 9371765743541136310324)) (node (node (lf 3288702993) (lf 1062940778772709414) (lf 3288702993) (lf 3288702993)) (lf 67626072629275) (lf 3195179) (lf 1157552657113350158)))) (node (node (node (node (lf 1613965) (lf 1157518573862993958) (lf 1613965) (lf 1613965)) (node (lf 29140480991253) (lf 8707755008982864412714) (lf 29140480991253) (lf 29140480991253)) (lf 16980353229) (lf 3227973)) (node (node (lf 1220629) (lf 6272640657369000624136) (lf 1220629) (lf 1220629)) (lf 12819325103) (lf 16846250155) (lf 9371864802941729341456)) (node (node (lf 270353) (lf 693632413443768334) (lf 270353) (lf 270353)) (lf 50033081294923) (lf 16711999703) (lf 9371846801737359360040)) (node (node (lf 130304007577771) (lf 891797394118197274) (lf 130304007577771) (lf 130304007577771)) (lf 14027432081) (lf 2105593) (lf 9371873833230728282170))) (node (node (node (lf 40134926082057) (lf 1157536166317735978) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655849) (lf 1044943972181000242) (lf 3825655849) (lf 3825655849)) (lf 14966972575) (lf 3359063)) (node (node (lf 14429905049) (lf 909801897023062024) (lf 14429905049) (lf 14429905049)) (lf 2105535) (lf 1135037413930401964) (lf 7895990175650529263644)) (node (node (lf 1368103) (lf 7453367389375915655182) (lf 1368103) (lf 1368103)) (lf 114912724082885) (lf 13872528070709319761976) (lf 9372026947921477763116)) (node (node (lf 25841409253391) (lf 882795691481907236) (lf 25841409253391) (lf 25841409253391)) (lf 990910679573102740) (lf 3457297) (lf 9371927887421373104206))) (node (node (node (lf 1207006484530167821) (lf 108862456348742) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 67623924949019) (lf 1071986461069115442) (lf 67623924949019) (lf 67623924949019)) (lf 15638257831) (lf 3244399)) (node (node (lf 1270064576834273307) (lf 9224065668171392303116) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1630279) (lf 8855513644349823500462) (lf 9371909845535072895004)) (node (node (lf 97318121824421) (lf 765693306016710676) (lf 97318121824421) (lf 97318121824421)) (lf 61028197556295) (lf 139105067032763) (lf 9371873826633658515502)) (node (node (lf 131403384971407) (lf 1125990074984054820) (lf 131403384971407) (lf 131403384971407)) (lf 14564368585) (lf 3195173) (lf 1157554855733985288))) (node (node (node (lf 113261375783055) (lf 5682236760618164142088) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107741) (lf 1044946171204354122) (lf 8389107741) (lf 8389107741)) (lf 136905372803241) (lf 3539321)) (node (node (lf 8117414157133615939732) (lf 1044912086343630860) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 128106595147973) (lf 9445818464107210014928) (lf 9298113863140357341214)) (node (node (lf 32438747504683) (lf 7305649328194964455450) (lf 32438747504683) (lf 32438747504683)) (lf 8781650092566125297862) (lf 16980484285) (lf 9371846809433940754486)) (node (node (lf 7583703057) (lf 891803991187963942) (lf 7583703057) (lf 7583703057)) (lf 138003676356811) (lf 3506477) (lf 1157552657516003348)))) (node (node (node (node (lf 122889) (lf 141298384650278) (lf 122889) (lf 122889)) (node (lf 12685058213) (lf 1062942977796227114) (lf 12685058213) (lf 12685058213)) (lf 8523604055) (lf 3162443)) (node (node (lf 1243022086335823893) (lf 765686706799460360) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 12819292319) (lf 68727060930605) (lf 9371864807339775852568)) (node (node (lf 1319057) (lf 747675608972312590) (lf 1319057) (lf 1319057)) (lf 181425459019851) (lf 17114652855) (lf 9371873823335123632168)) (node (node (lf 130304007577765) (lf 1062934181703204890) (lf 130304007577765) (lf 130304007577765)) (lf 6107603027) (lf 3350935) (lf 8855355999663247949896))) (node (node (node (lf 13490135177) (lf 1157562554597195818) (lf 13490135177) (lf 13490135177)) (node (lf 8120639529) (lf 111056177938482) (lf 8120639529) (lf 8120639529)) (lf 1810649) (lf 3408225)) (node (node (lf 14362787992) (lf 1071931485487513608) (lf 14362787992) (lf 14362787992)) (lf 2105529) (lf 69826572574767) (lf 7822239228152575868956)) (node (node (lf 1324087980348211239) (lf 909805195557945358) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 130305886871749) (lf 16712016089) (lf 7600896323561772761134)) (node (node (lf 61026049777679) (lf 1044925280483164196) (lf 61026049777679) (lf 61026049777679)) (lf 14564384967) (lf 3408153) (lf 9372026969911710318676))) (node (node (node (lf 95118293082253) (lf 1157555959674814538) (lf 95118293082253) (lf 95118293082253)) (node (lf 138001394393259) (lf 8707755023276515573828) (lf 138001394393259) (lf 138001394393259)) (lf 1892551) (lf 3375473)) (node (node (lf 120409073901723) (lf 6272640659568023879692) (lf 120409073901723) (lf 120409073901723)) (lf 126457663258823) (lf 1974385) (lf 9297915704756752678942)) (node (node (lf 128104984289447) (lf 81369363791892) (lf 128104984289447) (lf 128104984289447)) (lf 114912858300615) (lf 1144052860663316666) (lf 9371909855430677545006)) (node (node (lf 8781505959783715651750) (lf 8560054953404329705510) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564270233) (lf 3326245) (lf 1157562552583929868))) (node (node (node (lf 9346855575561) (lf 7453124191697502322696) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 1062977062656868434) (lf 16980091067) (lf 16980091067)) (lf 1117024664621465768) (lf 3391869)) (node (node (lf 52228882915343) (lf 882782498282045452) (lf 52228882915343) (lf 52228882915343)) (lf 128107668906183) (lf 9445818463007429755056) (lf 9298239963929923944478)) (node (node (lf 129204361732267) (lf 747682206042079258) (lf 129204361732267) (lf 129204361732267)) (lf 7583965263) (lf 14093889002892771967038) (lf 9371873831031705026614)) (node (node (lf 16174686383) (lf 1071947978161930278) (lf 16174686383) (lf 16174686383)) (lf 1126021967399051418) (lf 3424567) (lf 84671052791834)))) (node (node (node (node (lf 581647) (lf 91268122820646) (lf 581647) (lf 581647)) (node (lf 1499191) (lf 909834881834975282) (lf 1499191) (lf 1499191)) (lf 8523603999) (lf 3293515)) (node (node (lf 117108525703317) (lf 909801896485994504) (lf 117108525703317) (lf 117108525703317)) (lf 516153) (lf 1639371844329504812) (lf 7822131141761518780444)) (node (node (lf 160531650773029) (lf 891790796242960398) (lf 160531650773029) (lf 160531650773029)) (lf 128657491869899) (lf 139654621610166) (lf 9372080988917983051816)) (node (node (lf 130304812884109) (lf 747687701452734500) (lf 130304812884109) (lf 130304812884109)) (lf 48933972254741) (lf 3514795) (lf 9372081006510169096264))) (node (node (node (lf 110512261177481) (lf 141300532297778) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639129) (lf 1126010965704917042) (lf 12416639129) (lf 12416639129)) (lf 2105561) (lf 3211625)) (node (node (lf 10330573028833030774792) (lf 7231763265011608305676) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1613893) (lf 1648386740299874350) (lf 7896107269240841109532)) (node (node (lf 1384489) (lf 1125977980356149262) (lf 1384489) (lf 1384489)) (lf 130306155323589) (lf 69827377979483) (lf 9297996778346138517550)) (node (node (lf 97318524510351) (lf 882795692421578788) (lf 97318524510351) (lf 97318524510351)) (lf 8120901719) (lf 3391773) (lf 9372026973210245202010))) (node (node (node (lf 918828892453732493) (lf 1157562558757945448) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 138001260044443) (lf 1126007667170099268) (lf 138001260044443) (lf 138001260044443)) (lf 66528037642313) (lf 3506545)) (node (node (lf 119859250954395) (lf 8707610877302113878028) (lf 119859250954395) (lf 119859250954395)) (lf 57729259987013) (lf 111225898279995991730552880) (lf 9297978755151535980574)) (node (node (lf 128104447385737) (lf 1125981278890770452) (lf 128104447385737) (lf 128104447385737)) (lf 122609439695047) (lf 68727731888189) (lf 9298239972726016966702)) (node (node (lf 8781505959233624260750) (lf 891803990382493734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 52232909840411) (lf 3457321) (lf 1157533965415399438))) (node (node (node (lf 44531361898505) (lf 666607514997129224) (lf 44531361898505) (lf 44531361898505)) (node (lf 16980091053) (lf 1126029657402867794) (lf 16980091053) (lf 16980091053)) (lf 16040960235) (lf 3506557)) (node (node (lf 10671579279) (lf 1044912086343893004) (lf 10671579279) (lf 10671579279)) (lf 128107132035209) (lf 16913465556) (lf 7379481348182792060968)) (node (node (lf 128655344107691) (lf 882790193923768346) (lf 128655344107691) (lf 128655344107691)) (lf 5436416017) (lf 140204578824383) (lf 9372062982216054931510)) (node (node (lf 11879653521) (lf 909820588183666730) (lf 11879653521) (lf 11879653521)) (lf 8389369933) (lf 3375425) (lf 141297579606042))))) (node (node (node (node (node (lf 1613961) (lf 1157552658589745188) (lf 1613961) (lf 1613961)) (node (lf 3959873587) (lf 1125993373518676010) (lf 3959873587) (lf 3959873587)) (lf 14832853149) (lf 3547567)) (node (node (lf 7674638256168252850316) (lf 6272631650169745866760) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8523341871) (lf 16040943819) (lf 3506559)) (node (node (lf 270367) (lf 7231790287708884205582) (lf 270367) (lf 270367)) (lf 8560262142083443769480) (lf 138555109834932) (lf 9297978760649094119464)) (node (node (lf 59926403964941) (lf 1062934181702942746) (lf 59926403964941) (lf 59926403964941)) (lf 14027448465) (lf 1056881) (lf 8043708259921224646714))) (node (node (node (lf 22541666230281) (lf 1157562554328760358) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819292327) (lf 1126007667169984562) (lf 12819292327) (lf 12819292327)) (lf 14967038159) (lf 3277139)) (node (node (lf 14295670933) (lf 1125974681821003784) (lf 14295670933) (lf 14295670933)) (lf 1564861) (lf 1135039063399416012) (lf 9371702679952213475356)) (node (node (lf 12148088997) (lf 1071934784022134798) (lf 12148088997) (lf 12148088997)) (lf 59928551661581) (lf 1693423836756508728) (lf 8855355984270085161004)) (node (node (lf 8707709976289488437388) (lf 765702102109732900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832804037) (lf 3326221) (lf 9298122896727891165262))) (node (node (node (lf 42333143965709) (lf 141303216980018) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 1062977062656868402) (lf 1531963) (lf 1531963)) (lf 16040927463) (lf 3309933)) (node (node (lf 7969822190145161560200) (lf 693631311784656908) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 14295834821) (lf 132507191861423) (lf 9371900838335818137628)) (node (node (lf 57727112224777) (lf 747678907507195924) (lf 57727112224777) (lf 57727112224777)) (lf 8707854109071898083468) (lf 69827243499579) (lf 9371864819434403758126)) (node (node (lf 131403384971431) (lf 1044925280483426340) (lf 131403384971431) (lf 131403384971431)) (lf 14564384981) (lf 3490079) (lf 1157502079175065608))) (node (node (node (lf 113811198828687) (lf 630578717978099720) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 1071965570347974726) (lf 8389107771) (lf 8389107771)) (lf 1621357445551554600) (lf 3449251)) (node (node (lf 85837127663781805736280076) (lf 891789696731332620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 99135754527527676485861384) (lf 132507057856721) (lf 9298086841542593069086)) (node (node (lf 8560118009301034123400) (lf 1071938082557280276) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 131406606491847) (lf 16980599021) (lf 9371864822732938641460)) (node (node (lf 7583703085) (lf 1071947978161668134) (lf 7583703085) (lf 7583703085)) (lf 138003542139083) (lf 3244331) (lf 1157554856136638478)))) (node (node (node (node (lf 1351829) (lf 91262820859937) (lf 1351829) (lf 1351829)) (node (lf 33538661720085) (lf 9224263843047671382058) (lf 33538661720085) (lf 33538661720085)) (lf 14832738461) (lf 3293509)) (node (node (lf 29139004497941) (lf 747672308289945608) (lf 29139004497941) (lf 29139004497941)) (lf 12819325087) (lf 15772246187) (lf 9372026932528314974224)) (node (node (lf 1319071) (lf 738668407570071566) (lf 1319071) (lf 1319071)) (lf 1486237360290627659) (lf 16711999671) (lf 9371864816135868874792)) (node (node (lf 103915460059277) (lf 9224263834251578359834) (lf 103915460059277) (lf 103915460059277)) (lf 16174948553) (lf 2105585) (lf 8855419042361449857082))) (node (node (node (lf 11342585993) (lf 1157552658992398378) (lf 11342585993) (lf 11342585993)) (node (lf 8120639543) (lf 1062958370958917682) (lf 8120639543) (lf 8120639543)) (lf 778329) (lf 3424599)) (node (node (lf 14429905055) (lf 8560199052099731406856) (lf 14429905055) (lf 14429905055)) (lf 1548465) (lf 1135039063399170220) (lf 8855220867485170778140)) (node (node (lf 30239724216359) (lf 882783597793673230) (lf 30239724216359) (lf 30239724216359)) (lf 130306155323595) (lf 2040041) (lf 9372080991117006307372)) (node (node (lf 61026049810471) (lf 891802890870865956) (lf 61026049810471) (lf 61026049810471)) (lf 1761367) (lf 3522833) (lf 9298239990318203011150))) (node (node (node (lf 10537279629) (lf 141300532396102) (lf 10537279629) (lf 10537279629)) (node (lf 67623924883483) (lf 1126029657402867762) (lf 67623924883483) (lf 67623924883483)) (lf 1958119) (lf 3285391)) (node (node (lf 1270064576834289691) (lf 738667308058443788) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 47834058006599) (lf 9372026984762365821102) (lf 9372026939125384740892)) (node (node (lf 101716168335525) (lf 882786895388885012) (lf 101716168335525) (lf 101716168335525)) (lf 43435743043599) (lf 140204578660539) (lf 9298113871936450363438)) (node (node (lf 105015105872015) (lf 765703199473877030) (lf 105015105872015) (lf 105015105872015)) (lf 16711885013) (lf 3227941) (lf 1157516373094875148))) (node (node (node (lf 927837191354318991) (lf 639585917232857096) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107381) (lf 1062960569982271562) (lf 12685107381) (lf 12685107381)) (lf 132506789159081) (lf 3187075)) (node (node (lf 8117414157133615939724) (lf 1062926485121548300) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 110514274869385) (lf 9445818464107210014896) (lf 8855401012569777553438)) (node (node (lf 163830319906859) (lf 738675006787321882) (lf 163830319906859) (lf 163830319906859)) (lf 8781650092566125265038) (lf 2089087) (lf 9371864823832450269238)) (node (node (lf 11879702701) (lf 909818389697478694) (lf 11879702701) (lf 11879702701)) (lf 138003676356763) (lf 3457327) (lf 1157516374034399258)))) (node (node (node (node (lf 319497) (lf 1157536166049300518) (lf 319497) (lf 319497)) (node (lf 12685058197) (lf 1071950177185185834) (lf 12685058197) (lf 12685058197)) (lf 6376054815) (lf 3195211)) (node (node (lf 1243039680132513813) (lf 765686708946944008) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 17114325175) (lf 62129722466349) (lf 9372026936926361485336)) (node (node (lf 1351717) (lf 765690005334343694) (lf 1351717) (lf 1351717)) (lf 120410416455883) (lf 17114521783) (lf 9371900844932887904296)) (node (node (lf 130304007577741) (lf 1071941381092163610) (lf 130304007577741) (lf 130304007577741)) (lf 1522266157846528083) (lf 3416479) (lf 9371864833728054919240))) (node (node (node (lf 13490266249) (lf 108856349179937) (lf 13490266249) (lf 13490266249)) (node (lf 8120639513) (lf 1044946171204288562) (lf 8120639513) (lf 8120639513)) (lf 1810641) (lf 3440993)) (node (node (lf 14362787998) (lf 1125974681821265928) (lf 14362787998) (lf 14362787998)) (lf 2105521) (lf 62129856700463) (lf 7896026204447548293148)) (node (node (lf 126455515512999) (lf 1044913185855520782) (lf 126455515512999) (lf 126455515512999)) (lf 130306960629963) (lf 16712016057) (lf 8043618181331607306286)) (node (node (lf 61027123585039) (lf 1062939679261081636) (lf 61027123585039) (lf 61027123585039)) (lf 14967038151) (lf 3490073) (lf 9372081013107238862932))) (node (node (node (lf 112711552868493) (lf 1157562556744679498) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001394393243) (lf 1044942872669470788) (lf 138001394393243) (lf 138001394393243)) (lf 1892519) (lf 3408241)) (node (node (lf 102265185861787) (lf 747674507313201164) (lf 102265185861787) (lf 102265185861787)) (lf 126458200129735) (lf 62129856946281) (lf 7379517371482252951582)) (node (node (lf 101716168335497) (lf 1044916484390141972) (lf 101716168335497) (lf 101716168335497)) (lf 114912858300559) (lf 1135045110511911098) (lf 9298140893534214635566)) (node (node (lf 8781442908838841073806) (lf 8707628905994274553894) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1794139) (lf 3211559) (lf 1157516373229092878))) (node (node (node (lf 26939175854093) (lf 639585919380340744) (lf 26939175854093) (lf 26939175854093)) (node (lf 12685058221) (lf 1071984262045827154) (lf 12685058221) (lf 12685058221)) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 10551816850933027127310) (lf 891789697536802828) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 119310502125705) (lf 1007699) (lf 9372026940224896368670)) (node (node (lf 129205167038635) (lf 765696602404110362) (lf 129205167038635) (lf 129205167038635)) (lf 7583965261) (lf 17114816751) (lf 9298113876334496874550)) (node (node (lf 11879686313) (lf 1125991174495682598) (lf 11879686313) (lf 11879686313)) (lf 9224371956933029609626) (lf 3522871) (lf 141297579343898)))) (node (node (node (node (lf 581671) (lf 141298384912422) (lf 581671) (lf 581671)) (node (lf 1396149973103861798) (lf 107757643006002) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14967070935) (lf 3342667)) (node (node (lf 117110136316053) (lf 74772294025224) (lf 117110136316053) (lf 117110136316053)) (lf 516145) (lf 1639378441399271468) (lf 7895918118056491204636)) (node (node (lf 160532187643941) (lf 909805195020877838) (lf 160532187643941) (lf 160532187643941)) (lf 1679437) (lf 139654621479094) (lf 9297942734051098345516)) (node (node (lf 6936768500368374268044) (lf 7305658340891777351716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12544200349672429731860) (lf 3547567) (lf 9371927886321861476428))) (node (node (node (lf 110512261243017) (lf 141302814277682) (lf 110512261243017) (lf 110512261243017)) (node (lf 16711622839) (lf 127550328815666) (lf 16711622839) (lf 16711622839)) (lf 2105553) (lf 3228009)) (node (node (lf 84628054252200188107194376) (lf 639588118403596300) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 178125984563269) (lf 140203907735787) (lf 9371864809538799108124)) (node (node (lf 22542605918217) (lf 8707908115977032499214) (lf 22542605918217) (lf 22542605918217)) (lf 130306960629957) (lf 69827377979451) (lf 9371783754641110941742)) (node (node (lf 131403519221931) (lf 891802891676336164) (lf 131403519221931) (lf 131403519221931)) (lf 5973385289) (lf 3490077) (lf 9372063014101892137072))) (node (node (node (lf 1171471) (lf 1157555961956515948) (lf 1171471) (lf 1171471)) (node (lf 855787295844155546) (lf 909835981883523142) (lf 855787295844155546) (lf 855787295844155546)) (lf 66528037642281) (lf 3539313)) (node (node (lf 119859250970779) (lf 765688905822715916) (lf 119859250970779) (lf 119859250970779)) (lf 40136939708425) (lf 111225898279994892218925104) (lf 9371765731446508404766)) (node (node (lf 6789194545579406164104) (lf 882786896328556564) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 131405532717255) (lf 14020102025499227553884) (lf 9372026949020989390894)) (node (node (lf 3288719401) (lf 909818389160411174) (lf 3288719401) (lf 3288719401)) (lf 67626072694859) (lf 3506473) (lf 1157536164438687758))) (node (node (node (lf 82209907429036952849072140) (lf 666607517144612872) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564735) (lf 1126030756914511954) (lf 1564735) (lf 1564735)) (lf 16846266603) (lf 3359103)) (node (node (lf 14966579355) (lf 1062926485121810444) (lf 14966579355) (lf 14966579355)) (lf 8560262142083443769540) (lf 16913465524) (lf 7822203205952626606120)) (node (node (lf 128655344124075) (lf 891797393312727066) (lf 128655344124075) (lf 128655344124075)) (lf 7583965201) (lf 9445881521099197104318) (lf 9372080996614564446262)) (node (node (lf 16174686377) (lf 93463991697450) (lf 16174686377) (lf 16174686377)) (lf 8389369885) (lf 3408193) (lf 1157552657918656538))))))
set_option maxRecDepth 524288 in
private def p18554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b940918021034e0154349809f0435015602185890b1e1dec2c6877d013a1db422e83c306f6160411b852d0cca166402b810b0b561aec02a868b03da020a02bc0430b12163c3bd858d0efa02743b6845d0786162c3bf858115f601fc249868b00ae1dba07ac4d9073216242c7877b0b1a1df404e876d08ba0f0c04d858b0efe10fc21c885b092a124c391876f01ea0d1c021805700b61a2c35d807f046a08cc38487650246046a07ac5890b1e1dec2c5877f013616343be809d0eda117442d84930ede125439184d907860ad415883ab01ea010c02b805b0d161aec03f84ff046a1c24091821a81eb16242c7877b0b1a1df404e876d08ba1fb42c5877f0136216c249876f092a1c8c21e843905720adc15a82b1034e03c435d80f50d260dde2f580c681eb045c2c4858f0ef616343be809d0eda11741e18581046e023c29687650cd2048c2cd87090bba07ac016814a813b16342c584fd058e16242c7877b0b161dfc07a876f09260274010809b087e0ae415b83770a0e022c3e9868b008e028c35d450780120dde21e843907590a8e554847481eb026c21f843909b20b141a3843d08720b1400483ac80ff162c2c4877f04da0ffc2c7877b06fe07b4086858d0efa160415c852d0cc619942cb85990b7a16ac31b80e700fe10c406480f500be2b8c36f409d813616242c6877d0b1e1dec2c5877f087e10f415b82b5013a116c22f870905461f341848169092a124c391876f02460b1428342a38b12163c3bd858d0efa027422f80370e11027604d85890b1e1dec2c5877f087e10f421c8377092a124c391876f09b20a8c1a3804300ae016c34586bb021a07b41ff826d013a16a42cb85bd01d202341d644d98b1a162c27e409d8086015c345810d01390dde2c4858d0efa026c3e68af510b60be417d858f0ef62bc41bb86590b32176c42884d9078a1a4c01f8709003e052257ac235046e1c2401f869289b3026c3e6885b05f20bec2c4858f0ef62bc41bb86590b3219942c6877d0b0214b21bbc09b0b12163c3bd8581087e10e421984df09b20ddc1ba837f09621dbc3ba868b068e02141b74af183d607b4384803d0d150a8e04d85890b1e1dec2c5877f058a1dbc24987cd05f6216a04ec37f0105026e57885890b1a1df42c7858b087a10e4253809b07820f0c1e287790eda1a4c16283ad013e13fa04dcafd011a2bd424885890b1a1df42c7877b0b161dfc2c0843f05720adc04d86bb02120ffc1368afb0aca0a8c11a82370cea19f438486930b2e167432b85bf09be03a41bd837f00861db4345803f0115026e57e808d0b1e162c57884a709522bd424885890b1a1df43bd858115fe14b433186650cd6165c2cc859d0cea19642db809b0d26042c05f802115f21a2c0f6837f09bd026e2c585890efe160404e809b0ef21d941fc82690ac92bfe11b82330d26026c3b24afd8b1e162c57884a70952162421c82b905622bf435d805b01e12bf657a84910b1216343be858f0ef6162c3bf8581087a0ae415a83ff04da159457d8675054608d411b85970e121a4c32b80c709be00fc1bd876c95f709b41ff852d0aca198c33bc6770ce92be621f82b9056e015c0454af78baa0b0a403c20b09fd17563088a890241046e403884b0baa046a55ac5d30c1f18c430745d58baa2ad41614af595e216242c6877d0b1e1dec2c5843f087a116c22f845d0e121db425484a709fa2bd416282fe8cf3199c33c4af58b1a162c15b82b5088a13fc22c8af382460582578c58d0886162428e482f907e20bc125885c9063032c2a1880489a320c43e981831011133e2688443099d2bbe429834d10c52bb622882d895d703f406c4ae9887e10f400680010611211e27c884695cf163c2c58483094d2b960fb812302bd2b8e156843302092b8621885710cfe18ca27ac58f071e13d256fc58f09e92b762ff82a495b7135c25d4639824605a2311c52b0b3219922f6c111081e016c077432b8b3a18e4218418b87fa12640c5832b0bda18ec311467f8d0219fa56cc45908892b5e23f84ac95ab11fc569c45708892b460fb82770246067a567c48d08892b3623f84448afb15f4265480b9016203415d4abb8516097a2c8c59115752b2e1888a9d02e12b262428ac2958f11442224ac589122b0e22784449583123c18e45f98d0217e255fc485088915d62c185748c5b1a04316466f8bc6190e3378642957b2a741894abb8bca05ba55cc4550a4112d62c7858b0b121ec425a87ae956f06bc0da87d88ebf163c2c585890ec61d7c24987468bd710fc21c800700020d1a2cac5950bd52ad62ca861095670c5430cca9d02e5179e33086188b27179c08e85930b9d2a262ca85d48c9f2a24327844495630614557c1211557172c2f1464f8c9e115400f883c8c9f2aac27d8455003e213a313c64f0c4d2ab60d7816e95572a242224aa98b1e163421f843d08960c0423d4aa781c6025a2e5c66f0b95168633785a08be3193c2f84aa5803e20aa551ca9b06292a861908313153f2a5415f4a9d8bd22a6e318861c95270c841894a898b1616242458a891526155254cc321152f0c4c1618a958c2a18263378608952710e421983f2951312345444a9183120c94547c0e300992a3619082c2951716342c584fe95130ac4156825e950f19842f345d78ce2175a542c1af02e52a0e22b851c95030dec0f5846109b9) (ReplayFast.packedGroup 6 0x16242c787c104da04240db858d0f7e160421f843d05720adc2da866300ee1da401c8697078a08dc05e80bb0042024404587b50d1e009c014871b0f36015408b81230e5a011403c83fd061101e60f282bd058a01641bc818a80ab160415b82b507fa05a201cc663036e16242c6858f0f7e160421f82b9056e01ec3dc83bd00aa1a3c045810b00721c6c11a852a80ab16242c6858f0f7e01ec3dc83bd0c6a170c2c587c107fe04240db8581013e0a7411a822f0e36015404380a901821bdc20b843101f601f403c87c6813f16242c7807b0f72198c2c4858d0b1e1efc1de84de810f0ae415a843d0066031a03dc5890b1e01dc3b486630bfe162c3e0826d021206dc2c687bf0b0210fc15c82b7015602b437b8055045e0a0c152807b0182027c04587b50d1e0f040f481e50a5a1c6c396845b02f101ee2c4858f0b8604240db858d0f7e10fc21e82b9056e0ad4063807b04661a3c01c8087021611ec02f87ed0fa2038c07b42338b1e16240f480330e3501ee2c78589007600fc34781e90e3501de2ff85c30b6a162c2c4858f0f8209b408481b70b1a1efc2c0843f05720adc11984dd0d2e141c21783bd0f7202ac05686f700aa0a0c15280fb00be021c347807b0b1e162414f807701f602ac37b407b8b12163c2c687bf0a0e0f0c3cd83bd0f7210bc2da84dd0d2e08cc2ff85c30b161f041368109036e160405580ad0dee015414182a501f607a403d871b007e1f1a283c5890b1e16343df82330cc6137e2c08528821700e401d810a89bb08cc08483c5011e02ea0dbc4dd045606da26ec1b70b12163454144d18c020a920dbc58f036e163421f843d056e0ad40058001001a057c0688ae90602112c23a4497889211ca1fec45b0a550dde1f287bc8547167c2fb426b8366209210cc6810be506de21e82b9056a002400080c6834312442b2411984da03a2085c58f0b12042c22e81188217163c2c4810b0f3505e615b82b50c7105de0a5863282eb166c2d6414b8d021702092c6790c5503be2c6858908aa0ee428d40a58b1e162c2c480a501de1f02053c58d0b1613fc05384fc8233118c38d410b88be1c32077c4970e5d02762c7858b056e0ac404e84ae814b163c2c480a481a3163c2c6847b0b121efc34b871b0f36118c01687ca814b124c24c872c80eb01d415f409b858601d655a811e80b3026c09280a50b12162c3d2858f0f42163421c82b9056e0ac402c8075034e1ca424a87d30f9a000c07886bf008a1a34017803108f501d602c809b08b602942c685890f46162c3d2858f0f42160421e82b9056a010c00080090f9a1f1406384950d2a1ca41e2823700a214b4346866d03da0dfc041859f0b5d016604d845b0b1a16243d1858b0f4a163c3d08581087a0ae415a802100ea00240638695078a08dc02c868d00a2013c39486bf092a2bea02cc58d0b121e8c15c82b5004210f403a8009018e1a5411b83c50216026c15b812502321c3c0af844d08b6162c3d2858f0f4207b41bf80d10e52016435f826d0562029415b81250342026c22d85890b1a1e8c2c0852d088a19940ba81770b321d1c3c2860105020a92068c581092a137c311865880eb008415a82b7024a162408c870f02be02942c587a50b1e1e8421f843905720ac40d3808b0e521a3424a84d10fa6011403a86bf0fce03bc0e2817901a201a208cc021024a02942c4858b0f4a163c3d0843f087a0ae415b82b50562052c0d3808b0e521a3424a802710121f4c34a8119008a031c3b380a10d7d052e2c6813d0042026c2c7800d0545026e09280a50b1a16243d1858f0f420adc158814b034e026c387845f15d2000402887970f9600ac346409b8296049415b82b502d20294158809a8297049405285890b1a1e8c2c587a50b1e1e8415b82b50e52125442d845d08be1e5c387803702d10496005858d0b121e8c2c787a10296117c38781250b1216343d1858f0f42052c22e879708be1c3c0db868d014a162c3d2843905720ac439484950fa6011435f800f01e106de21f82b9056e00f4045414b82c2079c2c481670ece045c2c687a30b1e0864135870f08f611d422382350b12162c3d282b108720ae407886bf04da0ffc084843d056a0ddc346814b0042009c06386948297163c2c487a106fe07ac2c587a50b020adc156814b0bb2176c2cb85990cea16ac30086590aca020415284dd00be06dc0ed875e86ef163c2c487a103d616343d18581087e0ae415b808b004200ec0a586950bba0f142cd86690a5909ae2c48167024e1d9a0f3c58f0b1a11340a8847482cf16342c5880682c320fc27d8858814b16342c487a30b1e1e842c582b1055a12bc0528a8b094e2b9c221847f15a211d4387826108be20bc3c2411b857e03d655a811c814b2a2c021858b0b1e12bc0cd8193092216242c682b50562129c23f848109fa03d435f80a5043503d62c4858b0f4a160421c843305620ab408483ff04da159433e859d0b7e039c064826307ee1e14065879e813b2b9c0cf409b8002069a03fc2b7056a0584002816680af167c2f0405589b216242c7877b0b1a1df404e876d08ba0f0c1bd809b0b161dfc2c0843d05720ad427f80550e46079c24a826b09be195c32c85970b3219d433285650a5a0ffc1fe82370d761dbc34980a506ed015607a858d0b16163c04e847309fe113423d84d90136162415b82b50562)) (q (ReplayFast.packedGroup 6 0x12621c843305620ab413183f700b2012441a882d0fe20f942278455106620b42c58589087e10cc415836d069a05e43d6853f0f55012621c843307ee0ac415682630b16113c02488570ff6093c03b80f502cd01de15b82ad01ed012622782b1055a098c221858f0b160adc0478077094e12a418f85ed030205bc2f486310c3a0c44189804901a20f940ea834d08b21fe203bc455011e113c21c843307ee0ac41568263087e0db403b8589056e0ab422b81d50e6e151439f40778196093c40087f9069a01dc2248086811f113c15882ad04c6110c2c7858b056e023c43084a709520c7c2f6818102de17a4318861d0622012405e8aee811f113c22a8863087e10cc1b68aef00ee135c224885c80ef163c2c584bb01761ebc32584990b21016621c843307ee0ac4156826300b220d441687f107ca113c41980770232023c3c34119887e10cc08c408f80ee162425a853f0f5901660d482b1055a098c221858f0b16113c0478059094e12a418f85ed0302012430e86310bd201ec0b8408f887210cc1fb88570ff6215412781af00ee205c091817880b3113c21c843307ee0ac415682630b1e10fc02c817702da062c0d7807702f20db4091808f0fde0f943c7418b8b1e162c42f80d10e4a1e3c24a879082f3162c2c487870f1a14f43c5416d8b1e032c0b6824f035e20043f7844d08b2048c04387f9069a1caa02cc44f035210e421983f705620ab4131818102ee01ec0b885e90c6218740bc80490bda01620bcc179062a0f7c1f287fc82f3163c2c58589061a1e4c3c787910972124c42f4177889e0ac415682630b1e218c43081af104e113422c812310ba2bbc26b807b0f1101662c580590f0614f43c041678b1200a43ac85430e7d048e21f843308a611641b6411988aa0db2085c1870e4d03de22b81d481eb1cdc29e873c81d30b7415f40e7957a05c2024c30b087210cc1fb8313062203440248077897212dc01340498b1e01dc25987390d5e151c02440d190060f9443140cb9006093c43140bf817e115c40640bf88aa2a9205ec45903a902ee25d831101572a6c32840a9860610ec18240a78712100c22040a583c6136a048c11101e1020e136856280ab11f42694047886205dc07d403b838a05fa016c0f5058100a6014803b005a0bec053858b0b1a10f421c83ad09f900ee21f843d005a015401682c709b100b62c680290b1e125a014c0a70b1616242c687c3004e0ae421e8439056a0ac401680f10076031c34c80470f3a11743e58029009e1a42023c2b9014e0ac421c802d15d203c201dc2b1014e10e415c802d000203c2016c02d087e10f405480a70b12162c016858d0f86009c3ce845d0b16162421e8439075a02943db402d8b12162c0b3876b014e16343e180270b020af401d879d06f611741e1802d00420b9c309863b0cd61492016c0270b1616242c687c308ba0ae421e82b7056a031c3e58699005a1c740938168807716242c586d1087e10f401d80ef060d00ee2c585890b1a1f0c01d8235046e1c7401f8698807700842c585890b1a1f0c013858100761a641e280ab08be1c7401e86910a52009c1bf81ed0b1616242c687c3078a0424332866b0cce18ec2d585b7010602fc02380910f4a0b143db40ab8b1616242c687c300761a641e2802102121604296866b0c7616dc05e403b804204242c585890b1a1f0c0138581007600fc348871d03da0dfc22f85270cca13f433382c50b561e940238082815303bc17f40a58fda212c1cd885881430ffc136856501ca027e33e863b0b7d02762478444811f163c2c5844308b2112c22884a9104a208426b8822810f200c26b87fe80f701ec043824d049e20a2043c8350492212203ec59f0b9101ee3f8880504961fda03bc58900ee1aca03cc24f02e101de2c585890ec61d64418873e8093032c402404588aa1112013c5890b1e009c36782b1036e10e415c80f10b1a162c05080a30a0100e62248444804f162c2c4858f0f8209b41ff85810072165c33a81a1009200e42cb85bd036e163c2c4843f08720d1c01385eb00f201ec3da82c50f35009e2c4858f036e0ac415b8027034e1cb421f80490572011434785eb0115012601381b70b1e162415b82b100b201dc0d3872d014a01243e94077804e06dc04e4027800a163c2c480390b2e01e43da843f056e0ae40db808b0d1e19d42de858b0f8209b41ff8581087a0ad42b2849100fa02340638697011e1da4043807706120b1402c8047014a1f1c09180270e35021e2c4858f05720ad421e808d018e1a5c0478769087e0adc0db808b0d1e1e6c068807b02460114396407d8b12163c21f82b7057206dc045868f0b161f041ff8109087204640238059068e0b143cd83ab0b12163c21f82b7057206dc045868f087a0ad406387c900521a5a03cc5890b1e10fc15b82b9036e022c34786750c5216f42c587c104da0ffc084858d0f7e160421c83c10aca124403c81190742011c15e834700b101e62c78589087a0ae415a808d012201e203dc5890b1e10fc15b82b9036e022c347858b0f8209b41ff8109087a0ad407487c7011a00a403cc0c70d2d01de0f385890b1e10fc15b82b9036e022c34780390b2e18842de858b0f8209b41ff8109087210cc03b82bd058a0164023837901ce1f3c19480c90c9e0c2c3ea83f706ed01de21f843d00ab03bc18040398b16) (ReplayFast.packedGroup 6 0x64402ec25502f901660c9805900ba09cc069800901d916ce19982eb088116c624785af88b205fc2d5c13702f60a2c11d85aa8b5b123c0be45ab83ee09c415d45a9822a043c2d3c1c500d1169622a85888b47003c1d6459f870a131c0fa81788b3b110c2cdc4ad09520e2c0bc4599871e059a2cbc3210621164604581f302f5163e245831a89bf121426f4529866a14a2260c3c907aa02d2250c4a1098205da182c187092e0c140b7425782f60a340be4027804e095a053c027014d110601384408577009c15d458d82f2059c0fa818d02f5162e11581388b130ee416c4289883a0a2457040bf817e18fa2c0c48d04ba05f2068c48d01a115fe1f2824f156515f632186148ae72a6c2e9457183ae12722b2c6190621158e1dc82d68ac30afc30485e28abf097402c43c5878a0c422aec5d5057d155624184448a8f120c0c9817a8a8b164c0b8453f95360c4a14fc37503c719dc0c540ef954617a2013c0ef004d034612e817e814b078c05286550cba197c33f80d10656157414f406f815e01ba29ec2470aa914b6115813a8a57120419d83188a53120418c451980ce1462293c1f502ed149602f81d903e204e228cc2990209141e01f8245018d140600b88aa89e70d3418844f1846a187a1e5c3cb018d13be33b8adc89db0f5c07080dc89bf111c22244dd88a20b520e8c48503a215f226dc3d70625136600b889a89a30c9419088e48967113425944b5870a0b52259c151026d0dde17183768933179c1894497830e012a1e2c3c50c3d125629184fc89271654329447b88960bb4173446388960b5222fc1a902e50f0e1ac83c288bb173c543817086530b6c19442138426140a21fc44d02b210f6110813888730e140bb443389ae119a218c155026d10be11a861087fb0b6416b834905b60fde54f8310878b16540b743c385d20b521e0c44b05da0b521dec13f02390eae0d9816e8743112c17682d686ff2a54188437b830a04821bcc1ad02dd095e12b825b057505360a6813686ef0c8415f436d830a0c32194c2b505a90c5e190839b05850c360a3811c860f078c268430583da17a2181c1d3026d0c0616a82db057d0bee09d8139035204f416342e786920b52163c59302dd0b162e985e9056d0ae630681d7093d0ade08e816f027a06a409b41e7890a2b1a0dcc55b09aa126a086c1b903ce043215ac34906210ac61928310855b134c047c3d7011d028608480a0814b161c05240838b0a020a072c10901c90a962c18570853f160c2b9429d8b0a1582135c5850abd098e31d861284c318ec2e342378bf616ca11ac5fb0b4d08ce31885b8845f18c42d841ed8c6216920f3c65b0bdd0796333862e83bb199c2fa41d78cc219120dbc6610b450686338863c831718d421841118c6610c2086c603054903e608380f88103043404040fb820e03ea045c1150115022608a808881db044407641798b1e13ca0bbc58f09e105b62c784ee82cf163c27641618b0e2a02063c113018d04160878104823316242bf40f784f617b207ac149054a180433385da81e317f415240d1854a181c302408781fa01aa03fc45106d60b6202fc1d705560772024c3990581009e02480270b1a162428e822b01a10166241819302f9013e0e2813a8093007c42784fb1079009e22a8457004e113c02c80f100be0ab415b81db0892021c03f81610b1a0124027870308ba1bf2078c0f1035a06d441940f184d62032013c45708aa009c02cc4430b16162402c855304ba193c068c81509f6207a05fc6610c9902661f2831480b3016407b88528093163c2c6804880b3007c0b68826804f009c02c87d908ae11542c484430b16154415b82ad056a0ac4405864f07e210fc219844f03aa046203dc18302e1016615b82ad08ae113c0ea845508921624221858b004e154c1238551087e10cc158825f07e20db4065843f08660db42c787d70fca1fa43ee87df035e0d3402c8748804f009c05f404f88be11843a140498eb61c042318740804f115422b8026805303f405b402785620ab4130807b089e163c2c4843f08660adc0ea809901ea009c28c80290fae0dbc3ed81af04961cfc39c84b30e6900a615c84390562013a013c049089e0ac41568261056e075404c80f5089205842c7858d01a2009c39d873908be01fc37d40278886163c2c580290496009c29f875d0eae12cc26b874b10820c5c25340278886163c2c6858b0b1210fc21e80270ec2135c22e80f110810346227807b05620ab413082b703aa02640d780d10fad048e07e80de81e3048c3a24099908e218a027c0fd01ae01a4059804f013203c203dc45700f5048e0b384a680f7113c09182b7055a075415882630b16162421c843300f605dc39e873f0a7a0fd439b4177889e048c42381af02db13e440a4167866a0bfa091c45501eb209c00f88528093012407a81230fb1034607e80d100d103d602480f50fbe048e22b844f087e10cc15b82ad03aa115408cc36d019503d6024844f087e10cc15b82ad0892115c22a81d506da032c07a40f789f220f207ac2b7055a07542c7858b0b121fac3f487e50fae1f7455b834d0e9a1d2c3a4853f00b3135c02c87e681a310e415880d70162013c04c8090819703f403840bd8ce2192a047c3490629021e21f843d05fe01de003830680b3110c2c7858b094e12a418f8181159500a62a385430051))) (q (q (ReplayFast.packedGroup 6 0xd74220833707d20c6a073c3230306039a3f3c13302e51f961e783ac8d1713dc503458986c2162224dc68b023904c608e813102dd125624a849a8a3706bc3ce43018c22187c1804297852e146a347c20b0d1d10e6297865708f207fc21c47df89160c723eec52f0a391f6e56789e88fb313dc51e457589f6277a0e3c1c7091216ba03ec57501f601f434447d786c21692281c52f0a0505fe246817e8fab13ec4d847d3802e227a3e8ca1909f227fa3e7c52f0a351f361b581a4881b10341a3451786d6074c28b85c28603165c1908300892b156c24a43c9890e0f221fec32107f91f2e0d78a85092612ea3e2c3210f891f2619087c788aa1f161dc83fc8f87115456747bf89f625fa3dec01511351ee61f08a988f5f0ee403f47ad835e0b1a3d5c3490b491e9600d891880930b6c024430186920c023d1c66f09391e8619188fe8f3f1e6c39e479d830a05ba2fbc3230bed0b16475818306460ca416246358c6a10ca3cdc32106510da61b4835b08811e5e103863a8f2704843c8c5d30653183c54d8329057d1e3e34581208f1b0fc432d478b86460b0a16cc3b706ce0b620ddc3f10635055e0dd81568e6b13ec51441c383121cd20abc1c302ad1cd619380e3085e0b0a391c5710585180627b8a328bd70b6c391406f80fe0dac0e985c3060600f439a806e807b01fc1b581d30b860c0c037803d05a90ece1248a8485ef0ecc17b82d6822b18041b081150bd51e261b081150bd91e1e1268a0e8857061439642978a420a5c21545eb8bd60c723c2c3e115251e0e278831284b309640bf45f7954e17dc1614781830e01323bec60d150e199a3b7c01d122110be217804c8edb08140b8473b864e062402640f583be03d2131c1410c99052613181488cbf08ac17d427b84921cea0b0c27b02f9015e0b0814900ae197a3b5c32701d11da64eb818911a91d9e05e85cc8ecb0fc418e411f841a047a3b0c01f0ebf0064448475d89f229fa3acc20d0eb11d6e11c821a8d1f156c347475984921d5e0c2863a8e93007c4d0474793661d1627c89cc8e87287c3a0c4f914b91cfe51f84f914f11cf60c282c48e7717a40b84739835214b239bc3650c7e073418e854f09a50dee106837a8e6b07f4110472f89f62612396c24902e11cae11586908e53088c09d47258032229a391c141086500ee01d804e8e1f0f4c290470d838a14b2384c0191151088609b813b044205a2381c01911151c0600c88988dfb13ec37dc01911111b7e27d891c8d9f0b8c0a3811a8d171a2c24e46bf92421ace27c893c8d5f13dc27d89288d3313ec487449989f626ba1bbc49906ed15c62b8860c8d2f05040a3889088cf135c0c2846689330c8424c860c8d2b0f1c1d64693828204fc43c4691830a0bea347c1210d1b127c345c1d70b9d1a0614d851c85170a2c15d433986620ce233ec15b0271091611082450271055e15d822302ad19e62bb855082af055c09c408983e6022233ac611058519c614d8118833b06740cb82ba8cdb0f8418943c986be0c741e483188cd706bc48c42f585ea19a61da82d68cb31004204831a861f0c84187418f85f20b5a02ec18f00b90ce619c84408513041c144451788a2145a2d9c2e90b6516be2d785aa8c5f0cd431745ef888617ba2c8c1f90b2116c62d885aa81431614050465788921962322c4490cad18761ff861c82cb1204322416382ca0acc0b144a183de1282076c48d01d9199e0c3816e83a3114c0e8408387fe020a0d2c44b0349199622c82d68a0f0f5428345df85c60b0202ec48d00b9098e13185de8a5b115c296466388fe1986284844488fb11f4222463186ca18c232ec47d1585196e240833b063515662bb85588cb314bc23946578a5e11d232ac35103660f122a5c54b0889156624285588ca712342ab4651891611121e6c3cd0881193e04982c2834f07bc0d3464d830604721a9c38306a5192e0e28136899b122426643a7836612ea0fcc1f901150e8e1d183a70881191619a831a8c7f12240e6817e87932bb41e484dc8c7b08ac2e1438385ae0e0c16c463b955e05c231cc31b07020c7231bc47f0ace155a233c2e3028e0c34233863583421732319c4c5070a05e20e4c2ef05ad06f60e481bd057518c6243831c8c5f14a4210831a88ef112c17684768c57062408e4629821e044c1dc80b2822b0454087836100d5188e2a0849e8c4314bc27f45bb81ca03e40a585ba8c3b09b414e46138892184a30cc113021e08ac05846138a5e11e2303c401083e0fca203c0fd0246035c2038090834b0be416a41a383460abc0d243cd879a0f1c16b46058332065415d460389021112300c3610631145e16c8517099d17fe2e384b502f113d627a84b515bd0c0e22983028bfb121c1b283188bf7089c09d45f7846e18422fac38502cd0d4e18482d6869f17d41a7835106a628a21a7ca3b069e28c2093c127026d17d6493891d069a247a2f9c449159d17be22784490b1917b62478319158217ae16a82d90793107c1e445e189ae12722eec323057d176e244817a86ff0c8c1bf82c28bb3103c04845d5846a19222e4c2e3057d171e1c781788b87114c0e9813a8b8328b416f8a208b7f0ee405a45bd82a20d16226813886870d1421b8342885710ac08c45b985be0afa122c245016116ae22c813a807716ac01d45b782b604da1e4c3c9014d16d61a8831481db) (ReplayFast.packedGroup 6 0x62a29ac35f031a0aac2d44389886a10ec1a0417983f605e217fc2ff071220ca254c4fb12f911c600f898c8317062c33b826a882714d40bc43d388fe159c2a983330806109406a83f285ff0f4c17f435f8ace20041af438b89f6244a1afc81708260ccc201847108fe159c254838b05d61fb41f78ac90aa609bc1af407d8d861b4435086b10d720a1403e44138ace198c27e43738db21b5c36e841306e616140f144718ace14c427e436f87f60fe4365435f82f20aac2c6825e85d315e4199412587f204920dcc8010372195a114c563089608ac2c584710aa103361148223057501e603c824f019908f63c4848105d205943178529047a0d7c200836e8b3f167c54b405788c2015a2d9c459026d15461dc8ab8892713dc475444389ee23ca1aec1b30756124c56d41ff83fe1972143c4fb1151078651984f714550206143807c80c326b427d89bc8047008c0f08061010105de1c9820115be111c0bb420384061e5a1aac60d0bce13ca0dfc455037d057e29784430cae11e40ff815e866711fc2a842e986aa0ba2196c333065a0d742d984550cd20baa2cfc31f102d0d9e1ab831884e70304058409195d6048c139809084e30d9c138438785de158a044c387011114e622b81cf03e20aea1cfc4fb10dd049614e8125073d08e61378238884310841c082ea85a714bc224829705a610e21e3c3cf078d0c5622487ce85cf18942f382e70629087e227821e89570c9c0c3849e842714e41d2821281bf151c255859f0a55036606f80d904e617622dcc3270b710226032808886bf11441af85b08bf7116409c44c186460fda16bc48b15b1030e16b85ed0166030c184429989820d4a113c5fb044e0a6405848cd864e06242ae407585c6051c03a44cb85ba0b8c45544b9882a0a9220ec1ff04760aea10fc577090a132a097c22d025e087a03ec41d00c612e403e48c78506106c07d407780ee0b2a43cc4f709f62622431c1a701a2068a0f1c10907fe078c04145358a6a0baa023c41b008d2186157808a860f161c18345bb882e16ea42fc86110be28340c488e090c3270446881871349217e0c2818311f120b648a882d13a52176137828d0575216e0c4832510b3135c24d4857891e0fc412e85568c6b051c31a836c8b8313ec445435986b2226444d82dd11410d662e082e105c6286a14ac185078909c61ac82ea81cb0a54082409f813e0392066c5e9046603320cfc27104be0aac0cf485583062372429c4fb11ad214627d89e4909f13ec44a484d9342212e27d899c90932124479824911992126127824b118d211e27d88e88e1f13ec4d1460581fa02ca129c22b077218120b0c25302c1181622a8665027200dc387835308e214822f6c0c1016506fe2458114821f043c0df4293821e0a4a11cc10f04710dbe087836e838f043c0e343e9821e0fa20abc10f02ad0da608783688673043c19c43c9821e0f220cec10f03390e8e08783a28b8f043c30241bd821e06f22d9c10f0b6516c608785ec8b5f043c2d84441821e16ba013c10f004d029e08780a685d7043c22042bb821e0aea174c32d063108f6087833505960bb417582e90c5e0f240b28441080a129c25681fb0b8d031e07e8029016608f40634099869a026241cc3350902129a22ec18308ba1932311c5e90c8e188c0b8481b830605ba408c44b01391c16246882a8c5311542aa461985b6158a25fc1831595044e382871300c61b52087c629021e20e430c801f1021043e27d810f022602c4059822b0772206c00f884c88e7113c28e84bf08e52106228847c907f11fc02240ef81de05ba41ec47f00710f2e1e580b08ffb0c8c54b41f1827207c409d47a382a6070409b465d82f2197456f4295852a02d2344c68913161ff452f46898d1229a41f2898c8d130f841ef898e8517110c253423984720a2a0a6c1c102990f362b3847f0c6e154c211840107e5072e3d1816e837f072c0df436f879a0dba259c385098e149a0b0c16101ad12861c9817885470a8c3444293852607d415d412b82a204ac25084b28cf3121433c483586460c4a419c38f094d20c625a89ce847f08e411f84fe896b13ec4e942f185e212d4239482f89f6273a416c1ad036627d2415c44b088920a610587e4904f0d8424a48258c72103c1a34439889210e20abc45702ad01be228806e8513160c144403d88a200f20e7c457039d0bde22a82f68c5f120431742f588960bd20c7c44b031d158e22a8562814b161405241bf837e0aea27ac1ff09e908860178220904711fc56c45a984e2097a2a8c5670aa100ee22b81c50b5200ea410c2f908f1207e22686508cfb113433e47dd8892069417c84388adf15bc3ee48178ace2b5a2c9c1850a3605042c94815891a159c406c1930959202e00f899c8b3b159c2ce47e589161f92404c56709511d96123817e8377122c0dd449589161d92232c4d7092a1192403c57b0aa5201622b8ace878f0f1c29041cf8452073c09d4803890200e2400c52f09f91ffe21b8178890f121c56147fd87c629823fdc567094d12ae24184aa8323120c0c8825302f91fe63fc847f090228f23fcca4f091628e23fbc3e106290fa624083e88fe3005c437439187220c223f7c32300991f962b3850509fe19643f244ab83260cec255406f80de138428b47ed8ace14123f5c4f914e51fa627c88b685b3115416c43e986aa)) (q (ReplayFast.packedGroup 6 0x3ec338813a819b14bc22b83a102be0bc421f83b702aa03341d1810482bf0f041d0842705da11642d9847708f207d425984c7070a104c1d1833f0595033622b80cd05761a042d54119889214bc01c815f08f20aa411d824101f6147423986210a9604621bac2ed0ac50dce4c884fb13010bce09b85270c890bae115867c8473112432885670a5e195c097862108f213a411c826f048214742bd82ba84e30bac13882f309b90296052896e86e3060c31d436f872a0c4a18dc31b0c7210321b6c4fb12650da600d890c86bf06140c188ee86bb0064447435790f2260a1a5c79d15560db2100c481095902de1dc80b6836b0e14294408b86ae0802029c4b1105a06d4335402f83fa0e34029802f0115093612689fb0f0e25e2126c34b049a093c519434b92fe092c4c7407981c601e2126c24d0492283a1a0c34111fe060c4e44341830e0b5446942ab830a0aaa0d3c1a3034e05fa19bc1ed151d0cbe25384c508890cae1e082f506d10c3e27b89e8861313ec482430788de13d2150c32705410bfe19382ce85d313e447542e794fa13e452042d58312061447142cf8ae20afa15cc1870e590ade19b832f05d50aae0a38544854b038c151c42f057d0a862b08666853f060c5448595056d0a7622c85548537140c3478800851f0c8424f428d8bd2178c0f6860f0b96012c15f802b02390a261e880b4850b0a7c14e42838ad213fa081c3e105ce0e5a038c5fd0c620d9420180cb00e2040c1fa427f806a0f541844279947213ec537427786422a7c187426d830a1512135ca8d06420ae205cc0b90161099e168831084c30ca409e85e9026e06a440d425b86461e44326425784de2aea121c27d094a069a0e5c187039508b619280e30f01086631c831b066e0baa100c36305d507fe0ff8a4507ca28d20ffc3e107c628f20fbc4fb141507ce154816883cb16642fa82d4815702ac56d41e389f624ba0efc35106b90776511819783460d0c26b84d10e4d06561908a8d057e0e6416d81b8831b0e6402340e5877216942f680c1085a03920c5c8bf030624420acc1c1019a14e20a5c22b016d04be1e68046822711b40ff402386fa008a088c451078504261b584dc820f11342db41058a5e13f413c850281f71484214851c81f3092410440f7889a056429b847481ab0c840c28a97151a0f643068611150e075c544817102de127c08e81210502077c133829d046213ba069c4fb13f1029e27d89da814b13ec4b540a180be07cc12b81da813f135432b408d89f6272a041c56b0aa5020610084a080fb0d9424a405584da18741ff809e808f159c23f84fd06be011c0fd8055088a11ac31940558fda0d7c02381fb0ace13f412182770576020c11c807d07260154235865c80ab011c3f6835f03f6159c27e824304ee0aec041823900fa0a4423f808100aa2004250407d8ace11fc3f6835f04ee13f4121804703f60aec040808305220ccc222850d00f9020e23f8567100d020614d828d0aa5011e2b38801008d01f603680b7084a0a3c06a810480c7155c2118552808f159c23f84a70fda0d7c13b84fd048614c4050808d057615ec2a9833304b6100c1f987ed0ace13f4121835f08fe2b4c2538531014202345798277057615ec2a9825b01ee0ccc2018421051e217411c827f092214ec208841f014a020c04080a7077601f408483fb01a603e437c87630f82018c2c38375008d03e62c182a50d0a1a1c0f2826106560ec41a5837501f61bd2069c7730f621d2c15282a3025d029e1dd826b0ce619fc0a582190c5a0a9406980a7020e03ec0c583b1025e0d2c3a640a78b0a1a8c37b80a70dd1034e2c287750d76029c3bd408184ee090c15d827f010209ac339867f02960a943d486f30eaa018c07d40818ea61bc43dd80810f4d020e13b8243057609fc069822d01060a9436387510f6e1ed4136812f03ba042418340838d061a1433b81dd025e1aac041874e81a71de436d873101021dc2052c0a501a60a9434186870cee098413587070daa044c463871281a71c6438e87150e361a9c1dd8585014f0dd40f140a58e2e1b4c37f80810e210286197833705d60fb4174408d86be0634155856709fa14c423f84a7011a0cfc19e82eb0af2154c19983ef0b5102362b384fd08fe02343308552811b11fc22280f9014e0d7c0fb81ef032a065c2b384fd0a6211fc25387ed04ee090c248853b0a121154287850d06660bfc29a83eb01a61084064834104360dc404680a10f661e643dd836f077e0a22050c10701421a9435e86c10d6e1b1436486ad0d9a08b41df841b050612dc05240f9814e0d7c0cb856709fa14c423f84a7092214ec566850908aa143419982ff0a6a0fac06a80d308420d0437786e50d3e1bcc37086f10dd60dc42c38419077e078a053c56709fa11fc29a86610fda0d7c13b856709fa090c0ca821b011a03240fb81ef0a6211fc25384910a760ccc1e983eb07de034c1758421014e0dc407c850f088903e62a883bb01f20444083841703161dcc39980810efd04461b9869a81f303e40888285097210541dd86830d0a19dc0f283b104d61b8c16786e684d70fe413541118df2028435140f98776041c20b8283031603e403e814b07f616ec15081108aa3154420b858d050603e42e2826103ba1a1c25c8717025e1d422c6c6b501421dda2a8c69d01421bb20c5c58507f2) (ReplayFast.packedGroup 6 0x16e0df80530036016c48488bf126a083c0e1883f1271083e1cc820f008e24e454884f11069083e1ed83dd06461f843f1853b07320e740238939152206240db81ed0b42173c32386150242127414782b1041e0a1202dc01b00a60cbc00d821907c20c8c02d83088433006c27d891e837f006c36f893283172a9c0c483990736011c53240db8646016e1cd8a9680a7036c029805b00bb007c4df405b80a6036c00d81bf1221014e06d805300ba12540dd807d06c20c7c02d818b0f1a0d8c00f8a6314ce29940a0829a8317016c02e849500a60d8403e80db06c6007c47b8a630762299a02dc05d092a014c1b0805b01b6007c505405d80a6017406d848b003e04544c6405b87e206ec24a805b03dd014e02980db020b006c02fc0010799014e00d80db00a624bc02ac0070799014e00f82bd00ba036c245853b025a041424a81bb07e207bc1c081bd0f4a062c1a081a306360d1c20780dd048e006c499893907921d5c49d805f041a014c38f80550d51062e06d810503de1e9424a801b1266062c1e483e912760bd41d08936820b017406d836881ff005c44440db803e03fa02dc25d01a21604033805b01b503fe07f8105043212541b0823e843303fc0008338834f005c1cf4105803e03fc10c8043034e122c08a81048433069c10c80fe8517135432242198036000414540ff803e086407f82a7092a0d8424c42a7843203fc0d3848b022a25b210cc0ff09f60fe207fc01f01fe0a9c1968003092a0d8410c432d81fe0a9c1f881bb01fa0362153c01f01fe069c24581150f7d03fe00f84fb01fe0a9c0dd8495000e0cb426c42a7834e0fea07fc4fb01fe006c3f8428b802e21b20f7c1ef0375090e2f48aac83b7112c56640ff834e000c1f781db07f606ec1f880d901fe122c12182b706be0a2400d82a700720a2a121c01b05ee24720edc1a703b6090c4bf862912ed076e24583fb07e20c6c42b81da87f7006c48542a7923a0f2449342438376076c0f7c0d10b02090c42b41db8036245a0d3c4fb07f505f60bf817d03de076c15381a687f7007c1fd805d091604544d7440d802e222a201c017110d0ffe22a865087f701741fcc01b121d0fce00188a087df006c48d43e790522a9a1f1c35f11da0e8447843d989f6252a02ec01f00b90f4e44b88b50a3622ca1e8c93704c622fa1b1c48b00710ce600b801b073d0cbe27d88ba822b115408a431d8896194208dc61902350a2e1d081af118224fc30c82a080bb194422a805c818b13ec4fd405d89160174222409b89161cda02ec05d013613ec2278a308137017404d84fb1436001c26c409b80ba0a2c062844909f6239c5168a2f02820c9c04d40c580ba0c7415e848b01da005c27d889b008e000c32c83ad0d2a1f94062875b01690c76145805d089213ec4fd88e7076228b2145c23f00b90a2600d891c847f000410cc4fb09b1084e00d86de80bb194422a805c837b006c490409b8312216202eca2b0ca20f4447b81bd00ba1124531848b0632026c1938a650ace205c145832f02f213ac319405d863e017447b844914c6026c0deca53002e001c455409b8282026c4b080030a01017610c8449089e298c0a0800d067629941f68339063e0f9c2458a670a62135c24d8181030a282c02e801b0b5a05ec499854f0a9a06f427e823f04261a5428f42198b1e0f4447b831f0916112453183d314ca0ccc023831d003624cc1b182190a26145414443d383120f4a04dc20d023e026c2e9839903da011c547818914c90f4e0a0811d0b9e075c2f08a67003618c449943d1800214021e6c01710ed0f0e0c485e0878323f40fac18303ea04821d8c18307410dce0e685da86af115405242f3814a0d5c1b983b109f60bca1d8c01f06ad0dce00f845712e90d5e052835709f611544bf4357814a11544c642f388ae25c2154c22b009d0296052815f90f2057a052cacf014903ee29780fa8477174c1bd40a584760aa405282f309f6057a179c357014b08ac56680a506e613ec17943738e56261a154c2a912f502de296822b0b4a02dc216851886ab060c090433f853e187c41a4315838210c2183c39b0bbd0bf60848517060e0c0a179c691132908861aa80e883fb0bf417941c58b4e071432581fd04410bc60ad882084830e54550423b847625c427d8974832b190c0ca423b848208ec00384fb076108ee178824106e625bc11d815e85e30c54120811905e10c5612084710233001c17681188483090443c833e852f14bc14b882b0b4a0ee42648314852f16941dc829687770624346811c876f061454485950eda048219fc15f0483090419f84a8874305043d6433f959a0cfc12080a506e62b3c1d043b1802e22021d0c53b0e5e050427d87f50fe6261c4bb832101aa06141ca811d0ae60c4a1c9c06702f50cfe12080a5067e0dcc56784fb130e25dc1c6c18504d50e1602383330c0e0c5219fc47f10560bc627d801f12fd0aa627d8976848309044b7847113260dcc56689950552265c00d87af12190aa60a0885b1196000400b88848537135c0c2849a820b005c082424192de0904238426b86420a6c1cc826b15ee156c105862084832b3426f8acf132a265c3ee897b035e22140c2879d15560ef211dcacd157e264c4cb89950282216c00688ca83eb2aac556415f933213e44c1415589f625c2082c8830002232207dc4570a3a)))) (q (q (q (ReplayFast.packedGroup 6 0x46444d404d80a601340ed8017050e07d400f84fb0236225a0fac4fb1159076e0268269009a005c0fa801f112a226c0ed838d114507d6029889c823722ac2258acd071a22ca081c05302350136001801f0099016e20483ac809b016c024805502060134072810f02620834000805511ee112c3e68901035e0a6c56688fe82630004475404d808608e40268a531412257c3e6820d03ea296a026c323051e060c121820d02420dc409885d3048e187c0f6883509da0132121c1830646258422587cd0652090c4b3428f834e282a11cca1f145627fc3e681a50692070a081c05b00aa040c27d82388513000447242398002069c473420f8002237a081c103041e13ec0d38a1a841f060c19184fb041e0e6c11ac2c302621842107c3230306254422587cd0652090c4ad410381a60c8c1ec839b058618342f384fb13f60ad40d2405b80aa014c00f805b0206000447d4125800223a2081c001108d016e081812514be258c51a87cd041a016a092c1a70e69040e14489fc81cb0004471405b83ea29c2024c01f00b60124003812d002e04644554049803e040c38281030092039402d8125002e22a2092c05b09be076c22580171166083c1e941038092016c280404981ca016c02a804902061f340d2800106921c142258a0914b623d40c181af078a0c945668a588207012402d8a52809317cc0728103034e014c179805b141601245338577071a0e145324049876617a4307838d14ca011c02482388207039408181a506920004225805305e6016c09281db068204c430f83010f420c420e1ca4311d606bc191818307890496225853b11c6076c19184c1142a0ca418082d50ba6191c1bf823502420a3c1df8a91024904c654485950261040e02d8a2a81cb040c029805b01c9040e02d8053034e297a072c0171159016e27d805a80bf1644036405b803e014c179805b0206014c179805b00be0cb40e180e509b1070e02a87cd090a014c0e183e114360c2418f8321145e13843fd4309952e0e640238308865b014c179805b00be070c196800904b20ce61f08017113205f4433432d80b6014c179800300bd0c261c68a2e8387005c0dfc0031139017e02f81038206137c00381bf002e003443341bf84b2060c1f081af002e03bc23d889a8207001c08d405f820606fc02f80e51435017e0df8447090a0f840e187b9152e0c8c02f8017159a228a02fc00100bd070e1cd882b12a106fe0df81c304d3005c44c4259802e22920e1c01710fa226c1cd844b159a1ee445141bf87c206fc50d8a25034a00040d78349061223920dfc3e10002017c191817d152e0e6c4ad405f9186239c1cd805e82fb060c41a8a9d1559040e29d8953143a28a4081811b802e2272081c39b000223a40e187f91055017e22582f9031e0ebc081405b80a60bcc02f811b02fa004402d8705003e286a02dc01f002212341f0882b03c628bc0df805a83c7011c1cc8a97063e0c8c40a88e682fb09a412c844b159a1f14501405f80a60bcc02f817d03c617cc12cc25913f109a600f89fa84b3001c00b889483c70f841cd87b9003e078c246839b152e0c8c18f882b11ce205451741e39406076c4fd417d80a6046e2f989fc80bf17cc4a54055803e006c02a832d04d224ca02ac01f00360154196892e80ab0154029817d0036096419680171266017c43b8001117e0c8c1e884550f21017e00b844b10ee06940008349117e060c19184bf040a1e4a02ac01b02fa0ce41a381e3003e014c02a82f3065a017c48c8581030224dc49988bf02820c8c08d434780360cb400f8919091a20ac4994339803605f40298258865f0b6c309432d89f605f217ac18d14290ab600188b0851313ec5084285959222920bec05300aa0bcc0968289050a006c491891f124a05041568917091a09742c08181003e005c08e891d10de174c000800702fa134448d845106510ab60298289050a006c48f8925124605042c98185124e04742a285d30b9e091c54d8a8702de06a4242844f0aee0ab42ac42858512014c02a82f3050a006c490892302820bd42c0855f030222ec08e80170ba621bc3078003000e241448d839b0f150bd64918917065a210417a432d924e0e840d78181065a02ee23f881710120c7c26a80ba865b0d242d2834e863716d45214309830603ba144c01f061203941444309803e0c24246882b05110c2618482850036249c48e8917124a112c0d781850f3a17a42f185cb077a21bc003879b12350c2600d81db05eb007c48e42a789aa0e9a14dcab10f390a16029801b123d09a600b838710ed096627d8934847f0d343fb421995922892109c3230ce9043e00088c4820b043c12c82ba81cb12144154055803e01540728104841f165418041bf86421ee455081b98c2a0e6416d86430371069e1dc818e81cb006c02a8001034d016e50d8785145d015602d80e500360152072c0e500b6006c0df8017041e0e1c432420f86ea005c107821303120c9433686150b960474003869284270e1c43d420f802e014c1c38874837f005c003887281cb039400d883f1265039641f821280b7014c02d80e5041e06fc00d892d12620c9433680170c2a21c42d08a910006241a107c01b125d06fe00d88bc81cb016c00d883f1255016e02d81bf01ca083a092c26902490396064801b002e13ec072886e841f006c00b800310ed) (ReplayFast.packedGroup 6 0x240a0c5c9a102f6274a0bfc00108b2031c27c813f02c205ec41189cc82f70c8c0c1832904f5058656a8902827f208c3e84041831e0be40d280410cf902b609980ad09f2208c52e410789ae041a099c005019202b427c87c913e6014453e40ad815a1d0208fc2190221041e3d587ca81f30014083811f019204cc27b80f8826b11f44f240f981f224a2099c1bd13c1049627b89ba823f041c06484fb09f224f400d89f6823713ec088c4f7144d041e08380c90222046427d890f0036267208cc0511341044622a8049022213ec56687c513c904460248455159a1f144f9410780c2012406480a70159032606480b6815b27ac02489bc8083056c08380ad0081043e0c381891335040e52380d9136901961918a9f10690106032804081f3006c4f440e583e217ec0f9852481b311643cf40d182d60d0202bc1eb00ad031e241803a8173112c14b40b5819a0462059c45905f9025619a8200812311fc404408f88ae162a024c117009100c6244803080ff112c178406780ce014422d805300fe00d4179407f80920f8400b88890002233c22a83b9000607244a080db1359019e024801f135d01761a482db0981014602e8049077216942b1834905b6019c4de83f706460144469406788aa01240e4840c80a30124000840c806311441b58109039a1334036817b071e00c402881f880bb012402e405589f62442024c02d0092014c02f8a6d00ce017c016804900aa005c03f8a1311620ab4000848d04ba03f40b0840680ff017c03f802d0092014c1798017003e298c458800312ca0834000800711fa295c2fb8399008e11541dc83fd14e9019e00f806700be00b402480170559019e02f807f005a012402a801714c62594458820d00020f043d78a7680bf019c00b801f00be00b4048848d008a023a048c94d0006225a033c017003e017c0a0807f005a012402a805300ce0bcc0478035877211542b1860507060f5401a827f0022031a047c961000622aa033c2490a8a060c0818009000621a202fc05f011e01fc0a0811f0ba217c4106802d00aa014c508801f002e297c03388ac811f01fc0a0811f005a01540298091011e29c2048c5cf150e17342eb8141035e0242047c01f0f5e297a02fc07f0282047c2e9822f0b9a175c106802d00920154029805f05e6023c07e801f002e02cc12e80d101ae06a40708135012a087405c40b39416225c2d2856301ca001c1a482db09822822047c141023e17442f885d31536083405981a90266082412380cb011e048a059c5cf150e17342eb8091826a081c0b9405f8282047c2e885f10b9e2a1c2e9822f03da17340d0820d002e007c04880d9091a03e402f810f00cf16942b183b9006a02d4059821d00ce1d94104410f916a18a42b185eb116503e6455800714a6000447b80e303161fba06cc89701ca2a4417a8aa6812309243f380f880ff007c03f404d81220132067c32301d101fe067802d1456079c521405f821201fc00682ef00bd033e06c802d019e0e840c181310fa5040e087887e819f03640a080cf005a28ac4ff8017113e03ce098885b0c52290206cc049005a28fa067c02d00a628d2016c4fb0059028e4768001114100b600f802d000e0034051801710cd028e02a80a3091a00b400384d9001a017c08180cf0282005c06c88a480bf07341b5811100bd036642d883f1145033e01680070092005c450402d8146036402a848d0092014c08d8141002e00b422a83b90ac616941c1827f0c0a02cc17980f300ce0f840bd817f0302091c08e80cf0466174a016c141091a287444e800312a60e6c1dc85630b4a0b6c01a802d016606041c9411b946e28843148563027e291c16d824080ff073403f836b02120ed403680310721036602a80a30092014c50d8a2d02820494514832301b228bc0c4885b093628c426a81cd043d036651481e30ace0f5c1f0865304ba0bca051c04900aa014c05180d90236076c41f800d06be11541dc85a50f5e07241a483e303ea0e8412c41f59492291c0d783250529076e516800d11ce060c1d081bf959228c208dca29146e0ee42b187af107e11540e482db147628e431a889c81b3028c024805500a627f44fd8a01001a1ebc41f814111be281442d8a028147012402a80a313f2288450d87af144a0e8400b818301870a2444c40a38186012402a80530736046c05180d9027f11541dc85630b4a0e0c16d8349058218342f387f705e609fc30240d987360364092c8e7002e000444d40a3945228dc2b1814105b600b40c180170145046e4fe89fb0ac6169416d83490982005c08d40d98646060c11a40c3809201540618a2113f2286c4a780090f5e23941d88a2481870364024805500a604940df81f5004204fc0ed800908aa096c1dc87af070623c4061833901fa0bca0fac1bf009207d4004845507e6050412d800310cd07d60df804903b728b40ed800911cd076e0a083230306098c22e83a10ba6091c5188a9b09b615620dfc9fb0ac6169400482db0692130446f412592ae25444a585a50f5e0d244ad81af0742164c0c080bb12b1046e107889481b3005c02981bf12a5028e092889c809317cc024409181462baa026caeb08160242024c04d00220154024804d0236007c00b800701b222aa08dc4fb0235036600682ed01fa0cac1f580d915d6102c165411b809a007c0038017025a)) (q (ReplayFast.packedGroup 6 0x225c190806f0452284a037c6cf00ea0b5410680091299013e1858107016e013c44580171341013e05b830b06ae041c020824909f2019c00b89f708aa2b344f9804f071a02d44f540679122012445b404f93e60aac4f84041837a274a01ec00d01a100de03780b2805b00140518021136228d401f802d13bd00861c380050146008401b81a7007a02bc020804f136a13dc4dd806707f1013e024804f00bf13dc525404f830601240a083a109ee096c2288a50806f028c010803705e600f4027805f034a0d2405780030192030c4a040c98092030c27b895c81870e6c1bf405f809e00f402f84f70646030c00180c9009209744a0839b152e006c1eb8123121d032600d80351251030e4d18049140d017e057803c809f00f4020c00101e6233a01ec001143e26cc4758323007a27fc0c18041147e112c0d28329069217a40e183790f9a2482020c18302820e8412d8451148500f6000803d022228fa01ec9b311d60c8c0a084550652174c3158555148100861c380050192028c02780d900060084228803d13b6204c407899d12860e6c27b80d50269008606c8003009e000406480a30042276c409880f133a250c1cd84f701aa27a441f89e4804305ac051845900821e8c2ff802100be13dc06189b9136a26ec56689b709ae061c05640c3864611640bd4021808211643d185ff014605ac01080c3144226b4512818309ee289c56681dc81b3013c01b80010192028c06c8451007e276c409880f1226267446b818304b60c8c19485d30bd2048440d8171046206ac0d8826501e217e427b825081b3013c00080a3007e276c489899d11ae279c0c180c78646195202fc8cf01b213dc4778ad511e5013e01b82f300020324051805f023e000c0008455018e276c27b804f13d20f5c2aa848d04ba16042ab827d10c5031e22a80310082192c0638acf027a13dc52888f31496293c42d89ba823f268c4fc89cf11be1164020803d0646280450284f70652281c32388230786280a02fc03705e6000406480a3023e000c17b8131038e0b644ed88d7128609c4191839b152e0f7c4f4825d00bd04c609882531225055e27b89288263000c000803f13b6235c4a189e707360d441bf411f814600fc4e740c98146278450f8005014604c405189b301922484020803d147e290c0e4817f13fd032619180a3136603244ff80d90306195452088411485032619180a31366116401b8983038e290c194864700fe032451f83c31481028e0028387014504463148ac50fb9028e083811109f6028c4e2411189f6041c12989ee820f0e1c27d8005023e0444083800100a204cc191815702c227344e3824b034a0d242b281ad035e24443e689ca82c31cfc22a82f90c2604f412d41578e8a060c0a084f90742096c2288a7e826713e4481411f89f6047c09981570e7e06943148ac505a504ce099811f020e116c00d84f9006a24f20abc11f0fa104ce08f803702bd047e002810709f60142088c11109f213ec52e4111820e00140248060820f00fc083811109f6042400088db06461154222847f13e6000c4a3800513420ca411d4111807e13ec22a89d302172b3c084c4f913ed041e01f810389f627aa06dc16111fd01fe0c7867d0a2201fa064c1910906055c220405f87d6156202ec56300ba169201fc563011e08ac01f85be806f036c01b80c913be017c0168005136100b608b802d0fb103e62ce8ace81b713ec02fc037146a017c27c8ac914e5028e02487ea80bf00dc51a8a710ac60be453680c913de13e45398455159e2b345088a6f0492041a01bc38701f2017c01b80a301b600041f0810905b6019427b81e711e503ce024844281b712c408f40af822226b2051c0f9006e042416d805f143e04c403281e703fd00de0028036813f135c0e540378266017c07c80f3013e076c0018001006e0f8405188cf01b62502051c3e1009e13dc02488f301b62572027c8d701b6250a01bc4590c96013c0e28037015e199204fc0f901e60f8402f80a3031e0be40d28041075e0d2427b87f70216185c30d80bd0c4e0e5c1cc8103013e26e40248a50813f06bc04f84ba820727a402387dc814703cc02f8103014626e44f3804902fb13dc52840a381f2017c09980f30206042c00083e10042028c22a83e109ee062a051c0a3136a05f44f1418b8316267403389ba8317062c56689e902fa23ca0c5c1e506be0e840cb89e48217268c4e780490d15040e02f80f9026603cc00083e108b21e8c2ff818b020626e419f88f08207017c00083e103c6042c08141e389ee078c41189ba83c71164411833f11e5042e0d1834303c626dc467832109ae042a0f1c45901b20d7c477832304b60194230872683170f8410787fd0736000c4a540f380be062c4ff80f303b7112c17c81a50aaa10e2079c05f031627fc52189b301f228fc0e489e1028203ca0e4c459053a192c520813d10b604c20c5c05f148626cc07c818b034a0d2402089e1009206bc2bf8a448317017c4d98133147e11540bf89e10282096c098417f88aa0004162417b84c2096a099c005026502ae05587f68267017c4d68a1f0192276c088c049022102b626881a306861c9a02fc4fb000a04cc07c80ad000205fc31484f900be112c56689cd120605ec50c405f89f2115402f81191399017e27c805f031605ec0dec0490fa1017e46d88fd00be) (ReplayFast.packedGroup 6 0x46c05688451086289452680d50642115c1ca853f0e7902b622b80ad0032228c115800106be0bea056c457069a046c0c280ad02b3165c0a5ca9b0e7902b622b8701027e1e8c510816d09ae00040564141807626ba09ac9b113fa026451c4113825e159c12b821f09fe138c0894131953619b2013c45303a61ca418185c308fe073c10f8577004d046e00380110221041e0e7817d087e14bc15d82170505020e0978107055e097a013c4e5083a009c0414107825e159c12f810708fe04bc2d4859a820f15ac097826f0c41039e07e807881670344004408b808e0e941d4808b0165025604a8179107102c652d88a9026e295a052c019112d02660c2803788ae197a004c0a5016e0022017c9ff009e2842004c70d020e029408d802f05e600dc31e8009016202645058a5f11ee093434480e6813304c404c87d0816304c43e880990022294a04cc2e9049e01ec2f48a9b09f2290c04c8a34805f046c01b802f01ae02c40018011001204c43a1813508ae13e430188eb113e052c52086110b7104c60018a69003222da08dc13102360af41294131806e000c27b815309f61c9208dc11b006d03be1a6873901dd046e008811a81d7287c475814b0c22177206cc6031481035e01d89be814b00dc052803708ae03f4296824500f2056407580d704de09d431040a581fa08ac139407988ae14b40478245038205a201bc70d006d01de5208171147d00de03b80b700ee00dc098407780ee056c0a9807782ca1f4403b81650282115c052874702f601e427c895480f303641f2807909f223ac0008019113d05ee4b48a45049208341b889030032000445b416582fe18f403b814101f6115c05284f702ca13ec528823f0c3e16541a683e10e4a14b40d48ab310360004424416589f628f20afc17f0fa1050631e813081b329cc27c8a3480ef01dc06c815a826b13e451540d982a601de0c587d1026a00bc01d818b01b2115c03b815f0e861cfc16e860302f605940c7800109f205040a5861080ef00bc003807702f6057c39f8165031e0b8427c889e831f25a453e87591489036601780d8831705fc017803b09ee115c27d822b05f600640c188a7000223ca0bfc4fb0d1501e60c1807880ef120403b403d807a0b5450a417d889a0c5209ac135005f114c0174135826a05ec0be813509f605ea017c36503a600bc2fe417b8eba290a0b2c16509f229040b8c635113d059645b863514f905860a9815b945613e4534415389f618020a5c8eb053e27fa0a0ca3f143e29043b588ea827f056c0fe8612826f0b8431a4135896204c60198110825b0b7416f88ae824b0854282402f80da00bc09b411988aa027201ac4b101b600d4016810700a6213416b802c806b00d408c890f02470054444411f891a2b6208cc03509f6222c00a8910806b00d408f803501b6041c27d810b00a6268201ac035016e036a01ac0350232047e44480171339046608380db104e046201ac0db04a600d406d411989f6042a06dc03b01b5044622b80fd0456052c12283ca8217013c4e2403586ea00d2060c0c11385036e4d780c389f626fa060c4f9135d02861988366807700ec3b7803b01810186247865b03260cec2a380a100b100ee03080c301b6123408589c500760462085c48d00a600ec4d040f1864e0a9206dc7470187018427d8125091a00ec40540b1891e00ea055c48d0075023600d89a080c301844dc808d00c3018408889b3015602c43a489a701e227141a6896f049226f429681a90aca0c8c00088d281631d2422b84f90ca22732055c0610e9200cc08840618e1e018427d880a80c301841a6830b022214b417581a901620bcc1f0857f01b62acc4dd89b5048e02ac09789b68163042c08880b100c1030627d80f28163115c060834d000213ec4a080c3119d018638787d5022203c4000806109f6233c27b89bb00a6122c4ce80390a5a115c4da81a9159a0b7415089b6806708ac296808f08ae02c40f88033044e047a060c0c1045614b40478153044e09cc08fc0fd03b102c6115808f006602c2088c6fd0e05042e07880608197014c06541078e8e03ee27d812481e3001c07840f3803a243a078c6fb09f6001c38140db84920f845594029845600a2045c08b07da1f7a065c4f90195036611580fa819b03344dd40d189162b4a066c4f71365032e27d89cc81930cec4064077866a059431783f5086a10dc32c80768167120404582b70631028e11585be810f11542b183b904560a62037c34900e6021a034c4fb009f01bc034804e80df013c00b830b020e019e0968066809f013c02084550215013e0278455008213e400a82a9100a24f2027c30b020e115402084f9159e22da020c30b020e010444580170082268411480410616041c445804f002a00d4488406989f201444e6404181460104037804f0616041c0598069002e019a034c8db03060c2c0838891002a245407e8011128e083409085cf150e206c0b881a9048e032c034840706b62182059c00d014701bc05980a309f2005c41f89f6816701bc02080a3002e27ac4f9838d0642061436789f081470c2c083806789f2019a020c04100df116403784f904a6028c248800d01b602be0c1865e8147094c00680d100eb116432f406f88b20c2c08388970fa204fc50a806f14122afc0668a171426051c42d800d11c501be50a830b020e))) (q (q (ReplayFast.packedGroup 6 0xeb421b840102f2130c199405d801e007c064801700ba2254433887d1136227c14283ff107e06bc06188a30efa0c5a02ec4fb115621a41ff805d1159032600b803f80f200fa063c49311e5016e1c4805a818700b444e40c185ce13dc27d8a4e817f005c01f40bd88fe1fea05dc481019101a608b8068815f00244d0402186160082056c117004d002600480268133061c311408d811a244434c808d8132009c0464099804e006c42540958a66089428e4055891a0412020c567005320e40da8094804f009c02080f30052010402a409189f604ca041c18905fd01fe2b3867880830104014807f12422b54357407f808200a449289210d5e201404c8916808300a427d804115aa01d2020c9390082026448c403f807e227a03cc4fb0fd10106569848d00e900de00c887680530074013c029004e03040138029006e0332013c029004e01040f0407784960dc2025c189064e012a020c029004e13e40a98a68804f00dc01389210052055a01fc4f7114d009e013803700fe02bc0148037004e01fc27b8078804f00fc01b8041004e01dc0168083015d01de22c83c9001a13dc51f8a1f1486000444f82e30c0601da013c03f008205ac01b8459004e0af4048802d09ee28fc51a80eb05c6227a048c037007e010401384590792020c51f88eb148602ac06c408389ee0102013c459010600b427b8a3f146a23ac44f81470306193401385450ba629042a48a9b10820c6a041c459079213dc51f8a1f1486180c0d98a410696001c44f4041807e00dc014804111e6000403c40419496116404183c90082294451380ab0c06293a020ca4b08b20f2452881b30c06293c003834b114d00fe01b8029007e24a427b8920807f010401b84f7002a00fc44f4041806e00a450380411022020a020c029006e0104041c02d00f300544534041949611641e485af0b6229440d4834900f2003406f8a27149e010400088a680f3292c479825308b216c41a485af03520f24528823d000e293c453818915b61d9c1864037805200dc03ac4fb0d6500de01b825280830b8c0a380ac806f00a427d8007002a1fa2014c041005226bc4878037005a048a01bc3c9005f00d44dc4029805e00a40208075143600dc40f8a2900f2239c1c68a2f103e0244041891c80f3207c514844d017601e451740bb8306207c1358a28810728a405d8a3080eb0104014891d000e1ef201bc029008200dc014804101a228a4516891d005e06140ef80d5146100a6020802f0052208c492818500e900a60208083017a0c2c01440bd85ae00b400a889c81570c9c06b4083816a00bc0b5800701aa08ac05540418082020c06140bb88fe0d440d980bb03020eac32a85e5063e02f415387fa81070104041836c812313840e880f7033a0242041c4fb017e01040008082817f010427d88f7005e010405f84fb01a2037452f80c708a6294c03cc047073201e2063ca5f0306031a072c24906e1031e52980c714cd03760c180dd08a6197a06ec16b03460d0c52f81830406037452a80c714d50376192822b0e41035e0d9809e817f13ec0208007010502c619a81ba808300bc0b582d7016213ec0208934816302c412940b783060a341d540b389160fc40dd882501b902c6017816b000e13ec02082d7002a22b2055c45901ca16aa017c02f015620144fd40ab8156094a057c015113d00a60168028815b2b6c05f8432815700bc08f8007112a005448b402f900a02ac01781f68157201416b81f6810f0c9c0c4873b0baa1782017c4fb005d020e00a88aa805308a404340278e7a09b41928a9b0776150c1894009801202dc1dc802880130024055802680c70c84110403795aa28ba019c47f008e159c03183a2804f18f401380b30012035c22b8033159a020a019c02701ae02cc01b8a671416297c0568a53015e00cc53240af830a0c841c683b714c619242f040ad9416115c004800d159a217c32f403d8cde178201bc02701ae02cc01b8a1714220d3401e8a090066285c22b8a15064200641108897027e284a01ec45700120034566803d11c6285419282b10c2a172c321862b0bc2127409e828b142501e614f8212806f02cc01380d7006e00cc056807908ae1cac53d4079815e115c1a680e700f2006400088b280f3115c057834d01ce00240ac807905e610ac2f185cb06f6257c0838001016101e603c800881df17842be84f281cf23d40ac88fe815f115c05740ad813229ba03cc0fd000204440838078806f115c004802701ae0034566803d006e035a041c9ff148628ac51a8a41069a020c475800d143e0c842cb8221153628fc226873c8107061419282b10c2a2a6c321873d0bc2113451f4027816602b404181d30606170c0048027022503562298abe810702b405980338012073c04180330222041c07340ad8c7a13ec0a080b3026a02b417980d513f628bc22b811b11ce003450d814b0f09035606a8a0514060d3411f8617017a115c296822b03522b6c25e856f14010356077800d01aa2894526878508ae052a06ac23f1536035400c8001114503be0778a4d11e2115c08dc32502621cf2077c35f07c203ba06ac4570e7902b627d8141001202cc09a853b015a27ec41d8837145e115c08d8a1b06421cf406a8a9b06dd02b627d8141016604d40568a051406115c08d89f90642088400c8a01027e2252056c0090a76) (ReplayFast.packedGroup 6 0x2b4076407185be0b74435406580f2276a02ac0791339013e027802701b20342027c04f091e045401380d902c1013e00f80268083005c013c04f004e00140208805007d013e0278041100a00640b0404f804e004c1298040804f010438680268083013c00e80ed00aa0014020804f003202fa02ac06501c2013c16680c7089e18fc0e6837304aa15dc10f81fb012a0152032c4f70081018e000875e8083278402782cd158a0104002875e809f013c061808080c3223c36789e2809f02040318061009e0422031c0810186018400980a7019203dc03186150c1217244f8844b159e02e2031c0610212004c05380c90f560c42030c07100c202bc032848f000a224400c804513d90186038806500c60f24030407180ca040407d84fb00c60f2403880cc820313ec061806b80d6277207dc08d00e2030c082404180820412079c3230c1e2a6c13385dc818f002408340918122031a073c051025d038e02e810881c302244f440c389ee13ec22a87da817f13ec44740bd80ba058402489be80c301c403040bb80920582058c253000a1c24529408b842a0a0a03fc3e1045a0c943c1404f809e2782034c30b005a01a444789e313ce186431a4065891e2b4a023c04700a20552023c0470732214c032810907c21ff2032c065008e0e6456682bd0892048c16e82c10c2213ec11b83e71285019604580fa80a7014c56a883f0101014641e883f15aa0194040805d00921264028406580a6019456a807f003213ec079407f95aa01ae00c8005111d01960298ad500d602c44ed89e30176042404b82dd098201941a683d700fe279a05dc06b13b60b7405e83f103761e340f7831f11ae273c00e818312260a8c0708aea816313ec56a805300d602ec3c681bb063e07bc05e80b113a603e446d8019030622442ae8003105102f601d808d133a01f405d405395aa01e427d805180ba014c02880e2817702f405d84fb00021d8205ec10100d604440738567017a02fc2e3821109fe14dc0614101820204241eb818d0ffa01ac0814111801e039e073810189f6236a073c10901b601ac08180470732159c05d832305861ff430683d7150e179c31b84f3048e097403d867913b1036e27d80ae817720fc56a80ba817b011c40b800f00b500ce019833d022501ae56a883f00d6039c088406b907e004c56a8ac900d6036c024808181762772035c013159200ec0248acd107a2b5402382c9102e02f40fd8633010201ac036806302020752091c4fb13c5047e02e84fb1285046e004894281930424191800b11b5017e39f80c900bd01be54d81ed064a125c03782b082331da40c28854822702f427380328107135c04140fd81fa27ba088c06109f60332084c57513dd029e05389ea820f018c082c03b133d03fe024815e81fb0c844f940fb803a03b207cc9eb13da0b744f840f780ba03ce002889081df0f2401640ed87162452075c4d7030e0c9c39140e780ba012404640e393de017402489c481bf000c44840d980ba014a066c0cd13b902c605889ea81af00244cd40a189f601e204dc9490006224a038c1cd0c7e01c42fe83650c6207341b9809b0a9e133c03684a302ed018603089ec80c7018c38680ac80c7018c05089e10f860c3a050c06313ba0d7400380a0819b007448940a180c627741ae806313b6279c05089df13ba03344f189e713b6278406b80d913c9035e1a684f7064227a411089e304d606042c0897107c208fc3dc81b904ed033611083230002235a050c06313ba0d74003806313ba02841ae80630006200c4f080d7061d0286247803900c6279c4f289db13ba278c26b82dd0106025e46b808580020d72031c041022e018c08c804080c713ec02cc04f13dd01060428063019a0284044883d0082016405d40418112028441e804080b302240508059012d035e08b805903de03b424686030ace011c3f283990cb20eb4105821b08760acc2f780f9094e060418f812115ee174c46c8973066e251204bc11703de035c27d89eb11b625d402382dd0732007416089150c22022c11b8097128d035e27d89f08143018c05080cd89f627ba050c0bb0112123401c80a109f6001c3b040a18112123427d80cd128e08344f589f105ba27cc46688db09ae045c00e89150142059c00080a902c61a5c38540cd80061d82031c0850112018c05d80d709f6033206bc34d0be613ec4f589f105ba0884260831f102a236a04bc0e3041a025a031c063017713ec4f64063891a018c01c84fb13e627c405d800d11b50336003875e8177062406640638be613ec4f989eb00c627c2044c4fb0211021627d89f480c3007448a40598a8e02ec19d865b0a56101402c8061010a022203cc0df0092035c03c87d701a101e606f80d7009201e2068c01b01a1037e02e89b301be014c07d40df80ba035c01680fe81bb060c16340d7803e035402481e081ab01744d740d18d5e1afa02ec00b00b9032627d873e817f0ccc1488636813b135c167405d80ba027406a805d01a2027622a809d019101e601680be80bb002c06b802d00ba03243e1801700f1017600580d7005a1154222805d091a02fa06cc4830071035e06880d5803e13ec00b80051155034600f8017000a226a066c32501dd0326002805d80ba005c06480131131032600b805d00260a1a061c47f088a159c023805b102e02f409484ff079e)) (q (ReplayFast.packedGroup 6 0x602e8109004a183401e8019112200f402e810901d200044f888db02ba0cbc2ee40258006017454385e706260c441eb83490f5600f427989f5089e12142bb855909a6091c22f4023800a0174070848b008a1d8401e4015800e017427b84f913c1001e004805501b6028403c80070216008a003c0cb00f1000e0038003004e00540158025004e0174017402b8006001c00a802700ba00ac01d803d0062013c01640318006009c02e80070b8200ae0138025809200fc027802d00450056013805d002a0234018801f017900560138023004e0124077803e800f0104001c003000e017402184fb0056273a003c003004a010c27b80351356137c4d44003804a001c00780030806035a003c043004a001c02e870e800f001c0198042800f009406b8005001620c4021800709f6057c4a5889511be115c5668ac907360c1c171865114062814305860d13fa0c9c00a81a103ae1ff43dc8465122e0f5c0268976808700944d38005112e001c01289a700ba274c15e80118032094c01e4007800e00944d3805d13a628240218011011e00f2021c007014a00940038005134d001e0698043000e213a021c029004a1c3c0218011011d010e02e882e806713ec500402b889a030a014c0190079009608b800901fe003200ec01d0079008e00f803c801b009c08b800d13a62784014805907fe0222006c4f7001a21440708023107e00a2011c027105d00360068023014d0036015811709ee038401981091592003401e8025016a01a2015c00d007a045c4f0805900660222006c025059a0032011c025005200ac0c28023057a124427d84f711ae0384000804302120c841c680608087045c18e80648057008c08b88db13c200a40008059079222444fa846713e20c7404440238086124401180630096042401284b1071a01a2012c0271061008e0138831064e045c013810f004a06dc54381d7092e1cec0b7807b095612740d4854109aa0384015855d0c3a19ec0ba80228057081410f80ac804b045c013810f004a192432381ed064e045c3068027021e173c09082bf023a125c1db873b0056193c4a18003111d00962e78121023a08c4193860d057e1274012805680c700a401e83270962009c08c811713a613dc070806f0212088413580a28097009c08c8831059a0c9c258811700ee02541b0807d035201b4039804b03da026403180e080fb0c9c0b7809f054217a42f1828d05b607b430785cb08c61cec16181210126026a03bc32703660eac05580b701ba0c1415085e90bc607a41be860f0b960b0c09083bf04620524172406581b2002400083c900ee13ec032406386c6018a03bc00901b2009c4e989eb13ea27cc4f88467030a135c448800111b60c9c07580870f1e024c040406f86c600cc00480d9004e01dc03f89d313ea27cc4f8807d08ce01ba03fc4fb01b2002401389cf01b200a203bc0330012036405340638012036403183ff0209018e24584450066002406c802700ee046403189d713a2276405188d509ae0bfc16e84550079018e00480d900c501f64fa88db13e627c407c808280ef0364004848b088a115401e802901b2002401380ae80cb009c4e789e513b602b44f18467111d00ce1ff80d900122b24082803301b2009c4e7806387fe00a2019c0d9001a009c25a4029807a00cc03184fb007a02e40068065007a00cc031810909ee0384245803913c60b740148051037601f44f2831f015a061404e4029806604240068065007a018c27b80e1091600e44f182dd022e25c400c8085111e235c023800303062794078811a801b00f40198063021201dc08b802709ee0384243848b001a00a4056803913ca278c09b807e80ef00f401984fb00c500a619a81bb0052067c40b406f80022242031c10913c21d84031801911b6001c06f8947041a01dc1b880e501c2091c05989748067045c01e830b006627843b08063003a006446d809500de0bcc072820d0103000c4a3406f8112206440e8051000e27cc4f5806f076e02fc30880ce806713ec0198097007900ce01e803309f6276c00c807f800e223a019c1830646007427d880f102603cc00c85d30bd202fc08e812100f6206c110814502860994140810c80532b240738567006600a201ec07f007a020405089be810302ec03fc03d0012020201ec013001600f427d88e702c201fc0288a2f018a061c02e89dd08ae030c516800514360d6417f84d7037d01fe02e803d09f6277422b816112fe01fc5668a2e80ff032401e84fb14520f8402e89dd08ae001444d80c3145a002c47380c500fe0ddc4a88011143500f602e8a2b02c2031c00288ab015200f400a8932807b263402e89ed0186298c515800b11ee032452f80c50c7a299c01e8acd14c900f60c38325007a0ae2054c05d1456031c4f680c314c600144558161001623dc0648a5f00a2299419280151266053431e801314ce05b452980a90686135c2658794818b02f40628a0a819301740b0848b0ca2031c56989dc818f13ec22b89ec817b031c01380bd0092054a05ec0bd01aa009a063ca2b017b009c27d80bc8147009c4ea408f8ac6023c28380a280ef083403b40c38012054432283450c2600e41c78223025608541498126817f17a42e9864d06aa01ec40d823104ca0a0407a40b380a202ca05cc01d012902be00c8001111902b603c89e6812b) (ReplayFast.packedGroup 4 0x6001400080070012005c033400780060014003801f003600f422a802d0b1201d2004c4fb0009001e00180490001001603c80038006003400040038012045c000c0070026000c003800104a6001401e801d006e00a41cf40038022001c0008015001608ac2e185390006115c09d81a9027204f415785bd000a003c011801900be024401f82e30542030200cc457001e001404585690ca2148c298812507320eb4200801904a600f401280708033000c29182c10032183401e8a8706a605cc285853c80330b04305860d03422a1c23480190041009601280f306fe00642f4864105a211a40104025800604b41508278804706642b68603024a016c1e384af0ffe168a010c00310d6199c45c4015829e115c21e4011800e00040588007000213ec008800511310006000800700ba029a000c00700ba005407080010042038c0118003001e047c1cd805d0ca2113c27d848b13ca02b401c89e301d6002c46b402380ba0384000800b008e014a010c007002a000402e80e1004201440c684fb12e20f843fe88d70336167a010c007002a000402e84fb13ca0c843e3806a80030174070802300ba0424000831f01fa0c8c40b819b11b5000602e8109004a18340008021107e1eac44889f30622172430a819513e1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18554 : (runProg 6 (evenMask 217) (s18554,get4 s18554 0) p18554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h66 h69 h75 h89 h105 h114 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s18554 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z6332,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1247 96),(R Z7637 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2375 112),Z3616⟩,⟨⟨Z378,(R Z6782 u89 89),Z378,Z378⟩,(R u32 Z1574 32),(R u113 Z2713 113),Z3881⟩,⟨⟨Z764,(R Z7018 u105 105),Z764,Z764⟩,Z1866,(R u122 (R Z2995 u121 121) 122),Z5336⟩,⟨⟨Z1095,(R Z7436 u89 89),Z1095,Z1095⟩,(R u112 Z2058 112),Z3264,Z5720⟩⟩,⟨⟨⟨Z141,Z6428,Z141,Z141⟩,⟨(R u75 Z1394 75),(R Z7691 u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,(R u112 Z2429 112),Z3672⟩,⟨⟨(R u66 Z502 66),(R Z6833 u89 89),(R u66 Z502 66),(R u66 Z502 66)⟩,(R u32 Z1635 32),Z2764,Z5071⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7121 u89 89) u105 105),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1930,(R u123 (R Z3049 u121 121) 123),Z5445⟩,⟨⟨Z1143,(R Z7494 u105 105),Z1143,Z1143⟩,(R Z2162 u58 58),Z3372,Z5813⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6516 u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z7713 u89 89) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2487 112),Z3799⟩,⟨⟨(R u75 Z593 75),Z6895,(R u75 Z593 75),(R u75 Z593 75)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2817,Z5166⟩,⟨⟨Z993,(R Z7204 u89 89),Z993,Z993⟩,Z1972,(R u57 Z3112 57),Z5547⟩,⟨⟨Z1180,Z7534,Z1180,Z1180⟩,(R u48 Z2254 48),Z3460,Z5871⟩⟩,⟨⟨⟨(R u3 Z306 3),Z6688,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R Z1514 u89 89),Z7775,(R Z1514 u89 89),(R Z1514 u89 89)⟩,Z2647,Z3854⟩,⟨⟨Z671,Z6973,Z671,Z671⟩,Z1828,Z2867,Z5271⟩,⟨⟨Z1037,(R Z7258 u105 105),Z1037,Z1037⟩,Z2016,(R Z3181 u58 58),Z5585⟩,⟨⟨(R u32 Z1209 32),(R (R Z7581 u89 89) u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2313,Z3515,(R Z6141 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z6384,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z7645 u105 105),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 Z2385 112),Z3632⟩,⟨⟨Z404,(R Z6795 u89 89),Z404,Z404⟩,(R u32 Z1582 32),(R u113 Z2720 113),Z3886⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7046 u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1870,(R u123 Z3030 123),Z5362⟩,⟨⟨Z1114,(R Z7443 u89 89),Z1114,Z1114⟩,(R u112 Z2067 112),(R u112 (R u96 Z3300 96) 112),Z5728⟩⟩,⟨⟨⟨Z159,(R Z6452 u89 89),Z159,Z159⟩,⟨(R u123 Z1404 123),(R Z7697 u89 89),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u112 Z2433 112),Z3708⟩,⟨⟨(R u75 Z544 75),(R Z6841 u105 105),(R u75 Z544 75),(R u75 Z544 75)⟩,(R u96 Z1644 96),(R Z2782 u114 114),Z5088⟩,⟨⟨(R u66 Z926 66),(R Z7127 u89 89),(R u66 Z926 66),(R u66 Z926 66)⟩,Z1946,(R (R Z3075 u58 58) u59 59),Z5480⟩,⟨⟨Z1148,Z7508,Z1148,Z1148⟩,(R u122 Z2181 122),Z3393,Z5827⟩⟩,⟨⟨⟨Z267,(R Z6532 u89 89),Z267,Z267⟩,⟨Z1483,(R Z7719 u89 89),Z1483,Z1483⟩,(R u123 (R u113 Z2603 113) 123),Z3817⟩,⟨⟨Z618,Z6937,Z618,Z618⟩,(R u66 Z1756 66),Z2827,Z5179⟩,⟨⟨Z1014,Z7221,Z1014,Z1014⟩,Z1977,(R u57 Z3124 57),Z5562⟩,⟨⟨Z1188,(R Z7547 u105 105),Z1188,Z1188⟩,(R u112 Z2273 112),Z3467,Z5964⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6724 u105 105),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R Z7781 u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2652 u50 50) u51 51),Z3862⟩,⟨⟨Z697,(R Z6984 u89 89),Z697,Z697⟩,Z1845,Z2879,Z5291⟩,⟨⟨Z1041,(R Z7277 u105 105),Z1041,Z1041⟩,Z2021,(R u122 Z3191 122),Z5649⟩,⟨⟨(R u32 Z1218 32),(R Z7587 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2330,Z3524,Z6156⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z6406 u89 89),(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u122 Z1348 122),(R Z7660 u105 105),(R u122 Z1348 122),(R u122 Z1348 122)⟩,Z2401,Z3641⟩,⟨⟨Z472,(R Z6811 u105 105),Z472,Z472⟩,(R u96 Z1602 96),Z2734,Z4903⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7088 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R u123 Z3035 123),Z5390⟩,⟨⟨Z1130,(R Z7461 u105 105),Z1130,Z1130⟩,(R u112 Z2074 112),Z3320,Z5745⟩⟩,⟨⟨⟨(R u66 Z180 66),Z6476,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u32 Z1424 32),(R Z7701 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2471 48),Z3756⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z6863 u105 105),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R u96 Z1651 96),Z2787,Z5113⟩,⟨⟨(R u3 Z942 3),Z7132,(R u3 Z942 3),(R u3 Z942 3)⟩,Z1954,(R u123 (R u122 Z3081 122) 123),Z5525⟩,⟨⟨Z1162,(R Z7514 u89 89),Z1162,Z1162⟩,(R (R Z2214 u11 11) u59 59),Z3418,Z5837⟩⟩,⟨⟨⟨(R u66 Z285 66),Z6584,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨Z1489,(R Z7729 u89 89),Z1489,Z1489⟩,(R u113 Z2613 113),Z3824⟩,⟨⟨Z647,Z6950,Z647,Z647⟩,(R u3 Z1772 3),Z2838,Z5192⟩,⟨⟨Z1019,(R Z7239 u89 89),Z1019,Z1019⟩,Z1993,(R Z3152 u121 121),Z5571⟩,⟨⟨Z1192,Z7568,Z1192,Z1192⟩,(R u112 Z2281 112),Z3493,Z6080⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6738,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R Z7799 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2674,Z3868⟩,⟨⟨Z723,(R Z6988 u89 89),Z723,Z723⟩,Z1850,Z2890,Z5301⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7412 u89 89),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2030,(R Z3234 u59 59),Z5680⟩,⟨⟨(R u96 Z1232 96),(R Z7612 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2341,Z3559,Z6304⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z6421 u105 105),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R u122 Z1353 122),(R Z7672 u105 105),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u48 Z2409 48),Z3665⟩,⟨⟨(R u66 Z496 66),(R Z6829 u89 89),(R u66 Z496 66),(R u66 Z496 66)⟩,(R u96 Z1606 96),Z2754,Z5056⟩,⟨⟨Z894,(R Z7111 u105 105),Z894,Z894⟩,(R (R Z1920 u69 69) u97 97),(R u123 Z3045 123),Z5407⟩,⟨⟨Z1139,(R Z7473 u105 105),Z1139,Z1139⟩,Z2136,Z3333,Z5777⟩⟩,⟨⟨⟨Z184,(R Z6498 u89 89),Z184,Z184⟩,⟨(R u96 Z1440 96),(R Z7707 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2479 112),Z3762⟩,⟨⟨Z565,Z6869,Z565,Z565⟩,(R u96 Z1657 96),Z2807,Z5136⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z7153 u105 105),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z1959,(R u122 Z3094 122),Z5538⟩,⟨⟨Z1173,(R Z7518 u89 89),Z1173,Z1173⟩,(R u123 (R u75 Z2235 75) 123),Z3447,Z5859⟩⟩,⟨⟨⟨(R u66 Z290 66),(R Z6632 u105 105),(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1507,(R Z7749 u105 105),Z1507,Z1507⟩,(R u113 Z2617 113),Z3828⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6961,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R Z1817 u67 67) u97 97),Z2862,Z5250⟩,⟨⟨Z1024,(R Z7243 u89 89),Z1024,Z1024⟩,Z2009,(R Z3157 u121 121),Z5580⟩,⟨⟨Z1198,Z7574,Z1198,Z1198⟩,Z2300,Z3509,Z6124⟩⟩,⟨⟨⟨Z357,Z6742,Z357,Z357⟩,⟨(R u96 Z1558 96),(R Z7822 u105 105),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2678 u114 114),Z3876⟩,⟨⟨(R Z747 u11 11),Z7004,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1854,(R u57 (R u49 Z2911 49) 57),Z5312⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z7425,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,(R u48 Z2045 48),(R u123 Z3249 123),Z5692⟩,⟨⟨(R u96 Z1241 96),(R Z7633 u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2360 48),Z3589,Z6316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z6336,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u57 Z1258 57),(R Z7638 u89 89),(R u57 Z1258 57),(R u57 Z1258 57)⟩,(R u112 Z2376 112),Z3617⟩,⟨⟨Z379,Z6784,Z379,Z379⟩,(R u32 Z1578 32),(R u113 Z2714 113),Z3882⟩,⟨⟨(R u75 Z768 75),(R Z7021 u105 105),(R u75 Z768 75),(R u75 Z768 75)⟩,Z1867,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5337⟩,⟨⟨Z1101,(R (R Z7437 u89 89) u105 105),Z1101,Z1101⟩,(R u112 Z2061 112),(R u48 (R u32 Z3274 32) 48),Z5723⟩⟩,⟨⟨⟨(R u3 Z148 3),Z6432,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u123 Z1395 123),(R Z7692 u89 89),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2430 112),Z3677⟩,⟨⟨(R u66 Z503 66),(R Z6834 u89 89),(R u66 Z503 66),(R u66 Z503 66)⟩,(R u32 Z1636 32),Z2776,Z5072⟩,⟨⟨Z920,(R Z7122 u89 89),Z920,Z920⟩,Z1931,Z3052,Z5453⟩,⟨⟨Z1144,(R Z7501 u89 89),Z1144,Z1144⟩,(R u122 Z2176 122),Z3375,Z5815⟩⟩,⟨⟨⟨Z247,(R Z6517 u89 89),Z247,Z247⟩,⟨(R u96 Z1452 96),(R (R Z7714 u89 89) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u113 Z2511 113),Z3810⟩,⟨⟨(R u75 Z595 75),(R Z6906 u89 89),(R u75 Z595 75),(R u75 Z595 75)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2818,Z5170⟩,⟨⟨Z1002,(R Z7216 u89 89),Z1002,Z1002⟩,Z1973,Z3115,Z5548⟩,⟨⟨Z1185,Z7538,Z1185,Z1185⟩,(R u48 Z2259 48),Z3462,Z5872⟩⟩,⟨⟨⟨Z320,Z6700,Z320,Z320⟩,⟨Z1516,(R Z7776 u105 105),Z1516,Z1516⟩,Z2648,Z3859⟩,⟨⟨Z676,(R Z6975 u105 105),Z676,Z676⟩,Z1834,Z2869,Z5275⟩,⟨⟨Z1038,(R Z7265 u105 105),Z1038,Z1038⟩,Z2018,Z3182,Z5586⟩,⟨⟨(R u32 Z1210 32),(R Z7582 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2314,Z3517,(R Z6143 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z6402,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1307,(R Z7653 u105 105),Z1307,Z1307⟩,(R u112 Z2387 112),Z3633⟩,⟨⟨Z405,(R Z6799 u105 105),Z405,Z405⟩,(R u96 Z1599 96),(R u113 Z2724 113),Z4848⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7071 u89 89),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1871,(R u123 Z3031 123),Z5378⟩,⟨⟨Z1121,Z7453,Z1121,Z1121⟩,(R u112 Z2070 112),(R u112 (R u96 Z3306 96) 112),Z5730⟩⟩,⟨⟨⟨Z160,Z6460,Z160,Z160⟩,⟨(R u123 (R u75 Z1406 75) 123),(R (R Z7698 u89 89) u105 105),(R u123 (R u75 Z1406 75) 123),(R u123 (R u75 Z1406 75) 123)⟩,(R u112 Z2435 112),Z3710⟩,⟨⟨(R u75 Z545 75),(R Z6849 u105 105),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u96 Z1645 96),(R Z2783 u114 114),Z5108⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z7128,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1950,(R Z3077 u59 59),Z5484⟩,⟨⟨Z1151,Z7511,Z1151,Z1151⟩,(R u122 Z2182 122),Z3394,Z5830⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z6548,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1484,(R Z7722 u89 89),Z1484,Z1484⟩,(R u113 Z2604 113),Z3820⟩,⟨⟨Z628,(R Z6939 u105 105),Z628,Z628⟩,(R (R Z1759 u97 97) u114 114),Z2835,Z5181⟩,⟨⟨Z1015,(R Z7227 u89 89),Z1015,Z1015⟩,Z1984,Z3133,Z5564⟩,⟨⟨Z1189,(R Z7548 u105 105),Z1189,Z1189⟩,(R u112 Z2275 112),Z3488,Z6008⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6725,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),Z7787,(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2659,Z3863⟩,⟨⟨Z703,(R (R Z6985 u89 89) u105 105),Z703,Z703⟩,Z1846,Z2882,Z5292⟩,⟨⟨Z1042,(R Z7400 u89 89),Z1042,Z1042⟩,Z2022,Z3193,Z5652⟩,⟨⟨(R u32 Z1219 32),(R Z7590 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2331,Z3525,Z6168⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z6407 u89 89),(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R u122 Z1349 122),(R Z7667 u105 105),(R u122 Z1349 122),(R u122 Z1349 122)⟩,(R u48 Z2406 48),Z3658⟩,⟨⟨Z478,Z6812,Z478,Z478⟩,(R u96 Z1603 96),Z2748,Z5001⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7096 u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R u123 Z3042 123),Z5395⟩,⟨⟨Z1131,(R Z7468 u105 105),Z1131,Z1131⟩,(R u112 Z2076 112),Z3322,Z5746⟩⟩,⟨⟨⟨(R u66 Z181 66),Z6480,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1426 32),(R Z7704 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2475 112),Z3758⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z6864 u105 105),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R u96 Z1652 96),Z2795,Z5114⟩,⟨⟨(R u3 Z953 3),(R Z7138 u105 105),(R u3 Z953 3),(R u3 Z953 3)⟩,Z1955,(R u123 (R u122 Z3082 122) 123),Z5530⟩,⟨⟨Z1164,(R (R Z7515 u89 89) u105 105),Z1164,Z1164⟩,(R u123 Z2223 123),Z3420,Z5841⟩⟩,⟨⟨⟨(R u66 Z286 66),Z6600,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨Z1500,(R Z7734 u105 105),Z1500,Z1500⟩,(R u113 Z2614 113),Z3825⟩,⟨⟨Z654,(R Z6952 u105 105),Z654,Z654⟩,Z1796,Z2839,Z5201⟩,⟨⟨Z1021,(R Z7240 u89 89),Z1021,Z1021⟩,Z1996,(R Z3153 u121 121),Z5575⟩,⟨⟨Z1193,(R Z7571 u105 105),Z1193,Z1193⟩,(R u112 Z2285 112),Z3495,Z6084⟩⟩,⟨⟨⟨Z353,Z6739,Z353,Z353⟩,⟨(R u96 Z1548 96),(R Z7802 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2675 u114 114),Z3873⟩,⟨⟨Z724,(R Z6991 u89 89),Z724,Z724⟩,Z1851,Z2891,Z5302⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z7413,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R u48 Z2035 48),Z3235,Z5685⟩,⟨⟨(R u96 Z1235 96),(R Z7613 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R Z2343 u105 105),Z3572,(R Z6305 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),(R Z6422 u105 105),(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R Z1354 u89 89),(R Z7688 u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u48 Z2410 48),Z3666⟩,⟨⟨Z497,(R Z6830 u89 89),Z497,Z497⟩,(R u96 Z1607 96),(R (R Z2755 u50 50) u53 53),Z5061⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z7118 u89 89),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,(R (R Z1922 u69 69) u97 97),(R u123 (R Z3046 u121 121) 123),Z5414⟩,⟨⟨Z1140,Z7489,Z1140,Z1140⟩,Z2145,Z3335,Z5785⟩⟩,⟨⟨⟨Z185,(R Z6499 u89 89),Z185,Z185⟩,⟨(R u96 Z1444 96),(R Z7708 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2481 112),Z3763⟩,⟨⟨(R Z588 u11 11),(R Z6890 u89 89),(R Z588 u11 11),(R Z588 u11 11)⟩,(R u96 Z1658 96),(R (R Z2810 u51 51) u53 53),Z5137⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z7154 u105 105),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,Z1960,Z3105,Z5539⟩,⟨⟨Z1175,(R Z7521 u89 89),Z1175,Z1175⟩,(R u48 Z2243 48),Z3451,Z5862⟩⟩,⟨⟨⟨Z293,Z6656,Z293,Z293⟩,⟨Z1508,(R Z7750 u105 105),Z1508,Z1508⟩,Z2628,Z3830⟩,⟨⟨(R Z668 u69 69),(R Z6964 u105 105),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1818,Z2864,Z5251⟩,⟨⟨Z1025,(R Z7244 u89 89),Z1025,Z1025⟩,Z2010,Z3158,Z5581⟩,⟨⟨Z1199,(R Z7578 u89 89),Z1199,Z1199⟩,Z2304,Z3510,(R Z6128 u89 89)⟩⟩,⟨⟨⟨Z359,Z6743,Z359,Z359⟩,⟨(R u96 Z1559 96),(R Z7823 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R Z2680 u114 114),Z3877⟩,⟨⟨(R Z749 u11 11),(R Z7009 u105 105),(R Z749 u11 11),(R Z749 u11 11)⟩,Z1860,(R u57 (R u49 Z2913 49) 57),Z5329⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7427 u105 105),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,(R u48 Z2047 48),(R u123 Z3250 123),Z5704⟩,⟨⟨(R u96 Z1242 96),(R Z7634 u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2361 48),Z3613,Z6320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z6348,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u57 Z1261 57),(R Z7639 u89 89),(R u57 Z1261 57),(R u57 Z1261 57)⟩,(R u112 Z2377 112),Z3619⟩,⟨⟨Z380,(R Z6786 u105 105),Z380,Z380⟩,(R u32 Z1579 32),(R u113 Z2718 113),Z3883⟩,⟨⟨Z774,(R Z7042 u89 89),Z774,Z774⟩,Z1868,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5338⟩,⟨⟨Z1102,(R Z7438 u89 89),Z1102,Z1102⟩,(R u112 Z2064 112),(R u48 (R u32 Z3280 32) 48),Z5724⟩⟩,⟨⟨⟨(R u3 Z151 3),Z6436,(R u3 Z151 3),(R u3 Z151 3)⟩,⟨(R u123 (R u75 Z1396 75) 123),(R Z7693 u89 89),(R u123 (R u75 Z1396 75) 123),(R u123 (R u75 Z1396 75) 123)⟩,(R u112 Z2431 112),Z3701⟩,⟨⟨Z504,(R Z6835 u89 89),Z504,Z504⟩,(R u32 Z1642 32),Z2780,Z5082⟩,⟨⟨(R u66 Z921 66),(R Z7123 u89 89),(R u66 Z921 66),(R u66 Z921 66)⟩,Z1934,(R (R Z3073 u58 58) u59 59),Z5459⟩,⟨⟨Z1146,Z7503,Z1146,Z1146⟩,(R u122 Z2178 122),Z3378,Z5816⟩⟩,⟨⟨⟨Z261,(R Z6519 u89 89),Z261,Z261⟩,⟨(R u96 Z1456 96),(R (R Z7717 u89 89) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),Z3813⟩,⟨⟨(R u75 Z600 75),(R Z6910 u105 105),(R u75 Z600 75),(R u75 Z600 75)⟩,Z1749,Z2819,Z5172⟩,⟨⟨Z1004,Z7217,Z1004,Z1004⟩,Z1975,(R u57 Z3117 57),Z5550⟩,⟨⟨Z1186,(R Z7539 u105 105),Z1186,Z1186⟩,(R u48 Z2261 48),Z3463,Z5874⟩⟩,⟨⟨⟨Z336,Z6713,Z336,Z336⟩,⟨(R u32 Z1520 32),(R Z7777 u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R Z2649 u50 50) u51 51),Z3860⟩,⟨⟨Z694,(R Z6982 u89 89),Z694,Z694⟩,Z1843,Z2870,Z5286⟩,⟨⟨Z1039,(R Z7272 u105 105),Z1039,Z1039⟩,Z2019,(R Z3184 u58 58),Z5597⟩,⟨⟨(R u32 Z1215 32),(R Z7583 u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2315,Z3519,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z6404,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1315,Z7655,Z1315,Z1315⟩,(R u112 Z2388 112),Z3635⟩,⟨⟨Z459,Z6806,Z459,Z459⟩,(R u96 Z1600 96),(R u113 Z2725 113),Z4875⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7075 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1873,(R u123 Z3033 123),Z5381⟩,⟨⟨Z1125,(R Z7454 u105 105),Z1125,Z1125⟩,(R u112 Z2071 112),(R u112 (R u96 Z3309 96) 112),Z5731⟩⟩,⟨⟨⟨Z161,Z6464,Z161,Z161⟩,⟨(R u32 Z1418 32),(R Z7699 u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2436 112),Z3716⟩,⟨⟨(R u75 Z548 75),(R Z6856 u105 105),(R u75 Z548 75),(R u75 Z548 75)⟩,(R u96 Z1647 96),(R Z2785 u114 114),Z5109⟩,⟨⟨Z936,Z7129,Z936,Z936⟩,Z1951,(R Z3078 u58 58),Z5505⟩,⟨⟨Z1160,(R Z7512 u89 89),Z1160,Z1160⟩,(R Z2184 u105 105),Z3395,Z5831⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z6574 u105 105),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1485,(R Z7723 u89 89),Z1485,Z1485⟩,(R u113 Z2605 113),Z3821⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z6945,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1765,Z2836,Z5182⟩,⟨⟨Z1016,(R Z7231 u105 105),Z1016,Z1016⟩,Z1989,Z3141,Z5565⟩,⟨⟨Z1190,(R Z7551 u105 105),Z1190,Z1190⟩,(R u112 Z2279 112),Z3489,Z6012⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6733,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R Z7797 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2672,Z3864⟩,⟨⟨Z720,(R Z6986 u89 89),Z720,Z720⟩,Z1847,Z2887,Z5296⟩,⟨⟨Z1044,Z7402,Z1044,Z1044⟩,Z2024,(R u122 Z3202 122),Z5671⟩,⟨⟨(R u32 Z1221 32),(R Z7598 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2335,Z3533,Z6212⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),(R Z6408 u89 89),(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u122 Z1351 122),(R Z7668 u105 105),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u48 Z2407 48),Z3661⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R Z6818 u89 89),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R u96 Z1604 96),Z2749,Z5028⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7100 u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R u123 Z3043 123),Z5396⟩,⟨⟨Z1134,(R Z7469 u105 105),Z1134,Z1134⟩,(R u57 Z2089 57),Z3328,Z5757⟩⟩,⟨⟨⟨(R u66 Z182 66),Z6492,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u32 Z1431 32),(R (R Z7705 u89 89) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2477 112),Z3759⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R Z6865 u105 105),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R u96 Z1654 96),Z2796,Z5131⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z7145 u105 105),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,Z1956,(R u122 Z3092 122),Z5534⟩,⟨⟨Z1167,(R Z7516 u89 89),Z1167,Z1167⟩,(R u75 Z2224 75),Z3433,Z5849⟩⟩,⟨⟨⟨Z287,Z6616,Z287,Z287⟩,⟨Z1501,Z7736,Z1501,Z1501⟩,(R u123 (R u113 Z2615 113) 123),Z3826⟩,⟨⟨Z660,Z6959,Z660,Z660⟩,(R (R Z1814 u67 67) u97 97),Z2840,Z5206⟩,⟨⟨Z1022,(R (R Z7241 u89 89) u105 105),Z1022,Z1022⟩,Z2004,(R Z3154 u121 121),Z5576⟩,⟨⟨Z1196,Z7572,Z1196,Z1196⟩,(R u112 Z2286 112),Z3496,Z6100⟩⟩,⟨⟨⟨Z354,Z6740,Z354,Z354⟩,⟨(R u96 Z1549 96),(R Z7818 u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R Z2676 u114 114),Z3874⟩,⟨⟨Z739,(R Z6994 u105 105),Z739,Z739⟩,Z1852,Z2892,Z5308⟩,⟨⟨Z1072,(R Z7416 u105 105),Z1072,Z1072⟩,(R u48 Z2038 48),(R Z3236 u59 59),Z5686⟩,⟨⟨(R u96 Z1236 96),(R Z7614 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2344 u105 105),Z3575,(R Z6307 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z6423 u105 105),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1360,(R Z7689 u89 89),Z1360,Z1360⟩,(R u48 Z2411 48),Z3668⟩,⟨⟨Z498,(R Z6831 u89 89),Z498,Z498⟩,(R u32 Z1628 32),(R (R Z2757 u50 50) u53 53),Z5066⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z7119 u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z1923 u69 69) u97 97),(R u123 (R Z3047 u121 121) 123),Z5417⟩,⟨⟨Z1141,(R Z7490 u89 89),Z1141,Z1141⟩,Z2151,Z3337,Z5788⟩⟩,⟨⟨⟨Z186,(R Z6500 u89 89),Z186,Z186⟩,⟨(R u96 Z1445 96),(R Z7711 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2482 112),Z3794⟩,⟨⟨(R Z590 u11 11),Z6891,(R Z590 u11 11),(R Z590 u11 11)⟩,Z1712,(R (R Z2813 u51 51) u53 53),Z5151⟩,⟨⟨Z989,(R Z7157 u105 105),Z989,Z989⟩,Z1962,Z3108,Z5540⟩,⟨⟨Z1177,(R Z7524 u105 105),Z1177,Z1177⟩,(R u48 Z2248 48),Z3452,Z5865⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6672,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1512,(R Z7753 u105 105),Z1512,Z1512⟩,Z2645,Z3831⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6966,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1821,Z2865,Z5256⟩,⟨⟨Z1031,(R Z7247 u89 89),Z1031,Z1031⟩,Z2014,Z3168,Z5582⟩,⟨⟨Z1200,(R Z7579 u89 89),Z1200,Z1200⟩,Z2310,Z3512,Z6136⟩⟩,⟨⟨⟨Z360,(R Z6753 u89 89),Z360,Z360⟩,⟨(R u96 Z1560 96),(R Z7826 u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2708 113),Z3878⟩,⟨⟨(R u75 Z761 75),(R Z7016 u105 105),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1863,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5330⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z7434 u89 89),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,(R u48 Z2048 48),Z3252,Z5706⟩,⟨⟨(R u96 Z1244 96),(R Z7635 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u48 Z2362 48),Z3614,(R Z6324 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z6380,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨(R u57 Z1267 57),(R Z7642 u89 89),(R u57 Z1267 57),(R u57 Z1267 57)⟩,(R u112 Z2378 112),Z3620⟩,⟨⟨Z403,Z6794,Z403,Z403⟩,(R u32 Z1581 32),(R u113 Z2719 113),Z3885⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7043,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1869,(R u122 (R Z2998 u114 114) 122),Z5361⟩,⟨⟨Z1105,(R Z7439 u89 89),Z1105,Z1105⟩,(R u112 Z2065 112),(R u48 (R u32 Z3284 32) 48),Z5727⟩⟩,⟨⟨⟨Z158,Z6448,Z158,Z158⟩,⟨(R u75 Z1403 75),(R Z7696 u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u112 Z2432 112),Z3703⟩,⟨⟨(R u66 Z505 66),(R Z6838 u89 89),(R u66 Z505 66),(R u66 Z505 66)⟩,(R u96 Z1643 96),(R Z2781 u114 114),Z5087⟩,⟨⟨(R u66 Z923 66),(R Z7124 u89 89),(R u66 Z923 66),(R u66 Z923 66)⟩,Z1943,(R (R Z3074 u58 58) u59 59),Z5477⟩,⟨⟨Z1147,(R Z7505 u105 105),Z1147,Z1147⟩,(R u122 Z2179 122),Z3380,Z5826⟩⟩,⟨⟨⟨Z262,(R Z6520 u89 89),Z262,Z262⟩,⟨Z1466,(R Z7718 u89 89),Z1466,Z1466⟩,(R u113 Z2602 113),Z3816⟩,⟨⟨Z617,(R Z6935 u89 89),Z617,Z617⟩,(R u66 Z1753 66),Z2823,Z5177⟩,⟨⟨Z1005,(R Z7220 u105 105),Z1005,Z1005⟩,Z1976,Z3121,Z5558⟩,⟨⟨Z1187,(R Z7546 u105 105),Z1187,Z1187⟩,(R u112 Z2269 112),Z3465,Z5956⟩⟩,⟨⟨⟨Z346,(R Z6720 u89 89),Z346,Z346⟩,⟨(R u32 Z1523 32),(R Z7778 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2651 u50 50) u51 51),Z3861⟩,⟨⟨Z695,(R Z6983 u89 89),Z695,Z695⟩,Z1844,Z2878,Z5290⟩,⟨⟨Z1040,(R Z7274 u105 105),Z1040,Z1040⟩,Z2020,(R u122 Z3189 122),Z5624⟩,⟨⟨(R u32 Z1216 32),(R Z7584 u89 89),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2329,Z3521,Z6152⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z6405 u89 89),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1324,Z7659,Z1324,Z1324⟩,(R u112 Z2389 112),Z3639⟩,⟨⟨Z471,(R Z6807 u89 89),Z471,Z471⟩,(R u96 Z1601 96),(R u113 Z2726 113),Z4900⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7084 u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R (R Z1892 u33 33) u53 53),(R u123 Z3034 123),Z5389⟩,⟨⟨Z1129,Z7460,Z1129,Z1129⟩,(R u112 Z2073 112),(R u112 (R u96 Z3310 96) 112),Z5743⟩⟩,⟨⟨⟨(R u66 Z179 66),Z6472,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u32 Z1420 32),(R Z7700 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2457 48),Z3719⟩,⟨⟨(R u75 Z557 75),Z6857,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u96 Z1649 96),(R Z2786 u114 114),Z5111⟩,⟨⟨Z941,(R Z7130 u105 105),Z941,Z941⟩,Z1953,(R u123 (R u122 Z3080 122) 123),Z5508⟩,⟨⟨Z1161,(R Z7513 u89 89),Z1161,Z1161⟩,Z2189,Z3399,Z5833⟩⟩,⟨⟨⟨(R u66 Z284 66),(R Z6576 u105 105),(R u66 Z284 66),(R u66 Z284 66)⟩,⟨Z1486,(R Z7726 u89 89),Z1486,Z1486⟩,(R u123 (R u113 Z2612 113) 123),Z3823⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6948 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1770,Z2837,Z5189⟩,⟨⟨Z1017,(R Z7238 u89 89),Z1017,Z1017⟩,Z1990,Z3147,Z5570⟩,⟨⟨Z1191,(R Z7567 u89 89),Z1191,Z1191⟩,(R u112 Z2280 112),Z3491,Z6052⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6737 u89 89),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1546 96),(R Z7798 u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2673,Z3866⟩,⟨⟨Z721,(R Z6987 u89 89),Z721,Z721⟩,Z1848,Z2888,Z5299⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z7404 u105 105),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2028,Z3211,Z5679⟩,⟨⟨(R u96 Z1229 96),(R Z7605 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2337,Z3540,Z6300⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z6420,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u122 Z1352 122),(R Z7669 u105 105),(R u122 Z1352 122),(R u122 Z1352 122)⟩,(R u48 Z2408 48),Z3663⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6822 u105 105),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1605 96),Z2750,Z5053⟩,⟨⟨Z883,(R Z7107 u89 89),Z883,Z883⟩,Z1899,(R u123 Z3044 123),Z5402⟩,⟨⟨Z1137,(R Z7470 u105 105),Z1137,Z1137⟩,(R (R Z2105 u9 9) u33 33),Z3331,Z5760⟩⟩,⟨⟨⟨(R u66 Z183 66),(R Z6497 u89 89),(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1432 32),(R Z7706 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2478 112),Z3760⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z6868 u105 105),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,(R u96 Z1656 96),Z2797,Z5132⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z7152 u105 105),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z1958,(R u122 Z3093 122),Z5537⟩,⟨⟨Z1168,(R Z7517 u89 89),Z1168,Z1168⟩,(R u123 Z2232 123),Z3437,Z5852⟩⟩,⟨⟨⟨Z289,Z6628,Z289,Z289⟩,⟨Z1502,(R Z7748 u105 105),Z1502,Z1502⟩,(R u123 (R u113 Z2616 113) 123),Z3827⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6960 u89 89),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R Z1815 u67 67) u97 97),Z2841,Z5248⟩,⟨⟨Z1023,(R Z7242 u89 89),Z1023,Z1023⟩,Z2007,(R Z3156 u121 121),Z5579⟩,⟨⟨Z1197,Z7573,Z1197,Z1197⟩,Z2295,Z3500,Z6120⟩⟩,⟨⟨⟨Z356,(R Z6741 u105 105),Z356,Z356⟩,⟨(R u96 Z1556 96),(R Z7819 u105 105),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R Z2677 u114 114),Z3875⟩,⟨⟨(R Z745 u11 11),(R Z7002 u105 105),(R Z745 u11 11),(R Z745 u11 11)⟩,Z1853,(R u57 (R u49 Z2910 49) 57),Z5309⟩,⟨⟨Z1077,(R Z7423 u89 89),Z1077,Z1077⟩,(R u48 Z2044 48),(R u123 Z3248 123),Z5691⟩,⟨⟨(R u96 Z1238 96),(R Z7617 u105 105),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2345,Z3579,(R Z6308 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),(R Z6424 u105 105),(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R (R Z1385 u11 11) u59 59),(R (R Z7690 u89 89) u105 105),(R (R Z1385 u11 11) u59 59),(R (R Z1385 u11 11) u59 59)⟩,(R u112 Z2428 112),Z3670⟩,⟨⟨Z501,(R (R Z6832 u89 89) u105 105),Z501,Z501⟩,(R u32 Z1629 32),(R (R Z2759 u50 50) u53 53),Z5067⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7120 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1924,(R u123 (R Z3048 u121 121) 123),Z5429⟩,⟨⟨Z1142,Z7492,Z1142,Z1142⟩,(R Z2159 u58 58),Z3339,Z5810⟩⟩,⟨⟨⟨Z187,(R Z6512 u89 89),Z187,Z187⟩,⟨(R u96 Z1446 96),(R (R Z7712 u89 89) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2484 112),Z3795⟩,⟨⟨Z591,(R Z6894 u105 105),Z591,Z591⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2815,Z5164⟩,⟨⟨Z992,Z7158,Z992,Z992⟩,Z1967,Z3109,Z5541⟩,⟨⟨Z1178,(R Z7532 u105 105),Z1178,Z1178⟩,(R u48 Z2253 48),Z3456,Z5870⟩⟩,⟨⟨⟨Z300,Z6676,Z300,Z300⟩,⟨(R Z1513 u89 89),(R Z7769 u105 105),(R Z1513 u89 89),(R Z1513 u89 89)⟩,Z2646,Z3832⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z6971 u89 89),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,Z1822,Z2866,Z5257⟩,⟨⟨Z1036,(R Z7250 u105 105),Z1036,Z1036⟩,Z2015,(R Z3179 u58 58),Z5583⟩,⟨⟨(R u32 Z1206 32),(R Z7580 u89 89),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2312,Z3514,Z6140⟩⟩,⟨⟨⟨Z377,(R Z6757 u105 105),Z377,Z377⟩,⟨Z1572,(R Z7829 u105 105),Z1572,Z1572⟩,(R u113 Z2712 113),Z3880⟩,⟨⟨(R u75 Z763 75),(R Z7017 u105 105),(R u75 Z763 75),(R u75 Z763 75)⟩,Z1865,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5333⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z7435 u89 89),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,(R u48 Z2050 48),Z3261,Z5707⟩,⟨⟨(R u96 Z1245 96),(R (R Z7636 u89 89) u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2364 48),Z3615,Z6328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18554 ok18554)
