import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38204 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1056881) (lf 9076545771971115532324) (lf 1106053)) (node (lf 1324087980348211239) (lf 7379454317788934766616) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747289221) (lf 9372062992111659581512) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832738461) (lf 1157560360539963508) (lf 14832738461) (lf 14832738461))) (node (node (lf 42333143965709) (lf 3391797) (lf 1108000968463532114) (lf 42333143965709)) (node (lf 4094009357) (lf 7379481342685233922078) (lf 4094009357) (lf 4094009357)) (node (lf 1486237360290627659) (lf 738678858701897736) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15503777959) (lf 9002704739286475030540) (lf 15503777959) (lf 15503777959))) (node (node (lf 82209907429036952849055752) (lf 3244397) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363716799950966136868) (lf 9150548923247225389096) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 131406606491791) (lf 1157555955648282638) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203773452463) (lf 891806194237751310) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 120409073868939) (lf 7526956208386795044880) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 14564384967) (lf 1044926383820439590) (lf 14564384967) (lf 14564384967)) (node (lf 13798732086666477846582) (lf 1071972167417741332) (lf 13798732086666477846582) (lf 13798732086666477846582)))) (node (node (node (lf 11208302727) (lf 3211529) (lf 882798996593606694) (lf 11208302727)) (node (lf 1384489) (lf 8855355973274968883224) (lf 1384489) (lf 1384489)) (node (lf 127008023060679) (lf 9150666036628746534988) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587351) (lf 6125012661583527231496) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479126669) (lf 3342661) (lf 8781596043866528170054) (lf 112710479126669)) (node (lf 34637770711055) (lf 9298059819944828796958) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458688581) (lf 1157555955245629448) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905372803241) (lf 1044928581434408972) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1946361877) (lf 3309941) (lf 1946361877) (lf 1946361877)) (node (lf 16577454263) (lf 8043618180232095678508) (lf 16577454263) (lf 16577454263)) (node (lf 14027448525) (lf 141300800765972) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731804368) (lf 945840589646282772) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 121506572230797) (lf 6346436645261274316816) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 9150666023434607001652) (lf 12819325103) (lf 12819325103)) (node (lf 8120901705) (lf 115460130095137) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 7231871359099246788634) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 92918464454791) (lf 3522833) (lf 7748542329347709157414) (lf 92918464454791)) (node (lf 128104984289447) (lf 7379472334386467536924) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 9298239993616737894484) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810593) (lf 945849389363642376) (lf 1810593) (lf 1810593))) (node (node (lf 43433863667727) (lf 3293515) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781505959783715651750) (lf 7379481348182792060968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 93469294034956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925291) (lf 945833992576466958) (lf 1925291) (lf 1925291))) (node (node (lf 14429708423) (lf 3391869) (lf 14429708423) (lf 14429708423)) (node (lf 12416622761) (lf 9298140892434703007788) (lf 12416622761) (lf 12416622761)) (node (lf 981902380739748034) (lf 882794047985975322) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727329169461) (lf 882796790993436692) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191210140627843104910) (lf 7379517363785671557136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564857) (lf 9372026953419035902006) (lf 1564857) (lf 1564857)) (node (lf 50033349713947) (lf 1157540566109143108) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980467931) (lf 7305793443383040573466) (lf 16980467931) (lf 16980467931)))) (node (node (node (lf 7379454317793297612932) (lf 3195173) (lf 1098986072627380292) (lf 7379454317793297612932)) (node (lf 102816082665643) (lf 7600977378459460927516) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455598217) (lf 141296371245064) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 747674506507747340) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198828687) (lf 3473761) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702673) (lf 7822320299542938452008) (lf 11879702673) (lf 11879702673)) (node (lf 100949364644900102929465414) (lf 738678859104550926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574827) (lf 6125057700878335901710) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14563877001) (lf 1080971123556745246) (lf 14563877001) (lf 14563877001)) (node (lf 12819325083) (lf 9298077843139431333934) (lf 12819325083) (lf 12819325083)) (node (lf 134705007206611) (lf 882795697723179044) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982617780) (lf 891820483057057812) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1315079681447624741) (lf 9371864802941729341456) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1630403) (lf 9150503904843137646664) (lf 1630403) (lf 1630403)) (node (lf 6241869909) (lf 1157560357452955718) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609204125884) (lf 9002920919765170602010) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1597575) (lf 2105585) (lf 945849391242690596) (lf 1597575)) (node (lf 161631833538599) (lf 7600842268271616311320) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412634141899923931268) (lf 9298086866831360507980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523604059) (lf 639585915219591176) (lf 8523604059) (lf 8523604059))) (node (node (lf 1207006483456327693) (lf 3350935) (lf 1099009162371563630) (lf 1207006483456327693)) (node (lf 103915460059301) (lf 7379508364282998194206) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 93469294002184) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 7453223273088327909388) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 114908697059465) (lf 3211631) (lf 114908697059465) (lf 114908697059465)) (node (lf 16443187381) (lf 9372026945722454507560) (lf 16443187381) (lf 16443187381)) (node (lf 8781650092566125297806) (lf 141298250317844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762366017710) (lf 1071950179332898830) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 981886983818403978) (lf 6420169578360718196752) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 135804116164807) (lf 1157559255793827878) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 1108013059601661972) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 1044928583179239462) (lf 13355835527)) (node (lf 57727112241189) (lf 6346391615862070296604) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489772093634) (lf 9372062994310682837068) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 761945) (lf 8559982879317617229832) (lf 761945) (lf 761945))) (node (node (lf 112711552835717) (lf 3260743) (lf 9076870052035007725642) (lf 112711552835717)) (node (lf 131403519221931) (lf 9298077834343338311710) (lf 131403519221931) (lf 131403519221931)) (node (lf 5167996941) (lf 1157560353292206088) (lf 5167996941) (lf 5167996941)) (node (lf 8855486620552901755048) (lf 9076680866765797359628) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5704491029) (lf 3252619) (lf 5704491029) (lf 5704491029)) (node (lf 16577388711) (lf 7822338316140471222316) (lf 16577388711) (lf 16577388711)) (node (lf 16174948557) (lf 141302814277652) (lf 16174948557) (lf 16174948557)) (node (lf 7986913395) (lf 1107970178647539732) (lf 7986913395) (lf 7986913395))) (node (node (lf 8117414157133615939724) (lf 7600815242275805528080) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 8043618185729653817398) (lf 17114325175) (lf 17114325175)) (node (lf 14564384981) (lf 127554758647912) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445145505848) (lf 8560036932408750424090) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 92918464454789) (lf 3490073) (lf 9076707902657212792870) (lf 92918464454789)) (node (lf 128104984289445) (lf 7379481341585722294300) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877768) (lf 9298239994716249522262) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2105553) (lf 1107978975949275144) (lf 2105553) (lf 2105553))) (node (node (lf 1216014783430770703) (lf 3162451) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8781505959233624260750) (lf 9150368779262130241576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 990906280989720716) (lf 891801246301208588) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8389484621) (lf 1107963581577723918) (lf 8389484621) (lf 8389484621))) (node (node (lf 117658348617862) (lf 3383707) (lf 117658348617862) (lf 117658348617862)) (node (lf 16711622825) (lf 9372026947921477763116) (lf 16711622825) (lf 16711622825)) (node (lf 1744981) (lf 909815645750247450) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781667380) (lf 1044926379994693652) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 270361) (lf 7527172381168909221904) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 8855355991966666555450) (lf 1548473) (lf 1548473)) (node (lf 121510733439131) (lf 1157555959272161348) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114554555) (lf 8781532969282489057306) (lf 17114554555) (lf 17114554555)))) (node (node (node (lf 10403029131) (lf 3326245) (lf 1044943976610463814) (lf 10403029131)) (node (lf 129205167038635) (lf 9298077833243826683932) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 141300800765985) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 945832893064839180) (lf 16443547813) (lf 16443547813))) (node (node (lf 7600842271574581174410) (lf 3162467) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16174686381) (lf 9298059825442386935848) (lf 16174686381) (lf 16174686381)) (node (lf 131405666967751) (lf 93468018089998) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 7748371179367729233934) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 32437673631771) (lf 918844288233209928) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550758555) (lf 8043708253324154880046) (lf 12550758555) (lf 12550758555)) (node (lf 1098999269854716114) (lf 1157552658589745188) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 2023543) (lf 1071964470836232212) (lf 2023543) (lf 2023543))) (node (node (lf 99517145063557) (lf 9298275985030361579536) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 9150512912042392404040) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241820701) (lf 1157559258209747018) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893308837950) (lf 9002956948562189631514) (lf 14093889002893308837950) (lf 14093889002893308837950))))) (node (node (node (node (lf 11074084997) (lf 3350935) (lf 1107978977828323364) (lf 11074084997)) (node (lf 127005875314855) (lf 7379535382582227583000) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468220762757857351) (lf 9150539935839179931724) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604047) (lf 738665108095533064) (lf 8523604047) (lf 8523604047))) (node (node (lf 112709673787531) (lf 3506497) (lf 7748524331441874059332) (lf 112709673787531)) (node (lf 6936768500368374268044) (lf 8043618172535514284062) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416439435) (lf 891801246032773128) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621361844068098088) (lf 7453232280287582666764) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 114910844559501) (lf 3441009) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702591025317) (lf 7527055302971760164908) (lf 134702591025317) (lf 134702591025317)) (node (lf 7583965263) (lf 11409825812) (lf 7583965263) (lf 7583965263)) (node (lf 9372022478413690945710) (lf 9002956941965119864846) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129237069845) (lf 9150287701274697891856) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341791) (lf 7822320306140008218676) (lf 4228341791) (lf 4228341791)) (node (lf 16577716439) (lf 107763549347908) (lf 16577716439) (lf 16577716439)) (node (lf 1144050661371723990) (lf 7305649328194964455450) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1122313) (lf 3211535) (lf 7453367402570055188518) (lf 1122313)) (node (lf 89462576903014139050622984) (lf 7379409283991684235292) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8486466157489704943750) (lf 9150548944137946316878) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827037) (lf 765702105733562376) (lf 1827037) (lf 1827037))) (node (node (lf 7527046280383705464964) (lf 3408201) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 8855419026968287068190) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 141296639574028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 9076743917160580661260) (lf 1925227) (lf 1925227))) (node (node (lf 46732801155093) (lf 3424633) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 9298077842039919706156) (lf 8120639541) (lf 8120639541)) (node (lf 16174948497) (lf 141303753916436) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867123) (lf 891802890870751252) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 52231030431771) (lf 7379472327789397770256) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 8855355989767643299894) (lf 516157) (lf 516157)) (node (lf 14564368585) (lf 141303217471598) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 882798995788300314) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 110512261111941) (lf 3440925) (lf 9076843010646034153510) (lf 110512261111941)) (node (lf 128104984289417) (lf 9371765730346996776988) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 9372081014206750490710) (lf 128106595147973) (lf 128106595147973)) (node (lf 23757471850) (lf 8781559980984648679432) (lf 23757471850) (lf 23757471850))) (node (node (lf 96216999387271) (lf 3424599) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583703087) (lf 7379517376979811090472) (lf 7583703087) (lf 7583703087)) (node (lf 52232104534087) (lf 1157540562351046668) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389533741) (lf 7231817309306648477710) (lf 8389533741) (lf 8389533741))) (node (node (lf 1253401) (lf 918841536031588368) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 9150404811357684154414) (lf 12685107355) (lf 12685107355)) (node (lf 64327672045637) (lf 1044923634571608090) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641205941) (lf 107763548586004) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1319065) (lf 8043681215233716191248) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 8043735281518988918842) (lf 1515697) (lf 1515697)) (node (lf 14967070931) (lf 1157536168196784198) (lf 14967070931) (lf 14967070931)) (node (lf 139654889947322) (lf 7748524308352129875994) (lf 139654889947322) (lf 139654889947322)))) (node (node (node (lf 11476787339) (lf 3260711) (lf 945866983831388234) (lf 11476787339)) (node (lf 1053944579064430763) (lf 9372026939125384740892) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8560226109437932765320) (lf 141303753916449) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577798375) (lf 6125012663782550487052) (lf 16577798375) (lf 16577798375))) (node (node (lf 9346855575561) (lf 3309923) (lf 9346855575561) (lf 9346855575561)) (node (lf 8855234388183685070992) (lf 9298077839840896450600) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 131405532717255) (lf 1157532865903755278) (lf 131405532717255) (lf 131405532717255)) (node (lf 13503521126143666798638) (lf 7305658328797149446158) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 50031738724379) (lf 1117009268907638868) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107765) (lf 9371873826633658515502) (lf 8389107765) (lf 8389107765)) (node (lf 1761367) (lf 93469629751334) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 945864778902454292) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125906229502117) (lf 7379400274593406222360) (lf 125906229502117) (lf 125906229502117)) (node (lf 178126521466949) (lf 8855401035659521736776) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853205) (lf 1157555960211685458) (lf 14832853205) (lf 14832853205)) (node (lf 17114783935) (lf 9076843004048964386842) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 13221798021) (lf 3514795) (lf 8781541981979301953572) (lf 13221798021)) (node (lf 1035927981531660455) (lf 7822320290746845429784) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179226167328839) (lf 9150548943038434689100) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070927) (lf 909801896485748744) (lf 14967070927) (lf 14967070927))) (node (node (lf 86321394720901) (lf 3195205) (lf 9076743947946906239044) (lf 86321394720901)) (node (lf 846771849111306380) (lf 7896107270340352737310) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8634058123378647646346) (lf 945844441561317384) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136904835899593) (lf 882798994848776204) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7674638256168252833928) (lf 3539313) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639143) (lf 9371729710346070769708) (lf 12416639143) (lf 12416639143)) (node (lf 5436448785) (lf 141300398063636) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991730552880) (lf 93468823339028) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85837127663781805736280084) (lf 7526983229984559317008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228243487) (lf 8855364995867386429492) (lf 4228243487) (lf 4228243487)) (node (lf 8120901719) (lf 141300533116998) (lf 8120901719) (lf 8120901719)) (node (lf 1144050110474928310) (lf 8781388854094412939290) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 40134926082057) (lf 3408145) (lf 7453376409769309945894) (lf 40134926082057)) (node (lf 101716168335525) (lf 8855148809891132719132) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 9372026966613175435342) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 8781397851398063046664) (lf 1826977) (lf 1826977))) (node (node (lf 1171471) (lf 3539273) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 9372080983420424912926) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1157515273583230988) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 93468017983502) (lf 1958123) (lf 1958123))) (node (node (lf 12282175623) (lf 3539321) (lf 12282175623) (lf 12282175623)) (node (lf 12416639157) (lf 9298086849239174463532) (lf 12416639157) (lf 12416639157)) (node (lf 6107619411) (lf 93468823396378) (lf 6107619411) (lf 6107619411)) (node (lf 64329148440629) (lf 1071946878649925652) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86441664369572614550798350) (lf 7527055287578597376016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 499761) (lf 9371900852629469298742) (lf 499761) (lf 499761)) (node (lf 16711884953) (lf 141303754342518) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302006923448) (lf 1044928582373933082) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 110512261243017) (lf 3408159) (lf 909834888277475396) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 9371783744745506291740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 9298276037806919712880) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925351) (lf 9076870015751124008968) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911371) (lf 3318163) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583703081) (lf 7379535391378320605224) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 88520215658510) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441600843820) (lf 8559982882616152113166) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 10330573028833030774804) (lf 954870333855924252) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325099) (lf 9150485876150976970798) (lf 12819325099) (lf 12819325099)) (node (lf 102762974726248130400518164) (lf 1157559254988521498) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 127554758180884) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1315079681447624741) (lf 7600977371862391160848) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 2105521) (lf 9371927876426256826426) (lf 2105521) (lf 2105521)) (node (lf 120410684874907) (lf 1157552660871446598) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389566557) (lf 9076689881661633511450) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 13624500363) (lf 3457321) (lf 1107996570417021002) (lf 13624500363)) (node (lf 1417261) (lf 7600815249972386922526) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1157503178686709768) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 7453178237092054122508) (lf 16040911047) (lf 16040911047))) (node (node (lf 82208726765350394861289480) (lf 3309929) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1523892) (lf 9150512894450206359592) (lf 1523892) (lf 1523892)) (node (lf 131405532717199) (lf 945844441963970574) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735727) (lf 8781397854696597929998) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 6107389979) (lf 5829855753602429288464) (lf 6107389979) (lf 6107389979)) (node (lf 12685107381) (lf 9150548926545760272430) (lf 12685107381) (lf 12685107381)) (node (lf 65427317907527) (lf 891803996489564198) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975260727) (lf 1044946171204288532) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1026919682362613892) (lf 7379409281792660979736) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377215173) (lf 9150666034429723279432) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 1157559260223012968) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 7305658340891777351716) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 1138821) (lf 2105599) (lf 882798996459388964) (lf 1138821)) (node (lf 1324087980348211239) (lf 8855193843688383250456) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 125907840311429) (lf 9372081006510169096264) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353181) (lf 6124949611188743929864) (lf 16980353181) (lf 16980353181))) (node (node (lf 42334217707533) (lf 3424565) (lf 1071984266072408168) (lf 42334217707533)) (node (lf 11068316686594672459788) (lf 8043564129339985739806) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246156383649867) (lf 747686057956655112) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 9076870068535266164902) (lf 9076491715581447454732) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 79724190736521) (lf 3309933) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950966136852) (lf 9371909852132142661672) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8781650092566125297862) (lf 1157559254183215118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407143362735) (lf 909820592747266062) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 837756402579759242) (lf 7600743184681767469072) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 122609976631495) (lf 1157552658723962918) (lf 122609976631495) (lf 122609976631495)) (node (lf 13798705064518622036022) (lf 1098993765584617492) (lf 13798705064518622036022) (lf 13798705064518622036022)))) (node (node (node (lf 13355786375) (lf 3293449) (lf 891806195848364070) (lf 13355786375)) (node (lf 26940786663461) (lf 9371864807339775852568) (lf 26940786663461) (lf 26940786663461)) (node (lf 118210990497927) (lf 9298239989218691383372) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967038111) (lf 765696608175341576) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552868493) (lf 3162439) (lf 8560235117180634153034) (lf 112711552868493)) (node (lf 61026049777679) (lf 7600977379558972555294) (lf 61026049777679) (lf 61026049777679)) (node (lf 5167996997) (lf 1098966828892192776) (lf 5167996997) (lf 5167996997)) (node (lf 136904835670185) (lf 1071950179198681100) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3556974613) (lf 3342709) (lf 3556974613) (lf 3556974613)) (node (lf 1499303) (lf 7527172396562072010796) (lf 1499303) (lf 1499303)) (node (lf 14027448521) (lf 115459526115348) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 1044919782924828692) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 846764701413228684) (lf 6420223621556246741008) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819325087) (lf 9298239976024551850036) (lf 12819325087) (lf 12819325087)) (node (lf 5973286937) (lf 115460130742354) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445950943320) (lf 7305658335394219212826) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 110510650499207) (lf 3408153) (lf 8560199068592405823526) (lf 110510650499207)) (node (lf 101716168335497) (lf 7527046286976412385308) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874249) (lf 9372026969911710318676) (lf 57729796874249) (lf 57729796874249)) (node (lf 1777873) (lf 1044928581165973512) (lf 1777873) (lf 1777873))) (node (node (lf 1215997190170869775) (lf 3342667) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8781442908838841073806) (lf 7600842277067709333544) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 936861435992506508) (lf 141298653822988) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15772246187) (lf 1044913185855012878) (lf 15772246187) (lf 15772246187))) (node (node (lf 14429905055) (lf 3416479) (lf 14429905055) (lf 14429905055)) (node (lf 12416622745) (lf 9371927868729675431980) (lf 12416622745) (lf 12416622745)) (node (lf 117661972979906) (lf 1157532866709061658) (lf 117661972979906) (lf 117661972979906)) (node (lf 13724936103172250681428) (lf 891803990382395412) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1318945) (lf 9371765723749927010320) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 9372062982216054931510) (lf 1564849) (lf 1564849)) (node (lf 12765570287955625001034) (lf 1044942876494856260) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16980336827) (lf 7453367395972985421850) (lf 16980336827) (lf 16980336827)))) (node (node (node (lf 7379454317793767399558) (lf 3227941) (lf 1107993271882137668) (lf 7379454317793767399558)) (node (lf 96218878664843) (lf 8043699236229295472668) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107668906181) (lf 10805583892) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 93467883765772) (lf 15638241477) (lf 15638241477))) (node (node (lf 6420178585566483398790) (lf 3490145) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16174686383) (lf 7896107275837910876200) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300615) (lf 1157515273717448718) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856929871) (lf 765702106136215566) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 972878685320454280) (lf 954870334661230632) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12550758555) (lf 9371864819434403758126) (lf 12550758555) (lf 12550758555)) (node (lf 134704470319301) (lf 1157532867380150308) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027413064843444) (lf 909834881834975252) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 99517413531813) (lf 8043708236831480463376) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663171) (lf 9298077857433082495048) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 1157540566511796298) (lf 8389369947) (lf 8389369947)) (node (lf 2089087) (lf 9076707896060143026202) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 1044928583045021732) (lf 1597579)) (node (lf 100617059377319) (lf 7379508360984463310872) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 9371873843126332932172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087583) (lf 6124958618387998687240) (lf 6376087583) (lf 6376087583))) (node (node (lf 1207006484530069517) (lf 3408193) (lf 1108016361626321006) (lf 1207006484530069517)) (node (lf 95119232770189) (lf 8855247890182446678046) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455051) (lf 141298653790216) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129453998121) (lf 765703205513641996) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 114910844559503) (lf 3244399) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058213) (lf 9298275998224501112872) (lf 12685058213) (lf 12685058213)) (node (lf 8781650092566125265038) (lf 91270269943828) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855513644349823500462) (lf 1107978976351928334) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952621706) (lf 7379400270195359711248) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 14430134471) (lf 1107976778603741222) (lf 14430134471) (lf 14430134471)) (node (lf 140204310323383) (lf 6125057707475405668378) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1368199) (lf 3293453) (lf 1071950180943511590) (lf 1368199)) (node (lf 57727112241161) (lf 6420178592157042720796) (lf 57727112241161) (lf 57727112241161)) (node (lf 7896134315035445444742) (lf 9372081008709192351820) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 761937) (lf 8781343808202534502408) (lf 761937) (lf 761937))) (node (node (lf 112711552966797) (lf 3293511) (lf 8781695129655400267858) (lf 112711552966797)) (node (lf 97318524477583) (lf 8043708244528061857822) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448837) (lf 725157614727577612) (lf 5436448837) (lf 5436448837)) (node (lf 9150634525732254580904) (lf 7748524300655548481548) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5704687637) (lf 3277175) (lf 5704687637) (lf 5704687637)) (node (lf 3825655833) (lf 8043699245025388494892) (lf 3825655833) (lf 3825655833)) (node (lf 14027432081) (lf 130852689133588) (lf 14027432081) (lf 14027432081)) (node (lf 7852679251) (lf 747687700647411732) (lf 7852679251) (lf 7852679251))) (node (node (lf 990895282853224588) (lf 8043537100045640073232) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 8855337975369133785142) (lf 12819226783) (lf 12819226783)) (node (lf 14564384969) (lf 141302814818408) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955257345633878072) (lf 8781397861293667696666) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 110510650499205) (lf 3522841) (lf 8560235097389424853030) (lf 110510650499205)) (node (lf 101716168319113) (lf 7527055294175667142684) (lf 101716168319113) (lf 101716168319113)) (node (lf 99135754527527676485861384) (lf 9372026971011221946454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1712289) (lf 7748515291257270468616) (lf 1712289) (lf 1712289))) (node (node (lf 87420906365067) (lf 3277139) (lf 87420906365067) (lf 87420906365067)) (node (lf 3288719405) (lf 9297942731852075089960) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 1157533965281181708) (lf 1695823) (lf 1695823)) (node (lf 8389484589) (lf 6051225688587089690638) (lf 8389484589) (lf 8389484589))) (node (node (lf 117659959279768) (lf 3506559) (lf 117659959279768) (lf 117659959279768)) (node (lf 16711622809) (lf 9372080991117006307372) (lf 16711622809) (lf 16711622809)) (node (lf 64327135158341) (lf 1157536165243994138) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028053) (lf 1071947978161569812) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270353) (lf 7600959357463881646096) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 9298077849736501100602) (lf 1548465) (lf 1548465)) (node (lf 14832853195) (lf 1157559257807093828) (lf 14832853195) (lf 14832853195)) (node (lf 15772377275) (lf 9002893898167406329882) (lf 15772377275) (lf 15772377275)))) (node (node (node (lf 11476770955) (lf 3162407) (lf 1071965574374735942) (lf 11476770955)) (node (lf 129204227498123) (lf 9371864809538799108124) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107668906121) (lf 141302814277665) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 1044912086343385100) (lf 15369543845) (lf 15369543845))) (node (node (lf 7600842271574581174406) (lf 3195235) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879653521) (lf 9371846801737359360040) (lf 11879653521) (lf 11879653521)) (node (lf 114912858267791) (lf 93469294051342) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438094895) (lf 8781388847497343172622) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50029859676187) (lf 954875284275494988) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124061) (lf 8855364992568851546158) (lf 4094124061) (lf 4094124061)) (node (lf 1098997070630109380) (lf 1157555957124677668) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827109511283) (lf 1098986069003108372) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 125906229469349) (lf 9372080975723843518480) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463857270853) (lf 9298086864632337252424) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 1157560357721391178) (lf 8389369933) (lf 8389369933)) (node (lf 14093889002892771967038) (lf 9076743924857162055706) (lf 14093889002892771967038) (lf 14093889002892771967038))))) (node (node (node (node (lf 13221568645) (lf 3416479) (lf 7748515306650433257508) (lf 13221568645)) (node (lf 127004935774343) (lf 7527109335172172431384) (lf 127004935774343) (lf 127004935774343)) (node (lf 1468220762757857351) (lf 9298113888429124780108) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6375989279) (lf 747672307484491784) (lf 6375989279) (lf 6375989279))) (node (node (lf 95118293049483) (lf 3522881) (lf 7748542345840383574084) (lf 95118293049483)) (node (lf 846773498580123812) (lf 9371783745845017919518) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634058124478226456770) (lf 1157533965012746248) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621357445551554600) (lf 7748380185467472363532) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7674566190327676371080) (lf 3457393) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1098981675520925860) (lf 7600842279266732589100) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5436465169) (lf 11409563668) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 9076743918260092289038) (lf 1974385) (lf 1974385))) (node (node (lf 33537051025421) (lf 6198817656675055681552) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228309039) (lf 7822338320538517733428) (lf 4228309039) (lf 4228309039)) (node (lf 16577650887) (lf 141300398899268) (lf 16577650887) (lf 16577650887)) (node (lf 1144050661371723958) (lf 7453223280784909303834) (lf 1144050661371723958) (lf 1144050661371723958)))) (node (node (node (lf 22541666230281) (lf 3244303) (lf 7748515307749944885286) (lf 22541666230281)) (node (lf 89464347826477860678582280) (lf 7600770212876601507868) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1646665) (lf 9371909873022863589454) (lf 1646665) (lf 1646665)) (node (lf 1827033) (lf 765703205245206536) (lf 1827033) (lf 1827033))) (node (node (lf 7527046286980976582794) (lf 3424585) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384971431) (lf 9371927861033094037534) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724082885) (lf 725164211797442572) (lf 114912724082885) (lf 114912724082885)) (node (lf 909419) (lf 9076897039547911536652) (lf 909419) (lf 909419))) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 9371864818334892130348) (lf 3825541145) (lf 3825541145)) (node (lf 1728595) (lf 738678859909857306) (lf 1728595) (lf 1728595)) (node (lf 66528306159669) (lf 909817289648668692) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10551816850933027127310) (lf 7600833256674315042832) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 516153) (lf 9298077847537477845046) (lf 516153) (lf 516153)) (node (lf 16711885013) (lf 134151828414580) (lf 16711885013) (lf 16711885013)) (node (lf 136905641238745) (lf 891806195043057690) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 92919001391241) (lf 3473693) (lf 9076870032243798425638) (lf 92919001391241)) (node (lf 128105521160329) (lf 7527109337371195686940) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 9298239996915272777818) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 9076707886164538376200) (lf 1892581) (lf 1892581))) (node (node (lf 113809185431687) (lf 3211609) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288703017) (lf 8855256902879259574312) (lf 3288703017) (lf 3288703017)) (node (lf 61028197556295) (lf 1157552656979132428) (lf 61028197556295) (lf 61028197556295)) (node (lf 7583932461) (lf 7305604285601620901902) (lf 7583932461) (lf 7583932461))) (node (node (lf 31337759285257) (lf 918841536568459288) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548475) (lf 8043618181331607306286) (lf 1548475) (lf 1548475)) (node (lf 64327135043605) (lf 1157552657918656538) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641074869) (lf 108863060230164) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319057) (lf 9150485859658302554128) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 8855419042361449857082) (lf 1515681) (lf 1515681)) (node (lf 122610245066907) (lf 945864784204152902) (lf 122610245066907) (lf 122610245066907)) (node (lf 138554170359994) (lf 8560181047596826542106) (lf 138554170359994) (lf 138554170359994)))) (node (node (node (lf 13624270987) (lf 3309863) (lf 1044946175633719370) (lf 13624270987)) (node (lf 1053937981860438154) (lf 9372080982320913285148) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8560262138234951729288) (lf 725156514947497992) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257863) (lf 765696608443777036) (lf 15638257863) (lf 15638257863))) (node (node (lf 26939175854093) (lf 3342691) (lf 26939175854093) (lf 26939175854093)) (node (lf 12550856885) (lf 9371864816135868874792) (lf 12550856885) (lf 12550856885)) (node (lf 113813078204559) (lf 891801246435426318) (lf 113813078204559) (lf 113813078204559)) (node (lf 13503584176538449985582) (lf 7453232281387094294542) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 3959676955) (lf 1144046259834699888) (lf 3959676955) (lf 3959676955)) (node (lf 4094009373) (lf 8855392014166615818286) (lf 4094009373) (lf 4094009373)) (node (lf 65426915254343) (lf 141298654036006) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827109511223) (lf 1044943972181000212) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 810742502202318980) (lf 7526974227183351070744) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 117111747322053) (lf 9150548940839411433544) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853197) (lf 1157559258746617938) (lf 14832853197) (lf 14832853197)) (node (lf 17114718431) (lf 9076870025646728658970) (lf 17114718431) (lf 17114718431))))) (node (node (node (node (lf 882795696314450053) (lf 3547567) (lf 7748542328248197529636) (lf 882795696314450053)) (node (lf 1035923583082487942) (lf 8043681219631762702360) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587355) (lf 945830694041583624) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743109) (lf 3227973) (lf 7748542346939895201862) (lf 95117487743109)) (node (lf 846773498580074636) (lf 8043681222930297585694) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478159274122) (lf 1044923633363648520) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 891806194103533580) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 221205) (lf 3178869) (lf 221205) (lf 221205)) (node (lf 1515703) (lf 8855256905078282829868) (lf 1515703) (lf 1515703)) (node (lf 7583965257) (lf 108862456250388) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074417) (lf 882790193923571732) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 85837127663781805736280076) (lf 8043492064049366286352) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8523341871) (lf 9298086853637220974644) (lf 8523341871) (lf 8523341871)) (node (lf 5973385289) (lf 111062083518497) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 9002749782979330211866) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1188989885655154697) (lf 3440913) (lf 7748524314949199642662) (lf 1188989885655154697)) (node (lf 92919941079177) (lf 9297870667660967264284) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 9298276019115222040654) (lf 57729796874311) (lf 57729796874311)) (node (lf 1810649) (lf 882798994580340744) (lf 1810649) (lf 1810649))) (node (node (lf 25840603766799) (lf 3162443) (lf 25840603766799) (lf 25840603766799)) (node (lf 131404458746023) (lf 7379472340983537303592) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 747686058225090572) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 882783596853755918) (lf 16040943819) (lf 16040943819))) (node (node (lf 14429659271) (lf 3187075) (lf 14429659271) (lf 14429659271)) (node (lf 12416639145) (lf 9371873825534146887724) (lf 12416639145) (lf 12416639145)) (node (lf 7718232147) (lf 93469294149658) (lf 7718232147) (lf 7718232147)) (node (lf 68727597867093) (lf 1098968476816801812) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551960982613844549646) (lf 7600842263873569800208) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 466993) (lf 8855401025763917086774) (lf 466993) (lf 466993)) (node (lf 1794139) (lf 891820489163980868) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 1071950180138205210) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 6198790635083801870468) (lf 3440927) (lf 945863685296504900) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 7527172387765978988572) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 9372063014101892137072) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892547) (lf 6124958620587021942796) (lf 1892547) (lf 1892547))) (node (node (lf 113810124955787) (lf 3375457) (lf 113810124955787) (lf 113810124955787)) (node (lf 7583703057) (lf 8043618178033072422952) (lf 7583703057) (lf 7583703057)) (node (lf 61029271330887) (lf 141296773791758) (lf 61029271330887) (lf 61029271330887)) (node (lf 1639371844128178220) (lf 8781343811501069385742) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 10330573028833030774792) (lf 878297595452440606) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 9298059828740921819182) (lf 12819325083) (lf 12819325083)) (node (lf 119311307530437) (lf 1107974029354909722) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 130853293113364) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 160531650773029) (lf 8043699229632225706000) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105505) (lf 9372026955618059157562) (lf 2105505) (lf 2105505)) (node (lf 14698569883) (lf 1071965573770756166) (lf 14698569883) (lf 14698569883)) (node (lf 8389566525) (lf 7748542322750639390746) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 7453250302387237781643) (lf 3506473) (lf 1044950573680230482) (lf 7453250302387237781643)) (node (lf 3288702989) (lf 9297915704756752678942) (lf 3288702989) (lf 3288702989)) (node (lf 50033081294923) (lf 88519813005320) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 7748326142271943819276) (lf 16040911015) (lf 16040911015))) (node (node (lf 82209907356971112272592904) (lf 3342697) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1523894) (lf 9298086847040151207976) (lf 1523894) (lf 1523894)) (node (lf 131406606491847) (lf 1044923633766301710) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191861423) (lf 9002758783581515202574) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 102815008776331) (lf 6198790635077291409424) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 9298122879135705120814) (lf 12685107373) (lf 12685107373)) (node (lf 12618104422856315822162) (lf 1157533967026012198) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 65428660084791) (lf 1071967769371164692) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1026919682631049348) (lf 7600770210677578252312) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111478853765) (lf 9298239987019668127816) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 1157560359734657128) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 7453232293481722200100) (lf 1056895) (lf 1056895)))))) (node (node (node (node (node (lf 1597573) (lf 2105597) (lf 891806195714146340) (lf 1597573)) (node (lf 161631296618535) (lf 8855211858086892765208) (lf 161631296618535) (lf 161631296618535)) (node (lf 8412670172896167502018) (lf 8855365009061525962828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376087639) (lf 765688911593832456) (lf 6376087639) (lf 6376087639))) (node (node (lf 42334217805837) (lf 3359031) (lf 1099005863836680296) (lf 42334217805837)) (node (lf 97318390292645) (lf 8855220868584682405918) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188956235) (lf 1157516372826439688) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1908841) (lf 765702106001997836) (lf 1908841) (lf 1908841))) (node (node (lf 97316511015053) (lf 3342701) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593222676) (lf 9150666016837537234984) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8191291231262545068174) (lf 88521021014036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773255855) (lf 945849389766295566) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 981871590655615114) (lf 5829873768000938803216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 16980091061) (lf 9298276001523035996206) (lf 16980091061) (lf 16980091061)) (node (lf 135804653068499) (lf 1157555957258895398) (lf 135804653068499) (lf 135804653068499)) (node (lf 13798732086116386258998) (lf 1108000964973576212) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1171591) (lf 3326217) (lf 909820594357878822) (lf 1171591)) (node (lf 31338833174565) (lf 9372026936926361485336) (lf 31338833174565) (lf 31338833174565)) (node (lf 127007083520135) (lf 9372026965513663807564) (lf 127007083520135) (lf 127007083520135)) (node (lf 17114587295) (lf 7453178234893030866952) (lf 17114587295) (lf 17114587295))) (node (node (lf 95118293049477) (lf 3211591) (lf 9002956974950468698186) (lf 95118293049477)) (node (lf 97318524510375) (lf 8855355976573503766558) (lf 97318524510375) (lf 97318524510375)) (node (lf 42336231399437) (lf 1157559253780561928) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 1098971776962953228) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5704458261) (lf 3162487) (lf 5704458261) (lf 5704458261)) (node (lf 16577388711) (lf 9150485875051465343020) (lf 16577388711) (lf 16577388711)) (node (lf 16174948559) (lf 141301337702420) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464106941382832) (lf 1071941381091704852) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 990879889489084556) (lf 7379454313390888255504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819292335) (lf 9372026952319524274228) (lf 12819292335) (lf 12819292335)) (node (lf 8120901657) (lf 115460130480210) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445950943288) (lf 7453232287984164061210) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 92919001325703) (lf 3424537) (lf 8781559997477323096102) (lf 92919001325703)) (node (lf 128104447402121) (lf 8855211860285916020764) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 9372081013107238862932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2105561) (lf 1071950178930245640) (lf 2105561) (lf 2105561))) (node (node (lf 1216014782356914191) (lf 3391821) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8781505959783715651726) (lf 7895990182247599030312) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990906280989769868) (lf 882794047046451212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533803) (lf 1071934784021889038) (lf 8389533803) (lf 8389533803))) (node (node (lf 14429905031) (lf 3506557) (lf 14429905031) (lf 14429905031)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 119860996235458) (lf 891801247240732698) (lf 119860996235458) (lf 119860996235458)) (node (lf 13724936103172250681396) (lf 909818389160312852) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 270367) (lf 7527109330774125920272) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 9372080996614564446262) (lf 1564833) (lf 1564833)) (node (lf 121510733439179) (lf 1157552660737228868) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114685659) (lf 7748515301152875118618) (lf 17114685659) (lf 17114685659)))) (node (node (node (lf 7379454317793767399556) (lf 3260709) (lf 909835987789103174) (lf 7379454317793767399556)) (node (lf 129204361732267) (lf 8855355975473992138780) (lf 129204361732267) (lf 129204361732267)) (node (lf 119310502109321) (lf 17248370721) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 891789696731086860) (lf 15638241445) (lf 15638241445))) (node (node (lf 7600770206283894702214) (lf 3514795) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686313) (lf 8043681228427855724584) (lf 11879686313) (lf 11879686313)) (node (lf 131405666967755) (lf 747686058359308302) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574799) (lf 7231862345302922264590) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269787) (lf 1144021519950659638) (lf 1269787) (lf 1269787)) (node (lf 1532075) (lf 7822347324439237607470) (lf 1532075) (lf 1532075)) (node (lf 9003002018649834406084) (lf 1157536165915082788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041811574325428) (lf 945863679390810132) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 95119098552453) (lf 8855364976076177129488) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728707) (lf 9371864833728054919240) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 1157552661139882058) (lf 6241869853) (lf 6241869853)) (node (lf 69826975227967) (lf 8560235090792355086362) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 106661890015364) (lf 3252619) (lf 1071950180809293860) (lf 106661890015364)) (node (lf 96218610196615) (lf 7379517368183718068248) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 8043735291414593568844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604055) (lf 765690011105476616) (lf 8523604055) (lf 8523604055))) (node (node (lf 1207006484530167821) (lf 3440961) (lf 1108019660161204340) (lf 1207006484530167821)) (node (lf 97318390243469) (lf 9371765731446508404766) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221707) (lf 882794046778015752) (lf 120410282221707) (lf 120410282221707)) (node (lf 66527500509225) (lf 7231871351402665394188) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316510998665) (lf 3285391) (lf 97316510998665) (lf 97316510998665)) (node (lf 16443220149) (lf 9372062974519473537064) (lf 16443220149) (lf 16443220149)) (node (lf 8781650092016033906830) (lf 141298384551956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762365821102) (lf 7748515294555805351950) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 15944730714125) (lf 7526974222785304559632) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 8043618184630142189620) (lf 4228341815) (lf 4228341815)) (node (lf 16577650899) (lf 1157560355305472038) (lf 16577650899) (lf 16577650899)) (node (lf 140204310192311) (lf 765702106941521946) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1630343) (lf 3326221) (lf 1098971778707783718) (lf 1630343)) (node (lf 57727649128485) (lf 6641539521041959993372) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 8855392031758801862734) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 729169) (lf 9002704737087451774984) (lf 729169) (lf 729169))) (node (node (lf 6346382602072256233604) (lf 3342663) (lf 9003056058540317540434) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 8855364983772758523934) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241755205) (lf 1157503178955145228) (lf 6241755205) (lf 6241755205)) (node (lf 9150666052579047833768) (lf 8560235083095773691916) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 29139004497941) (lf 3375481) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 8855355984270085161004) (lf 8120639543) (lf 8120639543)) (node (lf 16174948553) (lf 141303216979988) (lf 16174948553) (lf 16174948553)) (node (lf 7986896979) (lf 93469494509588) (lf 7986896979) (lf 7986896979))) (node (node (lf 34636696870927) (lf 8855193839290336739344) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325167) (lf 9150485880549023481910) (lf 17114325167) (lf 17114325167)) (node (lf 16711885015) (lf 130853293113377) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 9002758790178584969242) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 92919001325701) (lf 3375389) (lf 9002956955159259398182) (lf 92919001325701)) (node (lf 128105521160357) (lf 7600842270470639566876) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455614661) (lf 9298276023513268551766) (lf 114912455614661) (lf 114912455614661)) (node (lf 9445732885817342951584) (lf 7748524298456525225992) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96216999387275) (lf 3293523) (lf 96216999387275) (lf 96216999387275)) (node (lf 3288719401) (lf 9371729708147047514152) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139655) (lf 1157536164304470028) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181279277) (lf 6125012664882062114830) (lf 7181279277) (lf 7181279277))) (node (node (lf 117659959230598) (lf 3539327) (lf 117659959230598) (lf 117659959230598)) (node (lf 1414164371881811994) (lf 7379508373079091216430) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 46734814781461) (lf 945844442769276954) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028021) (lf 1098969576328445972) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319071) (lf 7822320286348798918672) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 9371864826031473524794) (lf 1548449) (lf 1548449)) (node (lf 14832853147) (lf 1157560357318737988) (lf 14832853147) (lf 14832853147)) (node (lf 139654890078426) (lf 9076680874462378754074) (lf 139654890078426) (lf 139654890078426)))) (node (node (node (lf 13624254603) (lf 3211559) (lf 1098987172139008070) (lf 13624254603)) (node (lf 102816082649227) (lf 9298140883638609985564) (lf 102816082649227) (lf 102816082649227)) (node (lf 8560262142083443769540) (lf 141303216980001) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1099005867796758692) (lf 1098955282677137420) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7600842271574514024582) (lf 3228003) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16174686377) (lf 8855355982071061905448) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 141298653839374) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573198) (lf 765703205647859726) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3959660571) (lf 1117004870861127756) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 9150512897748741242926) (lf 8389107771) (lf 8389107771)) (node (lf 1098999269653364932) (lf 1157559255659610148) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440377431) (lf 1107993268392067092) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 125905424130181) (lf 5829873772398985314328) (lf 125905424130181) (lf 125905424130181)) (node (lf 178125984563269) (lf 9371873840927309676616) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241755165) (lf 1044950573076250706) (lf 6241755165) (lf 6241755165)) (node (lf 17114783983) (lf 8781695098869074690074) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 11074117765) (lf 3449251) (lf 8781532974780047196196) (lf 11074117765)) (node (lf 127005875364007) (lf 8043618169236979400728) (lf 127005875364007) (lf 127005875364007)) (node (lf 179225630408775) (lf 9371900864724097204300) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523603999) (lf 93467615330312) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3547567) (lf 8560235113882099269700) (lf 112710479093899)) (node (lf 792728653582860428) (lf 7600959365160463040542) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 909815644542287880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621361843598065704) (lf 8560036924712169029644) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499191) (lf 8855220876281263800364) (lf 1499191) (lf 1499191)) (node (lf 5436448841) (lf 17248370708) (lf 5436448841) (lf 5436448841)) (node (lf 7584211049) (lf 738675003700232212) (lf 7584211049) (lf 7584211049))) (node (node (lf 85835946946058649289785356) (lf 6346391609265000529936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309023) (lf 8855355988668131672116) (lf 4228309023) (lf 4228309023)) (node (lf 9076798002144061571270) (lf 108863060230177) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050661371592886) (lf 7748371185964799000602) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 40133852274697) (lf 3293455) (lf 8781532975879558823974) (lf 40133852274697)) (node (lf 89464347826477860678565896) (lf 7822131141761518780444) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 44535120453701) (lf 9150666037728258162766) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827025) (lf 7305658325498614562824) (lf 1827025) (lf 1827025))) (node (node (lf 7527046286980775231620) (lf 3457353) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015105904783) (lf 9298239963929923944478) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912724082829) (lf 1157509776025010188) (lf 114912724082829) (lf 114912724082829)) (node (lf 876619) (lf 738668406630416398) (lf 876619) (lf 876619))) (node (node (lf 12282224793) (lf 3473785) (lf 12282224793) (lf 12282224793)) (node (lf 8120639529) (lf 8855364991469339918380) (lf 8120639529) (lf 8120639529)) (node (lf 50033618231379) (lf 747686059164614682) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329415253) (lf 945846087204503572) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10551960966121102983182) (lf 8855211853688846254096) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 516145) (lf 9371864823832450269238) (lf 516145) (lf 516145)) (node (lf 14564368537) (lf 141303620124788) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360920) (lf 909820593552572442) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 110511187435657) (lf 3490077) (lf 9076897053841562697766) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 7600896313666168111132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 9372026973210245202010) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925349) (lf 8560235080896750436360) (lf 1925349) (lf 1925349))) (node (node (lf 113810124972175) (lf 3359067) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288702993) (lf 9150404808059149271080) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 1098966829160628236) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389238829) (lf 7453178238191565750286) (lf 8389238829) (lf 8389238829))) (node (node (lf 48929945329673) (lf 954870333587488792) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107371) (lf 7600959373956556062766) (lf 12685107371) (lf 12685107371)) (node (lf 102762089264516544363790356) (lf 1071945232335880218) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 111062083518484) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351717) (lf 9298059812248247402512) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 9150566947541339553850) (lf 2105529) (lf 2105529)) (node (lf 14967070923) (lf 1157540566243360838) (lf 14967070923) (lf 14967070923)) (node (lf 139653681987770) (lf 8781541976481743814682) (lf 139653681987770) (lf 139653681987770)))) (node (node (node (lf 11476885643) (lf 3326247) (lf 1071967773397991498) (lf 11476885643)) (node (lf 1053944578930204810) (lf 6420223629252828135454) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8560262142083443769480) (lf 1157502079175065608) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257831) (lf 7231817308207136849932) (lf 15638257831) (lf 15638257831))) (node (node (lf 44531361898509) (lf 3178857) (lf 44531361898509) (lf 44531361898509)) (node (lf 12483739828) (lf 7896134297435675148328) (lf 12483739828) (lf 12483739828)) (node (lf 131406606491851) (lf 1157533965415399438) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735783) (lf 7748380186566983991310) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6107160603) (lf 1144052856904466556) (lf 6107160603) (lf 6107160603)) (node (lf 8389107757) (lf 9371900848231422787630) (lf 8389107757) (lf 8389107757)) (node (lf 65427317907539) (lf 882796797234806822) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440148023) (lf 1107994367903711252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1026919682631073957) (lf 6198817661073102192664) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907840344261) (lf 9371909869724328706120) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353243) (lf 1157560358258262098) (lf 16980353243) (lf 16980353243)) (node (lf 17114718399) (lf 9076897047244492931098) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 9597689991) (lf 3383707) (lf 8781559996377811468324) (lf 9597689991)) (node (lf 1035927981128999046) (lf 9298059816646293913624) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486189767) (lf 8855419052257054507084) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967070879) (lf 1044909887320129544) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787525) (lf 3260741) (lf 9076707920249398837318) (lf 112709673787525)) (node (lf 1433647) (lf 8855337962174994251806) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1157552656710696968) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 909820592613048332) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 679957) (lf 3195253) (lf 679957) (lf 679957)) (node (lf 12819292327) (lf 9371765739143089799212) (lf 12819292327) (lf 12819292327)) (node (lf 5436416017) (lf 141300532297748) (lf 5436416017) (lf 5436416017)) (node (lf 132507191877809) (lf 891797393312530452) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 85837127663781805736230924) (lf 8855148803294062952464) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341855) (lf 8855392017465150701620) (lf 8523341855) (lf 8523341855)) (node (lf 8120901717) (lf 111062084231242) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 9076536759274302636058) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 1188989886728896521) (lf 3457297) (lf 8560181054193896308774) (lf 1188989886728896521)) (node (lf 128104447402149) (lf 9371657643955939688476) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964745) (lf 9372062995410194464846) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 891806193835098120) (lf 1810641) (lf 1810641))) (node (node (lf 43432789811215) (lf 3195211) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403384938639) (lf 7822194198753371848744) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 1157516373094875148) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 891790796242714638) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429905049) (lf 3219847) (lf 14429905049) (lf 14429905049)) (node (lf 12416639129) (lf 8855392013067104190508) (lf 12416639129) (lf 12416639129)) (node (lf 12470512453668972429395) (lf 93468824182810) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727597867061) (lf 1107975676205760532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10671579279) (lf 8043564121643404345360) (lf 10671579279) (lf 10671579279)) (node (lf 96718788214909369626001440) (lf 9371909859828724056118) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 52232909905995) (lf 1157533969039278148) (lf 52232909905995) (lf 52232909905995)) (node (lf 17114833131) (lf 1098971777902477338) (lf 17114833131) (lf 17114833131)))) (node (node (node (lf 7379382255801213173892) (lf 3490079) (lf 1044942877098836036) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 7822320292945868685340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 9372081028500401651824) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 765690011373912076) (lf 1925315) (lf 1925315))) (node (node (lf 113811198697611) (lf 3408225) (lf 113811198697611) (lf 113811198697611)) (node (lf 11879702701) (lf 7527172394363048755240) (lf 11879702701) (lf 11879702701)) (node (lf 52232104501263) (lf 725164211931660302) (lf 52232104501263) (lf 52232104501263)) (node (lf 1639378441197944876) (lf 9002704740385986658318) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 84628054252200188107194376) (lf 918841536971112478) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564859) (lf 7600977388355065577518) (lf 1564859) (lf 1564859)) (node (lf 134704738771155) (lf 93469495533604) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982748884) (lf 134151828045844) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 160532187643941) (lf 8855355968876922372112) (lf 160532187643941) (lf 160532187643941)) (node (lf 9445588753034933305504) (lf 7822338331533634011208) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14698504347) (lf 1157555959406379078) (lf 14698504347) (lf 14698504347)) (node (lf 14020102025498824769596) (lf 8560199061995336056858) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1155085) (lf 3522857) (lf 1071972171444502610) (lf 1155085)) (node (lf 4094009381) (lf 7527046288075924013086) (lf 4094009381) (lf 4094009381)) (node (lf 58829174317131) (lf 141296371138568) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781959) (lf 8559982881516640485388) (lf 16577781959) (lf 16577781959))) (node (node (lf 82209907429036952849072140) (lf 3178861) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 8855392010868080934952) (lf 1482805) (lf 1482805)) (node (lf 122609439662223) (lf 1157552657113350158) (lf 122609439662223) (lf 122609439662223)) (node (lf 131407411798191) (lf 9076545759876487626766) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 120407194820747) (lf 6862873421732043227152) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107357) (lf 9371909855430677545006) (lf 12685107357) (lf 12685107357)) (node (lf 119311441748167) (lf 1157536166049300518) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975031351) (lf 1107996566926999572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1368103) (lf 8855148807692109463576) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 9372026963314640552008) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832803997) (lf 1157559260625666158) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 7748380198661611896868) (lf 1056893) (lf 1056893)))))) (node (node (node (node (node (lf 1138823) (lf 2105593) (lf 909820594223661092) (lf 1138823)) (node (lf 161631833489447) (lf 7527055291976643887128) (lf 161631833489447) (lf 161631833489447)) (node (lf 7822338331541218279556) (lf 9150512914241415659596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376087631) (lf 7748263089678137262088) (lf 6376087631) (lf 6376087631))) (node (node (lf 1206988891270283277) (lf 3506491) (lf 1108013063091437672) (lf 1206988891270283277)) (node (lf 97318390292621) (lf 9297942726354516951070) (lf 97318390292621) (lf 97318390292621)) (node (lf 1486246157188972619) (lf 93467615436808) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 66528037642313) (lf 7231862344203410636812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697059469) (lf 3162479) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416622757) (lf 9298239969427482083368) (lf 12416622757) (lf 12416622757)) (node (lf 8781587041621250719886) (lf 90170758299668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762366017742) (lf 1044928581568626702) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981886983952629915) (lf 6198808649475800924176) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 14967038163) (lf 1098969579348983846) (lf 14967038163) (lf 14967038163)) (node (lf 140204444672183) (lf 1099005860212703252) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 11208351879) (lf 3178765) (lf 945849391376908326) (lf 11208351879)) (node (lf 22542605918217) (lf 9372080980121890029592) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023109831) (lf 9298276018015710412876) (lf 127008023109831) (lf 127008023109831)) (node (lf 778329) (lf 7748326140072920563720) (lf 778329) (lf 778329))) (node (node (lf 112710479093893) (lf 3227975) (lf 9076743951245441122378) (lf 112710479093893)) (node (lf 97318524510351) (lf 9150503881753393463326) (lf 97318524510351) (lf 97318524510351)) (node (lf 6241755211) (lf 1107974028146950152) (lf 6241755211) (lf 6241755211)) (node (lf 9150666052579048063144) (lf 1107978976217710604) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3557007381) (lf 3211639) (lf 3557007381) (lf 3557007381)) (node (lf 2023607) (lf 7600977387255553949740) (lf 2023607) (lf 2023607)) (node (lf 14027432137) (lf 127554154201108) (lf 14027432137) (lf 14027432137)) (node (lf 1153054011328954544) (lf 1098962979258581012) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 990895282853224602) (lf 7527028265980833103888) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292319) (lf 9372080995515052818484) (lf 12819292319) (lf 12819292319)) (node (lf 103972048106303450790821912) (lf 141301338423378) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 113643749955258445950812216) (lf 7748380193164053757978) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 110512261111943) (lf 3473689) (lf 9002920926362240368678) (lf 110512261111943)) (node (lf 97318121808009) (lf 9371720694350722990108) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 9150666042126304673878) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1777825) (lf 1098971776694517768) (lf 1777825) (lf 1777825))) (node (node (lf 1216014783430656015) (lf 3457359) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8781505959783715618958) (lf 8855220874082240544808) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990904631520952460) (lf 1157532865769537548) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584178253) (lf 1098956382188765198) (lf 7584178253) (lf 7584178253))) (node (node (lf 100066162573446) (lf 3359103) (lf 100066162573446) (lf 100066162573446)) (node (lf 12416524441) (lf 9298239971626505338924) (lf 12416524441) (lf 12416524441)) (node (lf 119861130453186) (lf 1157533966220705818) (lf 119861130453186) (lf 119861130453186)) (node (lf 13724918087124272185396) (lf 945847186716147732) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 270365) (lf 8043618164838932889616) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 8043681238323460374586) (lf 2105535) (lf 2105535)) (node (lf 14832853203) (lf 1071964474259128388) (lf 14832853203) (lf 14832853203)) (node (lf 17114685627) (lf 8560172040397571784730) (lf 17114685627) (lf 17114685627)))) (node (node (node (lf 9597722763) (lf 3309861) (lf 945864784808132678) (lf 9597722763)) (node (lf 102815948431499) (lf 9150503880653881835548) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 11409825921) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 909804095509004300) (lf 16443547845) (lf 16443547845))) (node (node (lf 7600842263877932630150) (lf 3539297) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11879686289) (lf 8855337967672552390696) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 1157516373229092878) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 7453223274187839537166) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 2080612379) (lf 981891933633462330) (lf 2080612379) (lf 2080612379)) (node (lf 1532059) (lf 7896134300734210031662) (lf 1532059) (lf 1532059)) (node (lf 990910679573217476) (lf 1044925284308811812) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 9298276040562678857908) (lf 1044942872669356052) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125905692598437) (lf 9372026932528314974224) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 8855365006862502707272) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 1157555959674814538) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893308969054) (lf 8781596019677272358938) (lf 14093889002893308969054) (lf 14093889002893308969054))))) (node (node (node (node (lf 9463472261) (lf 3318163) (lf 1098971778573565988) (lf 9463472261)) (node (lf 127005338443943) (lf 9371765728147973521432) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 8855392030659290234956) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 7748272096877392019464) (lf 6376054815) (lf 6376054815))) (node (node (lf 95117487743115) (lf 3473729) (lf 7453376426261984362564) (lf 95117487743115)) (node (lf 103915460010125) (lf 7600896314765679738910) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206375243915) (lf 1157532865501102088) (lf 129206375243915) (lf 129206375243915)) (node (lf 1621361844068098120) (lf 7305658327697637818380) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 114908697043081) (lf 3309935) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443154597) (lf 9372080988917983051816) (lf 16443154597) (lf 16443154597)) (node (lf 5436465225) (lf 11408777236) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762097385646) (lf 7748542316153569624078) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025429) (lf 7600761199080276983824) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228341807) (lf 7527172400960118521908) (lf 4228341807) (lf 4228341807)) (node (lf 135804653068487) (lf 107763548586017) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805189939383) (lf 7231862351899992031258) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13356032135) (lf 3162383) (lf 1107978977962541094) (lf 13356032135)) (node (lf 57727112224777) (lf 6862900449926877265948) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486466154191170060422) (lf 8855401038958056620110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106390194915959185433296928) (lf 6125057697579801018376) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7526974222789667537028) (lf 3375433) (lf 9076843034835289964626) (lf 7526974222789667537028)) (node (lf 105015105904807) (lf 9298086841542593069086) (lf 105015105904807) (lf 105015105904807)) (node (lf 5167947789) (lf 88520081440780) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052578913616040) (lf 9002956940865608237068) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46731190542357) (lf 3408249) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 9150503889449974857772) (lf 3825639449) (lf 3825639449)) (node (lf 14027399313) (lf 141303619682324) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 882795691481792532) (lf 2007157) (lf 2007157))) (node (node (lf 52228882915343) (lf 6420241635954756255760) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325151) (lf 9371846809433940754486) (lf 17114325151) (lf 17114325151)) (node (lf 14564384921) (lf 130853293531246) (lf 14564384921) (lf 14564384921)) (node (lf 136905775456473) (lf 9076545766473557393434) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 110511187370117) (lf 3391773) (lf 9076743931454231822374) (lf 110511187370117)) (node (lf 128104447385737) (lf 7379508363183486566428) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 9372062999808240975958) (lf 119310502125765) (lf 119310502125765)) (node (lf 942187) (lf 7748542312855034740744) (lf 942187) (lf 942187))) (node (node (lf 113809185431691) (lf 3391829) (lf 113809185431691) (lf 113809185431691)) (node (lf 3288719377) (lf 7379508369780556333096) (lf 3288719377) (lf 3288719377)) (node (lf 61028331806795) (lf 945844441829752844) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389533773) (lf 765696608577994766) (lf 8389533773) (lf 8389533773))) (node (node (lf 117659959279750) (lf 878288798419763216) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107371) (lf 7896026214343152943150) (lf 12685107371) (lf 12685107371)) (node (lf 64327135158293) (lf 1157540563290570778) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 1107976775717404692) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319069) (lf 7896107262643771342864) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 8043708259921224646714) (lf 2105533) (lf 2105533)) (node (lf 122610245066955) (lf 909835987185123398) (lf 122610245066955) (lf 122610245066955)) (node (lf 139654890078394) (lf 7453376403172240179226) (lf 139654890078394) (lf 139654890078394)))) (node (node (node (lf 10403045515) (lf 3227943) (lf 1107994371393765446) (lf 10403045515)) (node (lf 837765199746654346) (lf 9371927859933582409756) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7969930299079227113608) (lf 141303619682337) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040927463) (lf 6051225687487578062860) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187857) (lf 3260771) (lf 1187857) (lf 1187857)) (node (lf 16174686353) (lf 9150503887250951602216) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 882794047180668942) (lf 122609439695047) (lf 122609439695047)) (node (lf 13503584177088541573166) (lf 7231871352502177021966) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 6107144219) (lf 1144026468625399884) (lf 6107144219) (lf 6107144219)) (node (lf 4094074909) (lf 9298086850338686091310) (lf 4094074909) (lf 4094074909)) (node (lf 1098999269854716100) (lf 1157560355171254308) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440377399) (lf 909835981346619412) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 99517413499013) (lf 6198808653873847435288) (lf 99517413499013) (lf 99517413499013)) (node (lf 178126521434181) (lf 9371900862525073948744) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369885) (lf 1157552661676752978) (lf 8389369885) (lf 8389369885)) (node (lf 17114783967) (lf 9003056027753991962650) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 13221601413) (lf 3482023) (lf 7748524313849688014884) (lf 13221601413)) (node (lf 819750800968704134) (lf 7527172385566955733016) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 179226167279687) (lf 8855401037858544992332) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967070935) (lf 882780298318872584) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835723) (lf 3178821) (lf 9002956971651933814852) (lf 112711552835723)) (node (lf 846773498580123788) (lf 7822320294045380313118) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8634004080183119200394) (lf 1157536164036034568) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608430249) (lf 8781397853597086302220) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7674638256168252850312) (lf 3506545) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1396149973103861798) (lf 9297942734051098345516) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 7583965261) (lf 107762944606228) (lf 7583965261) (lf 7583965261)) (node (lf 7584211025) (lf 747682203089190932) (lf 7584211025) (lf 7584211025))) (node (node (lf 85837127537679366701088780) (lf 7379409277394614468624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8523341879) (lf 9371864822732938641460) (lf 8523341879) (lf 8523341879)) (node (lf 5973401685) (lf 108863060975686) (lf 5973401685) (lf 5973401685)) (node (lf 1117028512710705334) (lf 8560027925209495666714) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 40134926016521) (lf 3375377) (lf 9002893904764476096550) (lf 40134926016521)) (node (lf 97318121824421) (lf 8043492070646436053020) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 9298239990318203011150) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105567) (lf 7453232278088559411208) (lf 2105567) (lf 2105567))) (node (node (lf 7527046286980976582788) (lf 3490121) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131404458746027) (lf 9372026940224896368670) (lf 131404458746027) (lf 131404458746027)) (node (lf 121509793849541) (lf 738678858970333196) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960523) (lf 747675606019375118) (lf 7449960523) (lf 7449960523))) (node (node (lf 14429708441) (lf 3506553) (lf 14429708441) (lf 14429708441)) (node (lf 8120639513) (lf 9150512896649229615148) (lf 8120639513) (lf 8120639513)) (node (lf 7718215763) (lf 1157516374034399258) (lf 7718215763) (lf 7718215763)) (node (lf 68727329415221) (lf 1044925280483049492) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10551960982613844549658) (lf 7379481334988652527632) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 499769) (lf 7896134305132256542774) (lf 499769) (lf 499769)) (node (lf 16711885001) (lf 135251340042358) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302812229816) (lf 945849390571601946) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 110512261177481) (lf 3359007) (lf 891820489767960644) (lf 110512261177481)) (node (lf 8560118009301034123428) (lf 8043618171436002656284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 9372081016405773746266) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876163) (lf 8781596009781667708936) (lf 1876163) (lf 1876163))) (node (node (lf 113811198713999) (lf 3473755) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288670225) (lf 9371765736944066543656) (lf 3288670225) (lf 3288670225)) (node (lf 61029271330891) (lf 1157559254048997388) (lf 61029271330891) (lf 61029271330891)) (node (lf 1639378441600843852) (lf 7748326143371455447054) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 48932092846089) (lf 878288799225069596) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685107355) (lf 8855337970971087274030) (lf 12685107355) (lf 12685107355)) (node (lf 102762974726248130400632852) (lf 1157555956453589018) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 115460130095124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 29140078370853) (lf 9371846788543219826704) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 9298140900131284402234) (lf 1450145) (lf 1450145)) (node (lf 14698569931) (lf 1044943976006484038) (lf 14698569931) (lf 14698569931)) (node (lf 2072701) (lf 9002902905366661087258) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13624369291) (lf 3424553) (lf 1098989371162263626) (lf 13624369291)) (node (lf 1053944579064422538) (lf 7379454321087469649950) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 8560262142083443753096) (lf 725157614459142152) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577847527) (lf 7305604284502109274124) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175854089) (lf 3211625) (lf 26939175854089) (lf 26939175854089)) (node (lf 1491124) (lf 8855364989270316662824) (lf 1491124) (lf 1491124)) (node (lf 122609439694991) (lf 1157536164438687758) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735759) (lf 8560036925811680657422) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 50031738740763) (lf 5756068777307456864272) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107741) (lf 8855401021365870575662) (lf 8389107741) (lf 8389107741)) (node (lf 65426781003847) (lf 1157532867514368038) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975260759) (lf 945866977925742612) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1026915284316102788) (lf 6420178589958019465240) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 112713432342661) (lf 9298140907827865796680) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853149) (lf 1157555961688080488) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 765703207124254756) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1122439) (lf 3178761) (lf 8781596025174830497828) (lf 1122439)) (node (lf 1035927981531652230) (lf 8043699234030272217112) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113812943986823) (lf 9298140910026889052236) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967038159) (lf 6051225685288554807304) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293082253) (lf 3293509) (lf 8560235114981610897478) (lf 95118293082253)) (node (lf 61026184060943) (lf 9150485867354883948574) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436448843) (lf 1071945231127920648) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803273) (lf 945849389632077836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 679963) (lf 3277173) (lf 679963) (lf 679963)) (node (lf 1564855) (lf 7527109346167288709164) (lf 1564855) (lf 1564855)) (node (lf 7583965201) (lf 111061479538708) (lf 7583965201) (lf 7583965201)) (node (lf 132506789224625) (lf 909811792090447892) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 103914386186381) (lf 9297870661063897497616) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325111) (lf 8855419039062914973748) (lf 12819325111) (lf 12819325111)) (node (lf 5973385241) (lf 141300801552458) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077785) (lf 765703206453166106) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1188989886728962057) (lf 3490065) (lf 9076689888258703278118) (lf 1188989886728962057)) (node (lf 97318121824393) (lf 7379454319987958022172) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259986953) (lf 9372081009808703979598) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105565) (lf 909820592344612872) (lf 2105565) (lf 2105565))) (node (node (lf 43433863553039) (lf 3244363) (lf 43433863553039) (lf 43433863553039)) (node (lf 7010555477762724118670) (lf 8855211866882985787432) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990906280989769924) (lf 93467883872268) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1925323) (lf 909805195020632078) (lf 1925323) (lf 1925323))) (node (node (lf 12282224775) (lf 3375485) (lf 12282224775) (lf 12282224775)) (node (lf 16711622839) (lf 8855419034664868462636) (lf 16711622839) (lf 16711622839)) (node (lf 120410953392339) (lf 141298653937690) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 93469628743700) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12819095695) (lf 7379508356586416799760) (lf 12819095695) (lf 12819095695)) (node (lf 1564861) (lf 9150666024534118629430) (lf 1564861) (lf 1564861)) (node (lf 52232909840411) (lf 1157536168062566468) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114833083) (lf 1107978977157234714) (lf 17114833083) (lf 17114833083)))) (node (node (node (lf 7379454313395251101828) (lf 3178789) (lf 1071964474863108164) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 9150485866255372320796) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 9372081032898448162936) (lf 128107132035269) (lf 128107132035269)) (node (lf 128658297356482) (lf 7748272099076415275020) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 113811198697607) (lf 3440993) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879702697) (lf 7600959370658021179432) (lf 11879702697) (lf 11879702697)) (node (lf 61028197523471) (lf 1157509776159227918) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 9076491716680959082510) (lf 1957999) (lf 1957999))) (node (node (lf 12416393353) (lf 927848736225869854) (lf 12416393353) (lf 12416393353)) (node (lf 12819325099) (lf 8855355985369596788782) (lf 12819325099) (lf 12819325099)) (node (lf 121510330785989) (lf 141298654019620) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982748852) (lf 135251339690004) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 160532187676709) (lf 9298077826646756917264) (lf 160532187676709) (lf 160532187676709)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (node (lf 8191345281055680184474) (lf 1157559257941311558) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549821) (lf 8781559990880253329434) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 24740957921293) (lf 3391789) (lf 1098993769208774738) (lf 24740957921293)) (node (lf 3020201997) (lf 9371720695450234617886) (lf 3020201997) (lf 3020201997)) (node (lf 12175328519692063703115) (lf 725164211529007112) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16577781927) (lf 8781343810401557757964) (lf 16577781927) (lf 16577781927))) (node (node (lf 82209907429036952849072136) (lf 3195245) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987297813) (lf 8855401018067335692328) (lf 64324987297813) (lf 64324987297813)) (node (lf 131405532684431) (lf 1071945231530573838) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 882798994982993934) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120409073901723) (lf 7379382255796850196496) (lf 120409073901723) (lf 120409073901723)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 14564384979) (lf 945847192018108454) (lf 14564384979) (lf 14564384979)) (node (lf 13798732086666477846614) (lf 1044950569250865172) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 30239724216359) (lf 6420223625954293252120) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377247941) (lf 9298276015816687157320) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 1157560360137310318) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 8560036937906308562980) (lf 1056889) (lf 1056889)))))))
set_option maxRecDepth 524288 in
private def p38204 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200c33b8790a3b301a40065109894a44228ebc6490c8a005c0078476a3ab00f48e9c86b103f24ec40f51d1900a200c3e685db1015452643a9149082d473e1ec83c7005e00a415f51cd87b20f1c0158025057d472e2c58430a39301bc00651c785fe077a8e2cd2d023a37c28e1c3650f9d05ee1d1817b0381470617281e304a918163ff85990c0a18ba218c3e1086146ce29391b2a33318dc4019198a37f148c006919b07be11ba8dec3c70c6e07028ddc069016146e631787e9128e236a8d8c1cf0bee46c28dbc5430bbd27de05f80bd13ed46d616e8296a3670fcc23751b18c3219328cec3df0a4618648d4919d0c9a12242d8840c8e4f20242968726a35f083412a4cc7998a331c1ee51ad87e617e426051ab90121c9a8d4c5f10be61032684cd091a0e0f724fdc9fb017628228d3c88b0779469638a86f0a33b148c8ce864c952b12242624a81952a02fc05e8a80952b2a5405d8b54a347095412f8675043d46861ef840aa33f078c12f519d889e14128cdc3e1083e00328ccc5050a161aec384519780d202b28c1c81b11cd178640a89308a6b178429a4555a306065229ac6050b2e14d4317855511ba238e4a188ce90332064471862e928f25244a3519584ba00bc23a4d619ac635841ee51938c7611da8c8c6630815463e1ae831d05f51a8e35187baa31b0b941c081e3196f32e465b83dca3170b941c081e30521220e0ce830510a224cc44151898d82197a8c3c6750cbd461633584bea30721541de8819112146066858d0d07b945fe6b88d7307b945f6017800ca2f71ae48b851799a2234541ee51778bf215ba418c831127a22f28bac833114d45ce85f88bca2e319e432f516f8cee197a8b6c0c922d721bc419c929106545a61f186c30935459e3f686770f314596360836504ed458e35c865ea2c3250c427488f90021c641de8913122a223a214c3df08a210a28afc06b051602b28aec6690cbd23f649d88fca2b720244028803187e1b9c61b5159900a2c5c5b05157854633b28aac6490c7e007c0068013001e13228a9c3d9079e006400b829aa1c31ad46cf48ab91b222aa405c80b0d72201440187cf06ca438469f5151a22221aa870c80b0d72201440187cf06ca438288cc0672231453e35a8486a26b20244039134a29b43dc20a4811902221d28a5c8750832452640888aca28f24f441851458c9218dc2eb85052287162c016814ea28300440fb513189aa44c289fc809100e1a9435384330442105410288ab11b221ca89ec66f0d4944ee2198437087e37346548013081144e6009800ca26f2024403868b0d1a2efa89ac68b0d1a311a899c01321b144c635a90fda1fa1942871c929117d202e402880321c6202c3e64869902221a2405c80b225b44b46a7811b1a4944b6871880510061f3c1b2912ca25f0f641e7806d002e12e414980b4a25b047c69f48c9a1da2322895c01f001944a600f825ca24f194447788cb921a232a892c4510d49448e328886d127a23aa890c22903b9447e1518208a23b37fc2698de0a23710dc20a5119802e0032405d0e3100a200c3e785d706ca202a88bc1311a5d4456254910ea227158c3ae51119276217a413c93b104d443e35a910d901e1212880d0c3117d439e02181169017202c6d850d382060074406c06701cd202e40585bb10191df63be8b8691db0c9c3ca480d87ca1acc87390d311da203445f8d9f220212142438d93095213642698019198633b487f8d98a1a7194c87390f50d66202440388050c9218dc869867d0ce2140c6cf8d991b6a36ac26987150ca230d4881c731186d434e32990e721ea1acc6dc90d31b6943d64038805061e1d7a873c6b30ca60f946cf90f51b6a439c33886731b72366486984d321fb23c44608486a1cf42e487e4b17901220148738b16a2030f9c3598653094643d424291031b6a22fc338880d1b7223b4869480b87ca16ec40488070cbe36c435991010cc219943318d931b3e44346af8db50866128c3568485044222ec45f880b101a217c44b88ed03ba0fc439c8650a21b1acc885c4a322131214882d0ef07d9230646c88c0a203440488290b8a20f35941148de4a20b16ec334866b220718fc32484bf0d66202440388051b3e36ac6da8d930e2a128c6118c21090a1cc4407c8c10ca2203c478510187ca202440388050c9218fc87e86690cd612fc6cf8dab1b6a364c38a84a318463084576873d03d62e5287ec3d507b207f412b83cf05260f1c1608809100a200c324863f0c6e357c6d5871516122c1c55f8ac70daa09fc15186eb15da330c6768af7097e005c03390fd0a0543fe03390fd8052003287dc4d3090e43e620c90f7914a22f287ac807100a1d742a485631b2643ce25190f1890a0fc4877c8bb21db24ec44b50eb900e200c2c48790a1d3088410250e79012201436986d517012c5e58b86cf1629438e36090e2a1cb009400650e39a7e438608d8d14a1bf09fc254818d01194376007865d21b7019c86cc01d0019435e033800ca1ab128c1f850d38e521942868c6510832433e47588a5927a2292866c5c11b4d43068608d98a1972034864c8ed0ca1431e32e90c58b16151a629c6d30daa314a861c92911d943062698d9ea17f24f443650bd9012200c1598708a177047c6d350b99b5608a46af50b78a360b643458718a16b082c12b50b38c921914858c41b08d9) (ReplayFast.packedGroup 6 0x2f044b28a510146270c16d922b242d29464b28803100e2f0c4028bc514a21cf45c58045141e0cdc4048bc108462ebc34385a10a36192431f83d9079e132414d83e703aa078c2258ad711720b6411a881b10f92946401880717860114507833710122f042118baf0d0e168428d8805178a1fe4324863f0f561b3c49a8bb5102e22d44b2844b14a20f9c2644965900601145078423175e00c401a920b138501164018809178220145e28a8d24321b3c5da920f008a2594322863f0ade47bc8a9800d012e47ca90cd20f151a01142118803100e2f0c4028bc512ca191431f83d907aa0f3c39e8b8b0ade0c4c8a9866b17720bec204809704ce0a5a907c80310122f04402921317892c7612781f6951b200c4048bc1100a2f149098b1d0cc2201c402880908461a943af86750d5e1cbc401896507b20f541e791c103c600c4149829b00d6003c5288bb9141d294603e880310122f044038bc308462ebc34385a10a361fe419b87ab1262205454681c91076294404f89c305b60402546c07d100620245e088071786108c5d786870b4220145e28a8d0d9e270c0518bb4977347bc0064b1d900620245e08805178a201c5e18423175e1a1c3678bb50da22c7439785a112ca19141ed83d5177201f405180ab012e270c5288a8d066e483a5dcc80310122f044038bc308462ebc3438d29100a2f143678bb50da22c744b286490c8a18fc1ed83d907aa0f3c14d8297098a06ac03c8a511772483e507915502c52ee60ea880310122f044038bc308462ebc34385a10ff20cdc09687ab171624d40f1881715ae21e416c80390469011640188091782201c5e18423175e1a1c4028bc512ca2ee439d8045241e454c909c6d11639483e20591910cce37e2022c80510062f144038bc3177220245e08423175e1a1c4b286490c7e0f543678bb5097e1324036807d0da22c7405180a90156270c5289213066a0cdc1988ad7141e2e2c006804500564702211c80310122f044028bc50846486a906c807100a199c3ae51fda232045a8bec567177b162c0a64423900620245e0842315ae47f40188805178a19141ed83d50da2483c58e4767805a0032211d1fd0062200c4038bc310122f044028bc512ca1924322863f07aa1b449068b1d2416270c3b384bf099211dc237806d00fa02a4055868514a2108c546873d171645f48e044239006201c5e189650b322ef4211800c951b20144018bc506ee17bc4048bc10a3e0b6c0e5880717861fe41ed8a8ca42720144018bc506ee17bc4048bc10a3e0b6c0e5880717861fe41ed873b0b3a2a363d5892f1262204c40a884f1076237c0cd80fd0c5e05940d780b9237a2a323b3c80310122f044028bc50da22c7490691fd0062201c5e187f90c8a18fc1ed83d5079e0f9c1f98bb90e7616742f387670d0a1eac4978813119e15640b18a0f025e484a3b3c80510062f141f98bb9100e2f0c39d83f707ea20245e091fd00621b4458e89650c9219141ec83d5079e11d412f825d005e078c340821f0ece37e438a8dfd056648b414b51fd9006201c5e18809178220145e286490c8a0f641ea92190d0a1a2456b91fd08ee097c36886cf0cd62c745da81e307e62e2c3b3873d194947f640191fd176a200c4048bc1100a1b3c5e251fd900620245e08807178648643448ad700ae270c02c8a0f00a2011c911922112ca192431f83db079e48c426484c507e60fd491a91fd163a01fc52881a9246f01dc00651fd900620245e0880717861a2456b880507b20f3c14d91fd03c61d9a91ac80510062f144038bc317721cec4048bc107b20f3c66b86d10ece2c74919c1e3053548c640188091782147c4038bc30b4a072403e922f820248ae41d8815243b21140ad52199006201c5e18809178220145e289650c9218fc36886cf163a2ed4906922b243a12fc264806d00fa028c05589c314a2072c16d85ef06ee485c41c8813109e066c0ce92190b4a283c8aa921ea41b200c4038bc30c8a0f6c1ea833724464832916c097001948ae401880717862ee44028bc50e7648ac64e8ca50cc21d72915c803100e2f0c5dc859d100a2f1439d87f90f5624d440b88791262205441d880917821b3c5da86d1163a192431f83d9079e488490b84c905360fd423381d51bf208d43b381e315ad485e03e80a31386072c90b5229882e489e1f79225a1da228a911c335066e2b5c02c8a0ea4430b6416d8ad700ae270a90fc64507b60f540b1521d900620245e08805178a0fcc90dc6cf176948660b28803100e2f0c4048bc1100a2f143fc86490c8a18fc1ed83cf0ade069c3978a510f56063449886d10d9e205458e8bb51076132405189c305b6485e28f8100a42b210c0ac521394a202ac0d55211925e25064a18940a41f482c4e18033241b058c507520b8c920f6c1ec80a3023148261f892079142481643481dea4074544103520190ce227e46c889ea3ff1a5c32f51fd900a200c5e2880717862ee439d91f2a3f7153469751f987e61d728fbc06f21c934c6698879d1a5147d61f688978ca2225c387c93b11d11c3638786590e1947ce6da8803079e18fc1ed81ab14a2335c697818d1ab247c61b182faa3df19141ed83d5003e058a8f6c075001947ae1b382faa3d319a487a51e780de062a8f2c6770e0d478e40288030d721f3a8f0c3670305477e33c8430a3bb06f40c251db900e)) (q (ReplayFast.packedGroup 6 0xc0c579524b80f20a5a920c06d001948ee5c5800ca4431a34584520f8cd207e2441cb0f0d0e220a8f9cdcd094637aa88bc68915d530a601b8c9c984b2014401880718be202462e86490c8a11dc6018687006a32725e0c62f0f56178446f4b6397121ba461f4af3900a200c4048c5d07b20f3c14d8a238da62d2a181c80910060c0a4f0c4391bb125be40488070d5a200c62d8a2516122ff4346888380723272181c6cf0daa2d22132c809100e192432283d907aa095423786750d4904e609c83030e5e48d403e92410d0a220c40388031852202461287f90c9218dc1ec83d504ca47bc51181c90b4a1eac4988815107624444b7837113c20b6c28f810101fa1c6401880b90dbe0954017820d0a1647ca4b7c26524820c0c330888310062024612880518561b445998b8b079e0f641498807078e1a9c32c86750cde1d7c4b782f3004a0b1c13b496f879e220c1818807248220144048803184a2bcc16c8c290d0a1cbc09c87f904ca47bc51185a50f5624c440a888d03920f6461586d116660a4c31f83db008a0bec130836316c6069c1c98a6b06ee0ef2132c88310062024612880518561b445998b8b04ca25bc00641399106200c4048c25100a30ac3688b33171609944b7813900192e5e39e91168607220c4018809184a201461586d116662e2c1e783d905260994920868512de201c61487f90c7e0f6c1ea800d23de0c4c5118b9705f2169419b83630606069c0968a6a86e319241ed83d907aa01045e0825486071cf41b883030f5622044a1892e8273201c4018c29066e0cb45118139008931863b6865097cb119c2044bcda402077249cc809100e19d412286a6903701c486c42659106200c4028c2b101230941ec83cf2476099492086851106201c4018c29100a30ac4048c250ff219141ed83d500fa003c9078c6102c61b445118b330b4a0cdc04d87ab13c224e416d851f020209a640d884084cb200c4028c2b1012309491a924b100e200c61483db07aa00c4322923502c6288c19b85a5039249041ec888324422bcc12a8675100a30ac4048c2505b600d45f2869d0da22ccc0528a6b06ee09945cb92150e7a04b46974265879e0f64441829324821a14401896f100e30a43fc83d506261cbc3d5865f12620994134881516c62f34446838f077948ee14d923aa44300c440186490c8a0f6c1ec83d5249e0464910524f900600c44028c2b1012309432283db07aa058c51180332497278404d923aa483220c40388031852202461283d9079e490414d924b15e61a2492791d7001e026c5f28c9d006e2782927c807100630a44048c2524962bcc34488831ad249045c5896f001a00ac6c18227003e3272926c0331939492e441924117160f3c1ec829b100625bc923c3d504be095c91ec021182b003c0064883900620146158809184a48ec8f488829817433c3284883a46a0a2c403880318522024612888315e61a246d58803100e30a44028c2b248e1cec60a923d03e248d4145880911061a9c32c86730cde200c1e3923907b20b045b18809184a48d4322863f0ad2302c3748db09817200c4b786490c6e302c281806d0bae1262923d235051636d291ec807100630a44048c2511062bcc3449235002a20146158b9703f21cf433486651bf1220e0ea8803100e30a44028c2b101230943fc888317ca168434386d11666078c5cb873d06e20cc43d59247125d485640388050ebd220e401880518562024612923d1006220c02c8a2300ae27844038c29100a30ac39e9214910748d400a880312de201c61488051856192431f83db07b20f3c441873d172e078c5e181a700d202c40069245804a045a5e1c64907b60f6405b80b500ce045a441d235002a01f40ea8807100630a44028c2b0c9219141ed83d907aa49144f0811700ce492c53580b50bde0ddc0f18b970662220c0968bc29107071c441524ba46a200c4028c2b1012309404f923aa48b48d400a863f07b60f3c077924503c602dc058924980d2069a922c8030c8a0f6c1ea8b9717864856403880318520cc44028c2b06e248d400a81d50c7e0f6c1e785a5242a04b453581a700d24914923c81311020c02922c807100630a4198896f0ff224bc3d58685232a003290ac807100630a42d28331100a30ac1b881cb03aa0c144408813242942f635e90bca32b192432283d907aa011c8ca5243805e0972920c80310123094402923b185548f691e8b96a47f24d43d5523d83c648ee3688b32a473199440488070cea08f43535235879e0f644018809184a201461586d116660a5c918c6c1100a200c8e1522b8b321eaa880c6512202120a911d1e9052148864f080331785486e0379219804e003290bc3ed242748040ed520f900e200c614880518560f541e7872f0e7a0c4c5cb520b909e250c42151f396c602fc6054bc382c6288a5e0c027022d2ebe1ec83cf175e07bc5dac00f05352ebe32483db07b20f3c0068b8b03c6017c047811500e20a5a5c5c3d9079e0a6c03582928d5f20244038df91ada093c356c6af0ca61ab256bcc93191e10dc64e4a8d8f56112c49a88b5922a22d2528c0150019283e00c89c38026097a4b2c3d907aa095c12e801121b10116404880510062f145e09213100620245e08805178a011490d44239012201c0f881e30d5d011640188071786011450783370392108c5d785a11012) (q (ReplayFast.packedGroup 6 0xbf44978839038e026c4b987f90c8a0f6c1ea87ab06da04cc0b191ef188600c440b800d036a111c4f388b119ae03ec08048b18136202440185190a3a48d45fe83f324ed03ee018809b1012200c1ec83cf078e0b5c16a82cf16122d245c1805904c62ff4148851d24b203ec05c82be888f014c02a9116836b0f6c4018809100e316c42180f9144a0db4198880518ba1cf43fc892f0f4e222c42c8377038e026c32483d9031a03d46258137027a2adc022839503660ef405c80f3088d03d646e8859100a200c4048c5d0bde071c04d880718b61fe432483db07b21dd40228135156e183c31781b5017203d4223c11513cd0db640188071012316c198880518ba1cf43fc892f0f4e1eac42180f9144a0bf432283db07aa0db40b18d2f088e205e027804d222d111e40288070ec20f6c1ea864502c600c48f7876911ba22c4401880918ba17bc0e3897318b61fe431b800d102e0f9c33385631a4a24fc1f98bfd222e014c4f3851d0c5e111c2ba840f0b2a312a49fc803101225cc09c8409010201544f348178136485493b866902722e2c181436d813632c207cc331038e169409681588137200c40483cf0c7e0f6c04d80f912e6205c5cb800d00d2069c538872f06da2adc49f832300892e5e04d8803101203e44b98b97001a200c404863f07b60f3c0338069034e34dc5384b978136200c40480f9100a31744b9880718b6191431f83db079e1cec621856f001a4464034806d034e337c538488d9a6234ba442c807100619fc93442318462211c48a8878903b072492d4815900e2014889438f9266211218bc64907b60f6406b81168137200c403880918b6351c5128015002e0e3c39783370b4a1fe41ec800f07aa4a0c12f86850f5624c440a888d125a20744428661242a0db455b881703fa026c0228395062d0e3e4028803101231744038c5b0c8a18fc1ea83cf172d0db667b80f9100620244b9800d002e00546a38a25100a31744038c5b0c8a18fc1ea83cf172e49bc8f4872f01f2200c403880918b6351c51283370b4a20143fc86450c7e0f641ea800f002e4a0c12f86850cc21eac3ae82651262159c40a888d177a026e40b8803100e202462d8d47144a0cdc0e4880518ba1fe4179820b17b62e0c1b6838f077a0b3c16589e701362d22941c017001e351c40488070c9219144b791d708de19cc33086a6a4df47a467b80f91a8e20244018973100e20141ec83d50ebe1984006800f23ae097c4b75255a4de377a924c88d077933de1ed806724a9205e07c8809100625cc67b800d1012200c1ed83d9078e01ac0338069102e0afc8de8b83156e02ec4f38091011e46be181813899ef200c4048d47144a201462e880718b61924322863f07b20f541e78015001e005c12a896f23ae11bc33986a70cc22e5e2b7831318862e5c5d2481780ce01a44058ce68bd7198c35240f981f2009432483db07b2007c08b40f9803e03e226dc809100619248cc870c81f303e4401880913ce351c512864907b20f5401685eb17fa00d428e8025102e20f412e89e1041a084c8cc84da907b2024403880307b20f5433786a50caa19948d78708902f31e464988091006192431b850b1942137c61c45eb804a202407c802d0c8a192423791950d2e001c000863707b20f541e3924909b614148cc84b9041a0afc058828b04a9136e07c88031012279c4038c5b1a8e28942d281c900fa201462e87f918724a045c1870d017e0b3c6808cf501fa136c269883d19ee205c25c88e1027217ac31752819012200c1ec83c7041a0afc163921d8d7a1c1a07cc8031012279c00380011a8e28940e4807d161200cc16b801f12de487440a883b020203e428980b91872466c924521d8066200c403880918b60cdc2d281c9243949fe0e4815d020249f64228933107549ee33286a4a493200c404864907b20f6c08b89e70c8a18dc289851d0a3230e45fe81390a0a12e42374d47a3de49e4404880312e60f6c1ec83d5079e0f1c006806b00ce01a40369249237a29c455b8cdf127e0114405832322fd24fe1ca8803100e202462d832d100a31741bb85ef0ff2202c3ee8317127e25244424d37900a200c4048c5d06ee17bc1ed91bd156e201c62d87f91ab2340c0d6880b0fba362449f8323103a0114442832d062d337e401880907b646f455b880518ba201c62d86450c7e1cbc39d873d18862e942b48cdf029e0c8c1798bdb101605a469b4cdf900620241ed91bd156e192431b853f0b163154282816b1872337c6a584d51a8d49e632283db07aa003c0b152498c7e0f6c1e79248a4ef202440186490c7e0f6c1ec83cf0982123403980770916315408a81a9237a30e44f38a71156e02f40b58cdea4eb24dc939c8e5109149c621b8dcd0aee3702937cca50872372a90cc073243130a63458c28a4db2024401867b057a1c22935cdd91bca134c6fb526986521e4a910c37703392b5e19887aa93c3278456b8dbd087e371288bc8091006445c3439220a22f2024401911717f9467e1ec83d5233d4936344924ca4cf211449988dea4cb205c41e52639292215a930c0cf0019497e03c800ca4bb162c2a1525b82ba482c0ce4927927a249a92cc23b241d494e403880324a5495e2848430a4ab01a48de52538b261e42511c08f0019278656b844113c10c0e404880510060c0c5118c5ca4a30f641e7924f8536) (ReplayFast.packedGroup 6 0x162c0a44559888e05de3338807100a05dc3ae45198136201440186d100fe29ca247c3e10026114c20444478c92102e31f84c8876b199c40a439383920cdc2d2815924ea1eaa1c6c8e510a90db640488070719099e182813707c2099c1b6800c871b19cc353436d83de48520bbc401001905c60b88a6f14b205dc51e417182e22a4c0b58bd8860b0f641e7866905350c066698d53031a34a20ddc3e1218904de1ec83cf037601c491181bb00e604da0ddc17d07b20f1c180813700f246bc246848b091e06ec162863f079e0f6c0d4809b100a200c1828a730da2291a182c3db237a19241ec81150136201440183050da227ac5c48c3f00fe02fc65643058136200c59d8b1914fe2d0c374816b1aad04de324863f026d0c061ec83cf23d20a6a141c45300bd05c60b88169156509ae333865e84cf0f641e7829a8377202440180d98cf21c1a04dc809100618fc1ed83cf013603640d58a7081f70f641e7923281ef352c2548cb481eb14fc2b340f3879e0f6414891ae81b303ec06c88130136202440189730c9218fc26484c501e6330c03c915501ea03dc62183f317f903ce401880901360f3c1ec80f305362d2431f864901f613144b983db00fe09fc4f38d5f023201e48aa40fb81e6026c1ec83cf249e04e2079c0fb01e6004406c8813119e2014401880918ba17bc04d8973100e316c324863f07b20f3c0dd84c9098a0f9c1f9866b18861cec2ce8559025e289402c9155249607da0ddc0f30272004404d8809100620144b983d9079e007c181800d052e09ac13387ce836b19ac205417d8c9218fc1ec83cf00ea01dc0bdc297026f13148d740fb83aa03644098881100a200c4048c5d06ee201c62d80fb02f604dc5d2873d06620c020bdc0f30022026c404880312e6201c62d864907b60f6488b86ad19a6007c0c6805f1aa6472408a413781e600440ea80d9102621fc4018809013625cc0f18b4902f600741819235026e00320bdc8051006202462e8377013619241ed83d9022a279c03f82d5050504de04d86490c7e01cc26240fb81e619241ec83db0136200c404880518ba17bc0e380d91026213c910880718b60ddc44081d5026e2e9407d89e7022a00744b98baf10062024079801d0022026c4b986490c7e0c0c91a84c5027701cc00640fb9012200c077807f01f62d2209bc73d06620c1207dc01103c6017c8f7806481e7202440180d9102603d4621864907b20f6c04d811913ce213c32283d501f6058c512812d174a04dc079847707e604e4040830318ea078c0198b08826f200c40483db07aa19140b18a25025a2e9432483d9013604644f38bfd12de03dc0f1807f169103ee40188090c920f641ed809b0232279c4028c5d0bde071c31f9221010248d426483f317fa200c404864907b20f6c04d811913ce19141ea816318fa00d451240f59006202432483d907b6026c08c89e7119e213c4028c5d0bde071c4038c5b0c7e1cec2ce80f52442156404083e7099248d207ac809100619141ed83d5025e03d207bc803101219241ec83db013604644f3864507aa31d401a80f582c62892079d2391006202432483d907b6026c08c89e701b2204c427880518ba0ddc2f781c701e60fcc09c8081033632f40b2880a81e7191431f91e90add03664028803101231740e3809b100e316c3fc86490c8a18fc1ed83d9108624bc0798ba501b228942d2833702b60564018812f0232310c4f38033006a2c245fe80f703c62d2407d847701ea15ba07dc3f30daa04e207bc7f907b20f541e7831304be03d639786850f550366497809b1006201c4048c5b0ff219241ed83d901ee312c2cc80d913ce0464223805300aa2c24356833519a634a43d4818d01e9036640188071012316c07b8c4b01e62e9407d80d9066a04dc58440d9900620240798ba501ee312c44581c7100a200c4048c5d06ee1fe4497880718b6166407d83bd11ba19141ed83d5079e058c09b80d90022205c189872f0f5503668f783db07aa19140b180ef100620244b9805f001a200c403880918b616644028c5d0bde071c04d87f90c9218dc06c8ab70c1e0e643178b830a32144c91a8c3924ee037424584530a09036640488030c6e0f6c09a8045071a0e4c5ed8b8301b205ea09bc3db07aa19140b1803123de200c403880918b6166446e8839100a31742f781c712e61fe402c804d17fa1474317860501fe183c62a80b9156e46f40be800c81f7026c404880312e619141ed83d505ae0b541678b0916922e0c8c5826302c601345dc40f790062024445880518ba0ddc0e3880718b61fe409b813d02762adc022832d072a0ef4401880901e62e9442c81c70136201c62d86490c8a0f6c1ec83d502c603dc07d89e700a6045422386ad017234a4669818d036503ee04d8809100625cc16b82d5059e2c245a48b83009a462c131800c81ef2024401805500b2279c16b8b0881e7222c42c8843100a200c4048c5d06ee071c04d880718b61fe432483db07b20cc407c8a2501f6189c2cc8c4b026e04f455b8045072a0ef40dd80b9022a279c07b880910060ed407981bb026e2ada07bc8031012201c62d80fb0b422ff42cc8c4b0c4e210c07c8a250662222c42c880518ba0ddc0e3809b0ff204dc09e8ab7008a0e541de81bb05ae03dc584805918e903ee4018809100e316c42180f9144a0cc44028c5d0e7a)))) (q (q (ReplayFast.packedGroup 6 0x191431f83cf23b2069c539812f188a159c2c5800d19ee052207cc8051006201c62f83db07aa19140b18a270b4a0cdc39781350d0a1fe43d5893711ca21240e4815b077624c449988df125e250c46286490c7e0f641e783e7076a1e940bb83f3185612c40d5811914e627ac07c8033174e2c3c07d91ae8963026c28b8805100625d43fc83db0c7e18dc1e7807d23b2069c53985ed0c5e12c423c85df18ae16f42df8d4e82ef2014401897507761e943fc872f026a1a141ed83d50c8a058c513880718be0e4c023863f079e3114206812f14e606ac04a81768f4b0fec90643bb900e0f5409a804710120f6435686a50cea43d412a43058122003209ac8051006201c62f897501360f6c322863f07aa0f3c09a81a7035601a418283bb02c6289c3d28c030d0e327401a89eb013200323d2c80510060f6c18283cf0c7e04d40d581a700d225d42bad1d700190eee18283cf0c7e0f6c09a81ab034e01a4402880312ea3052182c01f100620148f78a27100e317c04d83db0c9219141ec83051806465423a8b0f0052493408b89ea826b2014401880718be026c1ed864907b204d48f78a270aea0c141dd8c03023246544f587a3a49a2c3a2bac01f02690eee4018805026a47bc5138001000e0f6c324864507b20c0c1828c0308ea22c40148117015d0c16401880523de289c18183e7100e317c19b872f01361fe41ed864907b2189c01a924513d50c0e402880307b6192432283d908ee309460189eb13c200a408b4135900620141828ba7100e317c4ba809b07b6192432283d907aa04d4181816308ee289c6018c250d0e27844f58c9d026e045c01c8067161e097c0f4800c860704d4401880514e6071c4038c5f01361924322803106060cdc2d283bb0d0e1a246018b0f08da015c09b89eb00fa0b6c28f922e87772014401880718be0c0c2d283370062222c539432d895e13246154303806204d4402880314e6071c397880718be026c3fc86490c8a289c181846d00aa016409b89eb161e01f416d851f0d120cd4080832d107e162c4728c51126e48aa181c803100a00c409a8305174e29cc397880718be25d404d87f90c9218fc60186870b420eec58782d9066a1eac49a891510f208d45d78b4b060609fc6158cd3097e01b48aa43bb9a52200c4028a27174e25d40268053001a27ac1dd811b1aa50eee402880300d201d4669918b00fe2d2a196c8051006191431f85671086311209ac803100a29cc0e3872f100e317c04d87f907ce0ed43d28c030a361a1c2d08d291bde233c018862708960ecc1dd832d066a0cdc45788b711662f145878a2712922394499805310ae24dc41d89eb027a04d43d1810118a22ae40c68575036d233e04d88051006201c62f868712ea0f6c324864507b20f540b18c9d144e00d44f591fd02311e964018805060a2e9c539880718be25d404d83db0c9219141ea87a502c611d45138137002e22c45e1919f161e493451189ea9163011c403880523f11e964028803100e317c3d28855866a0cdc5878059144d1e962298031076a1cbc4028803100e317c04d87f90f4a289c2d288b10d122c3c02b89eb05b6147c46787a7127e30ac1f98c45025e349442a8d1c927f071c040922e919f026c28f82db100a200c4038c5f0b4a071c49889371266239441d884902020574040812f18560fcc62248b1900a200c4038c5f0f4a289c2d280311117071c39788818ff221fe3d5893711ca21240ad47a588a600c41da81c7008e1cbc4028803100e317c04d87f900aa01644f58b0f05b6147c3448def1bb221543d289310eba24cc1f9883b185602040804855900a200c32286370ed215dc2ca8c508c4f146c34385a115190c160238807100a0bf43af4047900a200c4ba86670cd21984182888110aa1d6c5d3887f16962e2c3138a7324762014401880718be026c324864523de289c0968d290d0e1a246018b0f008e11da313c881100a200c4ba809f0c4e27aa43fc803100a21543ad8ba70cd2198418288810cce201c62f897507b61924322863f07b20f541e788b110fe069c034800d004600842368257111522c64028803100e317c324864507b20f5412f847711172c3c88b888a90ff0c143348661110209e433386490c7e220c25f806d015a20144018a7310aa1d6c5d3880718be026c4588c030d0e35a469481d7025a2c3c0298a2690ab19a43308305110221fc42a48b18cd219841828881100a200c4038c5f0136010c02b8855161e1d6c3448ba71117075c6b44883900a200c04d84478da630aa182c667060a111c8d74881900a200c4038c5f01360f641ea91d724f2003c6018a2704be220a43fc02d100a200c33086670c9219142368c03003e278242ac669100a201c33086671006317c4ba809b0c92191491d800d169621542368c030d0e35a413f8cd300d636aa42ac855100a200c4ba925c90ab198433388051006201c62f809b0c92191431f8567188a210c343868918062c3c236847700b2015c0188a2713d6011c02882db0136147c4028803100e317c19b859d12ea0f6c31f83cf026e01f493f812f14e6213e8ec81a6908734a46e2854d1bdd205e33088158ce2197a409c809100e192431b85090a0a19bc20f86a48c4f0034016801f0ab3026c40288030c9219141ec83d504be11d458782679852300a09bc267026e0f842ac91ae8c0b) (ReplayFast.packedGroup 6 0x56c5138059161e0cd411a81d5066334a418982ff174d056e4238c6b100a200c4038c5f066e16940ad42d98136201440182d905b62c3c02b89ea80a700c402388051006201c62f809b0ff2300c28d85a10726289c1988df919fa376469484b1089622dc472891709ba1c6485b82db161e014c4f544dd900a200c32486370dbe137c2858c3e8963011c40288030c8a18fc1f3855301e50cc640188050726289c4038c5f1806168404d851b008e20243fc83d5079e1ab4122824f00a60c4c4f58ba705b60cc406886df0cde1c6435289130cc624541dd923e81a3192431b83d9078e03421c9c8051006201c62f8c030b42026c28d803110121fe40e4833702b6212442588e5112a24dc45c87ab08960f9c1c986ad049e0eee02388051006201c62f86450c7e0f541e783130ade2e9c39f8c4487272014401880718be1fe419b8c030b4200c40e4815b1092239449b87a90ed2026c28d884b112a22e422488e712ea0f6c32486450c6e0f1c67e83930c5e0eec26e8579157230fc62881c10a0a142c2ca80770bb21aec8aa8498877733f440288030c92191431b86130c1e182c0d78c3f18a2315c6a985050bb216521c9c09b100a200c601851b0062201c62f85a103920cdc0ad884b112a22e422583e70ff2212447289370f56011c322863f0aa203ca021c01f008503ce2b78c4481a3142c1638392808700b404d88051006201c62f804318061a1c324863701a233f46ec80f31bca141426a8c3e81a3200c402864907b20f6c08b89eb008620244038637078e1ab4068850b072608341634393900a200c61f809b17121ba41c940f39006201432483d907b6045c4f5809b100e317c0218c030d0e00044ba8cfd193a15644f080f10cd6102425c8cd281a32024403883d0d59010e404880510061924322863701e627ac06884cb083e1414021801f08ea19bc8cc829d01e6202440386490c8a0f641ea83c708ea11bc33186a7041a095415f83bb096216f489f8c8501e232f22decc9301e2332a258c001000e0a2c25c80b0877733d489f8ce681a3200c40280f313d62024324864507b20f1c61f80d1003e00b4015847507260b1c8e6866f24390e4e4028803187e20245c4870d05a302fc6804177922e04d6472883e81e70f6c32483d921cd0346402880301360f641e386df0dd22e2401582c6808f2014401880718be026c3fc872f026a1a1402391ef144e072419b85a50f5624c4499883b122203cc03e80d1008227ac16d851f0e32040436f80350066300c5878697008630fc94081768087192431b841f0a150106404880707b619241ec81170086010435640d181e601f44028803100e317c397804723de289c19b81350d0a1fe42d287ab126224cc488883b0392026c05c80f913d603440698b89187e0b4428886e90e3103e616d851f01f903ce4028803100e317c397804723de289c19b81350d0a1fe42d287ab126224cc41d81c901360f6c322863f07aa0f3c0d58a7301e627ac16d851f01f20e4c05c8029004e03f407f807f010200d40198b4b1856300c58791c123661d821c9c09b1006201402380f313d60b6c3fc880718be1cbc8f78a27066e04d434285a50f5624c449989110a3e1c6436f86490c6e0f641e3802d0056142c1638b6282ef1ba45c441378392056a07cc01f008d03ce1ed864907b2046400e8114808f04d4342872f100a200c4038c5f0ff20f6c31f83cf01f200c40bb81ab14e6071c0238a27066e169443f4047900a200c1e7863f07b605dc0d58a73038e04d407c80f308ce04dc0188685008e201c62f89750c920f6402a805913d62c3c3ae8335001a0e4c03f8081169630ac8d6807921ea0a421c9c09b0a3e0b6c324863f07b20f3c080883f11ca21ec11a81d5053613248d74177826a03e40798137008e24e40188685100a200c4038c5f12ea026c3fc83d9078e01f40bb8a2700aa01644f58b0f03960b6c28f8335020220fc00688e500d6019c43d8917057e08cc38c9157171105de4028803100e317c2d2833701f200c40e4872f026a1a1444040f3826e011c09a80f912721a1439788051006201c62f809b10121fe4324863707b20f1c60186ad0d4a146c2d086730cde03cc0bb8a2700ba0cdc08187ab0a160b1c4988c3f171224cc37482d112221c620bbc805100625d404d86490c6e0f641e38bb900a601b40358cf700ce27ac28182bf157230fc5c480bb0dd23402079c3cf026a03e440488070d5a011c402875f026e200c4ba83db0c7e06ac53980f3144e2ee402989eb175e201440186490c7e2d2c03f91af098a01e466140f3826a03e440488070d5a093c4028803180604dc018872f18be25d404d87f907b6192431f83d902a20cdc02e8627022a0f9c006807100e61304079413781f200c409a8685008e1cbc4028803100e317c4ba809b10121fe41ed863f079e003c90a81ab14e6071c09b8c030d5a146c2d0804d0092289c4f5833705b61eac49889331076040403f8baf169504de4028803079e18fc1ed800f035629cc0e38011006204d4342872f100e317c04d87f907b2013c0258a2713d60cdc2d282db0a3e1eac49889331076040403f829b169503e609a8685008e1cbc4028803100e317c3fc83db0c92191431f83d907aa058c51383bb072603e4237813706da03ec00a8255064645f43ae40fb90062014513897507b6)) (q (ReplayFast.packedGroup 6 0xf541e7831302fa2e9c3448b0f04be095c229805901e615bc51380fb8262311204ac043100a200c4038c5f0136300c343809501f605f60238df91ad2201440183d5079e0cc207dc09b100a200c601851b100e317c2d08053081e1a1c22488b711ca24dc021804710121fe41ea83cf0ce61a94331831307762b5c5d34095900a200c60183db0c920f64018811713d603c4049405580fa201440189750c9218fc11984c914e60204615404383aa014c0218047100a200c4038c5f12ea026c40483db0c920f6402a89eb022e0454008809518061a1c35780fb04ce19cc93d40fb8cd60c142044095808e2014401880718be026c229845d00ae099c58786891bf101560298047100a200c4038c5f01360f6c322863f079e01540088095035629cc07d845308ba15bc1338c451bf234bc66b81330d1201fc5d38b0f03c62d2a07dc80510060f3c31f83db00aa004404a81ab14e6026c0778043100e317c4ba8c0300be1a1c127817d06010256018809b0a3e0b6c0e58053081e2014401880718be01f40808841112a22e404a8c030d0e1684224409580a6010c02388051006201c62f809b0c8a18fc229845d0ade311404a82671bf21a24587805901f5099e4028803100e317c02386450c7e15bc62280950a9e12c46e08dc50f3a3734068c67d21d502566978d19111a152c33e90eb1a4901560218805100625d41ed864507aa058c5138055002a025463e8033161e034491c8d0d001a056e034880a81a3011c4028803100e317c1ec83d5111a221412e4095900a200c03e809318060f6c1ea864502c6289c07780530086011c4038c5f013618fc0ad8a73025e31142b78451065a1e8a049c803100a0f6c1ea864502c6289c023880718be026c01a8393194a12c463e4055900620141ed83d50c8a058c51381d500a6011c04d863f079e06ac04a8a73025e04b46228ba70ade19ac02a807f01022d2c61581e307e62c3c1b6826680ab0f9c4028803100e317c04d83d5078e31d41c9803318062c3c1f9918d235d014e0218805100625d41ed86490c8a18fc1ec83d5079e014c08b89eb01260b640b181ab144e29cc04a812f00aa311422591b308ea48e400680d1235e19bc26d82632369137633786a68897024c40188050c920f641ed8053022e27ac4038c5f0136300c343844b19fa32740788cd28897112c3358803100a19241ec83db00a6045c4f58809100e48e426e444b8126200c402864907b20f6c029811713d62024403864508de112c60189e12472199426ed13d01a1112e3248805100618fc2648af318550b660498803100a19241ec83db00a6045c4f586450c7e0f541e781630356289c53982d90032015404accb118fa03c466d409380a6010c402880312ea0f6c31b83c701262ae40e0809523b1111e25c806d015d024e4028803012629cc03e864907b20f6c029811713d6201c62f809b0c8a18dc1ea8163144e025416c83e70726300c23a8663088e00cc5878697065a336c68e80bb017a137461f913f1a5a141468690bd247244ba223c0531006201432483d907b6045c4f5809314e60b64322809b100e317c03e83d502c6289c1f38393180611d43318095101231e46498c7d017602f426e832d171230fc65087030d4d0e4e2d2851f05b6072c34380350202112c420889511710b66401880507b60f543228163144e011c324863f08de15bc6018c45006a04bc63e4095808e201440186490c8a005c00a846f0776495460140938086201440189750126003405380a511062d2a049c803100a026c0498095088e2d2a0adc805100625d41ed863f079e213a029c8051006201c62f809b0062014c343868918062c3c16c805900ae289c4f581c9066e169428f815b245d0cb6023880510060f541e78a73025e04b46228ba707e60c4c0f180b682b7200c402809b100e317c029868718061a24587805713d6016451380510c921914342846d00860f6c31f83cf00fa056c19681ab14e601fc0968b4b03c62e9a196c07d100a200c4038c5f008e25d41198a730a3202045a58c2b03c60fcc5d38c450e7e34ba119c3db0c7e0f3c0d4817d82fa00320adc07d0136200c402880718be014c3438c030d122c3c02c8a270d0a0f641ea825700aa03ce02388051006201c62f888511190156023880510060f6c31f83d5079e06ac1898a73025a2e9a029c8051006201c62f805310aa014c16c815b08ce0154401880501e627ac0e580310466239441f80ff02020cb448c889510fa244c48a8935100e317c3fc8393161e01641278a270b4a0eec3d5432d80fa026c40288030ff2192431f871909ba0cb46de439380fa201440186490c7e0f641e7823503aa132414d8c2b01062d2a119c803100a03cc4f5805302b6119c02a82d90062201c62f809b0ff221ec48b87190dbe03440fe8245161e0cd411940f380a6010c402880312ea0f6c32483d900960454079888314462d2a079c805100625d418240558062011c4028803100e317c04d83db0c92191431f83d90c5a18ac28f851713d630ac08a805700aa028c050807d161e289c5a58a73066a0dcc40e812f01e5056e02982d90136201440187f907b61924322863707b233f42368dd909ba056c38c851f0a22145c4f58c3f1856045425c850482b7014c0238df905b200c44028803100e317c1ea83cf1226246448a889510fa) (q (ReplayFast.packedGroup 6 0x2206477865090ff2024403887f226e2eac3448bac90ff20244038ad315aa1a1c568487d8cf219bc032865b0c921914236847510f7004c8954879a246081a42bc0112255215657b8af90d0e2b7a427c8071006445c5864045900e200c022484b900e200c88b8c3c881730cc3738c2e808b102c02287730ee22d3a022c803100e102c022877516f9212601281bd01d9211e45e86f3108b24f44844843a2960822420c687160120fe4798650907b23ac328483b9012201c40286d50da61e9662c8b070d1a2fea3d1c0650cb61924322846d226611d23bec01503ed0c0618084088eab003c89547198946350a032c51700c91ba65b586d116dd1abe58a86e516251a5e32486370cf61a04281462b97921b445e54627886e0fb2307c23b03ed17ae37586e9013516f603382968aa326e44ec80c11331145e4018659100a470a248c491133603044de4491817a02fc5414181876a369c08e8d1482b7201440187cf03021f32032c3d907aa0f3c1e3815b0cf645fc24885bd00c9144660f8c1d0da22caa248c3d9078e0f541e7815b0cf6145c8bf448d8ca2433c20a415b87b2056c24880030cb2201440183c71b62154403982c50bd6144424687cc8a2333b41ec83cf052e20248d7860f1b32137c2bc8b170dce14448ad460f8ca620241ec83d5079e0f1c3398681091e36ac8bf8c8b04ba1c548ab822b158d17ae03980030cb6194c32486370916142c20e84088aa336c41ec83cf052e330c32d86530c9218fc31b8d9f098a12a420485510af210742814579827220244028579180915466d8855109a636ac16c8d988af31b9459386d11811056e324863707b20f541e783c700da019c6cf8ced00ca36c428482c509b2023c38a8dab0cea056a047ccf7101220145b58aad186e02ec4f28091011e3014288c6d51669019632c86490c6e0192248c6590c9218dc248806d00ce1444032c0650cf21412288c49100ce33b40368d9f0a2236ac6c9880910061924322863707b20f1c6d88509058a13642bc8d9908da10dc2dfcb5517da1b9c5f3457987b20f1c1ea83cf0d02056e0ad917e892314446d58d931012192431f83d907aa0f3c1e38cc30922367c26084a5052e15e433c86811b6245fc160871516be455c2dec06f101515e66d58d931012201432486451b3211b421b8be316461b445ef4551901204e41ec83c71b621c5426986eb1b322d7c34082c08923144432c83db0c920f641ea83cf078e01cc03b811519da124403285511b62137c6cc86810ab3202c8bf44918cb2201440184910f99154667683db237a36ac6c986590c9219141ec83c700ca0b144058d730d02366423684370a332a044e545119b260f641ea83cf078e19bc3398675058236c46cc917f02b6330c2888d9f0a2f01dc40545119012192431f863708f2134c25285030982301409c86e716b90196404880307b20f1c38687070cf60afa031c0650002018a258c1c7025e0ccc0ae44738eaa197a238c3870659112e35b86f10906230448744238c361fda205cb510efa2de21ddc4710c8611ca1c9c5270be619321b6c8010e310cc62978114865b073c0d5430385ce0a5a148c3dd060e0a420bdc0130cc62f9207dc6310c6a1312050c5ab0c3e148c3264093804a038a02ac1c706e601fc0ce4053866e1694317926702b1011e036849480870f3c1ea863f0c8a0f6c401880512ea011c021817b014201c402a8053144e15bc04980fb188a06ac5398133174e0c4c0088bb880a7014c07dc04300aa0074050807102f6011c402880312ea34bc00680110775014e0bd8047100a200c1ed86450c7e0f3c2b7809300a501560bd8047100a200c4038c5f07b61924322863f07b20f3c049811913d6072c90f8a27066e169402a8933108a05642b780538356014a02ac803100a19241ec83db012604644f5817b0136147c16d81cb008602e4322863f107603fc07c80350066300c58784c908de30ac8d7802924a2079402a40a180860094196836d0086019c198409386da010c0338805100625d486c88051006011c322817b0c7e15bc622836d0086019c4ba83db0c920f540b18a27012629cc097800d1a3231f4014846f1a3a10e46014093808e0f5440188050c8a05ec31f856f188a201c62f83930e7e2e9c1ed8163144e03ec1b6804300ce01f44ba8649001a00a4181846f1806108c0498b4b13d602844414393900620141ed83d50c8a058c513804702f618fc2b78c4506da010c4ba83cf1a5e04bc53981a7004a47621b6c17b001e005407d4331900a200c4ba800c865b0f641e7832d052e46ba196c649081605ee0218331065a019c03880730c9218fc1ec83cf02f50cc602388051006201c62f83db0c92191431f83d907aa0f3c0098017003206ac08c831302c629cc4f58ba7144e04b46978c7d0e7e00d462283fb18050cb60218805100625d48724305a292081a180c00d003a11d2119c4c5080d0256158827680a731140978a7280872014401880718be026c1ec83d500a6010c04a823305b233f4343868918062c3c229825e85b32024403867304cf11442f542338086025402383bb1a0503ce90983ee812b010c029809501e6117422880fa82fb01ac00640fb808e201440183db0c8a18fc1ea83cf0626058c1dd856f174e289c07d8d2e81e702540218053008e2014401880718be026c322863f07b2) (ReplayFast.packedGroup 6 0x7060e681c082f70f7c0bd4a6f80f245a252cd2311b31291e33d90bc90ef24cc43b4893877a18bc8c18892912b0ef444a8892947b06f40724a278cf213fc01484309217019c08180b090931ae43ea46358452081a286c06f1091141e38a86ed0ca2430c48542c98a1a18d428342c385860f0c164493989460fb2132d239008a202440386a712720992512c8a510c123a6474865081db01c4158802701d902560388094944701d41b1827693cb203c24385bb13ca151a4f5c6b721f9279e3e685bb21f92446015891093cb15c486849e18b76151e1f2854693b3489420b49cba1ee121a4dec2b1004e087a39bc7310e6e2e824dcd2270829266691283ec92870f8c4a14975808a201c401820e9287011432f4919837a479a43ec00f23b120d6402880310f9145e8b6820887b7236441a42138c9219141fc846c841f0c9c3c941ab8cca197a032c1ab028d0116022820f00ca196c1ec83d5123219d41098211001a0bdc0f4825f009a145c1ed48cf9b3236ac21b8d9287b702e41ed91bd028d145e32c880510060d9c3e7404592321a0431b8649041e02e433d850b0cea145c4678045119a24ae42a8daa9233145c48c490987b619241ec8117001e0452479c7151bb9233e340867500ca196c324864508da11d40109138918b1a2457448b18f3a1e0a42ac80910aa22c4346868917cd22c64048807186a1a2c5f448758456081a42bc28b0991011602286590f1f201440185d70f99102e486892a87ef08ac1824045808a0fdc340867310ad011610783f70d0219e428b892f081602e41e383d9058e19f433980650cb619643c788b1119e01146fd887509b223146f5404587ee19cc340867d041e02e41e383d90cf20b1c2058517125e1e3c4588045119f201c4018d831b1a21d44a188ce90eb20244038ac316da1a245b5404591621e3c10783f70d0219e428b892f081615c405c83c707b20b1c4038803008a0c5488f8875111223cc484894301362e1c3718c609287202440387710dca2dfa484c80710062dc43b88b6c919f026c5c38689159922c610783f70d0219e428b892f01720f1c1ec82c70ce610744258daa8f1f0fdc33c91c488170fdc34083d90ce6019432d83d50816083c1fb86810cf2145c49780b9078e0f64163878f0842212c45848c58936177440548b18ce61a046c18659100a200c462478f841e02e434083c707b219e416386730cb2201440188b1118a360a205c25704ba0044011800c87ef1e3c33f8517117e083c3c7867b0c6e02e4322867f0b2a0f641e38517058a0fdc1098211119d0fde03286590cb618dc324820f017219ec285840b119a125c33a89090c8a210423a83f712630084006440b8cfe19ec33a8809100e200c6178c331862102c6ff8df70ee61a245db821115e924266ec84df1bed23ae4758dfe87ef192432283f708d9212e403884a90ab20244038854917f26646dc487d8bba1f323c7c20f10fa19dc3388517117e1e3c17d8857126224246bd84df1b0924c6107892f01720f1c1ec82c70c6e19242858809100e2dac5b68ac30d1236aa45fc8bf10f923364ba89311bb921f632c8805100621f46c688c592121f3a425c84b118a2b243438ac090fb191431b8595041e02e41ec83c712860afc43e892f13322332374c809100a1ba2466c045062a18dc324820f0172142c032865b0cb2194c4048807100a200c5b38b7716fa2dec5bc86e50ed636146ee8df1041213544398de711b2126c46685bb0a7a152439d899b8eba37f2497cd73054636c243ec9430c8a18dc2ca866f10fa215c49789999b4e15dc6cc492f908236aa42bc0650cb60f641ea825710ae0972420c807108224ba4bac4d909be37424a1c0650cb2250c4b9c36504e925be251910e92870f6410780b9078e250c163826123c521b6104886d127a21840ef494380ca4592475cddd0aee37c2420c80711d644d4420493f953e2d6405d89d2926313546f3420f8cb2201440191c3041d24be4758bf30d122b8a42fc1df0e1f1944387885e921f22e445348ed8e762bf245fc807100623b23d1c7a3114d22e6494890a916742fc44c487f912e0fc20d5d27907b618fc1e781aa9097202440388b883c308a40f047a39252242c3794697987a2db43738c3488172024401840b16cd083e67688b31a7e42ec4018659100a24643408d990cfe36e433d8db10cea36ac3e685bb0bae1a5c6cf87a3121e1adc2698215041e212c8a7887f117e1de486548b3923219fc6dc86811b3219ec6d886751b56009c4018659100a1f343e780650c8a18dc2ee817f0bb61a5c6d3859501da15dc10a88b29233200c32c88050f9e0f641ea83cf078e24248bf4917900e200c04d8c4f0d0e2fd2459c02700ca201c076820f1166245c3728bb70ee630c248bc809100e311c3b98bba91d7202447548cf8cb601940068653100e2014322863f07b20f541e782f7042e07a446749138ace1d72488c323029d243e32d802700ca00341ec83d501ce0c8c17b821703d201248d1490986ce202a3d2c809100e20143d248ef91561062475caff226a2fc2427c8071006026c88b884f0d163002467d1a30026159c3ae83129163202440388b0918b1a243458b5891732dfc563868d16ad22ce40388030136313c3448b0291632de4562868916ed22be19382fa911b0c8c17d488b8136010c441c6cf0271))))) (q (q (q (ReplayFast.packedGroup 6 0x1c001811502260bac03051b78c7618cc2da85af236d489e00c840894d32aa40b48a68a44700bc10f52218756070290ec71519261b6a678ccef19e21932909c79d0d2147f63cd8782a3f30c8c10b51ef8aee2f928f3c4d30905478e41688c2a39716bc0b151c59ce2019c76651c18fba25048d351bd8e2a1a3c3b886ec9b330d746cc51af9b060ea48d787e0a36b15c48d9c5490a8546be31887f6a35b199464e51a9961e460a8d1c5db0a8d467e03d800c9bb31f346ec8544a3331f2417d5191861e0be2698c4a31a6146361f291d8a3170e0416e83dca30719e4216517d8faa1f3c2fa8d7299a3334466783dc9a9f353c6a683dca2db1e7434a51698eb21f4a3a2c79d0e8943a687481f6a2bf14a48d5515b8b2a05228abc54b1e993a3625484a31d1945261d282faa27f0c2c1b0513d85d21c8a89bd0c90ca2438c4558932a1df19d4877513586a60bea897c52b00bd446635c867b0cbd445e26a8482a22715dc20b510588e2142287ac3e122c543be11e821a9273110449c50eb86820972873c30f05ed436608e8f4286230c4490750d1802a435a867c55321a9432e2198571085d1bc624186d30de14316329842ca18719cc21650bd890e42ee2dd85470ae22f9285bc54921a92fb62338bec99ef128c67b4dd98bf61f8205bc58b157210bc291842f0a8e116463040b3816e000c0594d998c421fda6c1c7d30f9e0ea42114d7b8faa1f341bf87e09ae70e143f04d57867e1eda22ac4e908aa10b2499c4d512661052696c4a31a59354e08d8f2e9a8f161c2a34d43894634de864865121c6227c698c4850b7634b2697c571082d34b62a28d1d8a920fc268ac45508b231842a385450b0615843264d0d8cc611442044cf7978a194458bc4cb113e2c5a673c5db0a89337e2c5842e99b7199c2b1840c997b15c42a349e18ae2278265ac3490f6d32b61f28ca58d723276337865e992723f44744c8587ca458a63ec3a905f531ae310854698c3171c2e8864c98bf16ac2a14c5d8fa61f841df87f698b717ec2a24c578abe151262ac5630a8531460cf8182989f134c8804c4b8a521c8a622c5250e45310e4558416987f1f8c3c24c3d8d7209aa61cc7150d250906120821a986706140e781a10c9930ae330865e984b004c02f4c1f905a2282601c44d08592fd6339845108592fce11381da97e3302c5f24bed802629ca5f4c52108112f2e3398bca97cb134c20c4bdb89a6104242ec85d07792f662dd8486910f21744434bcb88a210ba5e4cc0b082d2f16251910097871ae45db4bbd912e24e25ddc5ad0f6d2ede3378bab87be198c32f4ba7a1de120a5d2c437082d2e8608e8f14972f2b4c3f54b89887e105a5c1c483099610b4219893896fb04747924b7b847607ca5bcc79d0e8d2dde0e881cd02912dc626a90f909052db60de809286c30d4c17c435786ae0d841ee4b6b823a3c8a25ec4bd08192d9e251854b07d12d8e078808a96b3047479c4b5585fa1d8a5a8c2fd12912d3e21c84169697149417691aa9693128c2a683f0968708bc0ed4b278442076a58bc42d161f10cc1f64b0d8646087a584d10509052c0e19191ea9603226c47886dc95ff01a400b8af987be0032135c3df04d52bd63ce883d124e1e0a579c6b907c219e48ae4ae3823e2b5e08e8f1695ab0dec14b4ad39032252a566c7d70e261b5a564c30f129127ee33580190819245601683e1122927de08e8f2a92930d9c17c493d89aa105c87b848292771044499c483086612742044929823a3d22486c3e11219247e229802300b9246e2548482922b00548ec490d805a4762480c2fd03bd23de26a841885230e041484555838e1552119c3df0465014e0e4805291cb27dc4fd48d9808a44fa467d231119d22fe91888be8963167c258428380260a0a45bc04525011ffe0e392208d47201c35147ab8ffe1eaa3d4c7ff0f51066e0e3819a8333071c0cc4195838e06520cbc1c7032d06760e3819c8fd31fec3f447eb8ff61faa3f3c7fb0fcd1e9e3ff87a68203072c08040fd839603f20aec1c902b905660e481588fbb1ff43ee488991ca22da42ec8e510b920b6444882c904b2224412482b91b220aa411c8d91045231e48a88c691a324cc46848d59292235247ac90d123d23c64948900905324a441445a7927a169a473c93d11ed208649e882091c324ec48d48df927623d2328c8f10ca118be473862e91bb238431748db91be18ba469c8dd0c5d224646d862e8b4f234c2d343bd91220ef2562c809008a200c383447187be44620dbc1c5036d06e60e281b8836707140d940ff839603fa052c0a508e1108e40184228663074c1984447802e111a0dac0190369011e1f1804681f3072c07c4ab9805a472a26dc04509b52ace022925295270f7c8d44a8d8b6246ca541c341238129fe00a915e94e70f7c8c84a718bd6456a08cc1d30231044e0e98112822f074c08b41a7839e069a204c3df081104560e98114834b073c0d241a3839e068a0d4c1cf0351125e1f184968e4b2024392472390121c8a390c8090e41101e1ef8406881b0f7c206454387ca150a2a0c3e50a8110161ef8404885f0f84217442b87c210aa216c3e1085915161f2854489270f8c249449b87c6126a0b1c1d102c512561f1849489330f8c24c47e1900a1f823ddc8070f751fde40187f68f73201c3dc47b7900e1eda3dac8070f69) (ReplayFast.packedGroup 6 0x1a141ec83d505a2232c219925485a3213c3bb858b108107963428b9f10a901360f2804d087614f42dd880510061f445598367101636348f4879d1b11079621d83e103ca0a0e022918883cb013434283d907aa095c21d868d0d0e10cc0228809100619240f2842d224e21540148023239e045c3868ac705a226b20f2c687009a1a141ec83d504ae1a3440483cf05262afc9508375256e10ec04d84330c9218fc31b83c703ca14241608029158e0e6c165883b15da0c5c25f810305050c5e632853d2542178c343809b0c121a342d088090ff2322c2218893243e0cdc50141e5808a202440183d9078e13fc35c82bf0e11013621d8687013614f430485a10d1a10cc342804510121fe4324863707b20f541e7802f085a01340f289b504be0a4c950821b157e178c1ba8317256e26b403e81cb0a3a0b54469862f10322504134894b0fba03f43ce80b90fce1b7c28449b5887610cc022802f085a0f843248637136a44740f28d9f136a10ec2198045005e10b427f804d053a079426586871b624a8c913849d089526d6928843a83cb013421d8433008a00bc21683e10d0a192431b83d907aa291c9598509043601c412f800d03ca1b04139404d887610cc022802f085a10bc3248637009a291c95985090436087c03889b50092050c07149b58c920114017842d0c6e291c28483e11035013602684330d0e10ec1f0802f008a2ebc216853d1012200c32486371636086c4da805d140a040c2848a458d721c22502c3d90c92498408a49b5879e0f64149809b0c12168440488050ff218fc0078049065a4adc4da8b47162a281452281cb0a3a0b3c2f1839b066e0ddc4494b1b88661a1c346843b07c200bc5d783cf07b20a4c026809b0a7a18242d08809100a1fe4324863f250a003c26292b7168e2afc5028b2d0bc6082c0e4851510322c6c4a583970ee61fa2942c04d086610ec1f0802f008a10b4324863700ba035c88ec5090dfa197a026c43308760f840178045085a4a1410e9223009a003488e865ea56f357c13f8cc2a567192431b8a4705621422942c433087600bc022813d085d44ee31f83cf00ce01bc0d4511d8c9218dc37e80dd0a112ebe11d801103ee2ebc0fc4de180424a1221dc975087531c668092a9194130be4048805186e1cc4880443b900a14f42dd88030f9a2964343809b0cba1ae421d87710f3a192431b850324621a144048645119e367c6d88db509a60ed42ca8c2e967710cc59d92b3192d10ee32486370a061a1c04d853d0c12168440488050ff231c46f58de11bfe447421d913b186e12742f1844b10320e6c4a587e88a7b1a1c04d853d0ed648c44ba8db8a55300742385285802208ec030460f8022183a921c045231236e2893c685008a2e7c21691cf109514f634384330d0a449c29e87a511d223f436b849d255e490a5cfc04507b20f545cf453da24e1a3434384330d0a14f424e86d5256e490e34288cf07c2011492184a32312364a921c0452312367a893c6b5183b48c46cf453da21a14f25cfc42d1197008c921453d8d0e10cc324863f119612fc95a92a90a92011440388030f3a1cf46f587930f2215c45cf8de3224e14f25cfc809100a200c29f8b9f0fa1232e346868708661a140228809100e201460e8aed11024abc4658b3b1b7e110464b8023085e15c495d8de301a214fc3ae92851bd54aee40388050a7a499c2a4875d1bd14ae6014842ca56b192431f91a1080a005c2624d4ba56a213238cc7191a954ade404840922a64abc55f4b9f85e62e7a95ad263036d4ace0098408a56300b4216529f808a4a7c34b4b7f808a132c94f8b7ea55f283c20452ad91c223a2955c1e30525283e1ec83d5141d4aa66f483b51bc604746904d8990163622953c22904094a961918146a547364c2208c8aa54310cc40388050f4a1a2c3438b0aa53f49dc216529d8032003294dc2ff03b94a668e38d289bdf1ca43958dfb01a237ba94bcdeb1bd24a5639486509a332dd46e58b7396e637042a78d18a527132c4215291912e0fa2947c81111f5451693681c106464512946c31525170bf417b52898f9e1f34943c3670bbd4a163ce8de8a3370f848cd800d158a49da60ac02318294a0e6fb84371bb94a066978790a4f71ca439589751be9123621b848c8eff1e743bf5207a40e0fb293cc8ab082947d621991f4a4ef0f641e38029005e0b1a93acab31b7122c639488b0a4df191431f853f0ac949a61518204a4cf1cac2a5853ca4bb008c2175251808a494292dc8c1090949660258118a3f72504469409980de060c04c80e2a197225c1f74d25a1961a5234bcb7f1012201c401869697031b945c047818f02102c44049c38c9218fc1ec83d5036a270c1194b7596e647ec6f94b738a96154c6924b659012200c5ba8b730dca2d9292ac04519bd48b6054922c8dc31b843285253805e0952928c3232445493e90181daa49b20f44738694a497050c07548d9a462233446c524789a61adc8a6d14d0905236649788d8a48b009c23846af9012200c357523f847648d25c3c8851bf52dfe2f58809100e200c5bf86e5170d2cee6f28dd1086e36fa58cc5bb0f991abe59d86af16312cee2f5880910062cd43738b3aa46b008410d484b909617ac42a4965804e25924ccc437133148ce91284149333266420a522f87b2491a2bac0670ae948ae19f87b88227)) (q (ReplayFast.packedGroup 6 0xf641e382c50602079414f86b5009a011440388050c7e1ba4497802f04360884253849d097e0fcc24188bd11ce30e44cd44a787b20f1c16286490c6e142437482791b6215e436a8a70893f192431f83d9079e0a5c2628cc3095215e46d8429f8602202440286490c6e0f641e387d90a120b1414f87290e56127c38a84d922061a5a24fcdff01a237c214fc29f073713646d8429f8d6a4404253849f0d6a202440287f92192438c45c848718ca36c438a86970a0e469461b87a10f3e18241cd829f0fb6224a3ecc43b06030114404880301560c04465457389aa4532180ca590ae6231460e86b5009a1a14324863709961414180849d2299169e35c87cc8603019c00b83df0c921914180457381563074918804d1082132c52c86b5229a12a466140ab9076307402686490c7e18dc28180ab098a055652c923107b20f3c14b8db109a60b342bc40ab8c9218dc281883b118a307435a804d0d0a2024403880510061fe4322807d002e23cc23a92b50812152424e8a59119a32846368a03099a1354268893b12ca30045ff86d10fb22c9405580a314be274c07c8837107249944a3916111ba1f9c3ff81550e5215cc2d3883c92cb1a14324864508ea31b435a80170812127450184cd09a224ec26a8d0100ce0f7c402879d0d1237fc4da8ae912ca11c24dac6b5008a201c4018731107a2294940493b9012201c40287f901362fec5fc87d90f3a1e7c56987e691e748c44798a590062005c1668a050d6a201c40283d9079e24ec36986cf167230ec149868915f6078c5cd84150e66302a49dc6b5008a20244038805100630d461b879d0e6237fc864883d21c622943c8857112750b36253849f0d6a202440388050ff20f641e7871509a6026c61a8c370f421e7c36a873d0fb61cc459a8b99219220f414981e31172229457b91a517b60b341cd860d18ca224a479c6b5136a23cc6ee89ad09b24aa467a49ad9012201c4d649b580621ad44da8a03140b13546384a03808a201c401910109061ca445e8dff114a1e442b88410936b1ad440488070e2a134c4d6cc2f186925b69188db4907748c441d8db4919b1c542698be691971ae438348c5983a20ec02686851012201c32486450c7e12fc23688c50ae2232c6e584a317be04e45f087150ee237f48ed8e009197192431f84bf0c8a1a1423692311199231602686490c7e12fc322868508da20ec60e9231118a232c466c8cd127b128c6c948cd9012201c40283d9079e2f7c5f18be111d61cf43448b23119a2e3a465c3e50c8a1924342846d0d6a48c4404880707b20f3c6ef8dcb09462f7c5f088eb127a1a245918d0315ba0a4c14b806712ca2942462c6450c921a14236863f0aca23146e584a316ea2f72462d27b0d6a20f432888a5113e105c6ea8b671b7922fe40388050c8a18fc489483b983a48c402686851012201c40286490c8a18fc1ec83cf1076060425f8d9308da128c5ef8be116461a241498add03c61d7a0c0d231030120ee3428807100a19243228637107611b41da875d07e625d42ca88bf118a1b443698c1a918b01144048807100a200c3c888bf18921b5460b483b983a1ad4918804d008a201c40186490c7e25b41ef92b5076a369c41d84c50802231411089ad0d26239c41e872d1196490a4d6d23112da0f7c38a86d11b6226b48ec91f7239a136a4d6cda7100a18fc31b85df1a7e17045fb48c584f2201c40281f7135a1b444628bfe935b357c342880907b20f541e783c715ce42e4117917f1916008402f806101222ee241dc68511d64abc41d496d8c9218fc25f8d93094623ae404880517be1b445f148cb91961e42466d2ab15b9232e1da86450c6e25d42ca48418d722b12168d1d1109d0136465864905a218dc022884107ca197c35c850324620134342863f07b20f1c6e88de7087e1a5c64b88eb1675232e16886490c6e011442083e50cbe1ae4281804d08661a144048807119a30d44b68ddd250610fc465496d900e202461a891789a62962466c64905a218dc022884107ca197c35c8503009a10cc34288f3086e10fc46588550e2a2332475c2c521ba1312466c805100e30ec324863f1b92328436892af22aa2cdc04b84c49197192431f88cd09a634046e48ca1003a11c400984c508112106168804d0866202440388050c92191431b89750b2a213c35c8503117e311c626891718621b946f386cf1081213e40288030c7e18dc94448418c6e0b4432289750b2a01340228809100e192431f8841097e25b46108c190cbe49c435c88f2908318dc168864512ea16540268433008a202440386490c7e0f7c32f86b10d72140c42784c5117e245c6188c4711e610fc3728840909f10cc3428809100e4abc610868b15dd21064758b7118e11e0e017842e85a310ec168477d85161df2168c3e1008a46241684317808a192431b802f085e10b42b8850911620c544de42d19b6210cc02682d107c20a0c18b453d910a490a18bcda724ea0c5c3968442862f1ad43598de685a30f84022918921c210ec02283e12312013421982d1062e36c4221c0450c9218dc1ec83d5079e0f1c38a8b7f253e1424864883d005222e44738927085e46943488571053a08843c1821b03fe45fa21dc04521e90c5e02283e1231203446dc42d181a20f840268433008a192431b82d10cbe1ae46ff929f0a1200a466f42d18866) (q (ReplayFast.packedGroup 6 0x308404d86450c6e08a40eb83ed095a33c20ebc3350e5e226c44f88f10ca21b6c3b5837503ae2e543ad8c0f0bce16743ee92110f4d135e9188daa87d31924304863f097e08b428382d31072202440386850cc21ab422e84330f3e220c32486090c7e12fc26c84cf09ae17ac26586b307b20f541e783c707d235846b684a312550fa632486090c7e12fc359880907d21f945768afd09461d021f4c09b0c92182431f84bf1012201c3fc84a3184224ac1f447f98caa011440288030c92191431f863719e200a4218926f0f991f9640486490c8a18fc31b83d9079e1f946078b6509461b546788c8f167a089c14982b11aed1f9640488070ff2179c3a084a31842232c19a859d18de2f023a0cdcb11961cd43a086d510bd1e7e26c85eb0996202440286490c8a18fc31b80430fb61b945838c230946358c6788c8f044e12b66bb82b11b2508b641c85eb0996141c1698609008a20244028c691aca1e7c02187db0dca184493b8b07085a10cc4cd8dbf045a37943308de9095631042a98d20895718246df850710721acc322863f0a9215941f780d1113e4a5a116c809100a1924304863f097e308c25584ad100e316419a86b30d0a08b433687e50a921d6c1f78ba31136075c47886d88fcb1cbc40288071012316402187f918821d842ce82fd103218bc49b87a70ed61f9442f827d1129266e304866308a637941178c968f3f18241698d650996141c41c8809100e1e7c33186671bca37a438a884b07f2114c64b88ed845e23b4582484b808a10b493b884a8f3f20e430486490c7e12fc3cf88838dca220a3cfc60905a635946df86490c7e12fc28388390d662024403879f1bd219b4356843312561b5449d89658e561ca46f180d11bd524ee41f88e910d243b40ef874107dd24ae404880718420fb439888968f3f20e404d860905a635946df86490c7e12fc2f584cb0a0e1acc40488070cc237943cf86d504fe2bb46108b5f199a08bc3469277192e0fb4007889f125619423cfc2d307b20f3c3cf892fa4620a4a3cfc6090cc2379404d82d31aca36fc324863f097e141c41c86b3008a20244038805165a1abc5a28abf095e49dc3468ccd085a475c49588e910be43b417e879f07dd24ae30486570caa2014401863f0c6e1dac6f587cd01a247642ef45078c1220e42838917a4624302283c2d3079e0f6491882930c12192431b850310722024402863f122e2ce461b87150da6141c604491785a60f3c1ec92310526182432486370a0620e431f89170daa15e425f83f50cc624aa48bc2d3079e0f6491882930c12192431b85031072202431f8b350e2a1b3c2bc85078a0e12fa484c53f05e61d82480c2f311e700bc10e48dd91be23a206ec0dd0019231644f83ee85a7182433286690cd620e41698de50e2a23146f28de91b7e202440388050c92191431f8c590f4a1e742368deb01a2378c2b2854b18812316304866b1b7e1acc324863f230a19a46f486651bca1c5446284af199a19544048807100a200c36a87cd11ba2d141458d9e91bb18243328de50cd237a433580451012201c401879d0e7a1cec6f5879124de2e740f88b3c918b202440388c518422bb4398873b0d1a4a42169c6490c1218fc8c286650cd219ac41c86551012201c402880305a637e46e284a302721b846f78ab31bf61f344668c231842232c3b8926f182d233640188050caa1f342dd86b30dca203e407847e8dc31924304863f230a04e433286691bf21acc4048807100a18dc281926b1812120c6038c0511821cc437042d38cd219ac3048809100e201438a82d30946372c05588cd18b21e7442791f2919b0f541ec83c7094619ac1e784a9198e19a46e586091012201c36a884f23e61e745a2828b1b25213e32a8609109d0b4e38a809b0c92182431f91850cca19a433586b3008a202440388030ff219144628c2115da0cd43468bdf08da233463783e9181e16742f382d31c021e9c3c889372166301430884cf10310b4e19a87e50ed648741ba82d323810fa66e586450c7e15242b283e901a2227c700876b0ca1233640488071842191431f879d11961cc439d856511d2034487683e91b99232e404880718421cec60748c59012201c4028c2315e21a24613483b8c12379c32a8809100e2014324863f07b20f3c41d8dfd0cce19a46e484bf094604e446288cb0ed6309c61092310da20a4c59748cb8c1219546ff884f81a2213a462cdc90c9219141ec83cf246211b4941829310ab23ac591483b8e561ca46f88dff110a47446c24839a46236c241bc4a307da227c35a8650906b0f641ea802324a51ffe64986dc8ecf195c3b3468b8d16076a3f3d2311b4d1f6e0218809100a2e045b747d991e21b6a3cfc5490ec118263cf86088f4309e448046098c1244b23cfc65510691e3e31f83d9079e005448481a7052602ca374c07904e91a5e03c82768c1319543c744a780da12e424b4213852602b2055c9170dbe11e405586490c6e140c38a868524621acc3978809100e20141ec83cf186e30d439d87310e7a30b48648b99042622e442a91a503d60a74149866d0d5e0ffc36a8c04853f192431f84bf093a1ad431b8509090622ec47e84a70e2a26b436d8db50cce0a7a253c6490c7e12fc25385078cc636aa253c6490c7e12fc24e86b5008a20244038dab05b21a9452c84330ae50a7e32486370a12) (ReplayFast.packedGroup 6 0x1924304863f01ba461433586b5008637f46e584a3243a23ac4678b9f09961cda0ebc04301ba07ac41d896d0e2a202440388050b3a2e8c3998c5881bb010c1ec83d504ae03740eb8df90e522e1a0ebc96d00860f641ea825701ba20ec12f80210cda004c30486570caa011440288030c9218dc3958729110a37d405587cd173e10bc00685090a7e019c4e140dd8086182435a86490c6e03746b58d6d1ad202ac5cf84cb0a12195c1ec83d5079e0f1c88084a9196e019c91740dda46236c402182210d6a23a488880dd07b20f5412b92311b6a4a6c95b825f004219b40eb80ab1a51075e02186090c9218dc8828b9e81bb1ad44749111164e010e3048809100e20e435982d30a0e079438a80430da603743568d691bca128c6e286671bf237bc41f8869253103760f2804310721c540eb850701ba128c254822d1b8a334c1fe8dab00d61d9a116c4a30cc619846e587370e52213c6e640dd8866079402186d3107208b438a81d70a0e0b4c30486b3100e20146b28de50cc619846df8de912ca12ac328883f113e21a41f781df0a961cfc6f18c3b0836150a021c83903ca1c5428386090d66202440380431bca198c33086ad1b7e37a421983ed12ca225a021c839045a010c0f286e70e2a075c2838609100e2014324863701ba0c5c6048b6115e2309c284841b01c20cd460d8aa90ee21664306839d0f5224b44a387e8862f1824324863f07ea12fa06ec22d008620e40f286e703ae141c3048809100e2014324863f0c6e1ab406e8c3b184e2c2c5c28bff0a1212fc201927701ae017c61489e881bb202440386ad045a010c41c81e50dce075c28386090cae2014324863f0c6e0c5c5f18beb16b612fc201850924ee037218bc83903ca1c54169822d00861b9c38b81d70a0e103c30485a1062e222449b83750cce37e41f4cdef11990dd630488050c9218fc25f866d15e21cbc19a87aa862f2014324863f0c6e111422483e7097e30245b08af10a12035c01b89de83cb08b40eb8507081e18240228809100e201440186490c6e316461b8b070a120cd405c802903ca1da43c8841b0d5a2fec3d285a11bca1ea449a88b506ea0c5c61143758a2a128c22241e58c92182431b8805101208b40eb8c370a12201c62c80430a0e0b4c31f83750cce198425f8c2323e61dc462481e52166128c3d28dc486eb00a405c8609101220141ec83cf062e308c1f4837500fa12a414d8d6504fe2d1a1f4c805100e202462c80430c1219b48f986ad0ee2106c6244375805202e44028809160e201c62c80430cc60dd4229841b18920fa43b88d6f045e32a21bac66300521e941ba43178c12192431f84c5097e0fd403e86630f4a0fa2116c1d70a0e0b4c41c8609008a202440386490c7e08b425f8317088619b4356845d09ae026c2b2868d18422bb4602841b083e305c3b88d6f1952089c6c685751b711a3630486b3094647cc6e587290d1915960228809100e200c322863f0f22034420d8565186a301461684a30e76372a26bc4330d9e1acc32a880510061f342dd847f117643b491883ed1b25110e41c84430e2a198426b44438cc2141c4278803100a19543e685bb01360c5c32486090c7e08b425f81d705a620e43598809100e0f641e784430daa47cc346876b125e2d12346c803100a19544f34443813620244038c2115da11fc45d90e321da43243b58dfb1b9a1a341f6431792ea08b43048deb062e079641c86090cc2379438a809b0caa2024403880510061f343e781e50e5a1de43bb876b1bc62efc4848c4683cb200c40286550f9e20e43048de50e2a0b4c0eb85070d6601143248637219223a445c88df234a0a7422181e50a1200a410d8d7d10160da46cf44438c12379402286490c8a10cc23b8693246a441c6be4317907218241698d65045a36fc28386b31012201c3368de9252e1ab44b2889f086624ec36a83ec845b141c169860910721acc40488070cc6199c11687411aca37946f48965109e37ac3ce8b051102441c4cd840b1afa0c5c22147418cce25b441c850703ae08b432a880510061f3c1b38803100a19543e787cd0c12011431f86370bbe202c06887370e5216744808d8c8e6f200c40286550f9a16ec4f5459d9012201c39b4575a566086a116c6670cc6075c283860910721acc32a880510061c543678de51bf237bc3e685bb101d075e2838839008a132c11684d903ae198c2ba859d0e2a220c67e83f5257116762ba81d70cce198c11684cb0a0e0b4c022859d005210b41fa83fd07f2114c3a084710f3e37e466984a911951e7e32b8809001a48ec2388071095a4adc2548b2c8e83195c4048aed0daa48ec55f459d8aea075c3338663107208b426c84cb0a0e0b4c404880719c633f4681884b07f2114c4768c788aeb075c3318839045a13642f584cb0a0e0b4c32a8045101220141ec83c700861f6c3729277160e10b41fa83fd08a6308c25483e9233612b40358067058912b665c822f18e90fa667e837588e2334a0ebc8390c12202440286490c7e12fc1ba813903ae1b94611437587d2192431f8839045a136426585070cae191431b83d907aa0f3c1e384a3095233c46e28cc7005215d442541d790721924304863f097e220c16983e90cda08b426c85eb0996141c359804510122bb45af9277085a10cc26b81d72462357a0ebc6490c1218fc25f8809100e)))) (q (q (ReplayFast.packedGroup 6 0xa7c6d844458c2a0e748dc429f89b20a7a221c18107c2010c92140658c9218fc25f818107c2010c02283d9079e47a490a865f088a034491882d30526069c69f844907d21f2c179805900ca110c3b99242888720244028442889324f460e4445808622fa221cbb30da22ec220fc2d9141d100e0c08041008a191431f842f0a860fec2b743fd907a239c61c439b8c9218dc2848ced183a0e6c24f43e9901220141f4862b1012201453486d1154a05a453243e9963e290c0b48a7c80cb019452141e583ca06021bac53f0bbd0dc660e84d919d90cd6360836904e90b4e0218807100a191431f83d5079e0c4c1698912862f0104324863f098a11c425f43018e7a2e4a169c8051006176c1b387d085a32acc0c040599012201402c8b2b16821b3c59f405984f220244028c5300b10b360219214850708ac1024265803207da106c549241a335c2a78cb083db128c6e04181830207b435c82d083db07b40c0880b03fa48c4324863707b20f1c28182c10a1907b60c081fd2462010c32486370a0a21040f68a5911b233b20c0d2310c9218dc1ec83d5079e0f1c0c085030a0a1ae4936917e830306040f6c04303d9060691883d907aa0f3c1e3917f1082010c1328809008a201c3528433183a1ad41ef9231008629646d884d3030210546da88a5107a1ca429e4041983a010c0228809100e0f641ea83cf078e001c0008283005a48c41808a5922fe36ac01386a72472204c0208ced041a0a4c26a84db093e36c414f80b0850700b40128a592462201c404804500860a0c35381fd0c9218dc28288b719da136c46c4283808600b40f6d231060236aa0f2c0430875056e1f0815580860a0a09cc6c11445035e5eb816914d902ae1698c208137364c1ea83cf07b20f1c8bc8809100a191431f8da70ace15345948c130da2303a021c655100620143e783671006201432a87cd1012011402187070c1218fc31b83d907aa0f3c1e3880b0bbe48c48a2917e80cb05ac53e405990122014288405791fa22ea028c3d907aa0f3c1e384a90946331a021d23100a2010c32280650d3a19243358477047607b48ca86090c6e0f641ea83cf078e015c28485590cae472202bc05100861914032869d0c9219ac23b823b07b20f1c160805708da07ac8ca80450862016492582f680b30194021869d00a246540f6865700b2003432a815a80b30194021869d00a2465402c81ed0c12195c8cf405980a2010c32280650d3a1924335847700ae07b40f383170c7e0f3c055405180ca010c34e83170c7e0f641ea83cf04be014402b80590526026c95b80ab816646ec0d3409b8c8a192403280430d3a026c2368609079e0f6402c829307aa097c01883170caa201440181390156035c6f3883b1bba31c458c913082731914324806500861a7404d846d0cce182431b8503079e0f6402c829307aa095c18b8433008a201c40181390d5e082c3c981390c9218dc28183cf07b20a4c404880707d205546f28de91bd61c543ce8b4482ab12a46698cd7059a332a09cc6490c6e140c6f38df702aa37f204dc3cf07b20164149806500860f5434e825f00ae01448ca83170c12195c6d8809b23764adc8e480d68137182402c8d9f00ca010c1ea83d90d3a097c31f86090c6e200c40286550f9a177c02c80d10b76114c6d886b3062e20244038dab1b2636e438a84a3013630843b5910c80b301941ea804307b21a7412f805900a2095c8ca8657001a18dc1e3807100ea070495240e18416051a032d2310c1201946cf40d78c9218dc1ec83c70a120b1435740ab801e242a032c0430c12192431f863707b20f3c1e380ab0cc6199425f9231052636c4032800700020dc441a80b10a064adc357820d058101960558665079e0f6491882930c92182431f8663097e1984022837509460fa42168db5094619941e783d905261924304863f0cc612fc35a83350c92182431b85090c7e198c25f81390cca0f3c1ec829300860f1c95b806703ca1b9c36891590582038406b820b0166019405843e98c9218dc28189170af10dd605592310cc6364a0f2c6490c1218fc33184bf0cca19841ea83cf0626079219ac1391012201c4028b31165e2cb439886e52201075e58886e7165902ae05586690cce0cd46b581d71b910cd61ba871506690dd605586690cce35a40eb8dc4866b02ac33486490c1218fc33384bf06ea48c449e833486eb010c1e783d905362e2c32b922e83af02ac33486490c1218fc33384bf0946201c40281d70ec20bf41ba81390d6a010c1108655100607744338863118223c41f486e5163211fa1f4c33504f21b6a1bac6b50086088441d8d6b0e1e07720ebd2311b6202ac333866906ea152425186490c1218fc25f81d706690dd61ec83cf125d0cd602183d907aa097c30488090c9218dc1e39231165a4adc007890b0a120b142bc85eb16bd075e32486090c7e02ac33384bf094604e435a86e501bb2e9c86a40ab80861824324863f01ba19ac8c281eb015637dc6fc8dc509461b8409c83e903c902ae02180dd03d61924304863f230a079c33581d70156372425181e505a61a1c42a42d3900e201461386d1165d08b625291008157075c02180dd03d61924304863f230a07b433586570c6e0f641ea83cf078e1c540558b9f0a1200a40f284a30952435c66341e59012201c4028c2318421cf45ca41d783ae) (q (ReplayFast.packedGroup 6 0xf2c14c48cd852e07ca465c4df2235232635b91e685230b7c171829086db0b6c28f836c826f0cdc2d2813724fa03fa45fc3df07c2192c323846c8bff0f7c1f185ff097d22de19d82df0416097245ac01f029d222644482fb11170e8c0e088858b0e2212444c3a702860704442c61d0a8d220e2d885a9085d0a36146828f00852156251844a909f23241f7484b875218843c687f69083227c47c483b80e613cc24b40a187c2106c05092270bf206d241cc6b90e1520d6254848490631aec27c84968f6b16b43da482f8cea0872390c5250e41204e10e83a506720102407c66b03f11a8e0108011101e0d0c19e86a303f1203e02d83311bc1202e3f086310bea1fdc3ea462588ee10ba1d7c3af0c4a0702404c00103d2086a403c52723261322402c2730006001c402821a87ab19ec1ea48058ca607da401c27504ee0a2414282af00851fe611e86650006001c0fb826321dd07b614581ec8fd3199433891888e7b211447f41ed84e609d40f6873c8fcf1b0c1d2839f0d2d1f9638387db8e220b8c8d540a18142187c0da85a901551ea636186cf14de10b421880f78c2e03da3cfc7150db51df625283ec8c47188c910473d802a0a2c3be873d0f3e07ea3d3d1fb0fb91e7e1bc879e8f4b1af413940dd894a03723cfc2df00851e56300832c8f1f17f419647738022092c0fb4767904e20ba3a0c011049607e239fc44107d91cf614580150efa0d040fd473b8c460702221c02f08851cde008823b0e2d1cc6013867b057a087a38cc5f901551c5e0fb838103f11ba62c9814c8dcf08f433a81f700020872370c02f08611b3e03c84968d5f183c11d86a38ca60872263c5210a11130e263863d09851a760088b7a8d1b1e4c3cc85ad0f75193621c83ec8c93008412182168c8b1a04911463f88921a5231bc6190c3e151a2d0c0710562009c35e867b0b420252315c5d70a8d18363c6842281ef16ac07b460989b2121a2f5c681005e086c2ce82768b43086c2cec2730b330e7c2bcc33b0a7915d613b853d04e5159624388310191156636186e88a7b0b941bd80428a2b154c1f745118436085c32c839f04ed12b60e981d1004212b2283c4db197512b600884ac89b707340e892a489af07340e78363030512b611d805a8957074c0e682b101c5127e20a8449915623e2221c681085910ee2968720883f007c8ec44038b520fee30f80aa87d319dc3f6879087bb0c9c1ecd1990f290f5638487111696086a1e7c5d709310f1e85f88a5082e1dd41034387870e069a1dac7891aad0e6e2d687b887271ae43378c2a86e316342a1435786921a8a18bc5b90696058a180c301010202144d843019482020c4c542d984561a54947820685a71a748ff42d198561f820cac3b307620654166d20b02b10a7e2dc87ba8523196c32b86a6841b175c2a241ed80d609cc1d0827483cb17cc2fc8544816b02d405782e7022d0106020918a8303010468a40b7808202da0bec0411865056e0208c6082ab01041ab40f780820e4a050c0410141036e020829081ab01048ce40d1808246c2055c0410c99010e1ee804180821afc021409b893a132c24b406587e2016644f892080a31d249028922809b2f341f7404584760872021c0431285010660e818107c2055407b893d03020f8402c809b009a05541e783d90082005414980f71116010c022863f0156014490a82d300ca069c3c780b301aa2ae2028c0590136060406d804c8083060402c809b009a014402081e9059a036a020c64900b2014400886450136060402680f70082010c0228809100e1a9c23b8cde80a306041f08155256e06041f08059013601340aa83d9079e0a5c60e80f700a220145988809165a02ac021843b01a2222c35a8db10886220c3b5910081ef060402c809b009a0ed406dc58b0805026e324863f011f131400b84be809b016460e8043100e2014322863f0c6e013400b80150ace023c2ef809b01b61d74322863f0ace34646f98d590b82303206dc6450c7e159c403880507aa0f3c3978b730626304c1808c108137023c02c804d002e307438c811f03d9023e02c804d002e00541698948809b06041f08043008a0f641e7804d23120a5a026c059009a06041f08043008a023c8c4809a8157202440380aa81374adc00c809a811f1f9c0c083e1008601148c48809165a222c60e86b505a236e4396910109961b944208db0809b060460e8043101220141ec83d5079e0f1c254805119a20b6424791530032107c1068cd3095a013404786d50da62c1a047cabb07f62af202cc15b02fa06041f08041183a010c31f863707b20f541e783c7001a023c033806f052e079425480f700a2123c06d85df19a2170402c40db83020104022864507aa162c55c80db02c605220f2c04303020f84022815b00820034047806f0cbe0f641e78067052e44ec0be81e51572431c06d87cb07d234fa0f2c18102b601041f0800d011e01bc1ec83cf00ce0a5c0be8c1d0c7e18dc2ef81e4811f0604021843b008206041f0800d02b605f402286490c6e0f641e38509058a0c5c405808f053e222c37386e516ba1b3c3ed4317830224341cd408f808a0f641e3815b058a0104405808f053f2c346c2408f80f60f1c31b83d9058a19242848371011e33b20f2c059219a34fa0adc15b030105f60c083e10082192431f84c502fa079418b8ced183a) (ReplayFast.packedGroup 6 0x2eac264419d993210fc6f6419b8c8e074c32581d100b6018c009846c8333074c0e6802909e603920cbc43300b90656113921682af351421c8c7e824f07340e8860481fb0f4c0e983d703a2003c02d805d05a6095a07ac7ad0ebd03ce6a5819881c307340e7800d030a007c63f40558c8e074c0e681cf0c82074400180010a0e07a400a800f00aa262c4bf899701c204bc09689cd137e15bc3a987590e5e274c4ea83370b4a0ddc2f78b7701ea06144e8816b0336350463f8d3310a224b42f0822f0f5503860e981cd00aa265c0e8897f039e262c283800100062ddc07080f5139a17a42cf80f301fa049c0db8d050c2a060c3e489d6824f074c0e68997039e059c4c540fd90b2216c8b0838f033a0edc0ac40f387620ecc16640e183a607344cb81cf131606144e8816b1a0901560f4800f002a141c000800307a60f341eb83c5024e31ec6318d171a12159c01980e100aa18a42f285e9009a03cc197836f05aa03f40b381950aa903f60e681d11536231454b4055800600040f48015001e049c2b380e118f600cc1e683d307ae0f146848507039a015453b825f0366073453b8d170c8e19042cf85a501e62a5c54f856f0e961a8455086d115390156001800103d2005400781270ace038463d80330a0e345c1e683d307ae0f146848c63039a070c0e781d1032e18b42cf8157009a03cc1b782d500aa0524429838d24ca0ef407e839d035a34140c2818301ea1f245f74197800600040f48015001e049c2b380e118f600cc0cb40e198f600cc1e981cd039e0f5c0e88a3f04aa03840e781cd1462074c0718913149106ce0f4800f024e31ec2b3803307a600541eb8001039a065c4848a76832f0f341e983d7078a34241e981cd079a0f5c1e281d102ce065c0ca884d10a2051c931838f062a06cc0ac80bb065e077443090bf0402136c8c04567839a073c0e889f113f2059c2b3491381763362462c0f50291159e0e681cf0006049c68281850bb6000c0e781cd024e34140c1818503a227c42838d170c8e19046918567143217a42a58197071a25143e18a1d06ee1f72093c1e90a0e23140e881cd13f2073c4f8800f002a000400189131256060c508816918fe34cc00081270252013426d82271a6924ae00081d1039a073c4f8812714160bcc0a34913922624ac0e881cf13e207340a4814701ea286409982f3141524ae0e881cd13f2073c4f88183142205a46a0491383a207344fc81cf13e2061450d816b1a8123160f4800f002a141c00081cd03a2231464680330292051c18a84db0ae2191c1e981cf0c820f5c6ba8255060a28fc6dd812f0b16159c57048c58242000c00081e9002a003c46280330a0e242c32381cd039e19040e881490ae2244c1798a4f026229741f785671132162c45284171921244e0e681cf0306243608d8c7e921707340e88146918b23141e981cf07ae24b44848a3e918b0f4c0e981cd039e0f5c0e88c810066051c4628a31147e095410580e312162922462c1d1039a32040a3803307a6074c1eb812d118a2b3c54482550416038c5a6890b81763382462c1d1039a051c1e981cf07ae136c179825503062b6453b81691a6507a628383d303a607340e783cd07ae0f146628935118a265c518893714ee32bc096892d151207a465b48c5995e24d40e981cf118a04844c548c5995e24d42838cc507a60f341eb83c5125624dc4858cbb12262434462831518e60804008886b127632da485c935126e32bc2838cc507a6074c1e683d7078a074449e8c73095a018c65b892d1216082c486493d995e24f449a42cd859a067249ec121118924ee876911107de04c40ee493783a60744110803300c631ca49ac1d1039e27c4489800109b524b6097812d0099244e4898cae9257000400181d3039a24aa489c92d126a244c0e981d100c6141c00d8cc5000207340a480f51432154c0998cd5061e282a07ac6470c8203d249ac1d1039a27e400181cf030a286c0b58cb2925b244c0e981d100c631cc65d8507003624b40008647039a1904097812d029215c449a803315c20c142b3858b199124d632381d30c8227344df830f0add24be0e981d115a2283401989c0925b00040e681d1122d244e65d8001039a07446578913122f0c540a349138442000400181d3039a0744489897f13f2245c495c29d0176038c65549178a0e33141e983cd07ae0f1448b8c73002232dc100887310d6227c88883ef0266077248bc03f23a60802489c2210a0e3314000864707a607341e6864107ae0f140e8812f025a013465b81e91722159c0a485710b160c1466448c58062141c66283d303a6073c1eb81d1131627c40198a3f12160a7448683150416095465d81e9040232bc527887302622312486c1d1039a00040a3490b839e073451881d31316000400180e31215141e000800307a6074c0e681cf07ae074400c8013002e31cc283898b146227c40198a3f028e095410580931217243452445078026005c63983c507ae0f4c1e68019196e242c11385071975242e00b8caf0242242a486c0bb1955242e009801900020f4c1eb81d11402242626d82548a0f005c0fe80010a0d24062208437192123b61a987ce91d70d0419c821c91b3154c1bac4410f3a0fbc420869481d717c430b837481d303a400380ea919f01bc0de8919030617dc196429988ba008c2164295852a))) (q (ReplayFast.packedGroup 6 0x35e0ac812d0262014c0e681cf030e0f3432081d1031e04bc07c89fd12c22ab455a86ff01ae1f8207cc1cd0c960f5c8d586f712be03e4557418f82b204b40988053039a073c0c3818f0fae05c20c7cd550d6607340e9864b07ae1c8c4ce87e3039e1bb448388fd0dae1b6424e808104f202cc659415980a607340e78187031d04b60988053039a073c0c3864b0c820f5c1e284cb032204b442487d50e46355435f86c115622adc3758d49150a11ec1628159154904b626581d3039a192c1eb812d0e4646ac4f880e919ba064c4cf80bf150d064e0e981cd079a19043f08193017e253c07c419392b60e4a096c4cb03a607344ce8ab50f7a04b4542813581d204d2096c641079a073455a87e103a626744b08ab103a227f43f1829d0326355438080d781ae2a2c0968d048327132c0e981cf0d661bbc48388fd0dae1b6424e808108f609e424980b31cf106462658053039a073c0c3864b0c820f5c3eb812f0e46355455887d30d7e1b046a4847b09b22a9466e8159898a019c1c7413180a607340e7818703a6192c1eb8957130a04c451c8723235603e43e889f10dee0562098c1cd039e061c029813102e305c43e94131839a073c0c380530262355438a8d5112ae0f3432087e113d2063e3ea81718d8234ea098c1cf03a607344c28053030e04bc51d884902621c0437f8159945603a45198135817e3372098c641079a1ae43f081cf039a255c0e889ed01ae11cc5168a3502623412097c7d70d721f4a06bc75722c5014e06b817900a504063f087d281af014c0e681cf01ae05bc51740d782ea014e0e681cf13ce2a440298bd301ae0e741cc817113e22d4a06bc1cf13ce295c0e68a9112ce192c1eb805317a61c8c8d580f901ae0ddc2f786df03a228540808bd50b4a0cdc09781d3138e070c09a81710c2a1fac4a5894d1032225428982cf179e1bec5a941358c960f5c39181d3138e073454881c313e21bdc5a98bcf059e184c289889281f30f3432083930fc1014e0e889e7142a04045ea85a5066e04bc4b381cf14ae074c4e381cd15220f4c0e183cd0c820f5c16d851f00a6035c3f0813501f20dbc1b9818f03262e34590927f0eae00c40198adb03c62a0c12f82930cea462209ac96703a228540e989c7039a2a440e7839d035a0e641ca8171026e2d4c5d489e9006200cc45b8ada81f303e428f82db11260ef40c8927302b103e616d80f880a70b6c2d2833706ee014c07cc1b1035e0ef409a927313bd014e1bb85ef0a3e0b6c2d28337112618bc0d6826901f206340294101825e279c4b381d1142a073c52b81d3138e0734548864707a6070c1e6864112ea0404199832b065e2b6c5d48b8d0d421e1c5e981710a3e185411a87e10f6e0d5c06b8769178e17bc2d18444846b074450a81cf14ae073454881c30e5e1d4c3a68bd101ae17a42cf87a6825f279c4b381cd1522073c1e6864b0c820f5c40087fb0ffa2f4c0b880d70f7a1c8c8d586f505a104064f38a0112ea0b5c0e88a15039e295c0e989c7039a2a4432383d303860f3432083d7077a469c924813524e614744a08877178e04bc56d803309622f443a587e10f76035c342869f046a2f4c0ea851f0da20404590807d053504be4f38a0112ea0b5c0974a0192ce073454881cf073a0e540b88787175125d60e789e714ae073454883cd0c820dbc1bb8b8d12ea035a097c1d1142a073c52b81d3138e0734548864703860ef48d39273128214745e383570e962f442cf812f02b1147693981350b4614723a5c72f0e96035c2f787dc85af074c4e382d705b62b6c3508bd292eb1d343f047878c8e18e41e983c50f0e1ee44ba8d5693f31b043e949f18c960f5c37c87228a3b00d428e815d031a04024f3c16d13cd27a631c83c50f7a205c4ba49e7839a073c0b98a3691b70bec3c6854691a3074c1e683d703a2018c02e824f176915ee46d88d10af5277e07c818d02b11a8632583d70d4246aa4ebc6390c9601c403c850893ab074c0e783cd07ae0a4c14d806b002e02ba4e9cd49095232ca4e8c02b043904ce09983f084270f5c1e681cf03a6084a4e6c11b023e3cd21d6c3ad0e020b1c33f87f693870b7414d49c18bee069a1c3c5f7070d26fe1a882f8936b3d6408d8fb88c4b251431249b1886e2f224d6c343133716d40b1497f8562086a4bac3930fed1b3e36186ce92db0d143a987ba85cf0b9c08c49658d7a0ae413b4947a3be03dc8c1456589b20a8c2b24945885e148c21846cb8d961d224a1c4990a42126a49ec30b05f124ee0098406926f239c430493588a64972496c00323b924ae2a58b7892270c3c3b249098022206a462c5d90a8d221e15a82a7008512f600b84bc90b70be442cc33905f5214e35f8d7a8af30e7c0fd8579241d100e29081e50a8e100c2a2447d87da11f420a48518ab629ca427c6b311d1213635d849a836b0f7c0da47ab86ba0c8417d462d801e436a314c67117550e4686488b923490d3601480e483730e441a688870371181633984510cc61aa2283c1d3039e0f34325864107ae12fc05985070525178616080e28acf09fc0ed4555a2a20822283c1d3039e005405743b78fda47921d9c30f241d0ec6031805d0022095a1c7c1d3039a0f5c1e280e901ca009c160438d8a96213c93342d58ae20522166c147029600b42ca4201804a03920f4c43304421aaa0d9c64b0c82) (q (ReplayFast.packedGroup 6 0x2b40588601034d1d1e32b8c1480b301643a347fb868a1eea3f5c6b717e11ef60e781d301591e9e2d4856e8f0f08840ee46f98df21ab2350c6a11e211e0e35a8f028e9b077c36e874b91e2218a3a4c31306ca21623a2c32723d51cf61d280408e631f5c1e74705873e010a37dc6530afa220c2a146f78d6a10e45de46f58d6e3c221fdc49b12860fea379c3a1043d1bc631886330add1bbe31e86430add1b9e3f687cc8dc3008410e46d99daa3b6c2698ed28da3150c36885468dab1acc32846d18be215ba31bc6370a091b3635a889716911b2e278849b128e125a364c32305ed1a6634c87968d5f0c9417b46a388720fba350c11d1d8d1a7e01684590b0210ba34bc5f10bf2126223fc4a308fd15962b283c88bdf17bc77a44b580da139425a84968d1315fc2a14687886e0fbc91291128c8b10e4914462f8cae1d5230ac36505f1100e2eb837786ee100c24d46138b66150a306c5f1015517fe41f83151022081a2f7c11d1d6d17ae011845d085d17a61b182f88b47164c2b6c02d085d15ae2b6863b0ad5168645983ee8b3f1ad469840518b3e01441f888a1113a21a447a86cb03bd014636686c900a1167e440883f10fe23d443487490daa077a2bcc6b51a85159647a88648a3b1ad4251887e8a2734bc2a1451181ee126a26bc49d093112c614382a904e512ae35a86f087231acc1c8447b8d6e1592239c6b324390ff635983fc8133000404c44638d6a2f1205bc673016d05f6034817c88ab08ec35144458cf220e220fc6690af1028633580a0880f17ac32243cf8e521d121e4c72916f1064e2908192878f003c20f43bd8d7245ba1dbc2af0a2104c63388130825f19c409743b5804e25fa12dc6691225096612d83d104b10e7635c83b68733118c42843958b421cc21bbc6bf079d0dbe01086ae86d71994373435780e212aa19bc3a90c190cd633c8454865f16cc4b6432b80e22592093c02d024d0666039819885af1a0437042998ce60a62168c6810f050b3e03a84d6853f0d2c14f42818b5a0ed2134c0750669097e3618696846b19ac91340a58bfa02920dcc3c70d2906c624e8496835f11041f741ad85ee065617d83790625064e31e86430a46102420386670ad1064626f82a31085063e151911f0d661bcc45c886e82e30c9c17b415987920f2c85a413585ba0afa099c639078a19c433787f6825b07340e8800102910406036849881fb16342a340f983a6073455589e301762da2076c5890a8d038627c884c81bf158c2a240d78c9619041f183df097d014e02981cd039e061c69d80e101ae04040e681cf030e014c06f817103a609e40598cb301da01fc531860b14a60a040dc86c10faa02f413a827114c21c144eb40ed839a073c0c380530202074c13c80b3196609fc699828101be05c406b8639079a192c32089c513b6182c0dc80ed13f202e428287e115e61422076c0d7039a073c0c3805301be05c408081d313b6182c4a889c504f202cc659827f1a660a0431c83cd0c820f5c0dc86c10faa27e405c8551026a1f82070c1cd039e061c02980df1a921ad40b880d703a603f46998a7f196603844fc87d70dba23fc48190bf10562304241808b0996073405e80f919ba03b41028d3481c3014c0e681cf030e037c080817101ae18e41e6864107ae0744096813301c2284c50f895313e6182c1b581b90d821f544fc80b901761f845038135875a4572070c0e10066004463f413383a6073c0e8898d02422602096c053039a073c0c38d0481c308840e981d1006631fc02d80070012038207ec3cd0c8203f409689f8826319843d686a4825f19843d686a6825b075408081cd039e061c02980df1a921ad40b881d303a21f5c36e86c10faa240c482889f10d204b46a083ed03b6077c219822100c631fc682803702662632096c6c10c720f5c4ea826b04e209d403883ac820307340e7818700a6037c6a486b502e2074c3258641098a12fc03583df002e02b413c81010cce1b043ea918913f209dc3f187010fae27a414e8d550dba354447f8715108a1bba080c641079a03f63f089f881bf07340e7818700a60f343208a6f00f21b0c24c812d02023554359849d0ab209e43618697053a132c1f186390c96037c69a82b10a161a0432f86611aa21c548d2873d0db5037e32583d7093a1b0c34b855900f20f8c32083c503fa0b1c0cc80df01fa4a7442b40fd83fa09e41f181d3039e0f341eb8d330536111c07e8d4118fe055c0ca412d8d861a5c53787051091035e02981cd039e061c06b8159025a1ef409783e3026234ec53787050d2d04c632083cd0fc2355438a8134825f19041e6812d0fc2056406b81cd039e061c029864b1a7605c40988d550e2a354409789e8826307340e7818700a605640968d3b02e21ef432083cd0fc204c413c827104ea1c04005806b22ba32cc13f8d3282e335240e981cf093a274c25180b314fe27546a04131839a073c0c3805302b2035c0968d3b1a921ad43de8641079a1f843eb81d30c9604c453f806b1a6609dc14e870105661b741358d3511fe12fc85f895d254e04d64f48d5082631fb46ad8d490d6a1ef432083cd0fc21f5c32383d3039a192c1eb84c512ba29f44f4829b1aa21ee4579915d154e351433d87ff0d0e1a243b6876f060a34d2097c5ff12b904b60e681cf030e014c0b840f9853a074c0e684cb0269) (ReplayFast.packedGroup 6 0x2bf404b83e701ae02a43238641136e2a042a285470ade0034187814505ed2a061f385d70a0d26de1e983cd07ae0f146d1811d22f11bae4db890107ae192c8d583e70c8e11bc37585bf19f6137c6eb49019202326c21c8dd68dd7192c1f3864708de240438a85bf16ae1bac5fe49b78c9618e428583e70c8e11bc0e981cd1bb6327c67f84390a332a0428c89b70182265a28cc1d3039a146257ec3cd07ae0a4a57bc3e122e11ba601686e888bb199422e4af3849e1aaa09dc01d02752bc62fc856895df0c1c17b4aed8cc61aaa108c21105ed2ba618786690ec52b8621b922895bb129487843a787460e9a56dc5d90a892b663f085c718b50e6e3dc839b0c252b4e10e82df043d108e3fb842318d516be2d785b50a851fee2d687fa95a316bc0a74acf8b5642c2563c66516392b162d485fb01552afe00f8146957b0f8c91b4abb85c21c3255cd20f0fc12ade33581f6822b14c408a413d827a150a55ac285048e07da20fc30f083d2ace6d08ab1823a343a557c6811075061e0a18186955b0e0c19645618ac21512382c3390e092aae00090e88e7b0ce448f873d22c9274619489d0955319cc32f4aa784562362092c125007d166617b82f903f216640fd4aa58cc6117c3544aa18be2186c05542b78d821f52154c2b705512a7e361807906b20abc13b4a9d8056051a54dc7a70a89203e00c880e952f40c42578e908d2f0c7410b43fb8d2e0fea548c30f0cd207d2545c3270f312a261b8858d064e05c4543c8b5150b26b40a54a7d863200ac53482f694e312cc3774805854a2012536ca6d206640dc2a78f4094db29b48ab8f4694db154c2a6904c94d30c6c1a181468e231c44386866f23550e9e1d382fa900b08dc4024a65804e085a531c30b069e0bd2301c6030351204e2fe81a6900b0a1440286590caa204a530c02b23f104561778114900b0a14152880494bf000418782f7083f107c17c4a5d8a86000433380f68b0300b42c08a5982c6051a1bbc65906ed0fee2d483fa8dcf1ae43734a578be216a430b80aa81ef03dc8d04a53894a121207bc40d01ee1512528c61901551c668d084090b521c624f3c54b13cd293e13f81de9493089c42b4a4780da01dc7374a438cd219948424a41814e1e5251dc07700f23e32176c66105d90ede01083b692571ca449540b7805a02da0f6c06b03d9280e1f18a029077008441d44598ce61162022c67f008921de03c887688071afc201445587a211523bfc7290efd13ce33284f281eb198407a475d8cc21d724b9c3e52311247e3608972896301ac25848f18026247a420c07710811a7e03b88f08bd719cc34f44b58d7612d22d1c6730bd50e5633e85a286af0e54013835689b700ac26d4a39801e040c00e805e946f0f8c92f4a3587c243fa518c06d0d9528b6159867b04350aa6154804293b7276c3e7438985ca0e2414b4a2b916606ba50fc229249d287627891de943714b489e481383ea20240fb43b5804e0d5c1da46e18cca204a122c675048a1b8222ec24f002207e2176c671053211741764a1980e209d21dac071076913ce00280091025066603984f300520662487c3e3243112b68d2890f082907b636081ec876f1cdc256823b0c1e0a141db48418d7e2102478c6bf11e11e1e17e8786942b10dc1148304905f08f441743b7876e010a409c67510251d763d6875c942723e434a4a11a23e3b3a2c7c67d0b1d1ece25783ec8e971d2c0ed445988b21ecc3524199885a066421848b785fa22da176c7ad02621aac1768c44941b1e6c5aa483b895a2832288c7ad0ec506660cc84f30a2220ea507c6c104ed283639b923f0476183c10e81f905ba0e944758042902743bc11e81f9102607da505c8eb008107b60f6828b0f79281e3b2875d068a0e6a365c6bb0d952816219842a94071afc32f4a018b8227f635a90f293e7194c2c987968d1712bc13f868a93e30a744f6c6b3234927a623b842c93cf154c7ab49e389461ad44ef49818d6a26022a0c0ab02b615842a0497f8d6a25fa27ec4fd09d602aa4efc89f11822e0a4edc5f50bbd163e2c784fb0861275e35b86509083177424c459d908216724eac27f095e063404683f093a71d5c3e749cb87121f3a4e3c6b51ea9271626c844a933f0e9415f44898936125c244844301ee0b5a4cec4a921be478c242498d867e1eea3edc4d5139623da393c39d0fb61c7439349818d6641d24bfc6b3208925d64bf866512e925fe7cb86611f3525d63348fee92db402c330900e92cf10dc83949658d663dea4b0c82b10cd257e33486671f1d2576804866920fd023660f808c92b709fc9024957895e09fc04649538fda1f524a8c27f238d244e48988e8928f15344a3494f8d66420a4a6d00b0cd641724a5c4af0c4d251e2a58f5c922743b431349058aa60bfc02848f18bba126a326c4390c9922de3eb874c912b03bc02f48938aba150243bc6550ca613e419582b909361f2438848638d66417a022c325008902b608180ac90b345d4062485785fa07722cec22918710ed632a8653056226f41da859d01291936919864c90a310e420a468b8ca24324474889f11e2444434583ec8e971d2c36d484d88721452424c869253520e644d90e309011f663ec889a90331acc835468b8d161b6a3edc6550ca61fb43ed839c9003202c6c146d3886e444487688df03b6189c36986928fff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260e4c185d7139126de0e881cd0ae20524016814b064e26dc2bb811f1a8927264c18da3023e177469d4551844e0762212c4251b5d020608e811f1a0901fe0e981cd039e02042a889c9162201fc52549c9817602fc55149b7823e356a4c1c983136d26ce6bf811d1a15260e6ce812700c6136c2dd83d303a607341e6864b07ae0f140e88d9722fe26cc31b82bf19d613544e48481120222f42b888a5217e052c0a48415062a007c1038c89006e00e44c149c983a6073c24e8081016633024d9c3c507a60f3426d83d722fe049c6cb81cd03a200940a481470ae20c544ca89af80de02a24cac02503a6073404989e901c9263e5268d0a812f074c0e787bd012e02ba4c4c64707a6192c1eb847504ba24ba4c2c1d3039a269405e8a768b7b074c0e885bc92170154180c1d3039e0c0452d89c900fe2c8a480c4d511ee43dc24047cb88021512392c43f1b011b96063916b0409067667c8c991afe103c323863907a6074c0e681cf0c960f5c6f6819d08ea097411589a514ee03c405e8ccf15be111c28243b187a6074c1eb81d1003e0ec22dfc64b07ae1c941e9825d078a0b1c28c8ce519fe31dc67d85bf04562b9c3728aea8a0f31dc21f8cfa89231144539438f8f9630aa19bc1d303a2016c02e822108660c1210cc1d303a2004c02d805d08ce065a100c01f02910216394910e810707340e883368103074c0e682010102020c0428995018226ba041c1d3039a073c4c480c1130902060e681cf010602f40408a288403080404085068403074c0e789b3010a263a0f3c3d3079a0f5c1e28c73199210e4663406389b6018a0cdc38f120236ea09ac23d0cea0862031c063000e000c2488afd03a607440cd813500b6078c3238639039a07440a481710b2904d624880630336001c3238639039a074410081e7026a19dc8ad413580c6242c00580070006124457e8639079a192c1eb83c5158607e432a82972356434409a85050e152b0e57e81f122c5242e0058afd0dfb199465241e795fa018c00583d307ae079c652825c866f0c9c0a3419b866e066c57e82010cde0f4c33b806309220f341eb83c50dfa0c544859181149b046c69a490b800e07440e681490ae2000c0e98d971b6e36a40cb805b076632246d9843f0e071e7416c46fd80c6001c48546eb9a36046c6a2438f9202370c21f8c8c832f0f4c0e983d703a2088412e819706090cde1b385db00a508060318491000e08046b881cd03a2051c0a483150ae236bc0c88d968403074c0e686390c96140c1eb83c5058203a4675419b80c6001c0e681d1028e0734031819b0d72001c0e8814900c6001c00183cd07ae08048c682968403074c031800707ae0f1416086390c961244281924b0ae2066c32a800b00062bf403d922d066e08046ce43378c960f5c39181d3249615c418a81d100a60be429f833703c60c3c4fd805b05021a9c3758d751b8e33bc0c88dba84030c5432a82f303f208846758d71040e21cc45588f71b2d066e57e80630016001c24886470c720f34325864107ae0f1432f82970cd6199433481f103ce43448d5856f05f2066c09a85050a8a1f2438586eb1b21018e24886470c72074c0e681d1071e018c012809304021bf4381814702920c9c2ca83e5158527a614e929291cb33742f0c11b19b1141e0e681cf149a02ec5194063892218e43258505078a04d457e83d303a607340e783cd07ae07446ce917f1b2e33ac26a85e11306141c00a80af093a1ad42b98b71090610cc2b888bd217e052c18a8207044200e40318c888bc307341e683d703a2239414b81d3039e074400a80af093a1ad42b98433006a32242dec01f00b9141e1e683d7052d0e3e31c864b0922140c1c783d715fa074c0e783cd052e141c00a80af07be127400683d7078a0b0431c864b0a060f4c0e983cd03a236746d7917f1b2e33ac35b8b1d054615cc00f8a09137600d4644449183a607341e683d7078a0a5c248802900ce0d342f0449189222bf42de81e7164a36ba2dec3c5026a27a424885bd163e2c961f0917a8b7b2bf41e683d7052e00541d989e90c8e192c32086530caa19ac33281f10b7a15bc8d582f90e121f24590c545127d2c7e695811b1aa927a657e83cd07ae245414b434d83a6073427f834c8b7b2bf400a83e10c8e18e40e9864b03a2197c561866b0cca079c003806700b614244f440a981523442248cb1f09220f5c1e685bc927f368c08f8d3a8923124449f4b1f892200b41eb83c50dbe0b040e981cd01c624fe66c8127127d2b0e57e83cd07ae197c14b866b0a0d124631c864b0dbe02e428483d7078a0b04016812709220be456180f906ce36746d185c11a752b0e31c8641250d124657e81d303a207bc0f1805b158510961e983cd07ae0f142484421839a0744210842502912b0e31c864b0dbe02e428483d7078a0b041e983cd1b3a32248bf84d9054600ca248c2a322fd00ce0e981d1141226ec0198ac281f3074c0e6849101f12c7626984d919e52c6e26f841896330b3c682811d1a9908060e981cd04012c1631c83c506ca45948c487cf05f61c045824b158236346a586c11b18f52c2e361864b07ae097c3e48710960f18e432586730cde142a582c78b0fed2a0666c893f823a33e228cc1d3039a146209dc64707a61eec0e981cd18ee326c6538ca30f3a24fa06bc3e3027502a608d8d3a812f) (ReplayFast.packedGroup 6 0x348a019c4db07ae0f1403182c1039a07440198025028e0c540a4857107a60f348bf89af069a26546cb4063839a00cc01281d3135e038a019cceb00fe020c019806313060f4c0e981cd0386073c1e683d7078a074426d82bf04aa319c8bf8c891aba089c07889ab130e25ec4c989a3134217941b9816b0c160b2c15080f3036e054c42e407f80fe020c1e981d307ae074400f80130b7a016c23384db04ad01fe03e80830066192c32084c109b601fc6758d911b3a12941eb83d304aa35741e981d3079a0f5c1e2917f1912089c07889a680ff33ac0e881cd0066007c0a4898307ae0f1426d82bf0c82192c03e84c100c618e40e7807f0a0a049c20d85bd0006061449f408389b604cc01980631306014c32381d3039a073c325864103a2020c00f8abf002216f402d824f02920c542198acf117e0884236800d05e6049c0fd9185016603e405c836700f503e666081d3039a2a04074829d1ae2080c439889f1b3a1df46c84083806604cc03189830c8e18e40e681cf0c9619041eb83c50336061407c840f08de020c00080250f7a0afc28284c1032e079c03f88e4832f0c0428c8caa810704cc3258647039a073c01989830336061407c840f08de0f14031863907a6074c32083d703a20524041859507ca1514006856f002a19a454884c104ba242c65281e70582140c0718196833700cc031898300a60f4c0e683d703a2000c003814705e607ec0f9866504b903e6099803300c6260c32383d30c820f5c07c819b04ba2a442b78b2083370f14019813300c618e40e981cd0c9619041eb866503f6000c0008005002a329426082c101c61424660819780fe33aa07cc98300a60f1401981330c8e18e41e981cd0c9619041eb81d105e60c3c0a581470b0215bc01285051b9e33cc6a28545057e03e42e08dd28277346c0c68cc8826700cc03180190cd607340e881fb1306014c1798147000e073c0c280a8812f0f4c1eb802b225100ce4c183d303a6073c1e683d707c6272426d8033000e0004016801f0d7e126424d813304ba04ec1d98097088e19ac14b81f6812f191c325847507a60f5c12e81cd039e06141e282bf0c82066c2b781970a8a067404b8d750456323204bc64b0c82025c264419d810237b20cbc1cd039e29dc51f8ae5032e05ac66e419783a607345608a770176269209dc9c919d6260c1e281cd039e00cc00381850d7e192c4e4802d0c72126c28581970dfe1f34320800109322bf43de84c90c8e007c1f1813308ea194c8d088530eb20bdc18a856307ae136c15f813a832f0f5c32583e3139200cc003800113060f140e681cf030a1afc24c849b005a18e428581332356190457e87bd0992191c00f847509b60afc0e8865f0e120ffc3f68545059a0c54675813b835604ec4db8dd2827727240e681cf130600cc003818507c6000435f8499093604cc00f84db136e0672099cb070276084c0d9403389b627241f1898300a6191c31c81cd0c820f140e880830292051c18a82f313d2000c03b806d0d7e00cc2498133032e0b4c5838bab185615bc42985450fee13c42ca42d3878a1afc249857107ae0afc16981ab19d50b4e323864b083611d20d5cd71099606ac27884451496081c43988ab0832365a0d5c3d707a609540e981d1084a32245258ac1134600d44ff419787a60f341eb813b04ba233209dcb07035504ce4c189e900ee1afc0198493099607340e8814700060c540a485710106136c1f186470c72074c32585bd00b610cc20d82d30b2a11b42a285630dd6065c20a8d8b1b02361c060c8a9081622c2019c98313d207340e8806d0292020c26d86470c72192c0998033076203042ca846d07e61512060c1d30c9619040e888f1099100ce4c1808303a207340a48053028e27a403682f3078a0f3403b813309160f5c4e484db057e11e4323863907a6190409d843304ba108436f91830b2a066c2998545101e158c3f080c10066141c6794033806603e2060cd790e4a320a019c1cd0386111452580c100661ff42f186070a1e170c46b88d5118e224421e84e081832b2c57d80c114f511164868c7a88430f4c26d83d71306020c0e881cd0292014c0a389e900da0bcc00183c50266097409d843309161afc4e482bf07c61084093842d0ca607e44d98a811912074c0e68a4b006610944d180bd14e900ce0e981cd006626a405d8a788843191c31c85950d06066c2a283ff0cbd04ce35f86470c7219040d98673026616542a288530c9619042b184c8827727a4245898300a60f1435f81cd03a2051c179806d0292020c1eb89c909b60afc3238639027606cc339859519d61514546851882771afc0e681d1028e0524029864707a61ee409d84210c9619041eb84c90e22199c3df875e8843191c31c864b0c820f143fb85bf099211d4210826a827718e432083c502761fdc429413b87a60f5c12e83150ae2191c3258477101e46ac22284750a3204ec5268ce488ef191c31c864b0c8215bc23b8545230616524f4c983039a07440a4808309b60f8c3238639001a1afc24c849b13d213c42ca8a290a8929360e981cd14960c144d28ac114ee02ec6794a4b844e08ac6b34a298802191c32586410ade0e4c56783b10336015403e84c893d3260c0e681cf030a1afc24d89c90c72192c2858127127d27260e981cd07ae0f1401280730126039427c84db0581)) (q (ReplayFast.packedGroup 6 0xcc14641c38066200a0dbc033110d028601980a0836700cc2ba41b1806614f20d5c0330f5106760198406808300cc02041818066060205bc033016d056e019815a82ab00cc0aa40db8066036a06ac03301a902ae01980aa808700cc021419ba2fa0be20cbc02d02fb00cc32984310c3225142a186fb0c1905ae329802b065208743cb869b06921d3c2d987ba82d312cc0be8003092d04b6019816902fa2fd4096800702d505f622684b3092e102400390c482d7295c24d41698006100424b4157a3d60d9c18a8c3f0fa9038603980e082a7028c17340dd8c9e03720a2c14902770cf40b141278066004c229858b085610bc3298127234206ec0f285210ab62942099c96116c504b63398428824f194c20e8408818719ac13240a98026035a04bc27f1685021e0088ac6810321a442b405580e620c2029c4d524f100e62a490f0806f1acc25640358d6a246a019c03500660b3c0e681d1006e0c9c5448abf010100de01b8033059e0d9402982fb062a00e404380a900aa459404b829d0aa901562dd803500aa10cc01982cf0c720734325864103a2001c03c806b00e2052464a85df01d631cc63b8571024e08cc6488c8d094a2402054c6390c820f8c1f285de812f136c01c803306ca0be448f8a8304f2459417e86c1006e00d41e6864107ae0f140068025058e025c64d81e1190207c41d987e11609025e26d803900660d9417c891f1506459436080550866191c1e983930f6e1be48be4087806e00d401c803306ca0bec18a82f905fa000c48f916504f207bc14e886d190100e601980550866136c00f85bd0762000c468891e806f136c01982cf131d00d626d8033059e263c01b80390062015426d8033059e18e40e9864b07ae0f140e881271a8a055c21f80971a82354466e81851aaa142c16384df0546282401a89ba807300dc58c8032806f00c402a8039006e021c1f084db00660f4c1eb825504ba19cc3329188806f015401981d3039a073c0e880368073015401981d3039a073c0e880a9006f00dc01c897712f205a41b2897c8153030c1eb84db07a600c405482550066074c0e78a7f162a025c08d8caf01e23362061cb1501860f5c26d83d3006202a412a8055087200cc0e981cf14fe0154219812d10e6046c4158caf1a2e022424e823481870f5c26d83d3006202a412a803303a6073c53f825d00aa04ec21c8685012e04b443983db0236059c68b8cd901860a8c0ce412d8066081c07cc31501770d9417d40a980aa021e0e681cf03a2021c01a89ef02ce27d2043c1d3039a073c0434097839a07440cb4087930e059c4c94063844e4754103405580c6015401982cf0dd5018e0938062810331fc08f8c9880ab02040e681d100aa0c5455f817c810302a404084db039a074402a8315028e052c2b88417115a2044453883311464444413881f05ee0bf4000800700660f4c1e683d7078a046c8c080bb012e341c078803d044208ac0ff8d27018619940b381f704f2021a05dc227040a49a40ec829d1a5609e43d2409783a6073c6578a7f1a0d020605481cd03a2015418a8147004a178202ac4db00aa05ac6854055815207340e880550ae2052401285e103a2073402a85710292054c01880a90102103c323864b017622b420a84df01f2046c096809708ea06741158984825b1a140ce40f982a6136c04080a900aa15c405d88ad082a135426588a103a207340a48025000e00c420780330c8e192c1eb83c508de146416386bd0236348c8d98d171a3e06c41f540bb825a191c408811b10ea081c88f8221044e348c0ce8d0707661b4202ac153006202a420786470c96105c18288ad04562044104805501f2064408d80bb033a11ba05dc1d3039a273c05d8a9881f304cc2f04055826602a42f08647081e18e407c8595082e22b44088209053a054c182822b026600c4054803303a607340e7864b0322066c0a2811b033a11bc28c8637146e0154078898b02ce265a0cec0331a560614693419b8442054c01880a9081e136c01986470c962624497846f023634ac0c2c6bd176d054e04080f9081e06141f28152832f009416a8132830b191c31c81cd03a216541008c9882a707340e881530ae2052400f817d98f605ae08d80a882a702a40a9801f1619054e20b88a321da02a4019811b02a601ac006800f18f5054e63d81531a2e1ecc657415389b6086468540a989b600cc16781cd03a234d40548c7f003e2afc0a483150ae2086420b83371a82228c00790ed0f6632ca054c08100660b3c6a683e5039a074405485710296052418a802519ba054c43988ab082a13543158d4882a7136c01982cf1a6a21d4103911f02a502a60e681d102d60c540548007028d05ae01982cf09b634d40998cdd082e22b440880811a9a0f9418288750322054e1138d511aaa34cc35e91ac815300cc16784db1a6a04cc66e8417115a204445388331146444440f81cd03a20c5417b814705f60bf400080a9196603c401e822b044e07fc6a88d33018e199426584d509be2aac6a48d5504c22c2c5374133806607340e8802500e2245c4ca40f9839a2a24031c033059e018a079c22703b9020601982cf010102a601982cf03a6073c53f87bd1a6609e42a840838002468203fc013146d00ce019864b0c72260c32381cd02fa02a2019c0331981018e1e983cd07ae0f140408d4f0236) (q (ReplayFast.packedGroup 6 0x22464528be489d713ac014844d0855221e055815b1a8d21fe25980aa90db10dc28a41cb8b16072a42fc2290bc521762d9832f24560bda109c493042610c2271c46f05ed05a6271816890b3439c9158ae890af1acc8de48478bae06ea10fcad3043e23ac223482780e6074a410c58b005a200e09d85428ffb157c05543878e524ab41e440af815e0e1c05847cb864a47aa3b3c4230f9917f608d8e148b7f194c3b145238a4614bc07245bd8daa137c477437d8ca61e5c3a882f6865b1ca4723425d886e03162de8ba4807700ec06241cb805a220c05b8624824f008c09341c9829a26b417b40898cce158c20287cb234100ee01d8d951562162c6d0403b956236840e4803b19d2209c4018d390ae2468a01dc03b190e022465f8ab11b420f9431641c98076321c12e8d9b011232fc5588da107ca13543168ce880772ac46d0837d1b1e07240e5803a84bb0df46c78ab11b4207240e5825d190e00ee21c803b1042207c44c88a30b7d09765588da1011232fc03683e50ea907162bf8161029902264238ab11b4203140e2853f011233a403e83e5038f12b42fe832c838b2ac46738da0818b2ac46d08827234634e2044c847018a0df46c780891b362ac46d081cb038a176403b85470ae2097435d8dad09be1ff2062c37d1b1e02246cd8ab110ae3682044c1c70396071425284d501121d9c06248479a72209e08d8d0e86fb2ac46d083e506fa32fc00b88471a1e366c08d885f1a72151c8fb8571104e33a21bec07d156236841f281cb038a211c6cd885d0abe343c08d8d3910be151c2b8832d19d2135442c88f6865b12b448c837d0659217e687811b1a722ac42ed8da090bb2ac46d08d0f0236339c69c48579a1e046c56d8d38908f2ac46d08d0f023634e4418c07703a5209e26a8803839607143fec0c522ea10621e3c383155a0f1c0d344fb804a11c2203c4fb080d1f9e3398c2a8f7b1c5c14b43d58d6a38fa15dc2bb07aa0ea410f45738d6a15ca01bc4df006d1eee21b91128f73010c0e6824903ed1ece08d8f568f53046c7a8474f86322bba3a6c3070081182635b884702ab1adc304409380ce06f4049804302aa3142049c067055a0414049473d8cfa1624392c5470a8610c44a286190be2220c05547198cfa1f1c3cc43178cfa164c1938797062e1ba2388d1ab07261c8a101c379040516de7118fb3087e3ee2247c5b70f6d0dce33180130b462fb424782990b5217e430f8373015508063328201230d1c161f08aa88df301b40e946f38556085a375c3bf07960afa281c6770a051b961b2855985f2156417d46e18e521e7492646cb8cf213c40d5469b89b21adc25284828ab30ce412f85590fce0102325c2f31b05191e34088f2873b1fb435c839d0fca1c748af4555894a2c22221c6b50aa9028622182d10a420282320c58d0c5518e6257887e8c6f01e40e9460d895e09fc3a6460b8a8e150c2dd854913f9181e2e186508bcb13544f24541913e15022f0c6b50b1a17841b845e3a40607722f0c4a30bbf15242a385bb21e1170e455889f0b7f105c2dec57123660fba01cc5430b7600e20a0c141031509a626a8998814b01d467385db04d20da405281888b73194c88088e9099643b458792b08b331ad425189128ae7128c2b9459589a6128c4cc458189a649e44eb4575895e09fc903409b9156227c20a809b07d905ae2c6816b06e1065e2c5819682fb05f42a3455584fe217a2a8c43713b2189a2a0c8c10b3d14f6328843f1885147e21b89d91295065e0cb85468a33195417989d28a1f151c12e85448a170f344448a888a0f0be442d80408a0b01d48f582330bd1140e3f68a4488071afc201449186ba31f43ea436d8c3214221a4c66309224494302800106922eec5e541778b5602aa07fc36d02ee03fa27ec861114a23da279c009001628f2274c64f16e10b3616690e686f70dec021835f052d13861778aba89b70b6c7c644ad925a47da24cc5f90a4e02aa0a9c52b02a50d2e2dc834b0f6d03fe28f80fe892f401413f8e9a891341a438a906a88ef148454a44758b0a151a237c21f15a623ac17d844786f20e8402141b183f607e417a82110de606c2222c6b704fe12a438a874a855300640178681043623cc4078ab7074a0aa221ec55b015510a63968c0b2225095e2b1825684df0f2c1df827504de1af4163442589be0a8c37244218a4602aa20fcf2b04563cda20ec2291c25106e2d88c5e880f13a405544038b961262200c11f1e310fee4f3905b0a9e3d421f5c94720c10f6e74384a31d110b6e13f8e7281ff0b6c07f42d78d020b5c4a2861901550f5e005917a81ab18642f8855b03b202ac06a8be8827705240a785b502750f4e1798a86879b2a242c688af02fe151a1e2c5490ae22b821d8c72910fd090e11f824300850dde35c895286e7148422f840884cb187c204852104c90d362b180f6866f3ecc08f906681ef03dc2a14301a2960812173c5230a5a0e7216ac5cb01550b4e1158374859f0474796403380661662166c033083d0b2e0198a5e81ef00cc07b42a98066282a146c03305510996019871884c300cc562425d80660fea12bc03314b909560198376846700cc39e421980662a82109c03314ad080e0198704840300cc27941ff80661b820f7c0330911079e019854083b300cc27e41d38066100a0e8c0331461073e01986ca839b) (ReplayFast.packedGroup 6 0x744278820d025a24ba06cc4f10cf210b404186bb03a21b2c3908a1d0b56036422b81690b9615841fa40d989e219e421683e301060e4c0e886cb0e421a7c403892f0c36416a041c4f10d3e074436580d90106084c10682d51215186e08f811d1e350b5633282d487eb416c1c6c11d1ea10b561f585d5039f1a4c74f41698156132430b849281b313c433c842d143a16ac35d890b01b205a41fa87e509261fcc16a40d989e219e42168a1d0b5603641069177125d03662788679085a242c3ae872703aa28742b886cb0d3e1aec0e78679085a10cc1c680d90bab0474200408d811a0fb21c6d081023e0b9e08e8f2881b3416c1f6889912ba41ec49388e70f3a1dfc34787e30e2603620e7c67909e210b450e85ab0ae210cc0e8869f0d76246c24e84930b7617542e5861b034a02ac296845705ce03643da87e3116e073c1c68eaf1d621ca4363438d93223aa41c68eb293231cb43638a30916f12bc45b84af13223db408d8fcc93231cb44c886c7023e3f2a4c8c11f1f8d1b1e3bf879d124a102c46f88810d8e1a3a45bce4b212e3f1484c8f0d212a3d940c6879d01e226423aec66d12151a4e82d90091f6e27547ab445184561a4a1f9ce5d04fe3b8a096c679085a0fcc33c842d0a4e04b2109c4f10cf21aec0418335042604b62fc84c8810713c42288663025a020c5fa412d8d7613c409640ff81fe1b6a11bc2370472010a212c0f10849144628888b70eb911be003846e948346845788408947b195451e82fa947f19541ae82fb05f20ea451ec51922f90ad62bb88f6854f0a9c15a8041088e286251bce7b023639a251ac34f070209c24d4c33b13510a96152834f00851fee3fd879285af00bc16b40c181822e92477c8ef0c6928c608e8e6c81030b6434a831511f6020417b48f191d220fc888881111e10a7e193829e9453264c505ca25171118fe117843f0c7e2e22504c0790a1d27fe32a88d10f9927f63f1878093e7195c00889308dd3273c456429f8dd20a7c4f949f58a9248a219fc5450cc20be43e1833e93df08a421b88f307dd27a611489cf11e6279e456825c8663254c4d640cd800e000c030805b019a0b8419849e58d6a43542518b008fa30bec3e987d10d72212a4edc3bf07960d4c4d587d10d72108a468cad9070a0d82373c3770dce0d4c56c418980060d9c4a488410bba23440c4423f847e1bca4ecc1b306b20252367cc5501be15c42dd87da839f00b450e858b039e3ab403b811f1cf90e761ce86ce8f2f0c9c3cb49d7838a1b424e9c00f1365273e408886911e11e26015832313891d860ef82fd0d9117de0d285f70ac1087e013821e867f150c17b8761067e1e241cd47518cae194c0b883270ea12726450859e8e630bf4398864a938b194c27149bb8686058a19dc33b06820bda4dbc4af04fe04cc2b3433d867a0d0c17b49b387c649024d7d1c500de01a472d47818f3a1ca43c047518fda459c1de87510f2526b61b082f70632010a4d5c2fb0fa60be41c28339008513de27b80aa9353094402147218d7e09aa27ac4f5015510ee21d872108590e46265829d0721269e2e680aa8b1f19542c787ed13b60dda4d2c5c5015504c625190d507da1524219813093471d7c3b285b3245526863ce8d251161265e15189c488df0c9423741b9887e08ac47381b8932b089c2f144dd8e36137210cc5b10431220e16e82e10ffd0b5e2f8888305ad264e11781dc8ea31d443fd498b93160bda4c7c72915e9054e35e815292db1adc87d493d8d6a442a1cec67707390aee33d82ba8c131364304490b8d7e2bda23fc6b508fd0b5e01782d69077290c4b641c5803e0712379c0270de517ce0088aae88ef17cc23b46e380222ad2308c34f127907b600a81ec8b37004441d45118cc21442022c0210089146e27f890a893316c424c44b18d7a12c21cbc72911620f243ce9213079e1dfc34a851b0bce0e5c2cd841911d21b8c3088b969317007c012854311122a124c4c02b06460532089c72d0d99035e06b83e3001a01740368112930f09fc5f9456d8cf215b2262c52b098a12fc04e91a0930b398408d8e7093071fb4346461b8b5614bc055450181ca140430d497d8a962b82472cb59203d069e1e581a68c773ecc2bb8fb682b7056c2a3461b89da02aa0e0d1230c6905fe30e83a302fe070220fc7d30c361f3a1d0c3a10081107620e88e5083d130631d8643098104c63ae8acd02611e7e359879e92f30c9c457858d0f9225e24bdc6af064a19fc237497985ee151c2a183d90f3219c41974977817608ce119861492c301d41b18a230a0e09d238cc3e1064e22bc33e87190cbd254e184830d008524fe0078a3491b7176c673894906ce47ac3ac91690fa20ea435c88db084524be35f85d70925248e2c4862a923701cc01481ce922f12a423941f38086073412381f286bf0d7c021490d86c615620a9c2b900e209cc0a980e6921700a48c148f3914221a444c90bf11e3081c477d28d03b91ebe21b8c388d4b2134900929a84170b7c1d2820b058111660178681043507fe01581fe869319cc22886630d4a11643d785b3069123ae001834d8cce0d32472c227045e3d2246bc11f1e45107670e841d1c21235611382291c850fae1fd83eb20fd23461c18a4085df14c417791ab0cde1c8a466c02b0646138a463d0f90901212617f83c90452212449148bf917a)))) (q (q (ReplayFast.packedGroup 6 0x2f9426987a2826f1ad44d8404b8aee263a01bc04b1f2606647c88137006e3e6413d81aa806f04dc327872f12ea257c0258f9303323e4421b86550e2a00dc03e83910426137c13c84db1d960d9450c40378e5e25d409b81cb1c3e257c0258f9303323e4421b86571cde291c007862d12623b2c7c582a3006d04de397897512be012c7c981991f2210dc32b81371c3e097c7cc86d50b56227c765894b0c5a39ba12fcf8d00963e4c09b8e1f00f2097c3178e6e84bf012c7c981991f22198413d8f950e5e25d44af851f0aee1d447ce41378e5e25d40258f9303323e44330895f026e3e5412f84af0a3e1934489857709961acc7ce8f99073a3e3212fc95f00963e4c0cc8f910e5e25d421b86570caa194c7378a47013621cc36a8f99096a3e34258871105061c2c12f870909961f2426b864c85070a7415982831f15012e39789750096257a09bc72f12ea257c2038f93009704dc7c8804b0b32072c70f440783323e4413dc5d70e5e25d44af81ef8a8e0f142a2404b8e5e25d44af86570d6a128c0278ecb0c5a39bc4a588991136229487184850b76012c2a385711749012e4af872f12ea16640258f9903573e543968f9d0cc21d4209bc1ef00963e6409b8f950e5a3e7439789750396387c01184790b1e0d947c641378e5e25d40f781cb1c3e008c0be86fb0b0604dc0cec5c70ac104de01180ab080e115c8c1404f886e15ca025c04b0e5e25d44af84a3009e26647c8404f80961cbc4ba871512be128c35a81ef009e3b2c4cb848308963e2c45e829d0eb6116447388451f3a0884376876b0d21013e397897503de072c70f804b12be24fc7378f1501ba15340cb8f9480971cbc4ba87150dbe257c25186b508f2198433386570ca6132c26c84cf09a63b2c7c8802903de10ec21681cb0866387c49f8e6f0986084c1f684db04f6226440d88e7009e012c3478a21026e27720ccc72f12ea07bc0e58e1f0046194c0cc84cb03563e320ccca3b0ca619540cc8ecb01063e64232829d05463e2c0ce8f8c88cb257c397897503de072c70f802313a639bc25780831f321c5432789ed120e23f436d897709b50e46257871504260fb413c84db113201e442289f104e507be397897512be195432985b91d96119403e895d1f26020c5238f990e8e213c38a8e1f11be110422883fd1f16088401781ef0722086a4aec5b91d96257c4ae8f9909b2118a4aec95f09461ad439789750ca2118c44f84cb1272387c01191a88b73257c329865503323e4c25186b5005216e47cc91f50a3516e625186530daa2c5c23144659cde257c257872f12ea195432984651f321b54239889f118209e426d873f0d36387c7c9802300f206ac1c8827288cb020c7c986b51cde257c25785b880733e5c3318f8f12463e4c35a84a3007110862328420923f25e42a3475b8396387c2d9c02112f50fa62b88c548397072c1eccba11f29072e0e5858d03961a142a3854302e20c9c19783d885b319dc3f683e90b6614aa0e5c23f1f3a1cb47ca864f05b23e443b78f8f0882247c018875b1f3219e40e5475b847e3e743968f9505b23e443b78f8f0c9e110448f8549035e22644738715187211441108f8b0646191a1ebc61506ca02ec4bb86c10eb21d6c1eb8d82923f151410685bb22163e4a3b7c58b18a90b663968f950ed208fc21f82d9114643b43b78f8f11d625dc7c6476f835e0fb42a4820d09463e4a16cc43f081e00c43968f950ed208fc3428b890ae21dec3b6854318aa0b6442e83bb1f160c8c5d64617915a204445188df045621d43b78694847f3e743948f9a819b009c238823f0486004c498804314ca0d0c06645b586ca22ba2d0c207086e168202ec5b50b6201720bbc61702ed246e2be81d88ffb452c1034791864a19fc01584e28c671ea47d84603823a3c622e2cf5703763d4a2b6d009037640122b4c11b1ea914ae3c8898d0f3113de8a4874c85270b7416083bf05251136016858b085606ec226861d0ffa150a27ac27901850e2e1c58602815f005c05744e580da02ba249c6bb0926139427a429b87020c4c1e8829a89cf139c27b443d8c6218cc2b4436d8b8a315a0a2c145029d04662b6836d037502762fc843c80930bac295809d009204620e7c55b039d242e0098af888db149c23648ed803e0182461c27f1ccd22fe2d487fc85cb0b9456a48b7802e26ca459c015136521fe54f80428ebb157c25e46438c7a190c3ae480780d6247a3f2d28f08a11d762b4875c8fb31b044fc8d990f991d7622691a1080a00043ae47b5868a2eea3aec521180512de6bd8d9918b9108623080aa881312dc2af892f084210222c4c0830b111c9e14a89c3141d12de25b887e8b1316246cc42e1a3ee01bc28680e505c24962390c36505f60be48be831513f91b2e3a480bb0d8f0e1432543ad8e920d941e58385146a23b420f832b0759177e1b8858d0bbd173e45f88c88b97230c4e440398b1200e407645ab8daa137c93c42d78d02150c16b854684ab01dc2ec825489e31ecc7db4213895e084a16ac6bb07c630aa109c7d907d90746459873e839f173c4d2416982363d92096cf6502363f1206cce27011b046c70d4083805a13c434f867903a210b4365808301b204b404684011ead02361f186bb22ba10cc34f81690a9a402474f8fb7095e09fc0c6808c82d31aec1f1915d0e421a7c08e81ce825b) (q (ReplayFast.packedGroup 6 0x164c14f8718848b0774430886522222294473892711ea0e5a10cc577087e2e24224916c8427006416641c989be0a8c18041ad8f620c4a0cac57712f905ae00882cc81e7047478f40ef844e20f447490bf22220306103928d01e5024633f83e5065205ac2a387990f8a197a026c665102900be0608fdb123e3f8c048804d005e3e9404ec74f06461b240be82fa805f01347ed809100220b347f0809d1fba1e7406085430a9200bc335839d00660bf418583070792247449090bf11ce20ac0778221048e081c0218315074e22d2077c04d012200447ed866b0066030404e8fdd0a86151c2f8914101de10cc230842104321a3c30c861d0e260f4c27b870c81df01343358091228209e47ed83e5003e08d4612849d245a03bc0458e78805f3f6c060804d012202747ee8011059a150c2a385f10a9200bc7e78fc3042615bc20d85a10442094204ec04d1fb60244060824f010e0044166854307ca007c0ca817b08ce48b407d912f013906562a3827b04a102467ed80c1123e03047ed85470a8601347f180911fba056c7f081951f4a1d3c4cd8988832b00bc7e78e25087e0724381415b8cd20c3c87382f90f86268a048c0eb1fc63e940ad866f039202447f087291fbe1acc41f88111f6a082488f829d1daa01c48b2415b9fb601340178fcf1c4a3f8c3328f1f1f4a02447f0872907ca197c358810f1f8600641cc81c9018200cc18387b7107e2044103822115da117c0ad410f912e2132048c04d061e18547da404d9fb6030448f80911fc63e4c060804d021e38944c483230d92057c0ca410f809a3f847ed80c10a86152478f82ff01d63f742b28992809b3f6c06085430aba043c19180211fb6030462a8fc30a8615240178fcf048a0bdc17d84e31fba0bf4184867b086e01347ef83ef0442226410b88a5088e232c3798ed4821f03044c489bb0d9102467c98fe31f4a03047ed85430a92043c7f08091080e3f72048cf931f4a043c7f0836b06de3f0c009817b08ce3c7c17f80910442094c2f1831503590246087836b1fb60f9400f912b11da017c1a580910d5a045440d8fb486df3e947f1810f0a9909ee20d86d084a3007c1f28061236e1b42109c0c11fb60c544eb410f9fb603042a18549005e3f3c62a8fc3021e27bc7ee410f86d609ec087822104a609442f182fd05ee0be41cf83610085043e1b5836f021e000c109410f803e3f6c1f2912b1fb603042a1855d00be056c087853102121ab403d87530c290dbe7ed80c10a861574234815a84f73f6c06085430aba151c2f8831505ee0bec3a983d3074622144a980ab04a211a413d436b9c4a089c0e4820710e621ac44f9111018200bc7e78fdb0a8615243518fc30ac63f8494d8f1e839303047ed8315131607242a1433b8c7e283451440c181820c8c1c842d1a2da24dc0ee417d847600841b783a1042d04d609a83a106d503ae33a88cc818303ac0be8fdd1f4a15c47ed82d11fb600bc7e7833b1f260fdc1668fe1018222c47e189250cd6238407b80330a920bf41e443f7802200647128fc308820fda19dcfdb005e3f3c1148a150c6a0c147e18871087e102c71288b100260d347f040eb9fb60b440be8fdd1fb63e9418a833b21ce3f840178fcf0ae20bdc20b8fc30cd6006407b80eb0a920bf489a83c9070e247435889270efe1f8c6ec433b9fb60b442b8817d1fba0c547ed8fa5005e3f3c17b84171f863e4c11484651fc244d41f2879d0c7e3894009912b003e0c4c19d834314d2016c065888888cb3f6c17b82fd005e3f3c333856301ee004c0ee8a0b1c49105e17e8ba51146444487691211f26439c7f0886d1e3d05f67d284651f86198c0be8fdb082e19643378671096a006401980f70abe03ac6b987d91f6912d67da86cb0c29105e7ed858d1fb6198c0178fcf02fa12d42948f93003200cc5d586b11fc215c47f187b5082d14a63318f1f1fc20bfc4ca85e31c4a08845f6817b08ce1aa45768529050222fc17b85850f6911967d285b90ae200bc7e784b50be619bc2328fde8be712d4332817d1fc215c40178fcf0be60a0478f81e91132213428a8e2508662bca0f4c8a503d1105e3949295107a22ac0f4d0bf082e07a410345f382fa3f847ed82f71e3e154c0178fcf0b1a19942b887b5245210cc21c86ab049e38922dccfdb05a23e4c7d2817d0a9b3f8439489051e3d135e5a78a2501e512d618a839082fb05f433785711fbe00bc7e78391062a11960c88ed51f6a11660388976872302ec7da42d18b1a3f8a12fc7c70f2505f67ed866107ca46247da402f9fb600bc22c82d6805f00bc7e1825f1fba3f6c7d2858b0722194c33c867d1fc63c7c0be8fe105a23e4c1cec0191fbe150c019854905fa1acc1c342d1a36621220becfdb005e1dbc7e1402f84be3f6c1f3839d08ca1a04017845905a205f42f986250b62150a232c39d04be3f747ed8fa508b20a0c33c867d1fc611947f083e707ca150c2a482d31c4a008c008800d0da21bbc37885b100ba10ac067850888cb0a0c33e865308c912c6515887488cb150c2a3830f10ba0be43e1875e88b3162c7ed444b8e661a5221dc91b08590e767ed8f9304be3f741c886810cfa3e947f1858b0a8615241ce8fe1080f212478f439d8a860f5c7da43919fb60a0e2c5802d0e4909ee38f86ac84bf02dc7ed421392ee3ed20e5c32321cd06ae33087048333) (ReplayFast.packedGroup 6 0x14401780810e5a0f7c09b86b51f72021441e883f0452229443482650ace3ecc73982b5030104de05d8365062a08cc17c806b05fa04dc2218e7c810b021439686b51f7a3ee441e822911ce249c370843304ca008c21689a109960c5488082f7093a0bf449d8549070d0216396853307be199c1358c3d23121ac441e88a504ca021429c42658e5a1472042c013004624d4229826508590206194803700a200bc20b839707be02040428fe51fd21ad425a8fb6810b02143948fef1f7a10be21780ba810b234400983df09ee1b041b2881b0fa60f242dd85290d6a021425a84a91cf913de35a8fbd1f7220fc114886925363c62040c0811fca3fa47138fd104521ad421f86e0810313dc3948fef1fae38b4114843f0c2e02043b68b8889ef13dc32a88d10a3a0d944bb87d300e216ec29486b50e4203bc71445299fae44c476e451d8d6a147227bd1890d6a3ef4394851c872f014401783df0652105c27b8655072e0a0c7f28fe90d6a1c8227bd189072d105e194805104d6199c27b85630a8a150c3e08a0686530144194866307be105a194c051006e00bc19485330e5a14a433183df1756462465286b10a6114e631d8fb317ca3eea298c83d0c763ecc4488fba8a531cb41b9866307be2eac8c486b10a3b03bc71143298cc60ca427b45198442058227bc3df09af46247db43298cc600bc4b980b706521ca47de802f0cc60f7c8b18973080f158c7d98fbb06df15142a185bb0ae225b2194c66312e61ad441f886906523c647de929b238e089c26d8e23002e1d740bd83990976221a194c66312e60f7c35a856317da388c1b78315080d00de028802f1f3a0ca401b8f96896b1b0439040378d6a0f7c7c686c1006e1c847cd43298cc60f7c194447f823a3c721e4c06b0ea90c3613c82708383129431341818c5a3b3a032c9e1033101460328f8f030201447d88fa11f8e08a418a863510d644442b3823300d639d2032c18100a201947ce8faf1fe210bc7df406587920604028802f00ca0704032830d08fd10be18a836505f20f4e17e885e83831cb418a802f1f723e7c09bc6b5038101967cb813707c23e3401b8f9b0a960d9411982f900d60bf4737892b094a01921e4c18100a20c541e48f9d1f5e3fac7f88229040e21cc455889f04ba0a0c7ec4269894a09a21e4c02f00a206041e9842f079211fe336833088cb129469b43c987a60c547cf83c908931ca47de44478e5221e221dc22911e110be017842f061b0cc4360836505f20bf419c87570c96146418689f907520a3402185bb04e20ba413c870b03be132c43388c108fd10be0178f9f072e11821e4c6b5107a42fc31a8fb883d325cc7c6418180a20c54017818103d23f343968fb10d6a1b0441e892707920d9411982f922fa01ac3f18e750f0a12a429c910c8793198419841e985ce00bc0f4872d0a3a044c2a58f26873b001c4f141e9862a198419886610d6a1cb42998f9f107a194485f8927073a3ecc31d81e8873b0f841c983c9073907a68fe81e88303014401781811f3a3f347f583e5085e3efc7fa84a30d6a0d94119861511a227e403582fd0b763a0c4b790f10e6a1832217c661082f46247df418180a20c5401781811f423f141f286b51f621b046158fcb0e5220f485f8209053a0d94119861504e201ac14d423fa3123e7a0c0c051030200bc11f8417085e3fa439489051e4110be0178051030208fc20b8449005e23441b282330c2a27e403582fd0b76128c2e5808510d2293c74044178cc2105c7db83318662462220bc661195a25cc1cfcfb31f760e4625188c90b9e22ec2b890ed216e150a198c00b046508fe7ca83e5066208fc2bc43318cc20ca68c48f8c83030c540178331030202dc7d3418186521ca40c080b71fd106061f0866123123edc1f0866123120e4c0c0819d0722172c408839d94223eea1c8c029087610ba194c6b5107e23a4328832910d243b4460836507220be42cf8a491c4d0cc605b8f9480a30e7c1988051082d0e3e56b8fa680a300bc1c78051088e04de3968f8f1f2e3e442bb813680a30e3c5d0839d01760bdc17d835d00a200bc35a82fd12a612d42bb84d70cc21cb40178429107a20fc4788433114a21a411086a9056a2f9420c81df05c61c6c265846509b512d60898f1c88cb38ac86986d8871f0e74017838f07a602ec230cfb91f66128c11488f30c4d0f4e1e98f94871f0e74017838f07ca02ec7db438f81760e3c7db84499f7a0e9e35a854125290e3e05d8fb7074e0bec451838f21da34b2203cc2b0d6220f445283a7872602ec7d98fb71f760bec5f2838f19790cc61988407073e105c01783a7088f02ec17b82fd0e5a3ee489091110d6a23a201bc0372311105e05d8f9e880f02ec1cb43d39f1a25cc01b866c872f0a0c7db4331805e0cc41cb83d31f9a3fd41fbc54b0e5614721e9c39d06620e5c1d380518e5a01421e4c02913c5014617b80bb05fa3ef42a58050874f02ec7c6439f81763efa1cec0bb1f610e5e05d83288723128c01189de86630f840178c2b0d820cc47df86c11f621b0439686cd1e310dbe113887886d70bf44ca433187c230ac3608329816e3eda180c1470c46053214fc43f08510286050823484f7463c19840f38cfe2742017c0f3005d058600988ed02c22902129c227107e21e443483152516264a0d6c6290ce2097c3d681ac84a3))) (q (ReplayFast.packedGroup 6 0x3eac7d1802f1f4e06462bb872d0fd5060601b867101ba060401786750cde19cc0c884528467010413b41918ce619bc338802f097a10b47f98feb0d6e02ec18a823300e23b7c88f8191217e14ec41e442d885a19c43378673097a00bc337844b1fce15dc1b286710cb2194c05d82f9062a08cc6c182fd00e2265476d8e2b09aa119c5f687fd0eb21462225c44b0e521cb47f483650cde19c432c80bb05f20c546c182fd0eb226545f68e2688971adc1b28651107a22ac85f8be50aee0bec18a8233223e01c476b442d8ce219bc33984bd005e10b47f98feb1f9a1adc26980bb062a08cc038806b1dbe3a0c0c8853b045910b6337844b0ce219bc33984bd06ca00bc35b842d0e5a3f141b2865901760be41198d8305fa01ac3eb860d1cf510b635b8651107a22ac85f8be50aee0bec7e2842d062a447c76b44bd805e3f647e88fd50e5a1adc41e90bf01760c54119911f00e23b4a229cf8b1f3a3e547c88f990aee2f94456881107390fde26983f686130c241cbc31b05ed019615180650c11037601b81810cde19c432c8397093e19cc3388fd9005e19bc7f98fcd09a625dc25a806b06de3a0c2a480dc872f00dc0c0866f0ce2196424f802f006e19c4337867303020e5c2298659097a193c26b8fc906ca25dc05d861500d6360c17e84071cfd135e39484d30cb20d944bb80bb0c2a01ac6c1836f0a921d647e580dd1d0112f601780370ce219bc0c083970ce6114c25a8fc90d6a12f2186c4d5108613f414e830d03bd12f6337897700d6119473f44b58d6e06b2229c65908a63f0424fc9770c2a23ac36544539faa1adc32c836512ee02ec30a806b1b060bf473b84078fae18321cbc66f0cea3e2c3398f911f320e5c439839d92ee02ec0388315223e3b2a1cbc4d30d6e22ac46090bc830300dc338839d030200bc01b866f0ce60e741cb820f1f763edc31d872d17e10e5e1cb8036873b0e7401b8407005d110e2b1836e880f19cc7d9866f041e19cc33884071f760f4c0d6439d806e0e7401786711f7e19bc10783971f76110c32888ab23de3eda225cb7d1fcd11263968c0b23dd110e3968fb6885b134c32d80ef0ca208b445591ef1c4e18b473d41998ef61de40cc44178e5206b21fbc0dd0a920dba1e9c4491f7d0e7e21c80ca873b00bc01b866f072e3eec1c88fb0872f19cc7d943958f6e355c1a282f686d701ac73e433d8a9e0e1a192ca0b1685090601382ab048109ae2b884e884cf0c9405d40918b1a024212fc22f10ce23e4225899284a70c5427142058d6a33da0f0c6c111a2185432580ba806f233401b41ad89a6194487e88ab2175032e20a89b9114e15248718bd90a8900de01b8205071d00e61ef866722dd00de0d68039006e094c0f083df002605c445782672256007c1a98313067a0d04534805b01960eba0f0c03904a600dc0d6866707be46247dc8f8d0452199c1ef91890cbe004c0b888af064e0bf43e3825f15161e6c3a985912342108421984bd0d2a0b6c47d886903c1094e01b826b035a00e4017829117422dac1b5822904a638b439586b50729094e21786b504a61cac7de436b8cce0f7c8c48c3d1f7608a41b5439590f20c5405d8e2286fb095c475890a84d706b413542d985b2150a1b5cfb30b6e0ca21a4c31506d50ca6269849f18710c5e1b2819a85db01c487241ad806e00e40b888af064e0de40d6418f864e164c1ca86990e3104c6114818e807300dc01c85b51f6100e601b8039174200bc09885b50d6a3ee411488f10a6e23cc86a429184a2164c193837d0e31083e35b8fba826300dc01c802f05da16d414887ad02621fb410741319f761eb47d98131114a2f942b8879685db0f8401b802f05da1b041b280bb18560be48be82330f1a1fbc3f6800700e2251492b42ed85220f841c982ed062d0a461fb8fbc807300e4135c205047e3e52133c171064e1fec545423f9f6e10bc7f24205806e07a62c6891e831f10dc26986e9082903d6269899880a301c40358ecb04d239ba01cc037005e03d401c8fc500a23f447db86c101760d9418a823305f201c48be8ed70fc61fb426a818f1fcd01460288fb7005e02ec1b283150466001c1ce80710b1e21cc76b911f1fcd01461f084d6807303d401b802f007202dc028865503d2099c468897706ca081403887d30fc61fb476885bb047e3f22133c5e1005d07a60178fb1073e1b9c7d98fbd0b761ad40f48e230946172c878893d221e182c43489cf0e7210cc2b881df0442240426d8a391d9d08fe151860883d3089c21c80ef139e170c45088670d461ce40ee412f90261512028c3e512e6458c02840398d0a07a432a80391f1a04bc7cc87ed040b23448e1412f9f22134c30a897701760d940388315147a3b2c3f1818e81eb00dc01787ad0cc208fc7e28f951f6e4624360800b01ea09e4139829d052204c485f82050412088418a812f0d561e4c29687ed0e4504c635a889911fe04c207ac4a30d6a14442a489e524121f5c17e80f484cb0cc405d423f805e0f94330897322c602dc028c39f1f6100de01b838f006e0994028802f1f5e3ea47c586b505063e8c11f8e2100260d347d684b51f3d08fe1ef822f087e1b847d68667047d099601b838f00a2198c01b89731f3d06061738fea826f08ac43c40818c0a099c1a48cb4806f00dc19480811fe210bc7df4085862a0f4a040c329006e) (q (ReplayFast.packedGroup 6 0x10e404d80c190ce21cc06040638dca018a274c5d701bd018e28c806307f7046c731406387f6047c08d80630a423d5c212c6670bae28fc4ff862b041a108c2d483fe80c7109c21283fb023e046c5018521081e07f4341853100c6175c06f84e880c7235483d90811c8203c421f830500c614a401e453183fa1a0c00985311ead14e611485668a630d3427443fb87f61ea228ec4b30bf214c2212c4250a31122e35f85d701be1472212c48b023e0fec21386bf02363d443318bb7084a14de0e9862b041a156c0018587081110967208227084914c62eb80df0c5614b445f448b87f6109c0fe86bf02363d445db82c3052a122c2988f5b09be0a8c589453184fe398a245c17b00260f8c245912a8a5b188442943fb8dca0fea294c8230eea284a1fdc427023e046c1fd8f57093318ac10685710a921912212ce9f084a41f21fdc5fd0dca0fec08f84988a43142c3d94499884e05943d9862b041a15c42a48ae113690fee08f849907c61afc40b850b02ca0fec83f44998932146608d8eb88933047c21386bf07c6059408d8519140630ac7ae852107f6175c4ff8a3f11a218ac0e9820d0fe6276c2d48003000e15244d48395022a10cc24c89b9099624ba290c3fb0bae27fc51f84228a33046c08f842703fa1afc0b2866f05860a5428c8f5d07f6175c28ec8d109221d9a1fdc3e707f514667ab8f5b1cc608340ce855d09be0a8c13f8887095e2c4c2908b10822b017c08a86ac884f047c21344ef8e56423226bc6bf07c6135a24dc43322d9109e28e851883cf175c29486bf0936250c21384ef03cd14a62be88928a3b175c35f8a0902361712274c4e90bae151c2a285a90d7e143c001865308121fcc42944e98bae151435f81e50bf624bc37f87cc87f73a7c1fd869281db083431585d70d7e03b42c184e88a331b943d945118a1641ba27ec01f13a513de08d8f7089d312dc2fd87d30b121f3226bc8770cbd12f608d8f5287ff0ffc2af849287b3046c7b94305845210fc514928d06090b9e03882b90f4908fe26989ea845b127446440dd80a2037401b822d05ce0f6411f446788ce3fcc33d8fae87b3047426b86771e4908fe7ca823f07b10b9e116805101ba00dc25e82e7023a135c33f8f1689af1cb479442e7845a00bc01b80dd00a20b9c25e86df081e07f434186030cb20d9405d878b0faa16ec29d896c897b3e5411f8fa706d63eda173c22d006e12f439682e70cfa11fa25ec051006e12f40288f9501ba3f94114802f088a3edc21d8e7a897b3e9c3408fd0890709e424e847287b33e9c33d8fe686770cec7d586811fa908b6116805107b20d94446838e88c33ea433d8fec87b308b401b802f07b21adc23043d9806e08b41ec846088cf19fc33b8faa88c33e7c33d8fba87b300dc11683d90cfe3e7a1ecc02f00a20f6441e88a51f663edc8f78fbe88a70e8453043d9845a00dc3408051071d08b602880dd075a08b421786031f6d0eb602883d884d317fc05d422d96d63f92065c4370195083e364878714c1014606e8037005e083c028822d073a09a41d6867b061a3e821d6c02f006e03741078051045a0e74134865906ca25dc05d861506720eb433f878b1f421f3c475838506250eb605d861512ee000c1b286591b060eb434081e1069a1d647e4836f1f810eb624f8fa084d30eb433d833b06ca25dc195806b1d9a09a473843ad875a19fc33e8fa31f5610dc35b84d30aaa39c421dc06b12ed0eb61d686830cb20d9405d8615042a0bf4138827903be101e43485ca875b1a047d586b70cb20d944bb80bb0c2a01ac6c182fd080e39c21cec22d005e00dc06e820f0c2a0bf405d831510be0142116c0dd041e08b47d4836b86ca2232116c0dd005e00dc107839d045a3f1c0f481fd0d060c3632c89770c2a23ac1d6422d873a3f4c32d83e7061a3ea433f867b1fe23fb426b84d30d6e194411688ab1cfa2144035923d1c510c361ce805108760c3433b8fed1fa625dc1fb836a861b07f41868fd288770e747e9843b0cee12d47f6443b873a3f4c0fe8051061b1964341836512ee02ec30a832b00d60c5417e8ed91cfa1354252830d0ae2150c2a385490b7620e41f8439d80a2196433e8679073a127c7e3439d9fda1adc1b28977017618546c1806b05fa1f5c3068e7c80a33e5c32c836512ee02ec30a8071073a3e440288f8f11d61d241df83cb146a0e1410a87cf0e020b1a1cec97700d639bc0388ecb0006185405d86590cfa1a0433c8f9d1f163e6435b839d09b221cc43588c111c2120c34d8731093a3e3c66d8f9a867719ec33c8fa2848b00b40dd858b0b76150c87e854909962814865420f83d210ec7c680dd006e00bc2298fb90676194c69e8d391f7e3ec47de83d31e320bfc1228f9f0cf6083c4748387222215244c980f70026388a122c2ff045221248da824486773ee43298fb10ac60d3462a80130ae20cec71144539f1a10ec06e8037005e3ee42298f9f0cf616547dd4453881e118221dc037087619f47d9443b9f6600dc3408f9f005e00dc33c8f8d01ba10ec22983d31f723eec1148fb1069a005c2228e7288a700bc01b80dd1f1a19e422986791f723eec1148715094611144cb8e73127e3b3a229ce231f723eec225c4410b3a24e221dc679041e10ec7dc442d8946491a13bc55b110d0606265842a81bb00dc33a86710cde19cc06e81811f5e) (ReplayFast.packedGroup 6 0x38240a48ebb002601ec0c2834d03c105267648149074e3b1a0a4c3e507260e447624133800203e428c83d702363af205fc00100c6046c75f40bd8872170a030c6c112ee18541b280bb0c9601ac029c38b027900f630a81790175000603080f902ca07f409980010236107401e84d5017a02fc21f8052817f26d444489770176001c18a87fd0ae2200a05ece1d085e385201ec11b02ca00f405f80bc81e319e414140bf82ca055205ec42f1ea500f60aa8f728003018c07c8061026605b40fe825902ca046c70c841d1ef222240b3843f060a22ac4118415007e00f42b88151017a02fc078814b029229d414d8e67000e00043758883133d05b60b2811b1ede05564448820826704cc03080f907ca05b408d81550d720e4c5db81c9044e08147b58f510d6a07a413487291ed9081611384d50dd221420e4ce1703331ad40b9c60b094615c45b8415581f204cc0b6811b02e6089c0cc81551eb63da40bdc1e902f5055693481c910e615c446085470b7605520ccc4390ae505ce030813302da046c0b98e1482db0184031811b1c32089c0b686b90cde2eac7b18f55136e0a6a0b6c06301f204cc08d81e9081e3d547bd84df02d904ce07c80b70266198c6568199023607a47ba419981f21da408d8f5302f71b0424f4133897a018c07c834902360812032c1330a2d018603280bb062a03e430a82fd12ee01ac00183650d820d8442f806109aa046c05a817b1cd607a47c481991ece0d347c387292261066625288c7090215c445d854321da34720bdc0f906c20194030817381f213541b2897700d61b0405a80bb062a185420783e500c607a40b683930e9205cc14e8a3482db25dc03583650c2a059444486c105921b2c2fb813d826628cc0b68a8e80c302ec18a861505fa217c031806102363de2030c61512ee000c360806300c206641a68bb70c521b2a030c0bb062a185417e80630bc6088408d829b0c2a0bf44bb806b000e000c46184af0aea48242198549027a0182032c36101f2018c032817b023615a4009834d1eb23d740b388ab11ee07a42b88f5f0a8e1ca42dd913082f7059403dc17b03ca004c1cc83e510f6221c25d807a80cb0d8403283d902363d447ac843700a7014c0b3406580ca1ea20ccc11b1ec5019607c81e906c20f6408d83e51ebe01941c983a71eb9019626a8f5f1eb60a8c35b81ad00ca06643bb884287b3018c2b44361884a0d8407c83d78c2a1b040f481970b162c942a183d70d950d8621283610c2a02ec17e831510be0f62212c4bd0236018c07c856902ca22240cb81bb22862c942dd83151eb6100e88f83afa2e605521b0c0f906c2198c65683af0d8218a424f43af86e612f21b0c11b06c10dde51e82f886c303e405b836100c603e41a482059ec225dc0358e65094a1ad413f820486c303e405b8f528693046c05b8f6e853710ec73342518fda1ae41bb81698f9e17d43f040f9823e05a407c811f023616d47ab41a78d6a20fa07cc11f01f2046c7ab836501760be418a82fd10be3dfa0b3c22910ce21cc47740f981f2018c08f810109aa103c3d986c112ee0d9405d800b00d60be418a80b502ce0e4c0b9829d053609c20b9c20910e623048a74167816a046c0b282c91b060e2c099847b1f0104ce0b9816714a903e608f80f908761eca08bc7292101040608d8f7681f3018c08f80f91e1e397c13f86b50952081478240f9823e04cc03180f9034e0404756842f1d3d04061ef816504fe045c25486b50202081403d8e41004644e2102c6c106ca0be417e81df10ce02d492d4117a146045c50f41a787be198c1b9867323123a7c83884a90202390207cceab04fe069c84f8a1f01f2419a0d3c06321360f7c3318ca52142136401a9067117a02ec85f8315223d05a608d8ec0826704cc08f816883270a34138413380da047c08d81331cd1062639482048267046c08f8ec100c6047c08d81331eed05e618a82fd0bc504ce252811b023e1ad413f81011c3604cc7c181791efe094434587291f0905e6339818f05323e14265872908c504ce1f08f570d8202ec3f38315143e3dfa08bc0f920e102d60b285bb02f205d40b787d50fa60ebc1c58a2e80db047c27b4063816a01b40318a3b03a502d603680630c6e02be08d8f2c80db018c057806d01a63e52031c0b50df2018c05780d3032502d606980b4820309fc0998986816b040403180af0326175c2a3854503a602d42bf858d0b0e000c21284088203034c0808063015e1afc08b81930bae074c31b85470a8a126400180070ae215240c4849113de3ee491484db086612bc1f8920911360bf44148361011626a444a41938dca3eda080c0d300c602bc08086e5108e3eda053d1f7014e12b20c4c6e51c45026e012809a82a725241a491ea815f1b9406980af0c05034e03b80d2822f1b9473941018dca3eca069c5dd07c606248f58367001a04fc0c540b58dca3ec2057c53300d9026e27c815300a902363a883bc80db2734031c06300da074c031808d023e109c35f81650236026c0578f6481370f8c316806d0236026c70d408d8dca018c37c8427023e023403686bf02ca416c00b84b9094e064c27e8101080602d4272408d811a01b404d408d89fa1be404640af80da12e4253810108e2034c05740b5816a069c08b40638dca018a290c5391eb1018e0318827023e1eca04dc6bf044e))))) (q (q (q (ReplayFast.packedGroup 6 0x14cc20780b50ada450c2dd8315080502d636080bb06ca25dc18a806b01690b8600083d720190ade10482b6852b0c6418e82950d8e010a15bc2b70b1605548d18fa102363d0215bc58b0c150ad635e822281ab03542ad844d028905562c5812723460552152c015059903b604180ec8543156c20441198b1604620d8c74f03610a6e2ad83fe838318c40e040818ce6020214cc2af05490a568c789ac850727cc1db418f8ce6063a137c67f08dd00060ea8000836327140d8426186260e041374223a3e225841d28a2284131a0446641c18bea09842a241798b9215820b3c5050309033e22c8e84816b447c05a83ae80bb0174067842a8263000480480630261052e4a982f682631414071c9cd01b903160388a0e81271adc56e40859d3218b471d403b838e339a011c89f01890006049803b010a27a403180bf0002037422c802301c613ec1fd40e388b21ea2011c08500c602fc0f4800101ba1164011811b02f2059c455814b11823d447af80e31eba1ca435a870f0a41038e06f86b50b7620d2042c0bf0002116401189b48077024c0718131041208a40008459010a018c01d8da520fa070474f84fb0182416c06e89ef086e059c455889f02362e9423e84150c4e165c26884cd0942234c2bd88e30dc2155a0e0c00108b202140b3889f0382416c105822284130004042802300c642ac1418ead01820822141c08500460004031807d031208267bf815382360372098c1530262000422c808500c6416c105820882a7000422c8085004641ea071c08500c60a5400040938126038c0a98063017e037400082830cf2116413bc11b1eb5054e0008459017e018c25e80dc81c7000422c8093010a018c83e829b0a3613fc1f080290542037403781bd0182148c071409380c6024c06e80bf0002018c04980dd010a0a6c1f0800100de021422c894906ce06f448c8153030617341e38e4084d306ec2e3858b09d609da049c29904d2000408d8459056a024c73184fb08963d4215ac22908890a86000808508b21eca14dc45920cd0a66011800108b2046c7ac4269810a018c000826901ba02fc14ac45920e109f683881e920f109a608d8178844b1adc8348a2721050546750862d1c850216112806302a2047c06e8949010a47aa0a8c02302a1089622c800083bf01bc0eb409383be3852011c0230a0a008c05f8092841713ec0c440e3837a0b82049c0e30126008c0a98e4081c7024c011815301a3047470a40938002008c8f589490672007403781bd063e0624049887d0206034410580e283bf3d4c49f8e6281a3040c1b3806f147211ac23481bd123213cc06891e083130d9c4a4806f037a233c1c191e0818347ac4a48339063e024a011c00108b2008c060818900c603742b48663195a046c7ad81e90d6e0dbc7af8563082e3d72060c00108b2030403187a901b90306000845900c60374112822303be000408d80c11c2a089c4e785ca8183046c1f280c1035a3d6c1c986b51eba15040f492951ebd06b635b83f7035903063168e62817b02f411380c0844b018c2b480dc8447000422c81898312018c104c7b301b908163e68d990fa5077e00084590047018c06e81890236008a0ebc3df226507263598e5083571c6c281418980c6061608f80dc82f311647aa40a586d201d41f285db014a468a07cc701056d008e7a980b71ead00060118063000203748f5831512920bf405f850510be41ec031800101ba14144a482fd23d60c5442f8150814b029407c4151823a3d62099c6b90fda272c128411389460ec203dc3df10f5008e03d80630002037428280bf0266008c35c8bb70e8a3c14031800101ba141477f8f0b02263ae2011c0630002037428281330f0602fc01183670a0a3c147848449115e3c2a011c13303fa018c00080dd0a0a0b0c8f58f011e120f840a98e0d0532168c01183730c3e212c43e8eff0a12131c1f98295094614940eb8b328267018c00080dd23d60c544a482fd017e0d9c282868502a2135455981330dbe1ae45db81791b4a416c35a84a308c615cc2f19117086a089411188bd117642fc88890ed11fa08240ef90d5054209f48d3888f12821b5c39a85e70fb905e645786b50282052615a872d181504ce8f5831512920bf4282814906ce14148f58315115e04ca0a8c063000203744a480bf06ce14140a881790d722edc337906720b606ac83f917d0fda4204016818882f300040a886b900c6000406e8367129214140bc917d0fea1fcc3f6894923d60ce435c8bb706ce141418983cb135617340c2802d0bd60cd40554185a0de3d4c83690570e5a24120bcc1ab02db04747a9415180c603741b388af00c6037428291eb062a252417e80bf02a205260a4907c82a347ac18a85050265052626c82a3223e21cc435886f1182444445c84ab03bd04ce099872d028304747af4133834e204408e911f1eb501ee031800101ba02fc03d40f98282003205fd1a30bb6236c1b388d10fa101ee031800101ba1414838806300020374282803d823a3d52000c00102a203e40f48149017e01ec113800101f204cc08d8ec71d923aec3948663007a03bc65686f48267052405f8133000203e41f2839302363b142218eba829302fc099800101f207a408d814880f7000403d815182363b0c2178eb8829727bc8da8ba480f704cc00080f900c602fc0b281e90236) (ReplayFast.packedGroup 6 0xdac7ab8b0305b7046c7db42998d6641f20c2c32300560612120c43f045e0ca20c2c29906860c0203fc293048201fc18e85b3004222dc0098021157a061416d872d023e3efa16dc83f10d2047c16d8760830b004c0108abd063101fe120801300420f7c8f681850482008403f424185261e4418e84170482047c0698fbe8483105c19b82410cea198c501424181a6047c20782410b6e10a220bc6e5082d10961b58f00883b047c23f44178352061219bc33704120c741b59066866f034c3728209066d105645089e688131ad480344039e0e165478443ff89be3dea1fec46d00bd0fde26a803487e71ad483843db8abe175c315852d05410f66697854687af1ad40a44349841a0d2431543cb887e08bc1fe408b84fe12bc04543c7805647621e2c01706990efe110849a870719d41c143b792b6172a1d8c0a50c6e03721d7c8a50a250e9e2a383490a890e0e1f28c2a867319ec64241c9904e01961048064820b04143ff40738d6a0722032c21105260ce4032907d20ce1acc1c1907109a60e9c74f924520b6128c07a864d20f6390486e8072874f009c4bd9081095200d488088bb0e524444193907e87070ce406984f087031cb42774339852a0c72193c27b0556083a14ac0d30ba901ce013897b0cea01cc14a84e28633047c12042c78526014e0299018857b0264149c67b1199015e3cf805711910a46269803484d71acc72242418d663eea10dc053203d0126024890e80cb019480b421180e20ac41918a61137a084432c834113b105ee0298b58824f047c01b40b78206003c02d406d80da3f42039c6750481015609386a8809319ec03984f9057a015401380e70092086a029c6df00a602dc02e80e39e6202fc13440b78672141407180d300c602dc36f817a83530d8c446418f831e0a420bdc20901320a4a09ec1a90279026602980991dd605ec80a8065064e066480e41b784d6182a0bdc06502f606020c1c4590d820efc1e58a35070a0b1c133864a8133014c79c80530302019404c831880a701940c084590dca0e044bb806b081e0b2405d80a500a2222430a83650d8207a4029864a813301c41f290e506c617a40de885b1232060c2e48aad070606dc04c426180ea0d8c2f4885b04c10c4e364832305f647c489a888b122229f454e857f06260df40b14391894a491a122c3e504890e2e2a586388713128c326406580ca2392193c6e5030101960c0840f071211644bb80bb0a0a1b9416483811dd201ac06e8315030214141b286c106460c9c7fe8d8305460e2c032438983021b940b3438189a6137c7734377800e25ea0c0c339017e06021b9c729201d029e21c8606808f0f941228047014d0d862ae868880770f9401d43498ae227d212ac8cd00560c8c12a8889122229f40a381a18afe058a023c3e50bb2011c49640a787ca176401d4047814e068446280470afe139a19cc2cf20110cd608f83ac858b1a7c42084cb093a1932067c729019d02be05f80af00a103361be83df0d920c8c89a831307820f4432480cd05890c7608f8b0301b90c6608d8f98860b001c0e9407b80ea01ea170c22b04310b5e31583c504190b4e3438f3c8583046c7c642939e62047480b426982363e42122c07321c904ee21b813b136106060578f8c818b060406281d0844b047c01741d1823a3cca0c0c181017e07420ecc7e510e9074680d890d201106060628187005d031603180c4827746d486540cf837220f2062cffb01a602de0e88f8a816b04747a24093836e031202ec0b508b202d42c580290e7a02dc42382d70a861524134813b0126416483b9073204a41e416980011c7e017480340938b1602d401483e1019e434409d805d0302150c2a485470b760b5c05b873d144e103c04981d90d6e0894845908905a639120ecc13b019e02d42c58543030200a41f090d10a92151c2dd873d15ba091475387291d49024e81580931d15033e0c0813b0b16150c2a480b7016a00a439e8a2703b20004805900d2022403c35b872905a61194718893f019d07660c0813b0b160b5c05a80290e7a289c817902b205a1ca435b82448303162c05a8029144e1cf42a182690276151c2dd906320be418435b87290da243f420d818080bb02d42c5854304d200a41f08011001a1b4422d805c827702d42c58547016e00a439e815b0b160b5c423813b204a0004803413b816a00a42c58a272346151c16b85c70a8615740ec8887085614bc2938457027606fc14982690a9216ec42389810582000480190f115ba0f6a160d02115ba3a2a149c80d05260b0405983cb13810ade08d8fa083cf02fc1ce41d182363caa0ddc11b1e7d03c60e8887481db118c41b84cb0866430a06ac247228102d606a86e5124603b406a85d70df21afc04180b507c219a48ae81e7000618ac106819d040a1f7c3ac8ab9071207ea06ac0b501aa03c405a4197823600ba0bfc5d900ee143a05ac84702fe02d405f8051030f046c799417f816a162c16b800107ae40920aac97306ca0dda093c48f0d4d04660c382fa81e3049c07840b5816a0464093c2cd061e004417c81bb02fe208208cc0b501aa11e4078c58b005a150c36886ef0b62046421540d5832e00b42c58019024e151c06a80f6816b0adc00080f1016a3bac35b858b02aa06ec2a18ee50b76152487940b581e20adc17080bf111211e415b839d0002)) (q (ReplayFast.packedGroup 6 0xf943328155005e0494026415582d63ef478c855300ba3ecc73984a507e2226c00f90e302aa23247dd417380ba12f40b9812f0f52074408d8f5905ae3d520e8c16b07ca1bf4026856882e71ea4059817307f6046c7ac86b504cd05ce1f286fd07f6046c0d68f5a82ab05ac008866508ba093c043830b052e0a5426e81e9069501361f285d70d7e18ac18e804d02e60812097c0b300ba0f9489f812f02aa39cc7d98f191f62388c21c81d11f7a0b348738003062a00bc252839101e23eec37e8fb883a310e4397884d113222945a785710c561b44017841b098216bc25281c5942e048452d415580ba12f405983e5038a074437e87a9023638547ae8f5921ce0c540aa41d18f5217f421c83fb02363d747ad82cd0722000c7aa41c5816607143d482770bfa0fec08d89b503de175c7aa81e90efa086c7af41c581660f9437e87a90bfa10e41fd811b038a3d6c35b83491ea9071621c80a709321ca41d385bb221207a47be41258d763272074c2ad09c203a2088c29721d607da059c0bf002a04943358033061604bc18380f70ab61d7418b88870086073425d81110165049637c8125002a44fc1988317025e07140f981ea824b04940dcc28b100d049602e81e9227e00541668633062e0cb419a827704d209740e883d5138e079c0dc841504562264412812507dd09a602e833504de0f4c4da811b04d23d7a19bc11b1f610cd67a9906d1c7a41a4553906e83d7005417d82f90636007c1898043066a07ac08681e5097e149c02f41f386360bcc0f941c5803e44fc00a805d05ee0714183831300860cd40f5810d07f90cd60e68043021a02ca198d13f062e0cb600a866500660c1c3dc412f938204ba18cc067002a0c6218eca9b0a8d0c661f290e4820b019c00a81cd020a010a18bc35d06190c4e02181cd01a90c3618f82fa86070d6c17d42d98022093c3de808685ab3c941de8f28858f0d3415ec3db04190a9e01e9070853b00641a640038006074a13bc43704ed0a560fb87170606016a12ec651113e20f445280a704ba390a13bc4391c8509be1968e4884d310dc0aa86170ef62d3a133c4a5086e15444f0910884c3134c1c442558d7e214c31084b682ab055443a42438b1a0b62120c7f502d1086e0dc8898842f1adc62740d7803e035a10ac1cd03ed024e1bd8092841f19dc4c141e78d6a41ca0b4c1690fa9074683c86f71c9104ce3f686b922fa04cc0fd41c18d4e286c35541b39ce60a447dd41a9854e09ca0d0c1511e0d00a601491c883371cac1c541878d820c5a0c2c3e71d1905ee02e864282eb018c1ce40b7803a02da0b9c63d038104e622a80c881c701947fe406183aa0182027c1d5009d019603280c8815f02bc0648ee100c6038c7748eb50236079a095c79d079e04ac3a140c786ce066a057c0af0192031c071c0e3019227da071c0e302e60b3a07cc4790b76170406e836901f204e20b9c47902cd0566111833481c7018c0e840cd8cde0b52063c1311ff902be02e80af018e03342b18f3119ce09a2066c05d018e401402e80c9018e3cc41308268818f031c23c80c90189031e06680c9018a1ad405786cf015e02640528bc309aa1af405d836512ee1854468830d11120cc43e98003000e1d242dd8a3502b21f6c243829d0ae222f42a18803228e0fe444a80c6819b0324057850b0812031480885e50d9e0dca057c05d01c6032405780630c6e3fda057c50b019a02bc1d886b5030d033606680a500a2354c06481730189033604c83e52006404480384d5019a1ca480783930196402a0b1c479018905564088414819b135423140c9819a013c0aa802b0646058c80b80c90cf2138a0b1c04f02aa01741634155809e0af2066c53305260326027821b009e05ea029c09900a5013e027850b0526013c03080c9042a05540b180cd06d603ac201416386d63c0a0aac36b1dfd033602e842481930a4c0c280c900c2013c02e82171e023c2407580cd1e0e090470640c980c2013c1898f0280c30a4c02780bf009e142c030407f8e521792030c04f111201fc02e815505920374030836b04ed018626f8061122215c458d88a3114e046c8888833041e0a74064817512da3d520aac04f0bae083435f862b0916055203fc2930342013c0d480bf1112058c0d9826700fd058e02e876900fe41ac191891114fa2a742bf918f064644d407584d90ed201fc02e81630486298414e848910a901fe8c78423080e01fa10bc313009d068602780bf11120dac02e81a120ad06ce02e8510835306a402782550366074c1bb821684ab01743b48217064602ec832421787ce08562eb820d0d7e18ac0aac2050bf61b243ac87a680ff02ec30a815506ca1b0410a807e830b013c0c280cd04a906a602780bf111206a43b486af036609bc0e941a980ba06a410b908f03430334191891114fa068454e421780ba122c82b41a980ba02ec31b83650d8225dc8478d8311d62342027c217009e0c8c05d8f0480ff1e84138404f866e085c0d4807f052a0dac4668675009e41ea14ac323017641c20d9c2090365085e0d4831c83671e4484e41a9836606a20c2c6c3121a06120d4c0d30dca13c20c2c02b06461564364818503520d0410b41b38dca0a520d4c1a9064600ac03c8a9f030a06cc10b407f80fe0c6419180bb20b50c6603f836b1606047c7d84301a14e1ca4852407f80fe) (q (ReplayFast.packedGroup 6 0x1fdc405841e806b16d400240298d8218441b2802904ca0be418381f1032500b61d480ba80531b041b2861102d21c0430a8271060e0a140348042800b01340028ac9030d001601a803d005200140598035009601341f580c70702047401680ed1ea1031e4c083810ca2227c01e90d520c6417c0c89056809700d401480b30baa00640e88005025e031a01ac029000a02cc4c08665009a3d5c838907f20fa4204394884f219243b487190cf20b600640e8804b20ce44dc2698f05006a13ec74f40b381661d142ea40cf802a0852059c04d0e8a13c2040c80105f5012e3398d0d0102035462540058cca1bf40688005009602cc0e880cf010d031e063865901aa0c5c02140d58cca09240fb82e900a9034637e800503a244fc06880d50085034633786650492137438d848f0d51033e332813306ba0e840e681ab01b502ce33886650dfa1ae43f6800b000a0024025917d03a244fc1ae82f30086459c3c982490e3616b435491bf0e0d00a60148ac90baa00a40268f5715920b6a014c04d054e00a4335804d07d602cc1fa80d101e2047c08e8f191eba3d640678f5e81a30fcc840811320fd033e5a88386818f47ac1b391af018d02ce02682a7005219ac02683eb0e8a13c41c6811d14023c62014c04d00520344059801103c203640fd81f91302088408781cd06ba0bd418a80cf070221e2067d081088e41fa059c0d10052252402680b3130213c41c0883d11ce047470a8f5d1eb23d7c7ad822b0e2a484a059c0d1009a2c94067811d01663852067c3f320ce033c72040d9802207840fd81f901b2043e17282f881b3073414780d586ba01a2068c02902e1012e002803280530c2c1838029009601b618b831280d31ae4120404b80d20bf4025898101b201b408f80d11e3101b606c804b130201a40148307061601b402180d504f2063c112810f0e561944460811f03663eca087cea52112421483680578952015a06cc04b130201a417e874501b23d5483b9073067a41e206cc04b130201a43a283810ca223048f58315009a2acc17e8141023a398c7ae8d131eb23d6c0cd8035222a0e1c4c784cf0a69012e03485d506160c1c06c8b2500d247ac18a8141023a271c7ae8f5900963d4a078c11d138d01b61ae83210fe21a3432c917c80d301a40268f57009a41c4036804d07e600a4078804d0ca2227c41e90bf23d60c5483f907d219e447c82d81df1e09040608b907e81e3013483f87290e8a4202036d1eb062a01341f9830706161ae406c80c70fc641fc83d8781210100a6078806d080200a2068cfbd0a9e0552036c06d005247ac18a80f1138e0342078c11d0051036612882f3041d03467ae8f590e5604da059cf5d1ea63d7c1708f5880db0344014c02900d30134278402980d224548f58315009a07f4720802900da42948518f77021e424a036d05b03de1294078907a80530d9c8f58b2507c20c2c00c80fb01661d14014811107862004016865902f614249588431089e269c08c4069809a13c4036804d07e647ac18a806901b2040485290a31eee043e2a984b082030f9c8f58315009a1d140f5810e81b339347278e55086e15cc25192471c1e030472b4069809a416c8f5831500da01a41b38015009a0fcc183830b15fe1d1418f813f039a010c0c580c30b760884175820710f246ec439849d11821214180406d809a0fcc185812d07ce130c1dd81f3034603640808a37025212943b4806d021e086c39f412987ce15ac51b806d094a10e41c8910914b625a45ee816f02520b520f9c3e707e647ac18a87451c82043c11580f110f2128c180410fa15a42bc7bf8729021d04b602681f3025a01341f9820501b201b4067d07f20f6033c8404205809a040402683df077a0364036907b045610fc194907c83e701341f9874503e6425c84a90911c96033c84c41f38e8a06240f9804d07e641c400c91eb062a013483d822b10ea21cc45588c120ce24cc21f8f110dc23c4a0f9c04d1c810406080802e83df381c75681eb894603c20f3c61b02590786183874083a31994183824d03f1043e84f810f2129071608f8f1c830f175427840fb887a03ec20640b38f1e1e54206404d81660134097836719ce176c8d1878f023105ce183839681d313b40744145872a2eec309412f861626fa026c04d0cd6006407b8033059a156c185812f028a01747d9814500ba12f20a2c04d003219ac019830b01ee156c166812f028a013400c82cd1f7a05cc02680190cd60b1c0a2802f059a3eec25a81e907a505ce1f2804d0cd60ef45e18019058e0514017803305fa03dc2a486b502ab3ee41c38fbe828b013400c866b00660c2c07b855b059a0554097c97706ca02ec22c8007111223440c389f9075214fc097814482ab013400c82cd02aa046c7ae4155809a006433582c700660bf407b85490236271c0b98f59070e05520b9c0b3009a006433582c70236271c5e18e631eaa3d6c26984a922021ca40aac1e91ebd04be00886e300660c1c021404d809a44fc3608365017618541878307030e0ea4021828504e20a340f481e0824b010c1ac830c81af0f9433280d70fd2078206bc6bd19390136059805d025e00440b581731ce63ecc78c8fb11f7a154c0268fb9086e07bc57085710a861b4437785f1083616bc0d2812501ae00ba092c479094a13040e2404d825e05ac0b98fb10166) (ReplayFast.packedGroup 6 0x140008409008b001407f401f8782007c18d815f029a1cec0a3402980a2004c01b4021808a1b9401080f1000a0114026808100220b34014404d81e2044c010c0f1008a1ac44028021009a01a40e1404d8e9e03c2010c6b1008a03c40268021000e01c411c8a2d00e501c602280f10ff2001c358804d00422014034807104e20a2403982bb008501c602282b300e501a61aa835e8043201411d8021145a01a4035813900e2194c91f821d055e098c13680430d3a0e140798d8280e301a4035813904760084402860f0e6e098c34b804280d327cc14181ed0271013607880450d6201c4026880506ae0ed4158809503da09cc03480730c92080c3a0404d808a03c4002811305ce0a2c02680818d6a38da026c04d00e200140eb8909098602041f2856b14da25ac0c28a96822700144bf40f1808a03c40898459019225fa089c0ff008903c602280ff008a03c428280dd0223046c35a8f44821f046c70940f186ae0322069c11b1e95020635a903080c724147a24045808a0014031800108110116069829301a603c413586b1019208ec008874f008a0ecc8c7913f01021e240fc82f302f903c607880d3009209ac41380650022243a07cc317111a1b241bc823681e3034c076c293130102d605a904081a7034c06d86b1037605fc7cf40db80f6409a069c6b5204903167cf811f204d030681586b7204a01ec8138831012f06ec7cf407b823a3cfa01fc211019100760328ff68027004c059801d007e004a02cc0051e5900fe00080c0803b007433c8013000a00047984013803a19ec02c811101a6004a00ec11d00b1004e36f867b0cde19dc33c8059002600fc00e905120860f5c77b401d8cf6016405a86df0cf619e400e8059002600fc07886b50292043c08f8ecd00f63bb201fc11f01b5004e076867b0cde016400e86790cee196c36f803f207a40fc81c872d034e21a408f833b23ee005c0098e8f012e38d201fc0ed0cf619bc02c801d0cee03148249043007e077c11240c580b2007436f80c5023e082c23340d18d6a2672062c6b500b215dc396867b0cde194408f88ab0dbe031423084190996143415c9028818b0164062811f003a0a7c06881df01b90346396811f0cf6196c06880171c0612a488680f91c6503b6062867b0cde016400e86790cee3fe47ff9001015e1cb42bb80ed1ff61ad432888ab023e2e247c581df1c5d03b606280ec8223047c78b410f853e382a01fc5771c6e10fc1178b891452228c40f803f02463d12085c11f1f3d031606280590cf602d402c867b023a047c0698f1682133d0c071c11b1f4503468fb8e20818b19ec33c805921b2031400e8059042619ec337892901a219ec57186770cf647ac18a80e3087e15dc88988a9081622c4083c11d1e99031602c86790cf6436435a80c4820700a407dc30f0c290316329865b0cf6007402c8677018a03ec03e8019023e44dc4d7912a81f703c402c85770cf619dc00e80c50ca6078423c80190cb20c5c166913f008603ec123811f1102058420584211526055c56b40f18cf619dc02c80e3823a3d3a062c0190e5a1cac166905480b319ec02c90270cf6016404dc97700ea019a00ec09b0002026c00e80c5000a400a062c2b503ce007600e809b00b30014098401d80b2026c00286770cb203140579011003a00140ac40c58002026a02cc679013601640708659023a088c0e240598136001402c867b0aee038c07884370f7648a445185492222237c08186b50189040e890822905fa1a543cd85be81e3026c002866f01e203fe0008459015d03c600280012015038e33785770e5a26c408e80e281db19ec0b140e1800a000480240db8cb20cec11190228137026c08e867b1e7e026c08f811d0cf60ad478b409b8cf640cc813809b0dca410204dc66f0cf6412c33c903b08763a4c252899909aa116477a40679f4e046c7a3401d803a0caa02cc6790cee19bc33d8059000a29b4033809b1e8e3d0c7a486871e9d026e33d8059000a038433d866f0cee19e402c8067000a29b408e903b209e412c394879d086e21b48658899113a239c47a868f0d8a1d0a033c0050135016606d805900ce0474098406780ce000479d40678cf219dc33780ed1efe3cd47c28f7104521e7421b869505a223ec17e881100ce0bda076c6790cee19bc2a580011e620b4c79b40e39eb20ad446b40db80b2036c0008f2e81b7016408e80012025016633d805901373d0408e903280b319ec33786770cf2036c04d867b0cf2036c536805901c3047482640598cee19bc33d811d209e038c82587290f3a0bfc02c886c81b7436481d409b9e9a3d1c7a481951e9d007603c809b09f2038415c84d7003a1f2438682ef01cd036613f805681a30474709408b895e03fc045406f82062db200dc06f003503060028099015e27341d680c10311031e0028001015d019e18a8634804b00941f2862d00ce05e40de88030b0e15fc05581070a0101be0378179007606f42e98361003a02ac08485008167001403140398002001402986b9178600e412140ad855a1c7408582f0809b19a40264093886e12342c084d51d89013600886e3009601c4360804d00d30a24049404d835207ea025c24b062100f61a381f4806b19ac163402d80ce02b2002c0050dca0014069804d030d0016002836523220014360861106ca05a40168029006a)))) (q (q (ReplayFast.packedGroup 6 0x414c03f8729012a007c4848e3880e306e474a406783723a5a024c07903a60124038890d00cd04ae2ae87630b5a150a024c12b0a660124032412b823e04744868f1680ab08f402a4129830602ea093c00502e9049600b88d081730014016406181720182091c0b9015d048612786650cde1aa438d82d8823305cc09241179c8e005c71d40e581ca4082084d017000a40ea079c00501cf000404c40e5802e024a06fc019073219c4335830b01ee010c2af824903ee0ba455280ab0ba211d2044c72f0112020401640d18e5212d2044c08908b23cfa056c459012d023e5e1801701260254044807f0236090c05f8fae8113005c04a809300fe07a47a740399d2e0fdc460809f0236414c1e68faa802f00e4274856319ce01740478011002e10cc0da808901ba03242dd83c5005a03cc0564017811e13a4072808f01a2023c0088017093a158c673805d01ce042200bc08f002213a42b18ce700ba336c62a80df13f6005c2b885bb01ba032401680ad09aa104c87b914e81cf02c426a88bd114a0fa420940e5805a034614e80c8811f0f142b188eb0cce095c06f8543033a023c0bb845f06e2281c3e18116815b3a3c7a180d11ff1023e333834d003223ac4138563080a0674262825701be11dc0738ce7011e037422c81ba811f0aac13d403991d6199c2b1825700ba07f400280b3018e000401c8053195a0df412c83c5069a037c2a1819d140e1f7c3e18727022e1014262808f08ee039405681bf0286052a08bc1770a46050c17d411591aa077204bc0bf012d044e10f80c8820f002404a4093820e41347a6811b017e3eb2009c01301250446009853c8197004c065407f802601fa086c013073d042e00991368207004c2f240ff80264422079c0130d9d03c6009863881df004c23240ed802603ba06ac0130bbd02de0098386816b004c24640b18026445a053c013131d028e0098a52813f004c94a406f80261d2a036c01316e1018e00988e880b7004c864404d80261b6a025c0130db900de00986ec805b002c05a400f801e3d1408d88db005d003e823800f00c6411a00fc013014d003e3958729001d002e0058f44801f41240f49040801702fc0cb40098c5a003c03e80310cae0f7c00483e501da002c0ea8005003e092c026877300961d0402d809f014615ac536834512b225544b5896312e217b42d2812101a9007e0058657227e01b2005c02d0016007c18d80b105ed002e005865d016e0bec17c831f006e08cc13a403787c6196c016806f006d02de1f1865b005a00dc05b806f80de0f943d940b78016003c1ac834f0086043414387fe81630d0c1a080b680df0f8c32d8127005b0f94076865d044600b403d83e501da00b432e8223204d00b601680c680bf05b4833402d805a002c037402d805a0d9c42d402d81e2197411183e501da003c02f82bf00860d440cf85070059017e00483df00160f8c00782df021a0b7402f80b1232e149c30084be81e30e9418140ed8cae196c2cd806481ab0ccc40e815d077208c202ac6750cca035402a82e3101103860098650818b004c46e9212814302841df82a8818300640ff4095802217ba045c01304fe022a046c0131d763b0c0498ebe8107004435040818bae1904106862b06da14742ad849304a900460088075819202fc4448041a31e44fc11b874f00561e24364888d06462984020817d0079004600880c71d6e468c08d8ecc8023163406380111df63adc08d88db1d99004603a80c71dfa0174778872f0e5200445e18ef90102198c00182bc8023031c77e87291dde004405789051d6d004600980c71dde3bf4394805d1de201d43038433014e382c3978665002211741278cad1df212d477983050df218ac3da8114810312d4779407580ba031c7788efd1dee020403a8efa8103031c77b805d1de202041e2829d18aa0df472d80af0ae2382c13f83248103031c77b8eef00ba031c7788437074e176c040407580261ca444088f5107a249c063807501033b3408d8eb680eb1ca406388312346176c7798eb70ae212d4095877f1df21f5c3f185a680e7004c09d403d828e053c8e583430079001e0038ad1028d01361a1834703f1004e02686e5002501c601f8049900a18443a7887e803b00d441380c8802701340388083003a004c010c0e12045004e010801d002601c4337804d0d6202cc5d590208043008421c801d009a0d2401080b3058a031200ec01300e201343588049003901c600980eb00e1007610080c88027004c00e881904120074038c04d0166030200ec04d0026020c05982932045004e02680b30026253c1499028802701c4010804d0026007403982c50baa0a4c14c401d802600ac0388065009a0f8c3358019157a175488c8298802701c402680b307c61acc815801300ea408400e916280eb01340598071204e0084162810a803b013405986b3205601c4813802107c6199c335902d003a08bc10c808d205d01c602680b30042175c0018245041a18ac2a485710b0e01c45c488a321da06bc03a90210d660a8414d902a80eb0134064803500e70a4c4314071809a000c12280b30042253c8148339009e12644a64035800600d2034c1d50392013a026c0710d6a01a4026902480e303b4034c069020625dc35a8075005e046c4b240698d6a01a401f804d02ce4102034c03f009a02940888050809b) (q (ReplayFast.packedGroup 6 0x11400780012041003e02284fb001e000406c8050801f00047454007808a000c1f2905d2106005c8428007001e026400880632222004c03e924502a203b48144013808a005c8428ea112a23d62008c0450e52421c00087912051003e0228017210a001400c9029248a243c75090730952004410b4007808a000c82e8017210a420c78380070302253400280192052003c008c7290f22421a007c0450b7a042c2b89073118a26d2003c0451e0e018406390288007011402e801b0006001c841800f2052001404c801120e6004c1618f070546008c27e8e42804700141f38031044e10e41dd82591581004e00180450036003c814800501320f9405e8150802301141f284a309a6066432681a0801f000c0229083000e003c064800904ee0e9c2eb842d20e5003e022800f0df241ca007c04507ca01240cc8f06800f000c00d80451d41000e00d8007086e0114751800f1d161e4475385951d3a209c00880c90b561ca475280030599001e37c8006801f00140118098800f001c02282a5013227a4009800f0b2a40aa009c2a50132032420a800d90d20c9a003c013005e0014049809d0e9e0f94024801500560f1c191800d1112001a017c099005e011403490770b2a4222017c9e90125004e0098099005e00e44f486f9005900e602280c90f2200240398729007208bc3528f5e807301a4729402f886e128c2b985990c4e03d4394889f04be27a401780091c721e4472c402f809e0252009c02f063210dc0228533005622cc01c8011002616ac394827c8027024485487290052004a01cc4370ae60042017c319000a10dc04a85730df202e2014c437013e227c28a4013802602d200dc0290bb6006c3978067008a049c7cf879107a603c42a98f188053006c2578067008a00a42a2854907e2227c04f8fbf0f22049c7cf40298a8a12bc03e83e50a920fc444d90e3005202c40e380108053006c257854907e2227c04f804501fa20c483c401b895e019c03e83e7008a00a42a483f11132226c45290e300363ef4046802f20ee01dc2a385710832132c24a81e514e21322017c4af005215241f8889b21c6006c02280671f7a023403e83e50162071c041401b895e00a42a483f11136438c0178479014602c414885bb0036019c03e80451e1200ec7dd402f80ce00e40258029095e15241f88899114a019c02680bf005d013602280cd009a20c47dd404d8a8e15c458d88270021012e0338045009610dc7dc804d106241ca026c04500ce012c21b8fb9095e00a42a483f11136438c03e80a3016216ec01d8f06809712bc014854907e2226c8718899114a012c05185bb07b1012e25780290a920fc444c88a500ce012c03883d88097019c28f85710a8e00e62ed8038805312bc01483ed075e2262014c4af008a10e421b80290fae01348428e470116012c13c827f010e403a026c0290fae10dc21c84af008a1514026804b04f209fc41d80791c86402c002860f205101e63e080450706060400280871c6501362a285bb00ce240c46080a3009a1512014c0670052240c46080788117240c4608067008a023a014c0291182022a047cfbd0a8a023602285bb0bb2028c83b408b80ce01e62a285bb0146013667380398bae00ba014c067008a219c0148039009a0bf4527825b0301013619f87648073150c2b885450b7601147de85d912da41da014c867086e10e421984af00fa011401490852112391c090900f04fe076c527804d04420bf42a18713007100a621b84390866019c03e80450a8a176c7118fb91f760484066802880e3011483985d91f71019e03c804503760594033882700820322033c0eb00f2059402286c905fa01040388575076e259a020c88d06a60c5c3a7804101f2010c033888880f300140228079000202cc8034079808a172c416807902de255c02c40798b9620b402281ad0332028c07f88bb087210dc47e808b00b101c604c82931fed01b692280c880d7011481587912115016608d805880cf0aac5304051904e00b2024c02721a1006e0f483090036001433481cb21ce05ac165830f005a0c7c17c812b0092014403389a310b217ec1bf87bf0156010c873800500ba0a94022815b0a8e06142b8814301d20044036902280cf0f941c94051910a161c4014049800a005c0e5804520410096022805d0041006e0128045009202bc02c801b02a501260008025808a0a4c79f80bf02a5006e00b83e523ee009400d4023845210dc36987af1146008c47c4045808a007a01fc001003d00e6356828105ed001e0038a5880270f9c00983ff0119007e00f8039100a0c8c5318118807300fc00fc0390a0a047c00f838e8073026c00fc05d003e3d0c360822301c5007e00f8049005a1164047805100723d02028c049005a007c01c8459011e029415b40398072116404a4039809200b40818049005a1354086801f0d7a0f940db84a5044626140dc83c9021e014200fc0a5003e024c07d804900a2034c024802d09a6007c049819d0092014402e861508b225dc1b2812905922224035813c803f1cbc00f861502521d2200fc3e5003e019c81a8f4b0032012401682ed012a06e401c4067809200b439786c101ae0dbc30a80bb06ca0cbc8be88d11096192c1ee89f8803f1cbc024802d003e019c26980cb01ae01c200fc049005a129406a8049005a06b41f28049005a) (ReplayFast.packedGroup 5 0x408400d8e8a801b1964325400b82260c1c09a4009804a001e075800380ba000c0038045091241ac8348021002e0174022906d0f2241bc394879d109e031488888df04421a3c2198009019201b48028e9b092e08bc48b802f20c9002606184830469001e001805d008a008403a800300ba0114835906920ae12241f280071d36002471e84410016408c3c8804920de40147a9822f11b230e4836800d11f5002e022805d20d238f4220800508a2076480288fb062a21a417b82fd0229001e001804500ba415c834848900fa12bc0039023000a401424b822900dd001e413804500ba000c3c8906f20ae12bc03e9065098603bc394906d033a09ec05f918f07a23d4c0d28fb308460e6c0c68a670ed629aa001c045000e003c0c080050026005c001800b21120044394908a8017001402280970cd6006400b80450f2200d43a780330616463c11b80c3019e09e4005872920ee015c752400b808a41e402b8ea6800701140078181000a000c00580118ed201aa005c013008a003c0c0866b0032000c07b855b002e016c45c8005000e1c54008810309be16ac2de8037086615c43f182350a8e14ac33f800b0966073a008c045001e0604009866b000603844608019000a1e4404a8033060e0c2c02880bf0f560a440828e8a8007011400980e11182003c0c08019000a001c1f2801d0006422c785902f0092243c753829120f1000e0228007001e0604009801d0032001400183e5002240ac784921b0081004602d88b900c6237c07088ab0032005c02287150022009c34780230f3a134c83b890f0105009e38a866b008a10cc21f8235093a11cc13c80c30c1e088490981168047215c20840118e2a018c46f80e11182001400880950f3a1a3c2198235045a014200ec103008a007401a9078803b040c022801d006a41d200ec05b1172018c46f84df0b5616f438a803708661dc411a8691093a088427a84728027000c0228012801f001c022800307ca075400780c90f220074013905f20c61ca401140278006001c022800f003a0754064879103fa01b4013872900d63a9c41380d920f1009e0018045000e003c0ea806d003a018c88880271d4625447ad402780c644440ea812500da1e440648027008a463c211803901b208fc75385bb006100e641380451d3a25447aa40318a8e1f342b8865904a6029a017c045015238144a88e14803b07540178045211241840368ea501b2007483b402f808a005c009c0131ea1008e1e5808501b2209c82c4013808a02fc19b400f801e0004008c04501c9003e0228011001e031c8108095008a004c016807f03d240ba009c72f01010046000902a801f))) (q (ReplayFast.packedGroup 4 0x27419181b106160bec00980c3007a0e8c11b40138e9e078c2294011801e006400283df023a175490d8f3e801f0004167400d8002048c002807a8003000c0ea80650002000c00f80da801700ac191882e8013000c02f8009083a007c002803f015e0d8c19580528013000c00f81fd00020422003c3e7023a001c00280011e59001e7a8800700123cfc00589470006002c7ae80650e9e463c3e58949227e010c7af82fd00aa02dc7ac400b8006072c03240098baa001e7ab8003800e031c0018045012d001e0228007000a0024796800b008e0b02005c007000a011400480bf00b20372004c001000f02b4001c2930006001c17d82f7001219d400540098012011400680f3005a07a40078093002203448174011801203cc022902a801f003400480f3005a005c00d8020801b02cc00480030df2003c3318536800f003400980150022001c00486f9001d00560038015005a004400e802180120114815902104c238ca00ec007002a00b4004801100370114810800f0332041a00ac00d0027039c00440118012003404c80010012003400b80070126000c3318537017e037408d8088801b000c3328011002e049400c81d100660c2c18f804301be09240a281f7001a0702008c0030cca004400a803306160c7c1964011800e0014004800f808a) (q (ReplayFast.packedGroup 3 0x32000c003001a0f9c0009009001e001481380090f224204005809d0646072c83d8e410c8e41fc1f5822106e9003e001800120120014813879121020034007907b03963d5c014907e801f000c0009009000a002c813400d801e000c006800120120014813905b04261e44080400f80060034008800f20f50046001800d0002402400290270182416a007c00300c6237c00680012012001481387912102416c109907f001e39043ce80a1001210fc08886950ae208844888a610186203c1d5874c801f000c00680012012001404e9026801b0e34000800d0cd60b3a006c011001e0014009800d0129004e00780190056) (ReplayFast.packedGroup 0 0x228001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38204 : (runProg 6 (evenMask 217) (s38204,get4 s38204 0) p38204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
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
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h54 h74 h75 h89 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s38204 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R u48 (R u32 Z3284 32) 48),Z7499,(R u65 Z19 65)⟩,⟨(R (R Z957 u3 3) u17 17),Z4942,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1756,Z5787,Z1756,Z1756⟩,⟨(R u112 Z2389 112),Z6704,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z262,Z3564,(R Z7671 u21 21),Z262⟩,⟨(R u54 Z1115 54),Z5225,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5974,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),Z6943,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z379,Z3813,Z379,Z379⟩,⟨(R Z1329 u25 25),Z5405,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2023,Z6156,Z2023,Z2023⟩,⟨Z2831,(R Z7109 u21 21),Z2831,Z2831⟩⟩,⟨⟨Z664,Z4742,Z664,Z664⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2224 75),Z6426,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3021 u51 51),(R Z7274 u74 74),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3352,(R Z7568 u21 21),(R u65 Z117 65)⟩,⟨Z989,Z5025,Z989,Z989⟩,⟨Z1799,Z5811,Z1799,Z1799⟩,⟨(R u112 Z2433 112),Z6780,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z288,Z3641,Z7778,Z288⟩,⟨Z1165,Z5275,Z1165,Z1165⟩,⟨Z1929,Z6016,Z1929,Z1929⟩,⟨Z2672,(R Z6976 u21 21),Z2672,Z2672⟩⟩,⟨⟨(R u9 Z460 9),Z3848,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u89 Z1399 89),Z5459,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2058 112),(R Z6204 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2887 u118 118),(R Z7195 u74 74),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z706,Z4784,Z706,Z706⟩,⟨(R u96 Z1600 96),Z5647,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2259 48),(R Z6465 u21 21),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3067,Z7413,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z173,Z3399,Z7605,Z173⟩,⟨Z1022,Z5092,Z1022,Z1022⟩,⟨Z1834,Z5848,Z1834,Z1834⟩,⟨(R u112 Z2480 112),(R Z6822 u21 21),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z320,Z3668,Z320,Z320⟩,⟨Z1196,Z5330,Z1196,Z1196⟩,⟨Z1972,(R Z6054 u21 21),Z1972,Z1972⟩,⟨(R u125 (R u113 Z2725 113) 125),(R Z7046 u74 74),(R u125 (R u113 Z2725 113) 125),(R u125 (R u113 Z2725 113) 125)⟩⟩,⟨⟨(R u75 Z556 75),Z3874,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1450 96),Z5501,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2130 u121 121),Z6310,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2965,(R Z7217 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z774,Z4839,Z774,Z774⟩,⟨(R u96 Z1644 96),Z5704,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2313,Z6544,Z2313,Z2313⟩,⟨(R u125 Z3139 125),Z7444,(R u125 Z3139 125),(R u125 Z3139 125)⟩⟩⟩,⟨⟨⟨Z191,Z3489,(R Z7649 u21 21),Z191⟩,⟨Z1070,Z5157,Z1070,Z1070⟩,⟨Z1857,Z5874,Z1857,Z1857⟩,⟨(R u113 Z2550 113),(R Z6904 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z346,Z3761,Z346,Z346⟩,⟨(R u96 Z1235 96),Z5375,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1998,Z6114,Z1998,Z1998⟩,⟨Z2789,Z7082,Z2789,Z2789⟩⟩,⟨⟨(R u75 Z600 75),Z4240,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u125 Z1508 125),Z5557,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2168,Z6362,Z2168,Z2168⟩,⟨(R Z2995 u121 121),(R Z7248 u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4875,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5758,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2349 48),Z6596,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3210 u118 118),Z7465,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 (R u96 Z3310 96) 112),(R Z7505 u21 21),(R u65 Z27 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4971,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1761,Z5794,Z1761,Z1761⟩,⟨(R u48 Z2404 48),(R Z6731 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3613,(R Z7682 u21 21),(R (R Z269 u2 2) u5 5)⟩,⟨Z1126,Z5237,Z1126,Z1126⟩,⟨Z1899,(R Z5982 u21 21),Z1899,Z1899⟩,⟨Z2646,Z6951,Z2646,Z2646⟩⟩,⟨⟨Z386,Z3820,Z386,Z386⟩,⟨(R u89 Z1337 89),Z5414,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2027,(R Z6180 u74 74),Z2027,Z2027⟩,⟨Z2835,(R Z7114 u21 21),Z2835,Z2835⟩⟩,⟨⟨(R Z669 u73 73),Z4754,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2229,Z6440,Z2229,Z2229⟩,⟨Z3035,(R Z7281 u74 74),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,(R Z7572 u21 21),(R u65 Z127 65)⟩,⟨Z993,Z5058,Z993,Z993⟩,⟨Z1812,Z5815,Z1812,Z1812⟩,⟨(R u48 Z2461 48),Z6787,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z292,Z3647,Z7813,Z292⟩,⟨Z1178,Z5283,Z1178,Z1178⟩,⟨(R u54 Z1934 54),Z6024,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2677,Z6999,Z2677,Z2677⟩⟩,⟨⟨(R u9 Z466 9),Z3854,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u75 Z1406 75),Z5474,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2070 112),(R Z6212 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u49 Z2895 49),(R Z7200 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z721,Z4791,Z721,Z721⟩,⟨(R u96 Z1605 96),Z5658,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2269 112),(R Z6470 u21 21),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3077,Z7417,Z3077,Z3077⟩⟩⟩,⟨⟨⟨Z179,Z3437,Z7610,Z179⟩,⟨Z1028,Z5105,Z1028,Z1028⟩,⟨Z1843,Z5858,Z1843,Z1843⟩,⟨(R u112 Z2484 112),(R Z6827 u21 21),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3697,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1200,Z5337,Z1200,Z1200⟩,⟨(R Z1976 u118 118),Z6066,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2742 54),(R Z7051 u74 74),(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3881,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5505,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2136,Z6318,Z2136,Z2136⟩,⟨(R Z2971 u50 50),(R Z7221 u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4859,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5721,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2328,Z6556,Z2328,Z2328⟩,⟨(R u125 Z3147 125),Z7449,(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3496,(R Z7654 u21 21),(R u65 Z225 65)⟩,⟨Z1077,Z5163,Z1077,Z1077⟩,⟨Z1863,Z5922,Z1863,Z1863⟩,⟨(R u113 Z2557 113),(R Z6910 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z350,Z3765,Z350,Z350⟩,⟨(R u96 Z1242 96),Z5380,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2009,(R Z6121 u21 21),Z2009,Z2009⟩,⟨Z2797,Z7088,Z2797,Z2797⟩⟩,⟨⟨Z621,Z4556,Z621,Z621⟩,⟨(R u125 Z1512 125),Z5561,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R Z2185 u74 74),Z6380,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z2999,(R Z7253 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z923,Z4901,Z923,Z923⟩,⟨(R (R Z1733 u33 33) u50 50),Z5765,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2361 48),Z6620,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3234 u61 61),Z7471,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3328,(R Z7510 u21 21),(R u65 Z64 65)⟩,⟨Z971,Z5002,Z971,Z971⟩,⟨(R (R Z1786 u33 33) u51 51),Z5799,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2409 48),(R Z6750 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z277,Z3618,Z7734,Z277⟩,⟨Z1142,Z5263,Z1142,Z1142⟩,⟨Z1912,Z5994,Z1912,Z1912⟩,⟨(R (R Z2650 u50 50) u51 51),Z6963,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z395,Z3828,Z395,Z395⟩,⟨Z1348,Z5422,Z1348,Z1348⟩,⟨(R u48 Z2038 48),(R (R Z6186 u21 21) u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2839,Z7155,Z2839,Z2839⟩⟩,⟨⟨Z678,Z4765,Z678,Z678⟩,⟨(R u32 Z1575 32),Z5610,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u75 Z2234 75),(R Z6454 u21 21),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3046 u121 121),Z7402,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩⟩,⟨⟨⟨Z141,Z3384,Z7589,Z141⟩,⟨Z1010,Z5063,Z1010,Z1010⟩,⟨Z1817,Z5825,Z1817,Z1817⟩,⟨(R u112 Z2472 112),(R Z6794 u21 21),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z296,Z3653,Z296,Z296⟩,⟨Z1186,Z5303,Z1186,Z1186⟩,⟨Z1946,(R Z6036 u74 74),Z1946,Z1946⟩,⟨Z2681,Z7020,Z2681,Z2681⟩⟩,⟨⟨Z475,Z3860,Z475,Z475⟩,⟨(R u32 Z1426 32),Z5479,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2076 112),(R Z6228 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2947,(R Z7206 u74 74),Z2947,Z2947⟩⟩,⟨⟨Z740,Z4803,Z740,Z740⟩,⟨(R u32 Z1627 32),Z5676,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2279 112),(R Z6480 u21 21),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3087,(R Z7424 u21 21),Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z183,Z3454,Z7621,Z183⟩,⟨Z1034,Z5137,Z1034,Z1034⟩,⟨Z1847,Z5862,Z1847,Z1847⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6859,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z332,Z3719,Z332,Z332⟩,⟨(R u32 Z1210 32),Z5353,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1988,Z6076,Z1988,Z1988⟩,⟨(R u54 Z2749 54),Z7072,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z565,Z4016,Z565,Z565⟩,⟨(R u89 Z1498 89),Z5529,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2153,Z6326,Z2153,Z2153⟩,⟨Z2987,(R (R Z7228 u21 21) u74 74),Z2987,Z2987⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4863,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z5733,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u125 Z2333 125),Z6572,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨(R u125 (R Z3154 u121 121) 125),Z7454,(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3503,(R Z7660 u21 21),(R u65 Z232 65)⟩,⟨(R Z1090 u81 81),Z5189,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1867,Z5946,Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z6933,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z354,Z3773,Z354,Z354⟩,⟨Z1250,Z5388,Z1250,Z1250⟩,⟨Z2015,Z6132,Z2015,Z2015⟩,⟨(R Z2810 u51 51),Z7098,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z628,Z4664,Z628,Z628⟩,⟨(R u32 Z1532 32),Z5565,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2189,(R Z6402 u21 21),Z2189,Z2189⟩,⟨Z3005,(R Z7258 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z927,Z4911,Z927,Z927⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5775,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6640,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u125 Z3250 125),Z7477,(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3337,Z7535,(R u65 Z71 65)⟩,⟨(R Z984 u81 81),Z5014,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5804,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2429 112),(R Z6756 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z284,Z3633,Z7752,Z284⟩,⟨(R Z1146 u118 118),Z5271,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1922,Z6002,Z1922,Z1922⟩,⟨Z2668,(R Z6972 u21 21),Z2668,Z2668⟩⟩,⟨⟨Z405,Z3832,Z405,Z405⟩,⟨(R u89 Z1388 89),Z5430,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2045 48),(R Z6196 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2865,(R (R Z7190 u21 21) u74 74),Z2865,Z2865⟩⟩,⟨⟨Z694,Z4775,Z694,Z694⟩,⟨(R u32 Z1580 32),Z5628,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2248 48),(R Z6460 u21 21),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3051 u121 121),Z7407,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩⟩,⟨⟨⟨Z161,Z3393,Z7597,Z161⟩,⟨Z1017,Z5069,Z1017,Z1017⟩,⟨Z1822,Z5834,Z1822,Z1822⟩,⟨(R u112 Z2476 112),Z6814,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z300,Z3660,Z300,Z300⟩,⟨Z1190,Z5312,Z1190,Z1190⟩,⟨Z1957,Z6048,Z1957,Z1957⟩,⟨(R u125 (R u113 Z2718 113) 125),(R (R Z7041 u21 21) u74 74),(R u125 (R u113 Z2718 113) 125),(R u125 (R u113 Z2718 113) 125)⟩⟩,⟨⟨(R u75 Z546 75),Z3864,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1440 96),Z5486,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u9 Z2096 9),(R Z6301 u21 21),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2956,(R Z7211 u74 74),Z2956,Z2956⟩⟩,⟨⟨Z748,Z4817,Z748,Z748⟩,⟨(R u32 Z1633 32),Z5692,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2287 112),(R Z6488 u21 21),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3103,(R Z7428 u21 21),Z3103,Z3103⟩⟩⟩,⟨⟨⟨Z187,Z3462,(R Z7644 u21 21),Z187⟩,⟨Z1038,Z5147,Z1038,Z1038⟩,⟨Z1852,Z5869,Z1852,Z1852⟩,⟨(R u113 Z2511 113),Z6879,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z340,Z3756,Z340,Z340⟩,⟨(R u32 Z1219 32),Z5363,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,(R Z6102 u74 74),Z1993,Z1993⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7076,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨(R Z588 u11 11),Z4164,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u89 Z1503 89),Z5548,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2162,Z6340,Z2162,Z2162⟩,⟨Z2991,(R (R Z7232 u21 21) u74 74),Z2991,Z2991⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4868,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1656 96),Z5746,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2339,Z6580,Z2339,Z2339⟩,⟨(R u54 Z3175 54),Z7459,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3512,(R Z7665 u21 21),(R u65 Z239 65)⟩,⟨Z1095,Z5200,Z1095,Z1095⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6938,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z374,Z3799,Z374,Z374⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5394,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2019,Z6142,Z2019,Z2019⟩,⟨Z2822,Z7103,Z2822,Z2822⟩⟩,⟨⟨(R u9 Z637 9),Z4734,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1546 96),Z5574,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2206,Z6414,Z2206,Z2206⟩,⟨Z3012,(R Z7266 u74 74),Z3012,Z3012⟩⟩,⟨⟨(R Z933 u81 81),Z4927,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1752,Z5783,Z1752,Z1752⟩,⟨(R u112 Z2385 112),Z6664,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,Z7492,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R u112 (R u96 Z3300 96) 112),(R Z7502 u21 21),(R u65 Z20 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4948,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1757,Z5788,Z1757,Z1757⟩,⟨(R u112 Z2390 112),Z6718,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z263,Z3566,(R Z7674 u21 21),Z263⟩,⟨(R Z1116 u21 21),Z5230,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5978,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2626,Z6944,Z2626,Z2626⟩⟩,⟨⟨Z380,Z3816,Z380,Z380⟩,⟨(R Z1330 u25 25),Z5407,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2024,Z6160,Z2024,Z2024⟩,⟨Z2832,(R Z7110 u21 21),Z2832,Z2832⟩⟩,⟨⟨(R Z665 u73 73),Z4743,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2226,Z6428,Z2226,Z2226⟩,⟨(R Z3023 u51 51),(R Z7275 u74 74),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3357,(R Z7569 u21 21),(R u65 Z118 65)⟩,⟨Z990,Z5028,Z990,Z990⟩,⟨Z1800,Z5812,Z1800,Z1800⟩,⟨(R u112 Z2434 112),(R Z6781 u21 21),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z289,Z3642,Z7797,Z289⟩,⟨Z1167,Z5277,Z1167,Z1167⟩,⟨(R u54 Z1930 54),Z6018,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2674,(R Z6978 u21 21),Z2674,Z2674⟩⟩,⟨⟨(R u9 Z462 9),Z3849,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5464,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u112 Z2061 112),(R Z6206 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2890 u118 118),(R Z7196 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R Z718 u74 74),Z4785,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1601 96),Z5648,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2260 48),(R Z6466 u21 21),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3073,Z7414,Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z174,Z3433,Z7606,Z174⟩,⟨Z1023,Z5093,Z1023,Z1023⟩,⟨Z1837,Z5849,Z1837,Z1837⟩,⟨(R u112 Z2481 112),(R Z6823 u21 21),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3670,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1197,Z5332,Z1197,Z1197⟩,⟨(R Z1973 u118 118),(R Z6056 u21 21),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u113 Z2726 113),(R Z7047 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u75 Z557 75),Z3875,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1451 96),Z5502,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6312,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2967 u50 50),(R Z7218 u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z777,Z4848,Z777,Z777⟩,⟨(R u96 Z1645 96),Z5706,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2316 u61 61),Z6546,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u125 Z3141 125),Z7445,(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩⟩,⟨⟨⟨Z192,Z3491,(R Z7650 u21 21),Z192⟩,⟨Z1071,Z5160,Z1071,Z1071⟩,⟨Z1858,(R Z5887 u74 74),Z1858,Z1858⟩,⟨(R u113 Z2551 113),(R (R Z6905 u21 21) u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z347,Z3762,Z347,Z347⟩,⟨(R u96 Z1236 96),Z5376,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2004,Z6116,Z2004,Z2004⟩,⟨Z2790,(R Z7083 u21 21),Z2790,Z2790⟩⟩,⟨⟨(R Z617 u74 74),Z4288,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1509 89),Z5558,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨(R Z2996 u121 121),(R Z7249 u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z920,Z4878,Z920,Z920⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5759,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),Z6604,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3211,Z7466,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3318,(R Z7506 u21 21),(R u65 Z30 65)⟩,⟨Z967,Z4981,Z967,Z967⟩,⟨Z1762,Z5795,Z1762,Z1762⟩,⟨(R u48 Z2405 48),Z6735,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3615,(R Z7683 u21 21),(R (R Z270 u2 2) u5 5)⟩,⟨Z1127,Z5243,Z1127,Z1127⟩,⟨Z1901,(R Z5984 u21 21),Z1901,Z1901⟩,⟨Z2647,(R Z6959 u21 21),Z2647,Z2647⟩⟩,⟨⟨Z389,Z3821,Z389,Z389⟩,⟨(R u89 Z1338 89),Z5415,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2028,(R Z6182 u74 74),Z2028,Z2028⟩,⟨Z2836,(R Z7116 u21 21),Z2836,Z2836⟩⟩,⟨⟨(R Z670 u73 73),Z4758,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u75 Z2230 75),Z6442,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3043,Z7398,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3378,(R Z7574 u21 21),(R u75 (R u65 Z128 65) 75)⟩,⟨Z999,Z5059,Z999,Z999⟩,⟨Z1813,Z5816,Z1813,Z1813⟩,⟨(R u48 Z2462 48),Z6789,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z293,Z3649,Z7819,Z293⟩,⟨Z1180,Z5287,Z1180,Z1180⟩,⟨(R u54 Z1936 54),Z6030,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2678,Z7002,Z2678,Z2678⟩⟩,⟨⟨(R u9 Z469 9),Z3855,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1419 32),Z5476,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2071 112),(R Z6218 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u49 Z2901 49),(R Z7202 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z723 u74 74),Z4794,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1606 96),Z5668,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2273 112),(R Z6472 u21 21),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3078,Z7419,Z3078,Z3078⟩⟩⟩,⟨⟨⟨Z180,Z3439,Z7612,Z180⟩,⟨Z1029,Z5106,Z1029,Z1029⟩,⟨Z1844,Z5859,Z1844,Z1844⟩,⟨(R u112 Z2485 112),Z6841,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z328,Z3703,Z328,Z328⟩,⟨(R u32 Z1203 32),Z5338,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R u54 Z2743 54),Z7068,(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3885,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1458 96),Z5508,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2144,Z6320,Z2144,Z2144⟩,⟨Z2984,(R Z7223 u74 74),Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4860,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5723,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u125 Z2329 125),Z6560,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u125 Z3151 125),Z7450,(R u125 Z3151 125),(R u125 Z3151 125)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3498,(R Z7656 u21 21),(R u65 Z226 65)⟩,⟨Z1078,Z5164,Z1078,Z1078⟩,⟨Z1864,Z5930,Z1864,Z1864⟩,⟨(R u113 Z2558 113),(R Z6911 u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z351,Z3767,Z351,Z351⟩,⟨(R u96 Z1244 96),Z5381,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2010,(R Z6122 u21 21),Z2010,Z2010⟩,⟨Z2807,Z7091,Z2807,Z2807⟩⟩,⟨⟨Z622,Z4596,Z622,Z622⟩,⟨(R u32 Z1522 32),Z5562,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2186 u74 74),Z6388,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3000,(R Z7254 u74 74),Z3000,Z3000⟩⟩,⟨⟨Z924,Z4903,Z924,Z924⟩,⟨(R (R Z1734 u2 2) u33 33),Z5766,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2362 48),Z6624,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3235 u61 61),Z7472,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3331,Z7524,(R u65 Z65 65)⟩,⟨Z972,Z5003,Z972,Z972⟩,⟨(R (R Z1787 u3 3) u33 33),Z5800,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2410 48),(R Z6751 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z281,Z3619,Z7741,Z281⟩,⟨(R Z1143 u118 118),Z5267,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1918,Z5996,Z1918,Z1918⟩,⟨(R (R Z2651 u50 50) u51 51),Z6964,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z401,Z3829,Z401,Z401⟩,⟨(R Z1359 u74 74),Z5423,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2039 48),(R (R Z6187 u21 21) u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z7156,Z2840,Z2840⟩⟩,⟨⟨Z679,Z4768,Z679,Z679⟩,⟨(R u32 Z1577 32),Z5618,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u75 Z2235 75),(R Z6456 u21 21),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3047 u121 121),Z7403,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩⟩,⟨⟨⟨Z158,Z3385,Z7590,Z158⟩,⟨Z1014,Z5065,Z1014,Z1014⟩,⟨Z1818,Z5827,Z1818,Z1818⟩,⟨(R u112 Z2473 112),(R Z6806 u21 21),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z297,Z3654,Z297,Z297⟩,⟨Z1187,Z5306,Z1187,Z1187⟩,⟨Z1951,Z6042,Z1951,Z1951⟩,⟨(R u54 (R u49 Z2682 49) 54),Z7034,(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩⟩,⟨⟨Z478,Z3861,Z478,Z478⟩,⟨(R u32 Z1430 32),Z5480,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2083,Z6294,Z2083,Z2083⟩,⟨Z2950,(R Z7207 u74 74),Z2950,Z2950⟩⟩,⟨⟨(R Z745 u11 11),Z4805,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1628 32),Z5678,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2280 112),(R Z6482 u21 21),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3092,(R Z7425 u21 21),Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z184,Z3455,Z7628,Z184⟩,⟨Z1035,Z5139,Z1035,Z1035⟩,⟨Z1848,Z5864,Z1848,Z1848⟩,⟨(R u113 Z2506 113),Z6861,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z333,Z3726,Z333,Z333⟩,⟨(R u32 Z1212 32),Z5359,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1989,Z6080,Z1989,Z1989⟩,⟨(R u54 Z2750 54),Z7073,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z579,Z4088,Z579,Z579⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5537,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2156,Z6328,Z2156,Z2156⟩,⟨Z2988,(R (R Z7229 u21 21) u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4865,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z5743,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2334,Z6574,Z2334,Z2334⟩,⟨(R u125 (R Z3156 u121 121) 125),Z7455,(R u125 (R Z3156 u121 121) 125),(R u125 (R Z3156 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3505,(R Z7661 u21 21),(R u65 Z233 65)⟩,⟨(R Z1091 u81 81),Z5192,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1868,Z5954,Z1868,Z1868⟩,⟨(R u113 Z2604 113),(R Z6934 u21 21),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z356,Z3774,Z356,Z356⟩,⟨(R u89 Z1281 89),Z5389,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2016,Z6134,Z2016,Z2016⟩,⟨(R Z2813 u51 51),Z7099,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R u9 Z630 9),Z4720,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1533 32),Z5568,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2197,(R Z6404 u21 21),Z2197,Z2197⟩,⟨Z3006,(R Z7259 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R Z930 u81 81),Z4912,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1749,Z5776,Z1749,Z1749⟩,⟨(R u112 Z2376 112),Z6644,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u125 Z3251 125),Z7484,(R u125 Z3251 125),(R u125 Z3251 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3339,Z7539,(R Z87 u74 74)⟩,⟨(R Z985 u81 81),Z5016,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1796,Z5805,Z1796,Z1796⟩,⟨(R u112 Z2430 112),(R Z6757 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z285,Z3635,Z7769,Z285⟩,⟨(R Z1147 u118 118),Z5272,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1923,Z6006,Z1923,Z1923⟩,⟨Z2669,(R Z6973 u21 21),Z2669,Z2669⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z3842,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5450,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R u48 Z2047 48),(R Z6198 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2873,(R Z7192 u74 74),Z2873,Z2873⟩⟩,⟨⟨Z695,Z4779,Z695,Z695⟩,⟨(R u32 Z1581 32),Z5630,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2253 48),(R Z6461 u21 21),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,Z7408,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3394,Z7598,(R (R Z163 u2 2) u3 3)⟩,⟨Z1018,Z5071,Z1018,Z1018⟩,⟨Z1824,Z5835,Z1824,Z1824⟩,⟨(R u112 Z2477 112),(R Z6819 u21 21),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z308,Z3661,Z308,Z308⟩,⟨Z1192,Z5317,Z1192,Z1192⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u113 Z2719 113),(R Z7043 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u75 Z547 75),Z3866,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1444 96),Z5487,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u9 Z2099 9),(R Z6302 u21 21),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2958,(R Z7212 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R Z749 u11 11),Z4818,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1636 32),Z5694,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2295,Z6534,Z2295,Z2295⟩,⟨Z3104,(R Z7430 u21 21),Z3104,Z3104⟩⟩⟩,⟨⟨⟨Z188,Z3463,(R Z7645 u21 21),Z188⟩,⟨Z1039,Z5148,Z1039,Z1039⟩,⟨Z1853,Z5870,Z1853,Z1853⟩,⟨(R u113 Z2513 113),Z6888,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z341,Z3758,Z341,Z341⟩,⟨(R u32 Z1221 32),Z5368,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1994,(R Z6104 u74 74),Z1994,Z1994⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7078,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨(R Z590 u11 11),Z4200,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u89 Z1504 89),Z5549,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2164,Z6342,Z2164,Z2164⟩,⟨Z2992,(R (R Z7234 u21 21) u74 74),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4871,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1657 96),Z5749,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u125 Z2340 125),Z6586,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨(R u54 Z3176 54),Z7461,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩⟩,⟨⟨⟨Z244,Z3514,(R Z7667 u21 21),Z244⟩,⟨(R u54 Z1111 54),Z5206,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1873,(R Z5962 u74 74),Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6939,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z375,Z3800,Z375,Z375⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5395,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2020,Z6146,Z2020,Z2020⟩,⟨Z2823,Z7104,Z2823,Z2823⟩⟩,⟨⟨Z658,Z4735,Z658,Z658⟩,⟨(R u96 Z1547 96),Z5575,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2212 u11 11),Z6416,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3015,(R Z7268 u74 74),Z3015,Z3015⟩⟩,⟨⟨(R Z934 u81 81),Z4929,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1753,Z5784,Z1753,Z1753⟩,⟨(R u112 Z2386 112),Z6668,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7493,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u112 (R u96 Z3306 96) 112),(R Z7503 u21 21),(R u65 Z23 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4962,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1759,Z5792,Z1759,Z1759⟩,⟨(R u48 Z2402 48),(R Z6719 u21 21),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z267,Z3572,(R Z7675 u21 21),Z267⟩,⟨Z1122,Z5231,Z1122,Z1122⟩,⟨(R (R Z1896 u5 5) u33 33),Z5980,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2628,(R Z6947 u21 21),Z2628,Z2628⟩⟩,⟨⟨Z382,Z3817,Z382,Z382⟩,⟨Z1333,Z5412,Z1333,Z1333⟩,⟨Z2025,(R Z6174 u74 74),Z2025,Z2025⟩,⟨Z2833,(R Z7111 u21 21),Z2833,Z2833⟩⟩,⟨⟨(R Z666 u73 73),Z4751,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1558 96),Z5584,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2227,Z6436,Z2227,Z2227⟩,⟨(R Z3025 u51 51),(R Z7276 u74 74),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3359,(R Z7570 u21 21),(R u75 (R u65 Z125 65) 75)⟩,⟨Z991,Z5053,Z991,Z991⟩,⟨Z1801,Z5813,Z1801,Z1801⟩,⟨(R u112 Z2437 112),Z6785,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z290,Z3644,Z7800,Z290⟩,⟨Z1175,Z5281,Z1175,Z1175⟩,⟨Z1931,Z6020,Z1931,Z1931⟩,⟨Z2675,(R Z6979 u21 21),Z2675,Z2675⟩⟩,⟨⟨(R u9 Z463 9),Z3850,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u89 Z1401 89),Z5470,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2064 112),(R Z6208 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2891,(R Z7198 u74 74),Z2891,Z2891⟩⟩,⟨⟨(R Z719 u74 74),Z4789,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1603 96),Z5649,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2261 48),(R Z6467 u21 21),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3074,Z7415,Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z175,Z3434,Z7608,Z175⟩,⟨Z1025,Z5098,Z1025,Z1025⟩,⟨Z1839,Z5852,Z1839,Z1839⟩,⟨(R u112 Z2482 112),(R Z6825 u21 21),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3672,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1198,Z5334,Z1198,Z1198⟩,⟨(R Z1974 u118 118),Z6062,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2736 54),(R Z7049 u74 74),(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨(R u75 Z558 75),Z3878,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1452 96),Z5503,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6314,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2968 u50 50),(R Z7219 u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4850,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5707,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2326,Z6548,Z2326,Z2326⟩,⟨(R u125 Z3145 125),Z7446,(R u125 Z3145 125),(R u125 Z3145 125)⟩⟩⟩,⟨⟨⟨Z193,Z3493,(R Z7652 u21 21),Z193⟩,⟨Z1072,Z5161,Z1072,Z1072⟩,⟨Z1859,(R Z5906 u21 21),Z1859,Z1859⟩,⟨(R u113 Z2552 113),(R Z6908 u74 74),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z348,Z3763,Z348,Z348⟩,⟨(R u96 Z1238 96),Z5377,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2006,Z6118,Z2006,Z2006⟩,⟨Z2795,Z7085,Z2795,Z2795⟩⟩,⟨⟨Z618,Z4512,Z618,Z618⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5559,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨Z2183,Z6372,Z2183,Z2183⟩,⟨(R Z2997 u121 121),(R Z7250 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z921,Z4879,Z921,Z921⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5760,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),Z6608,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3229,Z7468,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3322,(R Z7508 u21 21),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z968,Z4992,Z968,Z968⟩,⟨Z1763,Z5797,Z1763,Z1763⟩,⟨(R u48 Z2407 48),(R Z6736 u21 21),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3616,(R Z7685 u21 21),(R (R Z272 u2 2) u5 5)⟩,⟨Z1133,Z5257,Z1133,Z1133⟩,⟨Z1906,Z5990,Z1906,Z1906⟩,⟨Z2648,Z6961,Z2648,Z2648⟩⟩,⟨⟨Z391,Z3823,Z391,Z391⟩,⟨(R u89 Z1340 89),Z5416,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2029,(R Z6184 u74 74),Z2029,Z2029⟩,⟨Z2837,Z7130,Z2837,Z2837⟩⟩,⟨⟨Z676,Z4759,Z676,Z676⟩,⟨(R u32 Z1573 32),Z5603,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u75 Z2231 75),Z6444,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3044,(R Z7399 u21 21),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3380,(R Z7575 u21 21),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1002,Z5060,Z1002,Z1002⟩,⟨Z1814,Z5819,Z1814,Z1814⟩,⟨(R u48 Z2465 48),Z6790,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z294,Z3651,Z7820,Z294⟩,⟨Z1184,Z5288,Z1184,Z1184⟩,⟨(R u54 Z1941 54),Z6032,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2679,Z7016,Z2679,Z2679⟩⟩,⟨⟨Z471,Z3858,Z471,Z471⟩,⟨(R u32 Z1420 32),Z5477,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2073 112),(R Z6220 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u49 Z2907 49),(R (R Z7203 u21 21) u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z738,Z4795,Z738,Z738⟩,⟨(R u96 Z1607 96),Z5669,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2274 112),(R Z6477 u21 21),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3080,Z7420,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z181,Z3451,Z7615,Z181⟩,⟨Z1030,Z5107,Z1030,Z1030⟩,⟨Z1845,Z5860,Z1845,Z1845⟩,⟨(R u112 Z2487 112),Z6849,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z329,Z3704,Z329,Z329⟩,⟨(R u32 Z1206 32),Z5339,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1978,Z6072,Z1978,Z1978⟩,⟨(R u54 Z2744 54),Z7069,(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3886,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R (R Z1490 u21 21) u61 61),Z5511,(R (R Z1490 u21 21) u61 61),(R (R Z1490 u21 21) u61 61)⟩,⟨Z2145,Z6322,Z2145,Z2145⟩,⟨Z2985,(R Z7224 u74 74),Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4861,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z5724,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u125 Z2331 125),Z6564,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨(R u125 (R Z3152 u121 121) 125),Z7451,(R u125 (R Z3152 u121 121) 125),(R u125 (R Z3152 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3500,(R Z7657 u21 21),(R u65 Z227 65)⟩,⟨Z1082,Z5185,Z1082,Z1082⟩,⟨Z1865,Z5938,Z1865,Z1865⟩,⟨(R Z2574 u118 118),(R Z6914 u74 74),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z352,Z3769,Z352,Z352⟩,⟨(R u96 Z1245 96),Z5386,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2013,(R Z6124 u21 21),Z2013,Z2013⟩,⟨(R Z2808 u51 51),(R Z7095 u21 21),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R u9 Z624 9),Z4612,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1523 32),Z5563,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2187 u74 74),Z6392,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3002,(R Z7255 u74 74),Z3002,Z3002⟩⟩,⟨⟨Z925,Z4904,Z925,Z925⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5767,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2363 48),Z6630,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u125 Z3248 125),Z7475,(R u125 Z3248 125),(R u125 Z3248 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3333,Z7527,(R u65 Z67 65)⟩,⟨Z980,Z5007,Z980,Z980⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5801,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),(R (R Z6752 u21 21) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z282,Z3620,Z7748,Z282⟩,⟨(R Z1144 u118 118),Z5269,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R (R Z2652 u50 50) u51 51),Z6965,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z403,Z3830,Z403,Z403⟩,⟨Z1360,Z5427,Z1360,Z1360⟩,⟨(R u48 Z2041 48),(R (R Z6188 u21 21) u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u54 Z2841 54),(R Z7188 u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z692,Z4769,Z692,Z692⟩,⟨(R u32 Z1578 32),Z5621,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2236,(R Z6457 u21 21),Z2236,Z2236⟩,⟨(R Z3048 u121 121),Z7404,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩⟩,⟨⟨⟨Z159,Z3388,Z7593,Z159⟩,⟨Z1015,Z5066,Z1015,Z1015⟩,⟨Z1819,Z5832,Z1819,Z1819⟩,⟨(R u112 Z2474 112),Z6809,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z298,Z3656,Z298,Z298⟩,⟨Z1188,Z5308,Z1188,Z1188⟩,⟨Z1954,Z6044,Z1954,Z1954⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7039 u74 74),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨(R u75 Z544 75),Z3862,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1431 32),Z5484,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2084,Z6298,Z2084,Z2084⟩,⟨Z2952,(R Z7208 u74 74),Z2952,Z2952⟩⟩,⟨⟨(R Z746 u11 11),Z4809,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u32 Z1629 32),Z5679,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2281 112),(R Z6484 u21 21),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3099,(R Z7426 u21 21),Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z185,Z3456,Z7630,Z185⟩,⟨Z1036,Z5140,Z1036,Z1036⟩,⟨Z1850,Z5865,Z1850,Z1850⟩,⟨(R u113 Z2507 113),Z6863,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z335,Z3733,Z335,Z335⟩,⟨(R u32 Z1215 32),Z5360,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z6090,Z1990,Z1990⟩,⟨(R u54 Z2754 54),Z7074,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z580,Z4096,Z580,Z580⟩,⟨(R u125 Z1501 125),Z5543,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨Z2158,Z6334,Z2158,Z2158⟩,⟨Z2989,(R (R Z7230 u21 21) u74 74),Z2989,Z2989⟩⟩,⟨⟨Z883,Z4866,Z883,Z883⟩,⟨(R u96 Z1654 96),Z5744,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u125 Z2335 125),Z6576,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨(R u125 (R Z3157 u121 121) 125),Z7457,(R u125 (R Z3157 u121 121) 125),(R u125 (R Z3157 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3506,(R Z7663 u21 21),(R u65 Z237 65)⟩,⟨(R Z1093 u81 81),Z5194,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1869,Z5956,Z1869,Z1869⟩,⟨(R u113 Z2605 113),Z6936,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z357,Z3793,Z357,Z357⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5391,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2017,Z6136,Z2017,Z2017⟩,⟨Z2818,Z7100,Z2818,Z2818⟩⟩,⟨⟨(R u9 Z631 9),Z4732,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1534 32),Z5571,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2201,Z6410,Z2201,Z2201⟩,⟨Z3009,(R Z7263 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R Z931 u81 81),Z4921,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1750,Z5778,Z1750,Z1750⟩,⟨(R u112 Z2377 112),Z6648,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u125 Z3252 125),Z7486,(R u125 Z3252 125),(R u125 Z3252 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3341,Z7542,(R u65 Z115 65)⟩,⟨(R Z986 u81 81),Z5019,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1797,Z5807,Z1797,Z1797⟩,⟨(R u112 Z2431 112),(R Z6758 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z286,Z3637,Z7774,Z286⟩,⟨Z1148,Z5273,Z1148,Z1148⟩,⟨Z1924,Z6008,Z1924,Z1924⟩,⟨Z2670,(R Z6974 u21 21),Z2670,Z2670⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z3843,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1397 89),Z5453,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2048 48),(R Z6200 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2876,(R Z7193 u74 74),Z2876,Z2876⟩⟩,⟨⟨Z697,Z4780,Z697,Z697⟩,⟨(R u32 Z1582 32),Z5634,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2254 48),(R Z6462 u21 21),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z7409,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3395,Z7599,(R (R Z164 u2 2) u3 3)⟩,⟨Z1019,Z5072,Z1019,Z1019⟩,⟨Z1827,Z5836,Z1827,Z1827⟩,⟨(R u112 Z2478 112),(R Z6820 u21 21),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z309,Z3663,Z309,Z309⟩,⟨Z1193,Z5320,Z1193,Z1193⟩,⟨Z1968,Z6052,Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R Z7044 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u75 Z548 75),Z3868,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1445 96),Z5490,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2104 u33 33),(R Z6303 u21 21),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2959,(R Z7213 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R u75 Z761 75),Z4821,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1642 32),Z5697,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2306,Z6536,Z2306,Z2306⟩,⟨(R u125 Z3133 125),(R Z7431 u21 21),(R u125 Z3133 125),(R u125 Z3133 125)⟩⟩⟩,⟨⟨⟨Z189,Z3465,(R Z7646 u21 21),Z189⟩,⟨Z1040,Z5150,Z1040,Z1040⟩,⟨Z1854,Z5871,Z1854,Z1854⟩,⟨(R u113 Z2516 113),(R Z6889 u21 21),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z342,Z3759,Z342,Z342⟩,⟨(R u96 Z1229 96),Z5373,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1995,Z6110,Z1995,Z1995⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7079,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z591,Z4220,Z591,Z591⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5551,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨Z2165,(R Z6354 u21 21),Z2165,Z2165⟩,⟨(R Z2993 u121 121),(R (R Z7235 u21 21) u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4872,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5754,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u125 Z2341 125),Z6588,(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨(R Z3181 u61 61),Z7462,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩⟩,⟨⟨⟨Z247,Z3515,(R Z7669 u21 21),Z247⟩,⟨(R u54 Z1113 54),Z5213,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨Z1874,(R Z5964 u74 74),Z1874,Z1874⟩,⟨(R u113 Z2615 113),Z6940,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z377,Z3810,Z377,Z377⟩,⟨Z1307,Z5399,Z1307,Z1307⟩,⟨Z2021,Z6148,Z2021,Z2021⟩,⟨Z2829,Z7105,Z2829,Z2829⟩⟩,⟨⟨Z659,Z4740,Z659,Z659⟩,⟨(R u96 Z1548 96),Z5576,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨Z3018,(R Z7270 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z936,Z4933,Z936,Z936⟩,⟨Z1754,Z5785,Z1754,Z1754⟩,⟨(R u112 Z2387 112),Z6692,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7494,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R u112 (R u96 Z3309 96) 112),(R Z7504 u21 21),(R u65 Z24 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4970,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1760,Z5793,Z1760,Z1760⟩,⟨(R u48 Z2403 48),Z6724,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3595,(R Z7676 u21 21),(R (R Z268 u2 2) u5 5)⟩,⟨Z1124,Z5233,Z1124,Z1124⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z5981 u21 21),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2645,Z6949,Z2645,Z2645⟩⟩,⟨⟨Z383,Z3818,Z383,Z383⟩,⟨(R u89 Z1335 89),Z5413,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2026,(R Z6178 u74 74),Z2026,Z2026⟩,⟨Z2834,(R Z7112 u21 21),Z2834,Z2834⟩⟩,⟨⟨(R Z667 u73 73),Z4752,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u75 Z2228 75),Z6438,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3032,(R Z7280 u74 74),Z3032,Z3032⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3372,(R Z7571 u21 21),(R u65 Z126 65)⟩,⟨Z992,Z5056,Z992,Z992⟩,⟨Z1808,Z5814,Z1808,Z1808⟩,⟨(R u48 Z2457 48),Z6786,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z291,Z3645,Z7801,Z291⟩,⟨Z1177,Z5282,Z1177,Z1177⟩,⟨(R u54 Z1932 54),Z6022,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2676,(R Z6980 u21 21),Z2676,Z2676⟩⟩,⟨⟨(R u9 Z465 9),Z3852,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5473,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R u112 Z2067 112),(R Z6210 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2892 u118 118),(R Z7199 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R Z720 u74 74),Z4790,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1604 96),Z5652,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2266,(R Z6468 u21 21),Z2266,Z2266⟩,⟨Z3075,Z7416,Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z177,Z3436,Z7609,Z177⟩,⟨Z1027,Z5101,Z1027,Z1027⟩,⟨Z1840,Z5857,Z1840,Z1840⟩,⟨(R u112 Z2483 112),(R Z6826 u21 21),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3684,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1199,Z5336,Z1199,Z1199⟩,⟨(R Z1975 u118 118),Z6064,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2737 54),(R Z7050 u74 74),(R u54 Z2737 54),(R u54 Z2737 54)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3880,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1456 96),Z5504,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6316,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2970 u50 50),(R Z7220 u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4854,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5712,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u125 Z2327 125),Z6554,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u125 Z3146 125),Z7447,(R u125 Z3146 125),(R u125 Z3146 125)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3495,(R Z7653 u21 21),(R u65 Z221 65)⟩,⟨Z1076,Z5162,Z1076,Z1076⟩,⟨Z1860,(R Z5907 u21 21),Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R Z6909 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z349,Z3764,Z349,Z349⟩,⟨(R u96 Z1241 96),Z5378,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2007,Z6120,Z2007,Z2007⟩,⟨Z2796,Z7087,Z2796,Z2796⟩⟩,⟨⟨(R u9 Z619 9),Z4536,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5560,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨(R Z2184 u74 74),Z6378,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2998,(R Z7251 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z922,Z4900,Z922,Z922⟩,⟨Z1712,Z5764,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6616,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3232 u61 61),Z7470,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3326,(R Z7509 u21 21),(R u65 Z62 65)⟩,⟨Z969,Z5001,Z969,Z969⟩,⟨Z1765,Z5798,Z1765,Z1765⟩,⟨(R u48 Z2408 48),Z6741,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z276,Z3617,Z7733,Z276⟩,⟨Z1138,Z5260,Z1138,Z1138⟩,⟨Z1907,Z5992,Z1907,Z1907⟩,⟨(R (R Z2649 u50 50) u51 51),Z6962,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z392,Z3824,Z392,Z392⟩,⟨(R u89 Z1342 89),Z5417,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2035 48),(R (R Z6185 u21 21) u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2838,Z7145,Z2838,Z2838⟩⟩,⟨⟨Z677,Z4760,Z677,Z677⟩,⟨(R u32 Z1574 32),Z5608,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2232,(R Z6453 u21 21),Z2232,Z2232⟩,⟨Z3045,Z7401,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,(R Z7576 u21 21),(R u65 Z130 65)⟩,⟨Z1005,Z5062,Z1005,Z1005⟩,⟨Z1815,Z5824,Z1815,Z1815⟩,⟨(R u48 Z2471 48),Z6793,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z295,Z3652,Z7821,Z295⟩,⟨Z1185,Z5290,Z1185,Z1185⟩,⟨(R u54 Z1943 54),(R Z6034 u74 74),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2680,Z7019,Z2680,Z2680⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨(R u32 Z1425 32),Z5478,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2074 112),(R Z6224 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,(R Z7205 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z739,Z4799,Z739,Z739⟩,⟨(R u96 Z1608 96),Z5671,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2275 112),(R Z6478 u21 21),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3086,Z7421,Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z182,Z3452,Z7616,Z182⟩,⟨Z1031,Z5117,Z1031,Z1031⟩,⟨Z1846,Z5861,Z1846,Z1846⟩,⟨(R u49 Z2499 49),Z6856,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z330,Z3708,Z330,Z330⟩,⟨(R u32 Z1209 32),Z5342,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1980,Z6074,Z1980,Z1980⟩,⟨(R u54 Z2748 54),(R Z7070 u21 21),(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3984,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 Z1497 89),Z5526,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2146,Z6324,Z2146,Z2146⟩,⟨Z2986,(R Z7225 u74 74),Z2986,Z2986⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4862,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z5727,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2332,Z6570,Z2332,Z2332⟩,⟨(R u125 (R Z3153 u121 121) 125),Z7453,(R u125 (R Z3153 u121 121) 125),(R u125 (R Z3153 u121 121) 125)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3501,(R Z7658 u21 21),(R u65 Z231 65)⟩,⟨(R Z1089 u81 81),Z5186,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1866,Z5942,Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z6932,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z353,Z3771,Z353,Z353⟩,⟨(R u96 Z1247 96),Z5387,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z6130,Z2014,Z2014⟩,⟨(R Z2809 u51 51),Z7097,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R u9 Z625 9),Z4620,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1531 32),Z5564,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2188 u74 74),Z6396,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3003,(R Z7257 u74 74),Z3003,Z3003⟩⟩,⟨⟨Z926,Z4905,Z926,Z926⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5773,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6632,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u125 Z3249 125),Z7476,(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3335,Z7532,(R u65 Z68 65)⟩,⟨(R Z983 u81 81),Z5012,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5803,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R Z6754 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z283,Z3632,Z7751,Z283⟩,⟨(R Z1145 u118 118),Z5270,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1920,Z6000,Z1920,Z1920⟩,⟨Z2664,Z6967,Z2664,Z2664⟩⟩,⟨⟨Z404,Z3831,Z404,Z404⟩,⟨(R (R Z1381 u11 11) u25 25),Z5429,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u48 Z2044 48),(R Z6194 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u54 Z2843 54),(R Z7189 u74 74),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z693,Z4774,Z693,Z693⟩,⟨(R u32 Z1579 32),Z5624,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2243 48),(R Z6458 u21 21),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3049 u121 121),Z7405,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩⟩,⟨⟨⟨Z160,Z3392,Z7594,Z160⟩,⟨Z1016,Z5068,Z1016,Z1016⟩,⟨Z1821,Z5833,Z1821,Z1821⟩,⟨(R u112 Z2475 112),Z6810,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z299,Z3658,Z299,Z299⟩,⟨Z1189,Z5309,Z1189,Z1189⟩,⟨Z1955,Z6046,Z1955,Z1955⟩,⟨(R u49 Z2693 49),(R Z7040 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u75 Z545 75),Z3863,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1432 32),Z5485,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u9 Z2093 9),Z6300,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2953,(R Z7209 u74 74),Z2953,Z2953⟩⟩,⟨⟨(R Z747 u11 11),Z4816,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1632 32),Z5681,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2285 112),(R Z6486 u21 21),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3101,(R Z7427 u21 21),Z3101,Z3101⟩⟩⟩,⟨⟨⟨Z186,Z3460,(R Z7643 u21 21),Z186⟩,⟨Z1037,Z5143,Z1037,Z1037⟩,⟨Z1851,Z5868,Z1851,Z1851⟩,⟨(R u113 Z2509 113),Z6865,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z336,Z3738,Z336,Z336⟩,⟨(R u32 Z1218 32),Z5362,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1991,Z6092,Z1991,Z1991⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7075,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z585,Z4124,Z585,Z585⟩,⟨(R u125 Z1502 125),Z5547,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨Z2159,Z6336,Z2159,Z2159⟩,⟨Z2990,(R (R Z7231 u21 21) u74 74),Z2990,Z2990⟩⟩,⟨⟨Z894,Z4867,Z894,Z894⟩,⟨(R u96 Z1655 96),Z5745,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u125 Z2338 125),Z6578,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3158,Z7458,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3510,(R Z7664 u21 21),(R u65 Z238 65)⟩,⟨(R Z1094 u81 81),Z5198,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1870,Z5958,Z1870,Z1870⟩,⟨(R u113 Z2612 113),Z6937,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z359,Z3794,Z359,Z359⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5393,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2018,Z6140,Z2018,Z2018⟩,⟨Z2821,Z7101,Z2821,Z2821⟩⟩,⟨⟨Z634,Z4733,Z634,Z634⟩,⟨(R u32 Z1535 32),Z5573,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2203,Z6412,Z2203,Z2203⟩,⟨Z3011,(R Z7265 u74 74),Z3011,Z3011⟩⟩,⟨⟨(R Z932 u81 81),Z4923,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1751,Z5781,Z1751,Z1751⟩,⟨(R u112 Z2378 112),Z6660,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,(R Z7489 u21 21),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3351,Z7548,(R u75 (R u65 Z116 65) 75)⟩,⟨(R Z988 u81 81),Z5024,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1798,Z5809,Z1798,Z1798⟩,⟨(R u112 Z2432 112),Z6779,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z287,Z3639,Z7776,Z287⟩,⟨Z1158,Z5274,Z1158,Z1158⟩,⟨(R u54 Z1927 54),Z6014,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2671,(R Z6975 u21 21),Z2671,Z2671⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3847,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5455,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨(R u48 Z2050 48),(R Z6202 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2885,(R Z7194 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z705,Z4782,Z705,Z705⟩,⟨(R u96 Z1599 96),Z5643,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2255 48),(R Z6464 u21 21),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3066,(R Z7411 u21 21),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3397,Z7603,(R (R Z165 u2 2) u3 3)⟩,⟨Z1021,Z5078,Z1021,Z1021⟩,⟨Z1828,Z5837,Z1828,Z1828⟩,⟨(R u112 Z2479 112),(R Z6821 u21 21),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z310,Z3665,Z310,Z310⟩,⟨Z1195,Z5323,Z1195,Z1195⟩,⟨(R Z1971 u118 118),(R Z6053 u21 21),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u125 (R u113 Z2724 113) 125),(R Z7045 u74 74),(R u125 (R u113 Z2724 113) 125),(R u125 (R u113 Z2724 113) 125)⟩⟩,⟨⟨(R u75 Z555 75),Z3873,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1446 96),Z5499,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2110,(R Z6304 u21 21),Z2110,Z2110⟩,⟨Z2962,(R (R Z7215 u21 21) u74 74),Z2962,Z2962⟩⟩,⟨⟨(R u75 Z767 75),Z4828,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1643 96),Z5702,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2310,Z6540,Z2310,Z2310⟩,⟨(R u125 Z3135 125),(R Z7432 u21 21),(R u125 Z3135 125),(R u125 Z3135 125)⟩⟩⟩,⟨⟨⟨Z190,Z3488,(R Z7648 u21 21),Z190⟩,⟨Z1041,Z5154,Z1041,Z1041⟩,⟨Z1856,Z5872,Z1856,Z1856⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6894,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨Z345,Z3760,Z345,Z345⟩,⟨(R u96 Z1232 96),Z5374,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1996,Z6112,Z1996,Z1996⟩,⟨Z2787,Z7080,Z2787,Z2787⟩⟩,⟨⟨(R u75 Z599 75),Z4224,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u125 Z1507 125),Z5555,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨Z2167,(R Z6356 u21 21),Z2167,Z2167⟩,⟨(R Z2994 u121 121),(R (R Z7236 u21 21) u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4874,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5757,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2343,Z6592,Z2343,Z2343⟩,⟨(R u125 Z3191 125),Z7464,(R u125 Z3191 125),(R u125 Z3191 125)⟩⟩⟩,⟨⟨⟨Z261,Z3528,(R Z7670 u21 21),Z261⟩,⟨(R u54 Z1114 54),Z5221,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1892 u33 33),Z5970,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2616 113),Z6942,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z378,Z3811,Z378,Z378⟩,⟨Z1327,Z5404,Z1327,Z1327⟩,⟨Z2022,Z6154,Z2022,Z2022⟩,⟨Z2830,(R Z7108 u21 21),Z2830,Z2830⟩⟩,⟨⟨Z660,Z4741,Z660,Z660⟩,⟨(R u96 Z1549 96),Z5581,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2219 75),Z6422,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3020 u51 51),(R Z7272 u74 74),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z941,Z4938,Z941,Z941⟩,⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R u112 Z2388 112),Z6696,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7495,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38204 ok38204)
