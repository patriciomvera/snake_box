import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s19267 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 765700457405693974) (lf 22541666230281) (lf 22541666230281)) (node (lf 9076653869361651826838) (lf 9002956946363166375958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241869853) (lf 6346364587667236257808)) (node (node (lf 118759605141657) (lf 1126029660020228204) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058205) (lf 1062958370958917668) (lf 12685058205) (lf 12685058205)) (lf 1925291) (lf 8043564126041450856472)) (node (node (lf 3624255527) (lf 93461307228172) (lf 3624255527) (lf 3624255527)) (node (lf 15772377295) (lf 9224263847445717893170) (lf 15772377295) (lf 15772377295)) (lf 136905775308983) (lf 7895963155152276619294)) (node (node (lf 11879702701) (lf 9530359822) (lf 11879702701) (lf 11879702701)) (lf 1761367) (lf 2105597) (lf 8043618185729653817398))) (node (node (node (lf 43433863553039) (lf 1107974029354909722) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622825) (lf 1107970178647621658) (lf 16711622825) (lf 16711622825)) (lf 16980353181) (lf 6198817656675055681552)) (node (node (lf 1286173) (lf 82465788182536) (lf 1286173) (lf 1286173)) (node (lf 17114325179) (lf 129749754937380) (lf 17114325179) (lf 17114325179)) (lf 69276749652046) (lf 6862900449926877265948)) (node (node (lf 1400875) (lf 1125993373518610444) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 9003074066341757288518) (lf 44535523106831) (lf 44535523106831)) (lf 136905641107641) (lf 7600878300367170224158)) (node (node (lf 3892756531) (lf 129749620129812) (lf 3892756531) (lf 3892756531)) (lf 118211661586583) (lf 3490079) (lf 93469293232136))) (node (node (node (lf 82209907429036952849055752) (lf 1125991177113255974) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103916399583387) (lf 135250265948186) (lf 103916399583387) (lf 103916399583387)) (lf 778329) (lf 7379517363785671557136)) (node (node (lf 52228882915343) (lf 11408850952) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 11140972582) (lf 1548449) (lf 1548449)) (lf 16846348531) (lf 7895981168451274506268)) (node (node (lf 130304007577771) (lf 9529622542) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965201) (lf 16778215534) (lf 7583965201) (lf 7583965201)) (lf 9372081034555501134010) (lf 8043699237328807100446)) (node (node (lf 103366442524850) (lf 14093533204) (lf 103366442524850) (lf 103366442524850)) (lf 8120901657) (lf 3424597) (lf 115459526115340))) (node (node (node (lf 47281013456919) (lf 1062958374515998790) (lf 47281013456919) (lf 47281013456919)) (node (lf 9224227824150619963546) (lf 891806189405683748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925351) (lf 6420178589958019465240)) (node (node (lf 1318945) (lf 891790796242665484) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 115460130095146) (lf 118211393167559) (lf 118211393167559)) (lf 1135043461982863540) (lf 8855274910680699322396)) (node (node (lf 105015105904807) (lf 1125977980355772430) (lf 105015105904807) (lf 105015105904807)) (lf 119861130461395) (lf 9445872513899808129212) (lf 9371756729744811786280)) (node (node (lf 101717107957927) (lf 765694402843934742) (lf 101717107957927) (lf 101717107957927)) (lf 67626072694811) (lf 3449251) (lf 88520216395790)))) (node (node (node (node (lf 21991843299337) (lf 1125988427595989014) (lf 21991843299337) (lf 21991843299337)) (node (lf 3825655833) (lf 135249997512726) (lf 3825655833) (lf 3825655833)) (lf 8389369933) (lf 8043465042451602014224)) (node (node (lf 50031738724379) (lf 82464848576520) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091037) (lf 1126008766681628708) (lf 16980091037) (lf 16980091037)) (lf 68727060930637) (lf 7896026202248525037592)) (node (node (lf 126455515512999) (lf 129749620129804) (lf 126455515512999) (lf 126455515512999)) (node (lf 15705260236) (lf 129754318340146) (lf 15705260236) (lf 15705260236)) (lf 135805189939383) (lf 6862963501421172195358)) (node (node (lf 11879686313) (lf 9224434964440348983310) (lf 11879686313) (lf 11879686313)) (lf 65426781003799) (lf 3482023) (lf 8043735281518988918842))) (node (node (node (lf 42884040736783) (lf 1318948) (lf 42884040736783) (lf 42884040736783)) (node (lf 67624059232299) (lf 7305676349792728727578) (lf 67624059232299) (lf 67624059232299)) (lf 8523604055) (lf 7895918111459421437968)) (node (node (lf 33537051025421) (lf 10334978056) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 135247849963556) (lf 12819226783) (lf 12819226783)) (lf 1974385) (lf 7822131141761518780444)) (node (node (lf 3892674603) (lf 97863917256716) (lf 3892674603) (lf 3892674603)) (node (lf 14027448519) (lf 134154512400466) (lf 14027448519) (lf 14027448519)) (lf 1153058410180837560) (lf 9371765731446508404766)) (node (node (lf 102266796671155) (lf 11140382740) (lf 102266796671155) (lf 102266796671155)) (lf 135804116066455) (lf 3391797) (lf 1318920))) (node (node (node (lf 29139004497941) (lf 11408850977) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276699) (lf 9224434971037418749978) (lf 105015911276699) (lf 105015911276699)) (lf 106390194915959185433296928) (lf 5829873772398985314328)) (node (node (lf 86441664369572614550765582) (lf 1125993373518610440) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105505) (lf 9076897053841562697766) (lf 2105505) (lf 2105505)) (lf 16846315699) (lf 9371720694350722990108)) (node (node (lf 129754184655018) (lf 693632410356760590) (lf 129754184655018) (lf 129754184655018)) (node (lf 14027448465) (lf 1108015258624966764) (lf 14027448465) (lf 14027448465)) (lf 9372076526007534436538) (lf 8855401012569777553438)) (node (node (lf 134153036562613) (lf 16375513108) (lf 134153036562613) (lf 134153036562613)) (lf 14564384921) (lf 3440993) (lf 134151224066060))) (node (node (node (lf 100066162573463) (lf 14094180434) (lf 100066162573463) (lf 100066162573463)) (node (lf 4094124077) (lf 1098971775351734308) (lf 4094124077) (lf 4094124077)) (lf 958573) (lf 7600770210677578252312)) (node (node (lf 270353) (lf 163852) (lf 270353) (lf 270353)) (node (lf 1035945575865450695) (lf 11409408042) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 2023543) (lf 8043699236229295472668)) (node (node (lf 855780697969082534) (lf 93468018163726) (lf 855780697969082534) (lf 855780697969082534)) (lf 1744981) (lf 115457138711704186097745982) (lf 8043618178033072422952)) (node (node (lf 135802102669463) (lf 1062931982679572502) (lf 135802102669463) (lf 135802102669463)) (lf 14832853147) (lf 3375485) (lf 88521021014036)))) (node (node (node (node (lf 42334217707533) (lf 747686059164614682) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 747682203089272858) (lf 12416639157) (lf 12416639157)) (lf 14832853197) (lf 5829873768000938803216)) (node (node (lf 49481915793435) (lf 9529573384) (lf 49481915793435) (lf 49481915793435)) (node (lf 8523341883) (lf 1098993765584617508) (lf 8523341883) (lf 8523341883)) (lf 139104396091565) (lf 8043618169236979400728)) (node (node (lf 22542605918217) (lf 137447141048332) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249124504285802504204) (lf 9003074055346641010738) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 9372063017957162926262) (lf 6715398556030482104350)) (node (node (lf 16174686377) (lf 10066509844) (lf 16174686377) (lf 16174686377)) (lf 119311441748119) (lf 3457297) (lf 9298140900131284402234))) (node (node (node (lf 113261375783055) (lf 765703206922960934) (lf 113261375783055) (lf 113261375783055)) (node (lf 32439015923739) (lf 97866870046746) (lf 32439015923739) (lf 32439015923739)) (lf 17114587355) (lf 7600815242275805528080)) (node (node (lf 103364831715482) (lf 108856349065224) (lf 103364831715482) (lf 103364831715482)) (node (lf 516145) (lf 1126035154961088548) (lf 516145) (lf 516145)) (lf 140753663525072) (lf 9150296715071022415900)) (node (node (lf 128654538801323) (lf 14093533196) (lf 128654538801323) (lf 128654538801323)) (node (lf 13893165199) (lf 9003074072938827055186) (lf 13893165199) (lf 13893165199)) (lf 69827243499579) (lf 7896044219945569435678)) (node (node (lf 1482805) (lf 1107978974740693012) (lf 1482805) (lf 1482805)) (lf 9076770979996205891734) (lf 3408193) (lf 88520215609356))) (node (node (node (lf 46181367611413) (lf 945853789087875122) (lf 46181367611413) (lf 46181367611413)) (node (lf 138001528610971) (lf 891803990382395428) (lf 138001528610971) (lf 138001528610971)) (lf 1826977) (lf 6715317487938654404632)) (node (node (lf 105014032031887) (lf 14093533192) (lf 105014032031887) (lf 105014032031887)) (node (lf 1745097) (lf 97867943788586) (lf 1745097) (lf 1745097)) (lf 68727329169461) (lf 6862999529118679597084)) (node (node (lf 1433647) (lf 801718802353258510) (lf 1433647) (lf 1433647)) (lf 16174948497) (lf 114852675792889672658288700) (lf 9298140884738121613342)) (node (node (lf 65424767508503) (lf 1099008059235991572) (lf 65424767508503) (lf 65424767508503)) (lf 16711885001) (lf 3539297) (lf 725164211931660302))) (node (node (node (lf 117659959279767) (lf 1108000967859552338) (lf 117659959279767) (lf 117659959279767)) (node (lf 4094009373) (lf 945853783786012708) (lf 4094009373) (lf 4094009373)) (lf 16577781927) (lf 9371657641756916432920)) (node (node (lf 1319057) (lf 82470754238476) (lf 1319057) (lf 1319057)) (node (lf 126458200178887) (lf 1062942977930657834) (lf 126458200178887) (lf 126458200178887)) (lf 69277286588502) (lf 8855419025868775440412)) (node (node (lf 855780147877691534) (lf 97866064740366) (lf 855780147877691534) (lf 855780147877691534)) (lf 12544308438262711230484) (lf 9445881521099733975230) (lf 7600878309163263246382)) (node (node (lf 135801968418967) (lf 1125982378402283542) (lf 135801968418967) (lf 135801968418967)) (lf 16846119123) (lf 3539325) (lf 97867339808788)))) (node (node (node (node (lf 41784394874893) (lf 945844442769276954) (lf 41784394874893) (lf 41784394874893)) (node (lf 12416622761) (lf 945840589646364698) (lf 12416622761) (lf 12416622761)) (lf 16980353237) (lf 7379400270195359711248)) (node (node (lf 119857371906203) (lf 7382138888) (lf 119857371906203) (lf 119857371906203)) (node (lf 8523341855) (lf 901156) (lf 8523341855) (lf 8523341855)) (lf 1135039063399415980) (lf 6346391615862070296604)) (node (node (lf 11812544678) (lf 891806189405683724) (lf 11812544678) (lf 11812544678)) (node (lf 1941709) (lf 13288456262) (lf 1941709) (lf 1941709)) (lf 13872528070710259286072) (lf 6715425577628246376478)) (node (node (lf 32439284441139) (lf 93461307228180) (lf 32439284441139) (lf 32439284441139)) (lf 122609976631495) (lf 3490073) (lf 88520215609352))) (node (node (node (lf 9346855575561) (lf 11141390374) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124558541550665770) (lf 115459056353306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967038111) (lf 6715398548333900709904)) (node (node (lf 17044242358287) (lf 134148203511816) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 9002902911963730853926) (lf 1564849) (lf 1564849)) (lf 16577896691) (lf 7379454319987958022172)) (node (node (lf 24741897609229) (lf 129749754937356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 135255768875116) (lf 1712209) (lf 1712209)) (lf 140204713140459) (lf 9297996769550045495326)) (node (node (lf 64324987297813) (lf 1062947375842476052) (lf 64324987297813) (lf 64324987297813)) (lf 5973401673) (lf 3522881) (lf 91270269943820))) (node (node (node (lf 30238650343447) (lf 1107983375673507890) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001260044443) (lf 1098969576328445988) (lf 138001260044443) (lf 138001260044443)) (lf 1777873) (lf 8043483061248158040088)) (node (node (lf 8191075032088930599054) (lf 16778215432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 47834058006599) (lf 9076599818465178959914) (lf 47834058006599) (lf 47834058006599)) (lf 139104933028021) (lf 7527109337371195686940)) (node (node (lf 61026049777679) (lf 1062927584633061390) (lf 61026049777679) (lf 61026049777679)) (lf 5772050515) (lf 139104664527069) (lf 7379508369780556333096)) (node (node (lf 65425170161687) (lf 6567734527049943171094) (lf 65425170161687) (lf 65425170161687)) (lf 1794139) (lf 3539313) (lf 891801246435426318))) (node (node (node (lf 84628054252200188107210760) (lf 16510099574) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107373) (lf 1098976173398310948) (lf 12685107373) (lf 12685107373)) (lf 1941739) (lf 7527046284777389129752)) (node (node (lf 1368103) (lf 801725399422943244) (lf 1368103) (lf 1368103)) (node (lf 14564270279) (lf 1125993373519167530) (lf 14564270279) (lf 14564270279)) (lf 140204444672215) (lf 6346436652957855711262)) (node (node (lf 7583703085) (lf 108861181181966) (lf 7583703085) (lf 7583703085)) (lf 16443416787) (lf 1056893) (lf 9297996778346138517550)) (node (node (lf 7010591510958326464662) (lf 8707628897198181531670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956933029675162) (lf 3506559) (lf 134151224066068))))) (node (node (node (node (node (lf 40133852274697) (lf 801729254424723478) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653868811560468630) (lf 129752439291926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820749) (lf 6420151563962208682000)) (node (node (lf 1269787) (lf 135250735710318) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 108859033698340) (lf 16980091061) (lf 16980091061)) (lf 1941613) (lf 6715425574329711493144)) (node (node (lf 100617059377319) (lf 108856349065228) (lf 100617059377319) (lf 100617059377319)) (node (lf 128657491869900) (lf 115460666966066) (lf 128657491869900) (lf 128657491869900)) (lf 140204310421719) (lf 8043537107742221467678)) (node (node (lf 11879702697) (lf 134149948997646) (lf 11879702697) (lf 11879702697)) (lf 48934106587159) (lf 2105593) (lf 8855401025763917086774))) (node (node (node (lf 43433863667727) (lf 93469293232164) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622809) (lf 1125984577425539098) (lf 16711622809) (lf 16711622809)) (lf 6376087639) (lf 6346391609265000529936)) (node (node (lf 15944730714125) (lf 1107967979624251400) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292335) (lf 1108015258624950308) (lf 12819292335) (lf 12819292335)) (lf 69276749652014) (lf 7379409283991684235292)) (node (node (lf 32438747504683) (lf 891810587452260364) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028331806735) (lf 9076861042636729712710) (lf 61028331806735) (lf 61028331806735)) (lf 1153058410315284696) (lf 8043600158137004769310)) (node (node (lf 102816619602099) (lf 7382269972) (lf 102816619602099) (lf 102816619602099)) (lf 135804116164759) (lf 3522847) (lf 97867339808776))) (node (node (node (lf 114910844559503) (lf 801734202965245994) (lf 114910844559503) (lf 114910844559503)) (node (lf 138001394393259) (lf 1062934181837635610) (lf 138001394393259) (lf 138001394393259)) (lf 761945) (lf 8043618164838932889616)) (node (node (lf 52231030431771) (lf 1062942977795899400) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 134151559610406) (lf 1515697) (lf 1515697)) (lf 16577880275) (lf 8043555121041219354652)) (node (node (lf 130304812884139) (lf 1107963581577723918) (lf 130304812884139) (lf 130304812884139)) (node (lf 14027448525) (lf 135256305746036) (lf 14027448525) (lf 14027448525)) (lf 9372081034555501002938) (lf 7896134291938117009438)) (node (node (lf 1098981675520925874) (lf 1098993765584617492) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 14564384981) (lf 3539285) (lf 141301337702412))) (node (node (node (lf 47282624069655) (lf 108862456578118) (lf 47282624069655) (lf 47282624069655)) (node (lf 9224218816401005428890) (lf 945849385739436068) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1990887) (lf 6641539518842936737816)) (node (node (lf 270367) (lf 945833992576417804) (lf 270367) (lf 270367)) (node (lf 127007486189767) (lf 8707809052178392956970) (lf 127007486189767) (lf 127007486189767)) (lf 1117027414004367540) (lf 9150422815860589019164)) (node (node (lf 96218744414351) (lf 91268994875406) (lf 96218744414351) (lf 96218744414351)) (lf 133055269994707) (lf 9445872510601273245884) (lf 7379517376979811090472)) (node (node (lf 101717107957911) (lf 801723200399769622) (lf 101717107957911) (lf 101717107957911)) (lf 14832853203) (lf 3473785) (lf 1107974028549603342)))) (node (node (node (node (lf 39584029343753) (lf 84664811528218) (lf 39584029343753) (lf 39584029343753)) (node (lf 3825639449) (lf 137449020801046) (lf 3825639449) (lf 3825639449)) (lf 6241755165) (lf 8855121781696298680336)) (node (node (lf 50031738740763) (lf 84664140267528) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 14093533220) (lf 4228341815) (lf 4228341815)) (lf 68727060930605) (lf 8855256894083166552088)) (node (node (lf 126456052383911) (lf 7382269964) (lf 126456052383911) (lf 126456052383911)) (node (lf 15705260238) (lf 11946278962) (lf 15705260238) (lf 15705260238)) (lf 9372063017957968363734) (lf 7527046288075924013086)) (node (node (lf 11879686289) (lf 82465788182548) (lf 11879686289) (lf 11879686289)) (lf 65426780905495) (lf 3514795) (lf 8043744288718243676218))) (node (node (node (lf 113811198828687) (lf 2105380) (lf 113811198828687) (lf 113811198828687)) (node (lf 67624059232283) (lf 93468823470106) (lf 67624059232283) (lf 67624059232283)) (lf 8523603999) (lf 8043492064049366286352)) (node (node (lf 51129237069837) (lf 84669777526792) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 137447141654564) (lf 17114325167) (lf 17114325167)) (lf 13577380161132323012656) (lf 7895918118056491204636)) (node (node (lf 3892690987) (lf 1125997771565187084) (lf 3892690987) (lf 3892690987)) (node (lf 14027448463) (lf 135254024044626) (lf 14027448463) (lf 14027448463)) (lf 2056315) (lf 7379535385880762466334)) (node (node (lf 133053122248883) (lf 1107976775717404692) (lf 133053122248883) (lf 133053122248883)) (lf 9076798002144061571270) (lf 3359031) (lf 10805428232))) (node (node (node (lf 46731190542357) (lf 93469293789226) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001528610995) (lf 9076897047244492931098) (lf 138001528610995) (lf 138001528610995)) (lf 1827037) (lf 6198808653873847435288)) (node (node (lf 87421577519247) (lf 11945787400) (lf 87421577519247) (lf 87421577519247)) (node (lf 9445588753034933305504) (lf 9224480013630762303526) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 16309182643) (lf 6862972507520915324956)) (node (node (lf 1062952877965025450) (lf 84671925010446) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027432137) (lf 1126029657402884204) (lf 14027432137) (lf 14027432137)) (lf 2072701) (lf 9371909846634584522782)) (node (node (lf 1499191) (lf 16509747220) (lf 1499191) (lf 1499191)) (lf 14564368585) (lf 3473761) (lf 135250735710220))) (node (node (node (lf 117658348617879) (lf 1062964971585765458) (lf 117658348617879) (lf 117658348617879)) (node (lf 4094124061) (lf 1107978974740693028) (lf 4094124061) (lf 4094124061)) (lf 892965) (lf 7895918115857467949080)) (node (node (lf 1319071) (lf 134148203380748) (lf 1319071) (lf 1319071)) (node (lf 117661570236615) (lf 134151828045866) (lf 117661570236615) (lf 117661570236615)) (lf 69827109511255) (lf 8043735265026314502172)) (node (node (lf 792729753094504590) (lf 8707628892800135020558) (lf 792729753094504590) (lf 792729753094504590)) (lf 64327135158293) (lf 115457138711701987074490430) (lf 7527055302971760164908)) (node (node (lf 105015642841255) (lf 82470754353174) (lf 105015642841255) (lf 105015642841255)) (lf 14967070931) (lf 3391869) (lf 91270269943828)))) (node (node (node (node (lf 42334217805837) (lf 765700457674129434) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 765696601867190298) (lf 12416639145) (lf 12416639145)) (lf 16980353243) (lf 6198808649475800924176)) (node (node (lf 49481915809819) (lf 2416082952) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228309023) (lf 1108000964973576228) (lf 4228309023) (lf 4228309023)) (lf 132507057627309) (lf 8855401009271242670104)) (node (node (lf 10920724719606218145800) (lf 11140382732) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1712333) (lf 9076897060438632464434) (lf 1712333) (lf 1712333)) (lf 9372058511608756486326) (lf 6862972508620426952734)) (node (node (lf 16174686353) (lf 1107967979624251412) (lf 16174686353) (lf 16174686353)) (lf 135804250415303) (lf 3490065) (lf 9371927876426256826426))) (node (node (node (lf 927837191354318991) (lf 1157518573862993958) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924949035) (lf 8707664928194223816730) (lf 67623924949035) (lf 67623924949035)) (lf 14967070879) (lf 6420241635954756255760)) (node (node (lf 120957017759898) (lf 115454224138248) (lf 120957017759898) (lf 120957017759898)) (node (lf 96718788214909369626001440) (lf 93469628776486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 140753663525040) (lf 9297870667660967264284)) (node (node (lf 128655344107691) (lf 15838576652) (lf 128655344107691) (lf 128655344107691)) (node (lf 14966972559) (lf 9076897078030818508882) (lf 14966972559) (lf 14966972559)) (lf 69277555056730) (lf 8043618172535514284062)) (node (node (lf 29140480991253) (lf 891810587452260372) (lf 29140480991253) (lf 29140480991253)) (lf 9076798002144061472918) (lf 3440961) (lf 10804690956))) (node (node (node (lf 46182978224149) (lf 11946696754) (lf 46182978224149) (lf 46182978224149)) (node (lf 102816351084699) (lf 945847186716147748) (lf 102816351084699) (lf 102816351084699)) (lf 1810649) (lf 6862891440528599253016)) (node (node (lf 122606218076303) (lf 15838576648) (lf 122606218076303) (lf 122606218076303)) (node (lf 1745101) (lf 8707664936990316838954) (lf 1745101) (lf 1745101)) (lf 139104664576213) (lf 8043591149838238384156)) (node (node (lf 25841409253391) (lf 891790796242845710) (lf 25841409253391) (lf 25841409253391)) (lf 8855378520966094717072) (lf 114852675792889672121417788) (lf 9371927861033094037534)) (node (node (lf 30239992635415) (lf 134148204118036) (lf 30239992635415) (lf 30239992635415)) (lf 14564270233) (lf 3457393) (lf 747686058359308302))) (node (node (node (lf 1253401) (lf 17248911468) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 11945787428) (lf 8389107757) (lf 8389107757)) (lf 15503777959) (lf 6715371531134182948888)) (node (node (lf 3020234789) (lf 1125982378402168844) (lf 3020234789) (lf 3020234789)) (node (lf 1646665) (lf 9003074050948594499626) (lf 1646665) (lf 1646665)) (lf 65978684325942) (lf 9150566931048665137180)) (node (node (lf 7583703087) (lf 801718806379905038) (lf 7583703087) (lf 7583703087)) (lf 14564368595) (lf 1153061709118423230) (lf 7896026214343152943150)) (node (node (lf 105015642742935) (lf 91269531746326) (lf 105015642742935) (lf 105015642742935)) (lf 14698569883) (lf 3359103) (lf 108862456250388)))) (node (node (node (node (lf 1171471) (lf 10805788698) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 10335059994) (lf 12416622745) (lf 12416622745)) (lf 14832803997) (lf 7600761199080276983824)) (node (node (lf 981886983952629915) (lf 134148203380744) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 16375513124) (lf 12819325111) (lf 12819325111)) (lf 1080994218401956012) (lf 6420178592157042720796)) (node (node (lf 12349415590) (lf 11408850956) (lf 12349415590) (lf 12349415590)) (node (lf 15906611405) (lf 134153707094086) (lf 15906611405) (lf 15906611405)) (lf 13872528070710125068344) (lf 6862999530218191224862)) (node (node (lf 31889461510195) (lf 108856349065236) (lf 31889461510195) (lf 31889461510195)) (lf 135804653068499) (lf 3522841) (lf 88520752545800))) (node (node (node (lf 44531361882121) (lf 1062940782329954342) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916399648939) (lf 129752707727386) (lf 103916399648939) (lf 103916399648939)) (lf 17114587343) (lf 7527055287578597376016)) (node (node (lf 34636696870935) (lf 135247849357320) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 9076689888258703278118) (lf 1564833) (lf 1564833)) (lf 16846332147) (lf 8043537106642709839900)) (node (node (lf 59926403964965) (lf 1099008059235991564) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 137454792163436) (lf 5436448785) (lf 5436448785)) (lf 139105067032763) (lf 9371783745845017919518)) (node (node (lf 93091568025198314593337364) (lf 1125997771565187092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 5973401625) (lf 3547567) (lf 93469293232140))) (node (node (node (lf 47830836387863) (lf 1125997774183022642) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010609527555859234970) (lf 1107976775717404708) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1777825) (lf 9371648634557661675544)) (node (node (lf 8191210140627843104918) (lf 1099008059235991560) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5235081287) (lf 108863060230186) (lf 5235081287) (lf 5235081287)) (lf 136905641074869) (lf 7822257242551085383708)) (node (node (lf 97318524510375) (lf 78072707842062) (lf 97318524510375) (lf 97318524510375)) (lf 6040485971) (lf 139104664527037) (lf 7896017203845363302440)) (node (node (lf 65424633159703) (lf 84672461881366) (lf 65424633159703) (lf 65424633159703)) (lf 51133398278171) (lf 3375481) (lf 945844441963970574))) (node (node (node (lf 84628054252200188107194376) (lf 16778535034) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685107357) (lf 1107983372787269668) (lf 12685107357) (lf 12685107357)) (lf 15906726059) (lf 8043555118842196099096)) (node (node (lf 30239724216359) (lf 10334978060) (lf 30239724216359) (lf 30239724216359)) (node (lf 118761216090310) (lf 108863597101106) (lf 118761216090310) (lf 118761216090310)) (lf 140204444672183) (lf 6420223629252828135454)) (node (node (lf 3288670225) (lf 115458251046926) (lf 3288670225) (lf 3288670225)) (lf 16443449557) (lf 1056889) (lf 9371783754641110941742)) (node (node (lf 9076653869361651925158) (lf 9076563778673043652630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6241869909) (lf 3539327) (lf 135250735710228))))) (node (node (node (node (node (lf 40134926016521) (lf 10805755926) (lf 40134926016521) (lf 40134926016521)) (node (lf 1515577) (lf 10067230742) (lf 1515577) (lf 1515577)) (lf 8389369941) (lf 6715299469142098378768)) (node (node (lf 32437673631771) (lf 1126034058066739316) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 1098987168514752548) (lf 12684992669) (lf 12684992669)) (lf 8389533805) (lf 7896017195049270280216)) (node (node (lf 127005875314855) (lf 115454224138252) (lf 127005875314855) (lf 127005875314855)) (node (lf 14631420108) (lf 945853785665323058) (lf 14631420108) (lf 14631420108)) (lf 140204310323415) (lf 8855193846986918133790)) (node (node (lf 11879702673) (lf 135249460641806) (lf 11879702673) (lf 11879702673)) (lf 65426781003847) (lf 2105585) (lf 9371909859828724056118))) (node (node (node (lf 42882966880271) (lf 97867339808804) (lf 42882966880271) (lf 42882966880271)) (node (lf 9150418326558640242840) (lf 91269800181786) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 8523604059) (lf 6862900443329807499280)) (node (node (lf 33537051025429) (lf 84664811470856) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819292319) (lf 1126029657402867748) (lf 12819292319) (lf 12819292319)) (lf 61580100878382) (lf 7526983236581629083676)) (node (node (lf 31888924573739) (lf 945853783786012684) (lf 31888924573739) (lf 31888924573739)) (node (lf 52232104501263) (lf 129756465823826) (lf 52232104501263) (lf 52232104501263)) (lf 9445854497302812229816) (lf 8855256897381701435422)) (node (node (lf 133602945179827) (lf 134148203511828) (lf 133602945179827) (lf 133602945179827)) (lf 135804653068487) (lf 3375401) (lf 108862456250376))) (node (node (node (lf 114359947894926) (lf 891806195512819754) (lf 114359947894926) (lf 114359947894926)) (node (lf 138001394393243) (lf 9003074042152501477402) (lf 138001394393243) (lf 138001394393243)) (lf 1056857) (lf 7600977371862391160848)) (node (node (lf 86441664369572614550798358) (lf 93465870680072) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515681) (lf 135251071254566) (lf 1515681) (lf 1515681)) (lf 16577880243) (lf 9150359765465805717532)) (node (node (lf 103365905588394) (lf 675618011847245838) (lf 103365905588394) (lf 103365905588394)) (node (lf 14027448521) (lf 137455329034356) (lf 14027448521) (lf 14027448521)) (lf 9372081034554964132026) (lf 8043735266125826129950)) (node (node (lf 134152768102578) (lf 15838576660) (lf 134152768102578) (lf 134152768102578)) (lf 14564384969) (lf 3375457) (lf 129753177489420))) (node (node (node (lf 47282624118807) (lf 1107994370789785670) (lf 47282624118807) (lf 47282624118807)) (node (lf 9224227823600260169882) (lf 11408850980) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990891) (lf 6862900447727854010392)) (node (node (lf 270365) (lf 1062927584632881164) (lf 270365) (lf 270365)) (node (lf 127008023060679) (lf 9002956957358282653738) (lf 127008023060679) (lf 127008023060679)) (lf 1135041812513849524) (lf 9297996768450533867548)) (node (node (lf 105015105904783) (lf 6567806580245934718990) (lf 105015105904783) (lf 105015105904783)) (lf 133055538430163) (lf 69827243729007) (lf 7600878305864728363048)) (node (node (lf 101717107859607) (lf 891795194289356822) (lf 101717107859607) (lf 101717107859607)) (lf 121510733439131) (lf 3506553) (lf 1125988427059118094)))) (node (node (node (node (lf 24740957921293) (lf 88521021095962) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825541145) (lf 1062931982814380054) (lf 3825541145) (lf 3825541145)) (lf 8389369885) (lf 9297843639466133225488)) (node (node (lf 31887850700827) (lf 98312) (lf 31887850700827) (lf 31887850700827)) (node (lf 4228341807) (lf 1062964968028782628) (lf 4228341807) (lf 4228341807)) (lf 8389500973) (lf 9150404799263056248856)) (node (node (lf 126456052433063) (lf 134148203511820) (lf 126456052433063) (lf 126456052433063)) (node (lf 1679437) (lf 134152364916786) (lf 1679437) (lf 1679437)) (lf 9372063017957968232630) (lf 7895981169550786134046)) (node (node (lf 16174686381) (lf 891795194289242132) (lf 16174686381) (lf 16174686381)) (lf 119311441748167) (lf 3547567) (lf 8855419042361449857082))) (node (node (node (lf 95668115996815) (lf 137449758998564) (lf 95668115996815) (lf 95668115996815)) (node (lf 34638576115755) (lf 9076563780872066908186) (lf 34638576115755) (lf 34638576115755)) (lf 14967070935) (lf 6420223621556246741008)) (node (node (lf 51131384569883) (lf 91262015537160) (lf 51131384569883) (lf 51131384569883)) (node (lf 17114325151) (lf 1108019656671526948) (lf 17114325151) (lf 17114325151)) (lf 13577380161132188794928) (lf 8043492070646436053020)) (node (node (lf 102816082665643) (lf 13288128524) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858267791) (lf 137453047332946) (lf 114912858267791) (lf 114912858267791)) (lf 69827377979483) (lf 7527109338470707314718)) (node (node (lf 133053390684339) (lf 11408850964) (lf 133053390684339) (lf 133053390684339)) (lf 8191327264458147414166) (lf 3359035) (lf 135250735710216))) (node (node (node (lf 46732801155093) (lf 1107978977626996778) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911211163) (lf 765703198936973348) (lf 105015911211163) (lf 105015911211163)) (lf 1827033) (lf 6346382606463792283672)) (node (node (lf 105014032031895) (lf 1125997771565187080) (lf 105014032031895) (lf 105014032031895)) (node (lf 14295867593) (lf 7305712387385840779306) (lf 14295867593) (lf 14295867593)) (lf 2007157) (lf 7527055294175667142684)) (node (node (lf 129754989961386) (lf 747675606019506190) (lf 129754989961386) (lf 129754989961386)) (node (lf 16174948553) (lf 9076897092324469669996) (lf 16174948553) (lf 16174948553)) (lf 114852675792889672658419804) (lf 8855419026968287068190)) (node (node (lf 31339772796967) (lf 16778215444) (lf 31339772796967) (lf 31339772796967)) (lf 16711885013) (lf 3490145) (lf 137449758998540))) (node (node (node (lf 963870386419859607) (lf 115459526344786) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 1125993373518610468) (lf 8389107771) (lf 8389107771)) (lf 958501) (lf 8043492068447412797464)) (node (node (lf 1319069) (lf 135247849226252) (lf 1319069) (lf 1319069)) (node (lf 126457663258823) (lf 135251339690026) (lf 126457663258823) (lf 126457663258823)) (lf 69827109511223) (lf 9298122869240100470812)) (node (node (lf 855780697969082510) (lf 9076563774274997141518) (lf 855780697969082510) (lf 855780697969082510)) (lf 12544200349672429731860) (lf 140204578889919) (lf 8043618180232095678508)) (node (node (lf 100617327796375) (lf 1098960780235407382) (lf 100617327796375) (lf 100617327796375)) (lf 16846151899) (lf 3416479) (lf 141298384551956)))) (node (node (node (node (lf 41783321034765) (lf 801729254693158938) (lf 41783321034765) (lf 41783321034765)) (node (lf 12416639129) (lf 801725399423025178) (lf 12416639129) (lf 12416639129)) (lf 14832853149) (lf 6420169578360718196752)) (node (node (lf 120409073901723) (lf 93461307097096) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341879) (lf 1126015363751493668) (lf 8523341879) (lf 8523341879)) (lf 139104127393965) (lf 9371909843336049639448)) (node (node (lf 10920724719606218129416) (lf 1107976775717404684) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 15906513101) (lf 115462009143366) (lf 15906513101) (lf 15906513101)) (lf 2039929) (lf 7895990176750040891422)) (node (node (lf 8855234388183685070992) (lf 10334978068) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311441649815) (lf 3375385) (lf 10805583892))) (node (node (node (lf 113261375897743) (lf 891803996489564198) (lf 113261375897743) (lf 113261375897743)) (node (lf 67623924949019) (lf 108861986488346) (lf 67623924949019) (lf 67623924949019)) (lf 14967038159) (lf 7600833256674315042832)) (node (node (lf 120958896832669) (lf 129749620129800) (lf 120958896832669) (lf 120958896832669)) (node (lf 1564861) (lf 97867675353126) (lf 1564861) (lf 1564861)) (lf 140753663295664) (lf 9371657643955939688476)) (node (node (lf 128655344124075) (lf 901132) (lf 128655344124075) (lf 128655344124075)) (node (lf 122609439662223) (lf 15838593132) (lf 122609439662223) (lf 122609439662223)) (lf 68177976049722) (lf 8855274911780210950174)) (node (node (lf 64324987412517) (lf 945853783786012692) (lf 64324987412517) (lf 64324987412517)) (lf 9076798001593970114710) (lf 3473729) (lf 88520752545804))) (node (node (node (lf 46182978256917) (lf 97867340300338) (lf 46182978256917) (lf 46182978256917)) (node (lf 138001260109995) (lf 11140382756) (lf 138001260109995) (lf 138001260109995)) (lf 1810641) (lf 7379400274593406222360)) (node (node (lf 105014031999119) (lf 901128) (lf 105014031999119) (lf 105014031999119)) (node (lf 14228750536) (lf 801734199542693930) (lf 14228750536) (lf 14228750536)) (lf 139104664576181) (lf 6863008536317934354460)) (node (node (lf 61026049810471) (lf 945833992576598030) (lf 61026049810471) (lf 61026049810471)) (lf 1728595) (lf 114852675792886373586534460) (lf 6641611585233067819048)) (node (node (lf 65424633258023) (lf 135247849963540) (lf 65424633258023) (lf 65424633258023)) (lf 16711884953) (lf 3482023) (lf 765700456868823054))) (node (node (node (lf 13745439023113) (lf 1319022) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 1062947375842476068) (lf 8389107741) (lf 8389107741)) (lf 135255433986214) (lf 7895963151853741735960)) (node (node (lf 3557138469) (lf 84664811470860) (lf 3557138469) (lf 3557138469)) (node (lf 48933166964745) (lf 9076861027243566923818) (lf 48933166964745) (lf 48933166964745)) (lf 69277219209270) (lf 9298140883638609985564)) (node (node (lf 3288703017) (lf 9002812826777043746830) (lf 3288703017) (lf 3288703017)) (lf 14832804051) (lf 1153061708849987774) (lf 9371765740242601426990)) (node (node (lf 135802505322663) (lf 9076545764274534137878) (lf 135802505322663) (lf 135802505322663)) (lf 138003407855771) (lf 3383707) (lf 115459526115348)))) (node (node (node (node (lf 25840603766799) (lf 88521021702170) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622837) (lf 1062934181702828058) (lf 16711622837) (lf 16711622837)) (lf 16980353229) (lf 7895909104260166680592)) (node (node (lf 119859250954395) (lf 135247849226248) (lf 119859250954395) (lf 119859250954395)) (node (lf 12819325103) (lf 16509747236) (lf 12819325103) (lf 12819325103)) (lf 1135037413930401964) (lf 6641539521041959993372)) (node (node (lf 101166882300070) (lf 1062942977795899404) (lf 101166882300070) (lf 101166882300070)) (node (lf 15906513101) (lf 135253218738246) (lf 15906513101) (lf 15906513101)) (lf 136905775554777) (lf 7896017198347805163550)) (node (node (lf 3624304691) (lf 115454224138260) (lf 3624304691) (lf 3624304691)) (lf 122609976631447) (lf 3490077) (lf 88521021014024))) (node (node (node (lf 82209907429036952849072140) (lf 91270270533670) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399648923) (lf 10335666202) (lf 103916399648923) (lf 103916399648923)) (lf 14966972575) (lf 7600842263873569800208)) (node (node (lf 52228882915351) (lf 137447141048328) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 115459861659686) (lf 1548473) (lf 1548473)) (lf 16443662547) (lf 6715389547731715719196)) (node (node (lf 59926403964941) (lf 134148204118028) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583965257) (lf 16375513198) (lf 7583965257) (lf 7583965257)) (lf 140204578660539) (lf 8043681222930297585694)) (node (node (lf 134702591025331) (lf 13288128532) (lf 134702591025331) (lf 134702591025331)) (lf 5973385241) (lf 3391821) (lf 97867339808780))) (node (node (node (lf 47832447000599) (lf 945864784204152902) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029098) (lf 1125991174495322148) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1712289) (lf 6198817661073102192664)) (node (node (lf 8191210140627843104910) (lf 78067741605900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5771952199) (lf 8707755008982864412714) (lf 5771952199) (lf 5771952199)) (lf 139104664330421) (lf 7896044218846057807900)) (node (node (lf 97318524510351) (lf 1098956382188896270) (lf 97318524510351) (lf 97318524510351)) (lf 6040502355) (lf 9445872513900345131196) (lf 8855247895680004816936)) (node (node (lf 93696104730989123407855638) (lf 8707556839604143472662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 67626206978075) (lf 3408249) (lf 10805690382))) (node (node (node (lf 101165808427158) (lf 129753177505900) (lf 101165808427158) (lf 101165808427158)) (node (lf 16980091067) (lf 945864778902454308) (lf 16980091067) (lf 16980091067)) (lf 2056427) (lf 7600842268271616311320)) (node (node (lf 3087335463) (lf 1125984577425457164) (lf 3087335463) (lf 3087335463)) (node (lf 14698537165) (lf 8707755013380910923826) (lf 14698537165) (lf 14698537165)) (lf 136905775440087) (lf 6715371534432717832222)) (node (node (lf 7583703081) (lf 9224317870850037137422) (lf 7583703081) (lf 7583703081)) (lf 16443482325) (lf 1056881) (lf 7896026217641687826484)) (node (node (lf 9076653869361651925142) (lf 9224173760060007530518) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241869901) (lf 5756068777307456864272) (lf 137449758998548))))) (node (node (node (node (node (lf 40134926082057) (lf 17248206870) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825655849) (lf 134150485868566) (lf 3825655849) (lf 3825655849)) (lf 6241820701) (lf 7526956208386795044880)) (node (node (lf 50029859676187) (lf 1126035157578367094) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091053) (lf 1107994367903711268) (lf 16980091053) (lf 16980091053)) (lf 7584194605) (lf 7379517368183718068248)) (node (node (lf 100067236446375) (lf 294924) (lf 100067236446375) (lf 100067236446375)) (node (lf 15705161932) (lf 9002956961756329164850) (lf 15705161932) (lf 15705161932)) (lf 140204310323383) (lf 9371702681051725103134)) (node (node (lf 16174686383) (lf 9003074035555431710734) (lf 16174686383) (lf 16174686383)) (lf 47834326425623) (lf 3449251) (lf 8043699252721969889338))) (node (node (node (lf 42884040622095) (lf 108862456250404) (lf 42884040622095) (lf 42884040622095)) (node (lf 1531963) (lf 9076545766473557393434) (lf 1531963) (lf 1531963)) (lf 6376087583) (lf 7526983229984559317008)) (node (node (lf 51129237069845) (lf 765696601867108360) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325175) (lf 134148204118052) (lf 17114325175) (lf 17114325175)) (lf 69276682272814) (lf 7600770212876601507868)) (node (node (lf 3087368235) (lf 1062947375842476044) (lf 3087368235) (lf 3087368235)) (node (lf 61028197523471) (lf 14093762642) (lf 61028197523471) (lf 61028197523471)) (lf 1153058410315055288) (lf 9150404802561591132190)) (node (node (lf 133603213631667) (lf 135247849357332) (lf 133603213631667) (lf 133603213631667)) (lf 122609976533143) (lf 3424553) (lf 115459526115336))) (node (node (node (lf 114361021759633) (lf 945849391041364010) (lf 114361021759633) (lf 114361021759633)) (node (lf 105015911276715) (lf 9076861018447473901594) (lf 105015911276715) (lf 105015911276715)) (lf 729121) (lf 7896125277042280857616)) (node (node (lf 86441664369572614550798350) (lf 1107978974740693000) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1450145) (lf 137450094542886) (lf 1450145) (lf 1450145)) (lf 16846315731) (lf 9297933718055750565916)) (node (node (lf 1062952877965025450) (lf 82472901722126) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 16174948559) (lf 137455463252086) (lf 16174948559) (lf 16174948559)) (lf 9298289549712696230074) (lf 8043744273325080887326)) (node (node (lf 134153036538034) (lf 901140) (lf 134153036538034) (lf 134153036538034)) (lf 16711885015) (lf 3408225) (lf 10805428236))) (node (node (node (lf 118209782210711) (lf 1126008769299300422) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 93465870680100) (lf 4094124085) (lf 4094124085)) (lf 16242262246) (lf 7526983234382605828120)) (node (node (lf 270361) (lf 2416082956) (lf 270361) (lf 270361)) (node (lf 127008023109831) (lf 129753781469226) (lf 127008023109831) (lf 127008023109831)) (lf 1135043461982617780) (lf 9371783744745506291740)) (node (node (lf 105015105872015) (lf 7748398200965493506062) (lf 105015105872015) (lf 105015105872015)) (lf 133055538446547) (lf 115457138711704186634616894) (lf 7896026211044618059816)) (node (node (lf 135802102669479) (lf 10066624534) (lf 135802102669479) (lf 135802102669479)) (lf 16846135515) (lf 3539321) (lf 88520752545812)))) (node (node (node (node (lf 42333143965709) (lf 84671052677146) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 9003074039953478221846) (lf 8120639513) (lf 8120639513)) (lf 14832853205) (lf 9371630615761105649680)) (node (node (lf 49480036745243) (lf 137447140851720) (lf 49480036745243) (lf 49480036745243)) (node (lf 4228341791) (lf 115456103563300) (lf 4228341791) (lf 4228341791)) (lf 139104396091597) (lf 9371765728147973521432)) (node (node (lf 1384489) (lf 135247849357324) (lf 1384489) (lf 1384489)) (node (lf 1495254456089575501) (lf 135251876560946) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 9150697582724241866934) (lf 8043555122140730982430)) (node (node (lf 11879653521) (lf 945838390622994452) (lf 11879653521) (lf 11879653521)) (lf 135804250415315) (lf 3440913) (lf 9150566947541339553850))) (node (node (node (lf 113260302041231) (lf 141304022384676) (lf 113260302041231) (lf 113260302041231)) (node (lf 67624193450027) (lf 7305712378589747757082) (lf 67624193450027) (lf 67624193450027)) (lf 14967070927) (lf 6715371526736136437776)) (node (node (lf 85837127663781805736230924) (lf 97859890610184) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516153) (lf 1126034055449444388) (lf 516153) (lf 516153)) (lf 132507057660081) (lf 8855148809891132719132)) (node (node (lf 102266259734699) (lf 1062958370958917644) (lf 102266259734699) (lf 102266259734699)) (node (lf 14966972615) (lf 1062964968163213394) (lf 14966972615) (lf 14966972615)) (lf 69827377979451) (lf 7822257243650597011486)) (node (node (lf 133053390700723) (lf 93465870680084) (lf 133053390700723) (lf 133053390700723)) (lf 9076798002144061571222) (lf 3375425) (lf 137449758998536))) (node (node (node (lf 28589181566997) (lf 891810593559330866) (lf 28589181566997) (lf 28589181566997)) (node (lf 138001528610987) (lf 801731996492808228) (lf 138001528610987) (lf 138001528610987)) (lf 1827025) (lf 6420169582758764707864)) (node (node (lf 122606218076311) (lf 13288128520) (lf 122606218076311) (lf 122606218076311)) (node (lf 1679561) (lf 7748434245155675324458) (lf 1679561) (lf 1679561)) (lf 68727597867061) (lf 7600842270470639566876)) (node (node (lf 129754989985965) (lf 765690004797423630) (lf 129754989985965) (lf 129754989985965)) (node (lf 14027399313) (lf 9224471044914414518380) (lf 14027399313) (lf 14027399313)) (lf 114852675792889672658419772) (lf 9150566932148176764958)) (node (node (lf 65424767508531) (lf 129749754937364) (lf 65424767508531) (lf 65424767508531)) (lf 14564368537) (lf 3514795) (lf 88520215658510))) (node (node (node (lf 117659959230615) (lf 1098993768604794962) (lf 117659959230615) (lf 117659959230615)) (node (lf 4094074909) (lf 891810587452260388) (lf 4094074909) (lf 4094074909)) (lf 16577781959) (lf 8855148807692109463576)) (node (node (lf 1319065) (lf 82465788182540) (lf 1319065) (lf 1319065)) (node (lf 126458200129735) (lf 137450362978346) (lf 126458200129735) (lf 126458200129735)) (lf 69826975031351) (lf 9371909845535072895004)) (node (node (lf 855780697969049742) (lf 7748434229762512535566) (lf 855780697969049742) (lf 855780697969049742)) (lf 102762974726248130400632852) (lf 1153061709118619870) (lf 9371783753541599313964)) (node (node (lf 135801968418983) (lf 1107967979624366102) (lf 135801968418983) (lf 135801968418983)) (lf 14967070875) (lf 3506557) (lf 93469293232148)))) (node (node (node (node (lf 41784394776589) (lf 891801247240732698) (lf 41784394776589) (lf 41784394776589)) (node (lf 16711622839) (lf 891797393312612378) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 6862891436130552741904)) (node (node (lf 102265185861787) (lf 163848) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228243487) (lf 15838576676) (lf 4228243487) (lf 4228243487)) (lf 1135039063399416012) (lf 6198817663272125448220)) (node (node (lf 101166882300070) (lf 801734195516096524) (lf 101166882300070) (lf 101166882300070)) (node (lf 1810637) (lf 129755660517446) (lf 1810637) (lf 1810637)) (lf 113643749955258445950812216) (lf 8043564129339985739806)) (node (node (lf 1466419) (lf 91262015537172) (lf 1466419) (lf 1466419)) (lf 135804250415255) (lf 3424537) (lf 10804625416))) (node (node (node (lf 1187857) (lf 945847192018108454) (lf 1187857) (lf 1187857)) (node (lf 67623924883483) (lf 9224263834251578359834) (lf 67623924883483) (lf 67623924883483)) (lf 17114587351) (lf 7895981161854204739600)) (node (node (lf 1302559) (lf 7382269960) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 108862791794726) (lf 1564857) (lf 1564857)) (lf 1153054011597390000) (lf 6862945485923151052828)) (node (node (lf 1417261) (lf 16375513100) (lf 1417261) (lf 1417261)) (node (lf 999913480378695822) (lf 134156257230956) (lf 999913480378695822) (lf 999913480378695822)) (lf 69277487677498) (lf 9150422816960100646942)) (node (node (lf 64324987412501) (lf 11945787412) (lf 64324987412501) (lf 64324987412501)) (lf 5973401685) (lf 3506497) (lf 88521021014028))) (node (node (node (lf 1237015) (lf 1098976176418750514) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 1062940778772611108) (lf 138001260109979) (lf 138001260109979)) (lf 1810593) (lf 7526974227183351070744)) (node (node (lf 7010483411371519295630) (lf 16509747208) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1630279) (lf 9002812842170206535722) (lf 1630279) (lf 1630279)) (lf 139104933028053) (lf 8043600157037493141532)) (node (node (lf 61026049810447) (lf 9529753614) (lf 61026049810447) (lf 61026049810447)) (lf 50033618231379) (lf 139105067245805) (lf 7600842277067709333544)) (node (node (lf 65424633258007) (lf 693636808403271702) (lf 65424633258007) (lf 65424633258007)) (lf 9150562459341049888920) (lf 3506545) (lf 801729253887852558))) (node (node (node (lf 84628054252200188107210772) (lf 16375881844) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107381) (lf 97863917256740) (lf 12685107381) (lf 12685107381)) (lf 16846266603) (lf 6420241640352802766872)) (node (node (lf 28590255439909) (lf 765696601867108364) (lf 28590255439909) (lf 28590255439909)) (node (lf 14027399367) (lf 1107978974741250090) (lf 14027399367) (lf 14027399367)) (lf 140204444672243) (lf 9371927859933582409756)) (node (node (lf 3288702993) (lf 9076599803072016171022) (lf 3288702993) (lf 3288702993)) (lf 134705007206611) (lf 1056895) (lf 8043618181331607306286)) (node (node (lf 135801968320663) (lf 93468555034646) (lf 135801968320663) (lf 135801968320663)) (lf 16846119067) (lf 3473791) (lf 129753177489428)))) (node (node (node (node (lf 43432789811215) (lf 1098966830100152346) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416524441) (lf 84669777608730) (lf 12416524441) (lf 12416524441)) (lf 14832738461) (lf 8043483056850111528976)) (node (node (lf 119859250970779) (lf 137447140917256) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325087) (lf 16778215460) (lf 12819325087) (lf 12819325087)) (lf 69826572574767) (lf 6715326497336932417564)) (node (node (lf 12349472937) (lf 1107978974740693004) (lf 12349472937) (lf 12349472937)) (node (lf 1695823) (lf 137452242026566) (lf 1695823) (lf 1695823)) (lf 136905775554745) (lf 8043591150937750011934)) (node (node (lf 3892740147) (lf 294932) (lf 3892740147) (lf 3892740147)) (lf 135804116164807) (lf 3359007) (lf 91270269943816))) (node (node (node (lf 82209907429036952849072136) (lf 1107976778603741222) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393267) (lf 134150754304026) (lf 138001394393267) (lf 138001394393267)) (lf 17114587295) (lf 9371756716550672252944)) (node (node (lf 34636696870927) (lf 945849385739436040) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 129753513033766) (lf 1548465) (lf 1548465)) (lf 16443662515) (lf 6862963500321660567580)) (node (node (lf 59926403915789) (lf 78067741655054) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 16509747310) (lf 5436416017) (lf 5436416017)) (lf 9372081034555501134042) (lf 7600977379558972555294)) (node (node (lf 134702859460787) (lf 1098987168514752532) (lf 134702859460787) (lf 134702859460787)) (lf 5973286937) (lf 3391829) (lf 108862456250380))) (node (node (node (lf 47832447049751) (lf 13288874054) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150620029082) (lf 801734195516096548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9445732885817342951584) (lf 6346391613663047041048)) (node (node (lf 8191210140627843072142) (lf 801718802353078284) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5772001351) (lf 9224263843047671382058) (lf 5772001351) (lf 5772001351)) (lf 1135043461982863572) (lf 8043618171436002656284)) (node (node (lf 97318524477583) (lf 1107963581577854990) (lf 97318524477583) (lf 97318524477583)) (lf 120410953392339) (lf 9445872513900345000124) (lf 9150395800859894513704)) (node (node (lf 93696104730989123407757334) (lf 747680004066017302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 67626341195803) (lf 3424633) (lf 1062938032275816462))) (node (node (node (lf 118757994471574) (lf 1108015261510713452) (lf 118757994471574) (lf 118757994471574)) (node (lf 12685058221) (lf 13288128548) (lf 12685058221) (lf 12685058221)) (lf 16846250155) (lf 7895990173451506008088)) (node (node (lf 3624206375) (lf 91262015537164) (lf 3624206375) (lf 3624206375)) (node (lf 15772377293) (lf 9002902918560800620594) (lf 15772377293) (lf 15772377293)) (lf 136905775440055) (lf 7600815249972386922526)) (node (node (lf 7583703057) (lf 129751902421006) (lf 7583703057) (lf 7583703057)) (lf 1098999269854716114) (lf 2105599) (lf 8043618184630142189620)) (node (node (lf 9076626847213796245654) (lf 108861718052886) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369947) (lf 5829855753602429288464) (lf 725164212468531222))))))
set_option maxRecDepth 524288 in
private def p19267 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ac2e985e2905708dc09545838b0620aa627c6fd0ece016c339472588fe1c92626c791010a1bd2625c1ed00d131262e685b6988f04cc184822707b214d2622c3f3061113c62b284f09887132c0d74c4182b203f261fc47b08cd30f62f585b498770554080472584b204d2345c68b00b61c9261cc253026917de2e985f6986f11e41834c35842e149a619c16b02da060c0854c3185520372617c4c707ea0d92616c035185700bc614c185008d201e403880505952e561c48b94984f01a41e48080984b15442f585109847028c03a864c98430fd46004c1f83ae068260ec0db0069306e13f818105951f0e3e187c10595306609e8126982f01a41e483aa982b173428c4c13870a0b72608c34705d930361c48c0c981f0de41b24c0d83ae2e52153c5470a820a9c2bf4c0b8a9214fc13e85628407085c29241ff84060adc0ff4c0984622db2603c46913d930162a38563056a15d2601c37906c53006263836697ff0bcc16a4bb388d225722a2c2f705d9150e2a284650a852ec60ab81268b4316841594bad88d229625d5c227012d2e9e0a981268a9f13cc2788577052a17442a74b97821e042a5cac07500c52df6065802c84a3084c0fe4245848a0944165428988420a245d24b63854a037a2f6c3850712279200bc039002d178626481ed035d17462c585f88b9f132412b81ac8b97171c52a45c988d22b0a2e3c46b157d11262e98448867f0cfc5d845c58af22e522b4c3bd1765154e2bc85528a3708645be45198af6146a072c57b0a3102be07280ae8acf15dc2b3454f8aee15a228bc57b0a2d12b62bc854e808303a402040e78afa12b203dc0e700f501de073807680f3039c03c45518af215422aac5790aa915362bc854c8b43173c2d045bd8bda16f2224c5cb089116de2e484488b6b171c22445b38b8a1122159c5b70565038e2da82b2818b038c06240c781c6031a01fc0e9007d032607180c88aff15fc5d645818b022e9a2d3c581175500f6074803c8b0b15f45cb41c38432070a023c0f1008d01160788044816703b405940b181da02c206fc0eb01bd036e07580da896b161425a44b38b0a12ca258c58509610206077808080ff03bc03f458388f22d8a2b1c5810ac514a62c185288aeb15fc2ba45278b06149a292c5830a49148e2c1852281b303ac06c40dd81d603722b9c57f0ae515c62bf85708adf15fc2b745618b0215822afc5810abd15762c0855c8227044c15985b30bc2169a2dcc2b3089217442dc4bfd961211ac53945af8b5e0aca2ddc2b30b7616e20b8c0cb005d05ae0b582b902e12fee0b1803497f30c2c04a803497ef0c9c5b74bf588fe2fce263846697e3058c0864bef8072009a5f6c3e106b52fae0e58227035d2f1623083f317892fa60e481aa97cf0fcc1854be587e2097a5f1c2d106c52f861ec835c97bf0c9c16f4bdd84a606ba5edc15302012f660ed8100978b118c5e24bd788c611845e24bd5863e0b7a5e9c5650a6d2f461f0835c979f089c0d04bcd82a204025e5c13902512f260f68070978f0e1c16f4bc5976e0c225e1c0cb00e12f06065809e977f0e1c1ae4bbd87160b7a5ddc565094d2ee60658034976f0b4c1b2487387020b7a415c82b10e5191609e81288c7718ec32280230c4d2ed605c802897670394025820d00f52ec60018177001a17d2269c4d308cd2ebe1428ba4816b116c229828101692eb6218857497570a242b04ba98696104422f44ab8afa12aa5d3c4dd0832157a20fc41f174b03b405a455384ea154a5d1c47302dd0b261608457059214ec2b049b381d2003c20580ae8f270394138800d015d1d4e0da81b913651cee0b181348b27173c2c9403d82fe0d0401e46f7874201aa373c46105dd16762e7859c8d6b12e423345a38b461bdc373808b0d69168e3a9873b010e1e4a2c6c58d0b4517562ea84ac8ea7022404287528b8308dc09445878b0e17041b84ba1899a07222cbc5e10b2d2e7e2d982b28beb039c03d80410b57165c2f0858e8b3317d42d545918b9e16622c4c5890b21167e2fa859e973b112428d85cd0b91174e2c485d2973711cc5ccc11f02152e5e0bf834109592e5613a840d0a3615542ee85eb8bda17aa2cdc58d0b352e4e12981a89723132412b81ae971f032c04c46c783a60402139c27304da09a436342738d7e09cc37247f9878a0d1417082fa8fef060c081811c8f9312ec23347c58f8a11a43e445b18fee11a43fc44b78b0a12da288c5b10565143628684630a212e3626281ac8bbf08cc0d045d18b1a17422e6c5870bbd16fe2f685be8b17162c2e684488be717d42f945a98bda16a25c5c47709392e2612581eb099206ba5c3c18904fe0512417c82d105e0b2a5c2c4c108cd2e0e23f8466838709fc0e14b8188ee2dfe239846696fb09fc0c482ca80fb03bc03e4b7b88ee119a3f6c7eb0fda0b2a32ec0eb01de1972419c83110660b2a557caaf08d22a9206bc0eb053e035a5bcc48108cd2dde240830a96eb11fc5ba45ad8bea16b25bac255026915ae2bb856a8bab0acc2e985d50b692dce262846696e3054c0954b6f870a0b7a5b6c1d503412dae264846696d3028c0484b67870a0d725b1c5850b022d8a5b2c155024d2d8e18c849696c305640804b5f814601525aec1b5033d2d6e0e5810096b30e841784b5781460062415c46b10552d562328b5387420d9a5a8c1550255) (ReplayFast.packedGroup 6 0x1462072c0eb01da1ab414781df04da0774379854b041e0f042cc85430af203b4078861f08a2038422e82c7057612dc378817f0b76179c07284e90ae9166601f887a83bb152c01f81dd09ef150c43d41dd88a20aec2ba826d0af2152c07580ed0d5a0a3c078861f03be00fc070845d058e03bc27484f709f613e436b806d00b208244048547096e11fc378880102fe08c42d7859903b900fe22882bb0a5615cc01f466581d603b439b80870dc5174607580ed0ef5168607580ed01de194c04386648b1300f405180768ad71bcc042874e890b0214206875083bf03ac07680ef0cda021432c41138af6083c1e08c4901c900fe22b82c10a56158407880eb01da117416385a31a3214b4321803f022605fc1db411381da1b7c22b82c10a5615843c8840d04ea03ac399842b053215dc070845d058e044c2dd85fb0ad613a40ef83b7896e1e320efc0e101de1a44078864308b60b141a085b90782149c3c7411381d61ccc215829901de1a4407886430aee116c16280e10412083c10587810f1e1dfc071878d0682149c68284e90a021e242b5878b076e1742071c45d058e12da01fc457058214ac2b080eb01da168c68c852d0dbe1e4413a873308560a6407886430aee117416384b70f1a127c0bf83410ef2044c077869101e2190c075873301c20b1c15d816902da006c2d0878102061da4000820d007e1624071411388ae0b0429585611a3214b422e82c7096e1e34078864302fe127c2b280eb0e6603b436f879104ea10ac14c80ef0d2215dc07082bb090a05bc07c81130ed2040c3c08059041216bc2cc81de822705fc000820d02251216078864308ba0b1c25b878d02fe03b436f827501de1a44075873301c2006c0b185a1090a040441d45a180b208242d080c89a3303ac07685310a5e315a296c0eb01da14b43bdc77b0e71345e0f78d15898a06ba689c2110401344623f84c707e22ddc65585489a1f0f2c1324d0d855605bc23885749a1706040a74d0982c60422252c1570949019e033843901b5341e24083069a0b087426d85288317062c023437d86f60df41324d0386320c22680c2ef068a0bc267fc27f038133f61438181028933ee1848343061533e623b84bb0aae151a67bc3470969015602a8089033d33d61298c9699e72f9c1f9846506cd33c60b2815d04c533be26f821d09c933b60d68211035d31fe1138132980311f460545838686131c2c184c7180231fc1b24b97986e10bc1844785897611fc2ab85470a820aac2bf478389020ad41278cbd19751d2e0e58b9701ed1d260d384668d2703ac07787830e920164349469581d603bc3c2874b00b21a52675c38906b91d0e1c0806a8cd303ac077866900ba1d0a670cce110b933a607880eb005d339e07880eb19cb0cc40174ce38fb60fcc3e84ce187e6205a66fc2fd005d33760d9819e8def03ac07786f699b7074c41a4cd981e203ac0164cd78b2e2e7a3b1c2750aa11a1e18f802e8c8303c407787630d0e00043204cd5842a042a669c2190422042a668c46504fe0a0c24e45ab82c6059c12d4415812e0ed620a8ba4829b06ac13b81ae8293052415f814c80f3083c1e080790b5600fa1d8c3b5089a0ec264dc3c5075516de00e82970191100e19d84030b6d1fde10987f6873b083c28b40d78996326c0d780d7053e03741ce8cd09937132c1528c9b01ba33462198366999f1194230810d021606ac0d7829d030608640df826287970f2c1e182ee8b030a0c2c04ccd86620c1a608c34d182212d20c3c18719060d346404ccb88fa33262388b84998f07cc0864cc5870e0d62661c42f066d33062098560997f1584272427d883a09f265ec48105560a8409a4c9189020a8c6484cbb8a86152425d856284fb319c2b0827d026532e6240830716ee0bb4178845f885a117a65bc439186132d661e85509967106c5d24cb187860eca1a6c34d096932be21d8572995b0c640a74cab887615d2654c21f00d1329e239810c994b0fc46004ca3826a09e4098445f878a117a121c143048604ca650c31705f2099264fc481192b11cc09a810902620a6c1098c94993b04d464a813099370a940338c998872037a64bc481026532560c4827904c5324e084810708c2324614d81348fd7204405187ea991f01d43d94c4b81d603bc6254c8d81d603b41298096991703c40758c8982c600b260dc46f1835321e12e8096990b132c1b14c83868e061c25a4c8188e60bb263fc3c318fb10d41324c7b83e2143429e81ae98f313240d64c77853e10cc04a80da98eb13240d54c73808e06140984c7188fa0c22612c3c70a4d111e2218445088e14bc1488c2498df0e8c261836298db08842944c6b890204d4098827918d3062c0a74c37863230da633c287092a1582111c3d5044602020c9c193008d31961ea83c90a19318e1e283d300dd306e1d482f097530fc418445838822105c1b2451b8b06306a122c5830489117e2c18ba88597160c28d42658b06117a131c5830595071e13182b504c907160e382bd0389318625a84b1030e317e0a0813098bb160c0988109021a050410982ca98b70f6418f830a98b30f8429b4c57989a1d423bdc0870dc91de63bc877b0a5a1dda62ac33106152f8e5f182ee8ca31a7c02d865098a713045c147418dd21d0404287868e1f0fd404c47098d321c3c044870898a311fc12c81328957)) (q (ReplayFast.packedGroup 6 0x192401f80e1099a029c35983ff04da15442f7858b077a0eec1e086a90d561ac426d828b0d3a168c1058446814f115c1608561014e115c1608561097614e42334079808201dc04580ed01d6022422882bb0846109435580bb0b4501de07880eb08ba0b1c03b86250156038c02085a100f219941e080e101d603b403b86a1080202a405e85a3084a162c2eb85e5041e03c431287350a3211a42c240bd8082168403c866501d603b403b86a10802114407082bb017a15d42748112817b0104075807708461cc422882bb017715d42b985050a0611f42334079815203ac03b804101da02ec05e807908461094398828b0b4502a6075807708ba0b1c2be80a8817b03ac03b80410b420ef41df872f05a21caa05dc0eb01e2189422e82c701570d040544079808203ac07680770d421004070858b0b6a17bc2df8078815312dc39a4079808203ac07680770d4210042d0803f08b60b1403c84cd0a5101e607580ed0d420b0422b87630e72158c26b872f00960dc203bc2c108ae01dc03c8561014f11f465d407980ee00fc27b407781da0104043845d058e01dc25b86e080ef010404380ed00ee1b2c0788617084e168422882c108ae0aec2ba8573014e13a42608665078202a41ff86e50ac614e42668079073a141428385db0dba1b542cf805f0b6d01de03b8041084e021c2d0845101da0b0422b82c7057615d42b984e90982029c33283c101520ffc37285630a72133403c839d0a0a343428385db0dba006c36a859f00be0322054c0410b420f0410780f101da021c30b834102fe15f403b842701c20b0422b82c70b72162c2f28517099a158c2a3827308fe051a053c2bb01da021c2d082c501d60b0416380ef051a0a2c36a806d00b2201a03cc0ed0582115c1ff83fb0dca1b6c269856280ef03c40768041010e185c2d080eb05620a6405f80bb052e0a4c2d186cb0daa038c14686e10cca0d0403c800102061ada020c04108ba0b1c1db80ef00821a44072878f0782083c0e180ed0dbe03c432180eb0e660b1407082c702fe0d0403b803d014a02a42fa8001023e1da203bc0ef0d2203c432180eb0e6602fc05d8297052601e43bb878100021fdc3b4403d817a0d040bf85b90566029c05585930b2200f405c8076817b05fc06180c1017a0acc2c985910b1103960e1804101de1a4407680f10c8603ac399803f08b60db4072820d0412082c3b487810efe038c146878d0b460d042158c6d01de1a4407686df01d61ccc07084cd09b613643c48c4d080e0ef465a41c380821174163857d076d0396020844106da0394077869101da1b7c078864301d61ccc01f845b058a038415985110b2217ac1578769000215a43c481c30a510abe020844106da03940788643007e038c15783410f191106075873301da0a6414985a3051a1e021b6c0ed00821b7c07587330582115c13782750efe165c62642af81de1a4407686df01d61ccc22d80e1056614442c885eb18da070c3c48407077a012c2dc80bd00ed070e26684d7189a10342a840e581e2190c0bf80e30f19010601f80f101d6038407681df01ca0214135862b008211042228443077a0eec1e087450e8e1d3c057828b0b460abc1b681c30b750db622d80eb041a082c381871f09b631b2157c45b058a03ac2fd85f10ace13a429284cd09ae154a145c45b058a13e429340af81d603b414582910e460a342d1404181d6039404280f10c5609ac0ef82c501c203b416080af0e0600040bd820d055e168c071874d0afa0d041b6828b0e460a343a785990bea0104024858f0e3e17345d085188b3303ac07682c1058e00340a7870886db08340bd800105661b5c2c986ba855f077c10680f101d60214315817b000209ac070845d058e15dc14886d70566028c2c9804106820db2057c0eb01ca0214078862b03be00fc07080ed0582115c2ce80af055e0824107820b0e461d3c38f80e30e9a0d0414685a309f613a428087470852159c2fc858b090a165e26c856289f7116c1628526851b116c16284fb0a4d02be072808501d603b4057828d05160a4438b87230b46040e081859908a20b1c15d85968b3311441608457057615842b185390aea141c3e445978aea15cc0b484c108fe151a057c0e5010a03c4075862b015e070e0bf8598815f0394042859d01d609ac01f845b01c216ec2f880af0e3e070c3a78c6d099a136424285538aa21d420e1c0e5010a03ac070859d04d6038c3a685af0b5a16ec2f885e70582115c0e18563099f133428c40af81c20394042859d04d62e7c2cb81df009202bc03d41c381ca09ac042803f01d603b416082c7090a1d442a98551099e122c266871f0e12070c0cb81470473048411c46bb814601022cec0eb0afa1666071874c815f03ac072808508ba0b1c057857d06db12dc3a640af81ca03ac04281df01e218ac001873d009209ac07080ed0b762e7c15985c30b2e167403b89b30e8202bc1668744815f26cc07880eb080e1e4c05780170f9e33941b68bbf0fe503960ef82c501e203ac07080ed0582115c16386ad0c3e0a3c07286f50ac6166426c84d70da61bac133820b009a0ef43ca86d7023e1aea36bc00102f6335c03d459988ae0b0407680e50dea158c07586ad051e077c22e82c70de612dc378859904d2053c361459981da03c430f817f0782083c2bd84cd0af303840eec5bb0bce) (ReplayFast.packedGroup 6 0x8d40cf424388be0c2a074c47b18b902be07480ae84571204623420f85ee3282106c4c118f5082e64a8ca684070efc19f41df897a300a0eec319172d070e2308c60837705846494193831631ca0bfcc9f194d05de23c8d028237132c1b3411982360b0c08c414788fe090a089c47d1751040e2408308807f0a8401f4067854a019a072c3cd1a09030e23982f0818311cc17740bf86a2064a05ec41d18cd02ee2408134815b132c0d640a588362eba044c4210b4d021e11d8cf0810b09e415c82470289013623881f702190126209855e8083064467b403f8a7a10c42b9401b81f203ac07682c70576006c0ac816f0d3500f6020803f01e203ac07080ed01de02f42668cf90092013405d857b010e021439986910c8603041e085a3085600f4138826f015a029413a876d0efe1e4426e84950f121e1c2c38402807b013407580850e6603b4020803f017a33e406085a30532012405d80ef0d22083c1e080f10c8615ec26680e1007a1db40bb81dc807b013404280e1008203ac39980f10c86021c0778691009202ec2bd820f01da00fc05e8cf90182168c14c83c1007a1e3421584cd0906124424980bf0f0e10342aa833b187902160438049009a02ec01f80bd19f2010424180f101d60384076845d058e077c042826b041e18ac06085a30522022425a80e4811315ec0bf83410ba9021e024804d017615ec01f80bd19f2133402080f101d6038407680ef0dbe187c32c86ad0782083c06085a30856021c134826d04ce1b0c37a86d3092a137437486eb182a100a043c08901d603b402686ad008200fc05e8cf90182168c21586df051e012405d80ef0cb2083c1e080f10c3e15ec266848301c2030c0bb817f010e1b0c07280bf092612b437485eb067610242da40c38af615e2044c0eb01da010401f80bd19f2013406085a30dbe1ab41478049017603bc32c820f078215ec26680e1045634640ee808781da03c430f86df008200fc0bb817f0d861244072404d807e02f467c804108a203ac07682bb009a021c29885730b45021e01f80bd19f221ea026c049007e02f42668041090603c407685a10cca0f04107804d0c2e021c04486d90a3217742f185eb0ba61614370848f0ba20ffc2a6408981d603b4350842701e2185c2d0820f078215ec070833b07fa2e72043c0eb01da0134350842701e2185c02085a1009219941e0857b007e120c07083dd010e1b6419d85b50b7a0c3a043c04107ba03ac076804d0d42109c07886170b42012433283c10af602f4266803f0906038404385dd0bca17ac2c583410dc2123c24985d104e61552043c0410b420124332820f0782133c05e404d808216840248665041e0f042bd803f090603c407580e1010e1004312804d0ba202241ef80af0e5a123c39a834108921612057c33b001e16d42de8310811303ac0788625007e02f467c84cd0082120c07685190bc6174c2c28735091e1244396870900221f32026c0410b420124332820f078200fc05e84cd09061712024c03f017a33e402080eb01da02bc04485a1009a021c06085a3018614b402481470e5d012607584db0e3601243fe40c381d603b4020803f19f2022402680870182168c212857701e2189420085a1099a038426b84d90e5e1c6c1de804b0416040a026c0410112168401f8cf9099a120c07880eb01c203b430b86a10182109c2d185770186135c26c86db0da20fec1de820b009a040e3fe83e106de170c2df87b30b3616d401d807a818703ac07686a10532109c22d82c50ba214b41ff81030a99022601f8cf9099a0104241845b058a03ac0768089011603042d18531084a0a4406186b304da12b4081c5e90be6159c2748526818703ac07780ed0c92135c26c86a90d3a01343fe40af88b60b14293804101860324072857d03be00fc05e8cf9099a03c407580e101da044c042826b0c5602bc0bf80c10b4606ec68c823509ae13643a2871f0096082c08141bb81d603b4020803f19f2021406085a3015e09ac27481df099a120c07081bb017e12142aa85e90be217cc2dd8567041210a439185010e8d06ee07584d70e8a051e02587fc822702f402080c3019203942be803f19f203c4076861f02fe21ec07580ed008200fc67c80c10b461ab414781df099a03841158d19046a135c26c86eb0da6082c02681038a2216a40dd40e581d603b437880850e99030e01f80bd09f612e4061847908cd038e3d787ad0aca1eaa064c45d058e12d2061c0ef0d2203ac39984fd09fe1e2c036805b1009030622882bb0ae502ee02080bb0f1d02fe02080eb01da315a05ec87708da20a205dc0eb01da15aa055c0eb01de01aa054c47108cd029e2a38543098232aa04dc4bd181d01e60a8813480ef159427a403f807e010607580ed0136206a01fc0eb01da010403b808b011203bc3248451057601e401f85750a0a141c03686ab0d3e0174402403f80f2118401f82c108ae32ec43d407980f203b40208077011603c407580890c22038c357834102fe15f40778649007e0b0422b80a70ac61acc1ff826d0152168c2a182911102122435280ab077a0efc35482cd0d4502ae07580ef01da192422d80e10b6616e42f98209041e159c34f86b109d2080a054c4570582158c22882bb0aea15cc260847d0a8d029e03c80ed008201dc04580f101d6022430880e30d5e0d040bf857d01de))) (q (q (ReplayFast.packedGroup 6 0x1a7e16082bb07e200f434f825a8da7205c1aa8ce10d951b463ec883508a203c4075845d058e0aec431816f066e056435046cb81d603b404c46b98d961ae2367c37918011ae635c80eb01de01a40e5819d0342089c01e83f10d9e06cc3fe82350fd11b3e16282c1058e0aec417823510191b2e35c86c381d603b41f980988d731ae443446bb89f209a235cc0eb01de01ac034838103960d741ec8bcf00791ade0a781308d67044407e46158f320c9c3d5401b906a218c22880f101da117416382bb0fb20cdc0b781590036185400f86ce8d470f6404c468f839601a232ac26901d603b416082bb190d09a622882688c6b1f5432287de8c6703ac07786548c3703c4075861b0c6a1a3c0098623004618ca347c0f101d603b430a80230c2118d607580ed0022007c00786988c37186c00786a28c3703c407686350026186a346c387071621c2344c68d0d1213ac34746b183a6076c42c46af858a0b1c08e465583e201a2000c45b058a03c4076845d058e03bc08e82fb0f4a186432a80010d711ab60a9884a8d57016c16f46a980ba017c33046a781d603b404b46a381d603b4367801d0d4d1a863b88639003e1c4234fc0eb01da0b0415d870f190d1a763ea87d30fae109c3e8467d858a0b0416382bb0cf91a6e16082c702891a4622d845d05f519f60ab8159106518f607880ef0cfa18f400087568cd302e407586690e411a160fb83aa8d070b041638cac8ccb09543d746638f761ef43da87b70462024a321c1290fa918ae04b83f88c3f054c07e4617858a03ac16082c705761f3c3f687fd0fce1fa40a9823701721c4a2fdc3d9044e00f2082c463020a06aa2fcc431023517d608d85e3078610d41d945f18a4e30941e683628abb042c0c1810c852f157466082970ac115fe2ba857f086e046a146c4c505190a9611b823314290366152806f01b108fe11f8c788b87170c39d820904a607f22e1c1f90402094c61c8b8d0a3604ca1bbc28119650a5e1bb85c2818f0a5c063434184220d022f7c15501f917ae11883c10bd303d40cf42b3897e06b2158c2b10565179e68783368bcb120412381610269178e26583648b6f09e42db45cd890204c20f1c1e10622078c2e645dd898a07bc23885128bb7310c68980ac850b0a1404b45d79442159450f45d5863e30da0f1c1e3043601a22e9c3f90822341a06dc02d01b600c22e8c4cb0355173623181aa8b8b07b4083412f84a604ba2e1c4bd06c916fe1ca808100d116f624d8497050e16e620c855e8b6f0f0c19d45b5881e0f0c216826487ab14841ea806f00d60a940fd45af8422085c27045a988de1ad227bc4f7020109ce23e82728b1711c42c545a789860a320eec47903b909be237826e8b47089c04f45a1844e02dc04f459d87b2027a128cbf11a121cec104829b04a1166e0a986c68b2f12ec5c0420b9916082a29fc5570a7d08262388163191608242cb44f583a614c427a81008117074c1c3835d011614c22ccc47b0e75165e68481630b16327227ec33109f9164e19882f08b23155c5c5458f88da2b5a24cc5570931014602880b700e601b2272c4bb09c9102e23e840a87bf11f41ef408b811601922bdc57b17391636240847915a5162e0fa8167021906c60cf81b10a6902a625c80a88b13075c2c3c3890a0516162ab84968a671594299456b871215aa2bec47b028609040994579886e15ba2b5c1db00ed15a61c0835c8ac704dc094455587b22da2156c2ad0ae9154e11885308aa3055c41544918aae124467c44e58aae13922a6c1d516c1151e23e87c88a7b11e435a453988f61ad2298c1d3034114b61f483088a53074c61d42698576115c160825f04d1149618d83e90205145e0db82668a230e54175450782aa110a281c0b900c913f6176824305e1024e05c809288930f6422444fb8b1a17ea27cc47d1709090e67383310486333227bc1a109eb054411380ba89b711fc09a44d987d20c1226bc47d16d5133e2648b82895b334c28d449388fe1f22248c53f05430a842ba420b82c6082a247c4e509be087461241b18a9606c2244c47d17e506c60d884e4890b11bc629445f836e2a12224c30d0205111e0db819c888b09ec05844438276049a220c15717690cd619a832d04c9102e1fb8308815f102c057442784622d42206cce7081910961988ce71971108e185841d060d108611a8ade883b0bf4640845f0185105e1c982ee881b33341988c810486030a204c36b06b5101e119812a87ff02e41ff40db887a036a201c1b916210a161428132852306dc1484401864e05645da43ff871601921fec15101f90fee0ab812a87bf0fdc18543dd870a0d62109c10d042604221e0c231025108260f3810c80f70184032820900f5014e0398052877b04240868213023d0eee0fb810a80ab01541ad407f879201fa1dbc2a901b50ea61d082ee873b0444448437184c206ba1b7c30b060e10b420883f886db0c1c21783f886a3115419b43418536098a19fc2b5057e0af40fe8b9886770c2c67d8c7c86230794654810a861f0a7408642b38efa1c6402d868285630abc38e80590d090abe02f805d0cc50a4e15480de852308c40cf428f83da06aa146c1ef03550a2e0c0816e84f3103c20b830884eb0b7c62d835c84e70fc40898583061509c612981ac84df0ea41774079844e01e2136c38717a109a61fc803c84cf) (ReplayFast.packedGroup 6 0x19545ed81550fc1130618c8479092d09a61348001058a0aec30d81f9058e144c26086170db218ce28282c105761204003825f007a04cc05d83d9026e054431b863310221b1c40a46378a0a1ef436387b88c67000416282bb03f2141431980a30fd61b1c3f846338a0a03ac07680ef011e00641868d07063e0b7c02f86508c2f14144278863106a205c21384f51089130626086628a27130c22882bb08de0e7c5bc85130d3e15ca260c2c7057605bc22882c108ba0b5c19b84c101762f945bb44c188ba114416b8337058e0aec0b780010582096c34f869d0c6618dc2fd80a30c2e1fba134c001058a0aec30d81f90a0a116c228845d058e09a40b484c105ae0eb466c869d066e18dc334832710da20f40458854898309a430d84c119ce213c4228863106a109c40b44c18c361304331c001058a0aec0fc8505109e336c3684637858e0aec0b48001058a07e428287d11022205433181d30c6d130623786ba84d309a423e84c10576186c22882c108ba0b1c5bc800708de0cdc0b78c370d6d1a7634e87e08c3711c435d84c316f211c435d84c308ce0b0416382bb04b600f423c82ff0602052c674816d0c3618ca31ac39f17c5186e30d86350fa21f5411887d68d4b0e1c5ea46998272005a33fc71500b219fa33cc6270c9a003c32bc0130c01193607880ed01de189c32680110bf917ee2fd85048c472d440aa822716b606ba308c6110c45189e07680ef0cae03c40778679001a181a2fdc0b9011a17ec339461181e203ac07686110d4a0034313461181e203ac076801300221842311c0f101d603b43858699001e188a350c0ed01de193400786788d1f1b4c42e4687904620b411b880c8cfb0b1c15d8ce702dd19ce05c808e8ccb20c440882371081198e4098155103919563ea8b61109518ae01e845101d603b422b862a8c9703ac07686a28c8f000433187b08c831a3416f463d88f21272319c7bd0f6e1eec3e387b10c6308c41fd462f86b60b6c1b48bfe824f04e409345058002141230cc0eb01da195404c42e385e60b6a158c2b105c60b3c68344cf800e0b1c15d8b751746133a158c2b1018211cc1fec00108b6114462983fc85631ea400082c50576184c16082c70c320ac44034613800e0b1c15d816f16e90ac6357802300020b1415d81f90562214c00082c5057607e4011861303ae121441f42b181e203bc158461381e203ac0e986130dfa18bc00f87648c33001c3ee42b18c8218bc00186728373000416280eb058203bc0e481ab1006215c41287f103720ac21fecbf5075d001e07880eb191220e407880eb1912001c1fe802c8c27000416280f101d60aec077819703a607e433986fd0c5e016c001876705c21902282c2c505820b1c15d880687fb008c1fe44f38982000422d845108ae0eb41af85050d9d02ae00087ff07162082003c0f101d632243cf80ab04aa001c36e40ab80021e6c07880eb19121e7c3d181d30db5008634382de800f00043cd81cb03b6074c3d68d150f4500063d480010c62312c0108c8d01e203b407780ab09e6001400386130bf913ce00082c70c62312c162811709e6008464680ab0c271fac3dc44f381e203b407786130006192a055c829022203ac077868f01fd00063188021191a03ac07780010dee01ac1c080ab09e61f6c3e8835d17a20f643f28255007913ce6738000815703ac0778631000201a40e5806b070218cc37b8021191a02ac40c88210fd20d741ec835909e600f41b4836b0a2a069c0d184e3103d02ae010863101de03ac000806b07021bdc05587f506ba0f641f0803d04aa1ff2055c0210c6203ac077800100d2072c03583810dee312c16282c1058e0aec05587c30f720d7408083e102a22dd43e640ab8c7a03ac077806b004203c40768039014618641708015061a341a000c0ab0c62008464687bf102e1fcc0518631189602ac000463d81561e9407580ef0dee01ac1c08631004232343ce87a706ba0f641f08665007902ae05582dc8c631ae4429401b803618b640b87f301461efa011c023107116ae07880eb004616ac312862d003e1bea312c67d0d5916ae07880eb0c7a18c400e86fe804704444144021804200f415d82c101d603b42d5809904c211f418580ef00d2069c035802308a2117419b82e708cd16ae010803d01d603b416082bb0132096a011c021007a03c407580ed05820b1c15d802d02d2312c04c85aa804303c407582c705761b54625802102d200b2010c64706aa0fc41ec802119c61f543f282370f9e2da43d840218c8e1b5431280ab18960d5437b83f10d42132c1f982bb05820fc413081af039603c407580ef05ba0b7c08080ff17b6008c01087a1000e17fa312c0ab0daa191c62583550dee0fc41f982bb0582098435087d3106220444208237105603c407586cd0c4a008c16f46cd80420b7a350c84519c21f6443382370dad191e07580ef0e861b5462586470d420f641ae88468d4303ac077806903962f845ed87da8c8f0f641ae88368c77044407b463781e203ac350461d8c3a18dc00986468c3703c407580ed0c3618ec36f876b001a1b3236fc01d00421cfa36ec0f101d61b6e5e6802c8db305a466c46d796e220d236ac6d50cab0fcc1fb865481570e0405546d58d721b5442883d901d603bc2b4806a8dab1ae442187bd0d7220541f8885b046e20541ec8b690fe1)) (q (ReplayFast.packedGroup 6 0xb1c07781770c1219b432c86810296007401e867a8037006c025822708e60b1c0018c8d058a047c08581cb0342214a025c6a70005006e0018c8d0702000416282c70576004e0fc811d00460162004c003010600241ae868e8013002400186c30a0a006c025805d0025006e00186c3058a0b0416382bb06ba1f0a009c0030d86339c00d803901e203bc001860907ee0d7400186c30c56089c07680ef01e217f442385630c0204f4009886b0632181a004c0030d861414646804b01220024031805d80ea0172031c0630a0902461ae88508013072c00186c30122339c00d804b0a0a0d740eb81d30f8221c441b803908de042c08780ab00ea0022055c0030d860172048c0030d860d7442e405d86ba1fd2025c35d0f4d00f600687b080431b2c001401b86ba1f6a001c00300360b0415d8021110e20843e587fb00960984426803d046e1552025c01b01e200843e5882100961fec051805d10ca038c22d800108a20ecc16280eb0576322410086330236310c03dc3d9044e0242025c01b00420174432800308a2115c1fc887103720d7a010c05d10be141401080030036116c000845100ba0ecc160845705760e2c16f831f00f6098401e83d907f2077c61b87c50096116c00d800108a201741d9845700060aec1608261007a0fe40ef83d90ffa22145b4846d0d0d01ee282802107160b7c18f80030036116c000845100ba0ecc5bb8c3707b2174c0ef87c50006012c44284691101012e0018457058215842d884510576006c001857108b6000402e83b301da028c5b486ef0a5e1bb2010c01b00ba205c0558400800f120413a40038006006c02e8817015611f422d800108a20ecc65282751031000e00d845b0002114402e83b30a0a000c0038ca5004221c4432884d070e2f5407887cb01d600cc61b8151183221fa010c01b08b60004228805d0766000c652850501e203ac025868d0041012e00d845b0002114402e83b30006001c6528505108a21741c4885d0f7e0d741ec803d02ee089c32288608007006c22d800108a201741d9811704b6032428280b908fa14ac07580ef071617ec16f82dd0a0619ac18f81d103b2075c652830b186e0f6404980030146012c1ac8370800709ac07580f10c5203bc3358003077e141416082c7040601ec3868595029616b411c425b8036038a08bc50508fa006c22d800108a201741d987d90fc60e2c65282750fb5038e3e587e30ff6028c2fd40c980ba205c31685fb0fb1017607182c1022e0aec02e825b007a000400d845b08a20ac413480c885630b14163811f01c60b0408b82bb00ba096c01e8001003607f422d84510216008c02c826987e20eba071c2c1022e0aec02e825b007a0f64071405d8576000400d82c5022e07f416082c700ba097c05d8b9b0cf9017616282c70562047c085802307fa016602c805c8193006c23982b10191038e08b84510576006c2b88ce701e2000416281fd0a0a0b1c0b68ca70d3a185c31286b10c721dd4323803901c5045e00d800108b6114416282c704d20ebc267811709e6008c02cc0590a09133e2758269058a0b1c239811f0216120426787490c5513ce228800108b60ebc16282c70576080408b805d0047008c3d444eb88a2000422d801b04d20ebc26b80c880bb141407580ef189d016602c805f00ba197202cc50501d603bc33a80590e01032616282bb0002080422882c70aea05a4064851309d6176c2d5849f09e513ae15d84510aea141427586950ee6127c43a44eb88b60b1429382bb08a215d407586130e221ca4393849f09d6220a309c45b058a149c28280ef00b61a2443c45138a0a03ac07785130d161a4a279c50501d603bc279867e8b5714142d5883c8bb7141407580ef0d2a017c02e86708b57076c44145138a0a03ac077869300be017433744f38a0a03ac07786a889af0b1c15d847309e50406264810086bf0b0415d82610c5509a600d800105820b1c15d826906be118426b82610bb613ce673816d0779135e240835f84d2132c00d845b058a0b04293835f0392077c1bc846706ca137c1738c3719810d7e265801b00020b1415d85d116fe0802134c4cb0036000416282c105760fc42f1837903921744100810188fa2dfa00dc2690202006c1f88ca50bc60e7c638831909e6135a00dc10104d2006c40c851306be205a289c505070e100616f881d063e0c9c67487d080370404134801b06bf11bc26b401b803609a4080847d10da141416382bb10ba3324309883702d2100466c87da803709a408082c70576332c309816919b209a40808ccb058e0aec30981690a0a1144162845d09ae11bc19b811d00360e1c16f88390fba16ac30a410184d2131416082bb020218ac1308b79020218ac23782bb05820984228845707f20d7a1b8c2c505820b1c15d87c286bf217c43481b98a0a2f1c18f8b76820309a426282c505820aec080803d0bc6046c1308379037214245f441b984d213145bc410184d2131416082bb020211c40f78b7906e1040613480f1098a03ac16382bb0a26186c0b78cdf0a2609a42628b7908de1a4430d8151032e0b541bc835f0372072c08088388c372de4237848108a211740988cd9066e1a0c6834513857609a416082c704c205a462181cb0c2e3364289461785760b041308505058a03b416380ef0f721fb43cf87eb0cca01d432945138202) (q (ReplayFast.packedGroup 6 0x144e1548c988a1f04444d4430f931a264c1c2898e85370a6c18745058222230227dcac109e7044446a44ef82722e9a275c99d138606d44da42998532159a26bc281083d1346573846b14c9133e26581ed08b606aa25bc313007d03961e680e5186a06aa256c22300dd122e2ad84df19a2139a22ec4bb08ee14fa1e7c4c3079d116e2288c4280770ca401d445783ba03241958c3688a315740868cd304c911061cc843986ea00fa20bc31706260cbc048846f082e00fa214c46509c5108e23184e2883b0cac1834419887a00ac1494405971e2f0413d8ba4880701bc111850e880301a41cb808087fb0c9c22040258072009212ac4c904a90f3e2378634877f0d8c1788d01085e103c1e5803e875b11ec62f40ed84ee03b2047c06d016e023a1d3c3a7065e0baa1cdc15f020d095612a8383835a06940d7437d89860d941b183e3071e00fa1b8c3f306260c5c1b9803f054e0d8621c843d19e50a9e04f809904f6107a078c3f317ae0c5c5db82cf05de11941c680f0834b084405d8c971922016a0d1c1a3034a0a9a1afc47302150d76618807081bf026406f809c868304dc63f433b8236043c2f14335835e06a4232804b02650c2e0f68ca6859706b4676805a84e710a4139420388fa080a164c25f038e0a7409841f191ee07c447e42c786ea0b541b0845508a60b8415842c5892e33f424d42c188da2bfa15dc11103aa03fa158c2fb05a90abe1e2803e850b06441a640df853e037a139c4ef0acd09ae139826b15ba04fc48c42739502240c09e8a6084d704ec09c892e84d3130c1cd836684cb09dc14e803c84c7067c1ad84d10a69096e1b9803e814f12041ef83f704b2029a06ac0d5019600ac09a8ca304bd09165eb8cfb07420cc4197836104f203aa120c32702b2009a11cc3d1068a00fa116c11103aa2a72107ca7302222ad2062c22d085608c411980c509f6159a06cc0d901b9080e1f38308840308040d98402840326e40da89d083f307c4495823111f907c611b823311f1076623980c31a0210bc01f41d188c60d8a0dcc0a30ce5000e0358071079e000a0d3c0cb00d5066e2198439023505fe120828482db08dc5a8414b83aa066a0a2c1cb0bbd047623e84fc800300042e14117800212b2087c0010b6d03c6000833a81df00042da40ed80020d02075c0010bcd03a6000841c81c7000421140e180020cd2069c00104e50326000837c810f000404340c7800233c205cc001199d02be00085828157000464e40918002083a031c0011971017e000817e80bb0004074405b8002146a02cc0010489012e00082ca807f0004132403d8002098a01dc313060d008e00082eb0b6a0c2a00fc001065e099420c801e8043000418c82d505f20bdc0ee817704ca104c00fc497093a06341a6401d866230da00dc1f11a29004e0698c2c8023032c5e1800f80d6000e10a80808003000c07580ed1756000418c80030d86141400d801d001e004441b8c8d0a622142007c00f00250076000831900061b0c2828013003a3234240801f015200844288c1f10e1008600186c30a0a1a34003401f80061b0c07580ed00421a8c00f402190d611a4437401d80020c6400186c30a0a004c00d80eb01da02641ec8bbf002321ac3228846801b11c45b9400988ee3322000c003000200343258008801b03c407580111912000c646801d0a0a00841ec800d003e13d441b401f977e1412008c00301d603b400886a30011004616b845108ba0cdc683400d8a0a21441c380908003003400087b100221e6200dc01b003b1b0c001400180061b0c000801b8f82006c3df800f8a0a0e1c5f080208003006c001800108b6114416082c70d8600841d683d9028a00242828611003a007c355800e803b1414308801d00b603c4076861c803b03c407786270cae193200dc2d7002700241ec80208023141407880ef0d361f3c03a8678801f189c00886a0801b000c07580ed012e000c205802107b20aec2288573058209742828009000633a418f800108a21b0c22d80f101d633941d682c7057600b40b485dd0c810026004800d000603ac076800f109e323442287bf012e089c0948139104d003e004800d0a0a065c16280eb058203bc3f9800f033a0704157400f801200340d98826801b0e04282800d00b6003c00982c7057605a40788003058a03ac07682c108ba0b1c04c8097023e008c0a284b5007e188437d87070d2e1c1403186f88027000c00082c5058e0aec6468012801f000c28280eb01da0b1c23980c109ae0b3c04b83bd025a18446478796801b000c07580ed012e089c00186c301da03c400d8ce701de020c28280eb01c20b1c15d816d007a0fdc01f800d0cb619242fe864f0aee10a400e87990fb61f9406387b100760e0c29a859f06b610142d9400d8006186401f850500020b1407882bb01de016424184790632003c02f800d0c0a069c5bf846708de0802006c22705820b1c025800d028a1a82007c0030d8603c428282c501d60b0416382bb01de17fc33886670aee10a400780af07061f0a02cc03f058e0aec0b6822701d60b0422e80ef0592052c25b805d00b219bc32f86610ce2018e006849f0f8d017622e82c7096e03c4077860b0c02183c301860d093e122c43e405985820b1c0a582bb02da03bc025800d0cee0074321404b8f621eec00e812a807b03b407880eb0582) (ReplayFast.packedGroup 6 0x18ba283c23119b9136e49a850712650836235891c8407037410180d309b60832279c46b165d0836069846b08da2b8c3138ae48407037410184f302722d941068b57061a31c41ec8b0b04622da2106c4f302722d944e3420388fa0fb406e856709e604e45b289c7027211f42368b57061a31c41838203063e14fc59f8b3d178e0b7c28e8a0507020832279c46b08da2b9c3138aea89b704e45b28b2681bb0fb4279825501b90cf61f8809a81bb0374069897b164e184c46840dd88fa18dc236808b04ea0e0419e8983128e2244359846b02a225fc26d8177031a0374001433d88fa0b5c19e831902ee30dc0ee83d9066e0d6c1b48574867b0cf4309864788d62cd2321c46b1405190623589c48c7311ac59c463792e22c2c30988ca8c6b13241bb463388da2baa310c46b15e9104623588e487db1884121862107da0954208862512e205744c244118822189623784f8882310443098b0b02ba2cfa208c8cb02ba235a1f6c62109e6090e23e8c5507da10441988ccd0486024417544f38c6613cc30f85ef130113ce08884f30c4a2232319c8c112d2184c574462d88d625fa315c46d163518a6236846b1641188658c861d0c4211b458d862788ae0632312c13916c918864bc8613119d18762358b168c3711ac57e461988da2ca230bc32f07da2dda30ac3f108fa0cea309c1111881184651284711481183e51a846f148110fe5128473146902f605e843e8c1b058c0fe460b843e047a128cd0904a22fc40b181e503e602aa02ec47b02c62fc46518c9100b9182623d8163198e328c02e46078192137a302ca1b0c0711ac51d460188d628ca2ffc46b13b9101e0aa840681e72d9407985ee8bfb11ac524456d88da28fa21bc46d14950e7e1cf81de856701a465b806e847f2e2411f428d898a0a320dec1bd0565091e04382470ad90e7e1cf8399071a0de42cf8437007d0efe1d083bf16a517ee1c081de8bcf11ac57845df8466067a150c42d05410abe21682ae89670f1c28e83d484ef09dc12e445d8222228a1a5c43b0add04ee09d8139124d036606c806a821f130c1b2810f0a690ca622e843b06950bde17b83290965176e15f816e8b5b16b4622437d89860df41f583648b7b0d1c61b428788f213040bb82870935169e23c85bc8a7f0cac29f4287850e012201dc5a7007512ce183846105d9074667b8c37096504260e88108876f0fcc622830516aa0eda2e7c045069230da163c3e3058e0c122d3c3730aef0be416a403b8b9e00ec2d38393065e15da2e7c2e108ca0d8c37382f70b6e0d9a2d8c5b11999003e0078070843b118c2d98527057a087465f45b388c6108c2d984de8b87071c63b8b768b7f132c1c145b786e60e4a2dacc550b6311842c944218b622b342108a288b6316d42d88237160116d65178233146d16ce14185608b6308d41188ade8b5b11941b24439878610e22d5c0ab0262328c0a7c2b9029d0b862d58399071a0f9c19482e108820b522d5c399071a0f9c2d384610a8a0e641c683e707260c122d3c03b07260c0a1dbc331076d167e25e848f0826026a21bc2f705aa0d0c2a243a7981605f4602424388fa00ec62a8331199a090c21683f7074e12da1d2c3a5086d16560aa8bd88b07070427144b7805e011c61482b918390f9e18b84b68513341c1f38102814b029414440ef88f2008401d80ef02ed15de163803e8aeb0b541a283068ae330ac5dc4411999a104462a43a786620e9c18982eb072a00fa1dac37903190bc65a983a108c60bc2140c23718b106a60658bc1012e06a414083b487270fac1c9431b86360c5401f426583da02e2120c039048105962358b2482bb075427b405b82ba059402d8265026508ee0ad823b0079096e1f583e304b632122b6c23b075a00f211fc1bd047d135e12b85cf08160fdc26b809c86ef2dc45f58bda815b178c05683770139159e1c282748ac7089c1c141af835e06aa24ac287092a342a0c7c2b9031d15061938bbc847f08fc63a81e183c200f229fc333007d146618f8bbc89cb11a454b407d843e01f20c7c18f01b5087e10f8cd483fb043410983bd057207f225dc2b7023d12d665e8572892312045bb8bfb18ee1cea228c2c3057a053c21fc2c902650e4e1f1803e85d30e4c174428d851a07bc0d7c451035d07e62df807083e307e40f88917046a2482215c1f700e1076620783cb03b1008e19880228027113c009434b88ee124214cc34b008d0a56215829884e70a54139402188f20082156c43f0559124625d84908957056c1d64187830e146a150c3c7007d07160e282a0893b11ac4b5445f846204aa144c28909390d3e1e2834f007d10de1c9803e867b11ac46942a1823208920dac1b515fe1d4c537429f88da2d0a13fc4ab0a3106d613f81b3036a26fa13fc45f1335092e0d9819c831b0cf429f84e504fe12ec2ab84df043a063401e8477096a1164125852681bb10cc14f809501b905f621b82a081cf05f4073453f8aae1302125c56d0a82092c0e0450f912e143c4cf445b831a12d219ec3190b2105e60bc833d01cd0f9e21783e7065200fa165c5a703de11c422d41f584a630e4165813283cf07d40f3803c837b06f40df803c8a6b130c1b3452f884a11e401d817703ba30dc010840f01d5146e2398108876f0fcc622830508ca0cbc194836506ce037c1e1841b007d00be01783b70061))))) (q (q (q (ReplayFast.packedGroup 6 0xd8a1d4c0c101860cbc048439388d2292a19dc5790bf215ba122c3f3067503661d083bf1a020ea45ac8465065e09141f980d90725126611a8530892b06cc133426184660fea0d5c55d06be12ec619414d835605340e482b704c1121623489588897269423489a0888329ec2208aa8853f0a7c54e444182b21b1a0ccc19913cd01e623d8078887710444f3441b8822255a03cc53100f21b1a208c46b08da2cda1f6ca7b08da2c4a1f2cca30d6d0c7618e82d481b30f4c06c43d794aa11b456183b50b8d0f561ec809a8513112c14442f18632169a143c3790b3d063e18c82868307060c0c74245848a0bc21e0c3130ae908ee0b0823a87770dcc22043b787e60a9a18bc3190c790b1e18b82c683b311cc0ec43ad89020cea1abc477093103c607883b6851b11c414642f786260bda1a1c4710775007e1a2801e865b013c5394295852a2952173c235183d07d65ee81f5054630e2156c63314c90a261f282890bc50aae2368b44852b11b456142898836037a139c32d0a8909be23689c884d704e41e042598a0a03fa12bc0f3161506662368a0682472e3c20d840481eb044435980ff024603d40cc812884870e04001420d822204e407d820d025108b60658570824703dc091819e841b066407f40fb8272067409380fb01ed065623689d282d702dc2ce4153882a027a09fc46b08da2c42092c46d12e902be235846d15e5029e2fb8294814306cc4d6408f86d2063430e408d88d611b4598407388d611b44c3404f88da2c32022c43505ce0cda002c0d3008a00145454045800a01141fb83df081602bc0bb8164808b0014047801981a628e2002c019008a01cc027800507be102c1fb84d706320c5c202831f011a0284485852911dd028618f82df070e27ac4f4813d16c902365e389e280e700644ab800507be0c7c1fb8073009f00640278005800a006450d404580320014022808d0486285c20583f709ae0c5c5418a6f080a055436389e4811b00644ab8045011a011400c80051292285c31a8a15143e2d840ea8625144102361ef831f07ee01ce0a9812b0b4201ca022c019008a013e0138a64808b001400c8045142e284c50a828905f2057427a8a2104de275a022c25509ae284a00cc019008a0f7c20583f706320c5c0278405011a037418f813905be0e1c5b28a04811b01142058319004e1342027c0450032102c18c82430c3901160028045009e23ec09c8a31132a22a40d9863a809f001400c8a2b0c0611f418c841d18c211b42608557147d011602280050992188c51e404584aa00145154019808a0064205831901b9011600c802708160c6402284ef0c590116205831909a1006600c80050c5e180a013c3f7081609643928c51092a029c155854280330014027808d08160c6418b802707be0d0c0cb80f9003202840b58045032a0834208859b11e2184c44440a184d624645d388e08033102c18c8317004e0c341ef834307ee065c07c8125065e05ac022819501be028409f8139003104fe24e8019002a04fc01c88c2832b102c1ef832f07ce024418c8317004e05241a183f708fa0e5413784b102320bbc15382d3032a118c1568256824b2b6c2778978811b023447d8125145613d44ed408d91f60234092c4ef1295023651a8a2b02ba0a241ca82f90c1e0bba027c47d045a0f7c20583f7063e0c6418b804f011a009c09288df122e24a409d8bb0824b0494568402787ee102c3928c510f06009a027c40b062e0c641ef834307ee11f407c84d7009e0524022861b065e05ac20b83e701220a9c1698395055a12c408c82ef032a118c12bcc010a920f5402c83d70436138a116c005045a252c277863511f108b60028a2b04aa28c2092c139024a2d944b9408d8992095c046843b0a9104960a98073016e168c092408d9722095c5b1809e811704e45d8407382a600a2027c3f7081609643928c51013e125406680a6804f12540534005800a192404780270462109c0468129027a242a013c649000a022c04789e7011e136c48380050c92023c23e84f704ea072c1c0899f00de028c01380730332013a0a3c147007a031c1d640058c9e00120e6c319186e05dc29d8cf7092d05ee23784fc822b2ecc4ac40058c920014116408d8c5e2a82002c08f12ae023c23e852b04ea2a645b081cd000901462b38a9c804f028c1c08b69011a0d5c0284005864e31040ac82db004e00140bd81150b4a17cc13984a6845b08b432442898c2e0fb2116c08f045a12141448a66890b023c329428982ba1932116c08f045a074c2a984f516c2253a116c08f084e29fc2a6815d0c2e13dc116894512be09bc17c8091051108b60ae808f18821214116465588de2de2116c22d117515364a7854d0c4a29aa329cc090c9b2a0c3128aa88c931924326465188d229e2324c6490992023c3118a988c9f090c0478a7e8c9b023c539464b88fa159a324c25509b7023c53243ed87ce0a22101c31f16dd03762358932811f023c06e846d08d624dc3138932811f034c047820304aa2c0c23689c1165206cc5af8369031a0592047c20301ba0fb412a847d09b6022c27b827503960e0431786410c86028c04744db936e136c31bc46b1611136e23e831902ee10741ec8c610812125c2ab8b0c811f06cc5af804f06ae01cc047420381a6080c498820307da246c26d862f863205dc61b83d9063e) (ReplayFast.packedGroup 6 0x2a741c2847f04e901460288a9515260a145468c3702ee0c7c1ec814c850b120c0cc4249819e0a9a0f1cd0716ee0fbc1f34051815a120402841c78bc632c408d412383da052c62140d787e6032c15381230b5901a626781ed178a035c5e481e300d20e4404041a988160fdc153412b93be101c4f8400b8256054400541858196305c5e14169819600d40b8818502d2092415181a88297089c1fd413d88e2130c0fb83a3080500de0f680cb1786078c613400b863e00d401880b7006e018416c800a815b2a640568a73027a052c0e382158212044e18c811282130b8418c8c3702ee063c2de85b705aa1fe41428c830211071e0e38999038e04f423c814b14c6060453580a914d2002453682d706d6145c5098c3703ba063c2de8359198a0cdc1c089e103ee2f0a0e3c13d0632052c0e382150012102c1488905143205dc118855513390a4623c838d0302269c1488a20842b071c09e847905ae0b220e3c13d063211e40e385850b2216f422d41c7827a11e40a580a9042a2a540e38a92869f15941ec8536842b18bc09e41c784660d3c5e9413d952e01fc2688367029602b409e81c708fa02a40288198838f241c10a8a9e827b05240698353058e02cc0e38a1b133e241c11880a3027a1afa1c6ca910ace2ab210ac13d04290dd611a807a8023032c040800f00220ccc1d5401181960044009868500d1090e1b48327004a0d6405b824286cf02b4539414b95320d9c0a5837505c218bc52943758b960d9e0028a9f05ae006c2038a648297299454c814b00fe0a5423c82d7000a0b2613c825982ee063c1f485bd03a2116c15f855f062d052e16b801b02960a540aa84790632311422f8a1a82970b5c00d814b04b106de2348a568297001416482330a52052c261831b07460d9c1f98a9b08d2109c50e414b953611a44d08aa3036e052a1a9c3f30135069e1e981a6869f0f640bb433b88d22a8216dc2db15450c6e60389e885b711a4556425b85ae006a11ec00305a902b616b8197015a006a0bec9a714422da448740b1864e1292056c2db047a02b40588181151502c6274825b015a2a2c54f8a65133e286c54b838508d22a6c11f890702920afc16180a3027a02c436083b1184a17840f686c502fa1af427686c8847b08f416d42818aca0a0216dc28d15390a2623c827884b7135c1468a9d153e08f60568a8b1532060454b8469153602e61c2827500ee072c05c414d8aca128429984a90a961302056c0ad029a185454f414d8a560b2c11e82e1029a072c0f68a99153a279c1c58076829b132c0a6423d952e14ac1658a1b02920cec26882371532241c4cf8a9d0aca028c09e86c9088a1dba0a6c14d188502b65e283f304b6133c2f1811b015a0a241b8823d174a0c1421a80de84f30c640bb81dd07f2114c22a82790561080e0c785bd18c106061018c3680f70f845b4401b80f629540c08a7314fe001400d426d864e0b6a00dca9f14360f8400d826d13cd006e483899f16d22d9c113801b15390b9e18f8c37154902162e680bb18d6021406d418194aa01ec5398a7f000a0b9c532848119ea30e40fa8181097e074454d818f09c90b9e54c8623098a12fc54e8a9b070a11a416f85d5152d01ee03d8a8b14e6096c1f983ad015a089c54c895707f6299212dc3f30bc6046c1e1837506e2096a172c37907820df203dca8b14aa29cc54c84cb1436241c4cf80a30c4629942df807b07590b8661b831906f2077c3fc82d485a311d423342cd88f214fc18d830684e725842b2895e84b714fc1824259975a295a106c2331795082e0eb838900ed071601d8a8b038a096401d825b04160834498425b80762af212cc1c508da07ec01d8931165204e42cb8b2d042b08cc094420b807623420fdc03b0331071601d8ae08333059454540d98702057a01dc03b0742036419885930b620bac23182cd06c5060e1138b6882bf069c5e18215192207ea01dc3cf04b600ea070c411089501e60e581ae80b3057c0c1851a8077016401d800501c1010e2368ac8807700ec02182e5033100ee02c803b00f207120edc93708da241a0e2c04305ca0296208807f952e11a454d4059808600ec06c805908c218341cf829480b3036410580588087001401d80d908fe082c1eb403b807601fc052804301c30b9419640a5814a00ec03f80e105ca2ad458583ed0b2a27640b689fc81c300ec03f800515690296568807f807601fc052804305ca03840e28a0503a60b9a0e2c5290331038603f8aed03aa096453240a581b20cc417b82e1069e16d203fc03b03b6010c02cc2e50529010e06c81ff098e30841fa8c2f071a0e6403f83bb176e026c1ba82d10a4603840e2827308c20e9c052809d00b212bc021835283b700ec4f9803b15662b140ed8a24869f0fac25b42e7834208cc5a042c988222aba14ec47909f9076e1188c1e805f0d3c017403b85c20ea401d40f18902173464b829d0bb60b2206cc0d905c200ec18c81df0835036617383bf01e20b8401d80d9079e096c18c81df03b60c7622089ee83b710ec00281db16c2287c555849914ed0b961cf837903be0a1c1c6839905ca00fc18e821c85cf0b9c12dc2f705c2096c08d42e7877e0b9c170803b079e0ea452d42e7877e03c4170803b01b20ea46528a4f14ba284417389de877f0b8401d831903be104206cc2e105ee03642318b530b6e)) (q (ReplayFast.packedGroup 6 0xbf401f82f9072a08f204ec103054e107c05b809d004a089c5b688fe81d3078c17c8510801f11cc17b805f00c60cbc12d8419001e0fa4074803f01d615da12dc47300c60cbc17b824902060fa401f82f9072a0302124c3a9072a0f9a111c47312c222f402f8063122205ee0a8831f17dd008e0dd812b09020bdc1988ccd003a10940bd81e304fa118c17c82eb0046123c03f420381b6254c0fa83d909020d6c2048369150a02a41e08a87066e14cc6838c37061a2a04246801683eb040c5bb830d063e240c00b828517dd06ee06d8a7e800312040b1873b17f20cac0c98c89019631dc0bb8000825704ac0dd41eb83ba00840648258837706d453981bb14c90766077817703b200820ddc26112ad06d65368961117a24440ab8c1905ce2fba095c1b501b62a7c0dd8331003a0bdc1168a7303d61344095852911fe191452b41eb846613420ddca6f14c2101c52841b581b606ec232840d151211942068a6f14c208cc53e899b08c622c40da84b9150e30344f280cb06220044229834f080906ee06d81bb153e07ac1f483ef03ea06d65378a61036a177a0ddc0db153e07ac1ec83e907de07d45378a61037608cc22b81b083eb0cc417b847305da0be401f41eb82ee06ec198847305da004c0488304837729bc53082331502191448141b7879a142a097c16303ea2f74138812f08c207ac0258d0881b700cc056825501b6000c05682d7029e06da06dc03301b602b400680338006034c01980ad0006053c5538051067500060b1800107c9053e0c4814e836f075403f40338006034c019418989020b920a7c48105c206dc0dd40e199460382000c73b049a058c09882c3031200040834033806602b4240800300a20b9403f4033829e00ca0eac2e102e1053e056800300a311ec1708202806700cc00180ad029e01440ddc2d70445014602882db177a0c6a0a7c2d7000602b4240818b036e014416d8aaf09022eec0a880bb0b9a328c0a7825e83170fcc5f38c4519f60cdc1b083b68067000c056818b090206ec53d8a7503aa09244f18bbd17b20c7c0a880bb18d6170c0194249836e19420eac0d717ce14644f141bb83760b5c0ea8aa308d2088c55641d585ae07541118aaf00ee0e2c18d422386f212f404d81df058e2de41f583b3078e16ca0ddc481036e057416d41b786f2026c0ef82c707820fac1c8803e8317000c056818b020a293a0c5c0ad000612040828a5d14b6295c0c58a11046a23fc4cb846916d20f5452c418b81ae2f9c28c89de820b120439d816304a2328c5e280e184be0adc15c811f0375036e0cb825a80df1204111400d8902179403781630922173461c80db0656062a001ca99000600340568255000629ca006c00d151501be037859902c6182412385c504320412037c1ed02c62fc42e28461020a08642d5400d801a0214037825a810b1a9461b406f815a003402b8a7301c2120439d816304a60212006c2d7003606dc056848100de00344f1406f815a1204104828d052601bc4a841b785ae006c05681b709020b5c124808304f109260c08248836f02b40db800714f62ac455183e1010611a455684bf0ac605f20dbc1b704b50a2e0368d0a836f02b40db8249890229ec4f78a21044717940f681f5187233d45c98463022d06de0568007870a001a0a6c4bf03e901360eb83fe80072a2c026800301c303845e34051863e0c9c0a6404d80060144056804d08fe0824067c00514a9013654586a5015a12041c38d07186e09f40268a9f17a2286a026cb771a0e0c4c0f183ef00d601fa001c051000602b400280cf015a12040138005009a33244ef404d94aa11c40fb804d0686157430582b2819f12041048a5480072a2c0018050801f0a9c0814003819e000c007894513be0c9c0ac894511422fbc477400f815a065c16b80e1001e01140b8cc3703ba063c2de833680db120415a82bf02de328a022c06d036e11a445a8959008a2422036c95d14b2243445c804582b22fba007c48105ae003c078827908a2011416f838100da10bc1a883f880db120425c846704f2114468385d304fa1134219806c808b120425c846702062ddc67d827d008a0cdc226843d00db33fc04084e109fe01b2007c2d702e20fbc16f8381012a003c61b8222801f0cdc22c800e812b033404a80bb0516325a111c4811a0e078c189827d00d505c6240810316ee33ec124833681c30c9c4ab40038006279a035c4b90a3a181a001c0ad0902065c0b88263065603541998193005a001c1c0800300e2003c03581cb03d2114c111805b07f205dc081827d09ce03842238a9a84c712045bb836f0ba61134219800e82e31204065817f02e20c7c1958193005a031c0f48873178505c62408d0702e20c4c0c940cf815a120405482a3064e033c131829313e227b428b898a85271204104847103ee0134159821f0102113425a8c6484c7275c452804d02a2079e5f788f4819f0a8c0568481015201bc4f889ed17be0e0406783d907de12d40f3822704c5079e240820908e202ec0ad8161052605fc01e81e70a1a088408540cf88d205dc4f4406f815a07dc5ef8381085601bc0678223096a1432151c0ad09020824054894512ba07dc0268161127e0dac0a68caf06b20e04256850c829b257461b848480a302b40a680508523032c5e0817f082905360a68a8a850b054409b85cc829b) (ReplayFast.packedGroup 6 0x2e0058b19009611e402384710d6a0962023c04b08f2077418c8c3704b2004c22b807f07a2011c245807900b2108a025c00b0c8e036a023cc9b034d002e025800f001602a412c84108017012c009844d08a6011c005806b063230dc12c807908ae0b5411c8423091601660e082b70422086404b805880d718740074047819601ac1f7804b0016003c0488013030a11640f9822d00b20bf415f81d1008e00b4162861c8097002c00784790c3900462358200801701d4008801308a611340058319186e096422b80a905aa01e411c846309c6122c0e082b70422086402580978056041a005c00b033101fe1bd82d480f307f419f816700560162009c013066614fc1f3852c8027004c1f3830680eb11e40cc801108f2002e007846b09a22cec46989c514062c24119807500162f1a008c00f00f2032c03583ef07b202440c281e503e6004402c832b05fa0afc023802d19060b140cc82c508d62d9c59c4079819601ac230830106220046048822d08b20042035c09f054e0264184827b08c20a6c12e405984ba054a025c0b504ee025a007c023001d005610c811f009607240c88356801f2a2c00b805904aa005c0dd8059001e131432a400f80fe03e4035800f002e06ec02c807908c60e0c11380b71882143c4838b69002a0f8445e40b792c209cc62c40798a5e01e45bc400f801e286a032c38900ca05ac675405980b2001452a80170376040402c407f83760164035807f001e02dc06f83e101d6120407380e281d7253447f89df0372265a073c31f00be05444f38bb512ad02de02c806b001e06ec00b8263065e02dc06f80e708c611cc1c18997030623fa073c52f0b96017c0f682b31862087c0fc40df9422252406f88a4816f0f641f081030492284203fc22314b901ae00781bb00d60162007c01700b2003c07c81bb00fe005c044c2530706118c212407780ee11cc02f84810bca33d4031815b022e10645c9817f03c1003e0078a5480ff094c03680b719ea342c05d407784a607b4185835f02c20cd2007c059002e022400781ba80b32a2c0dd807f00b229b45098bed06d200842684059953e016403b807f01d603bc0aa80170c3e2e9c5b083fb1056081c0ba8229045e202c40785bb0bb2039c262837681cf28842eb8bbb09460c8c24380e681df05b44a440eb94ba28442a8894c80ff01fc0dd80b709a101fe02c8a55002e06ec03f80b785ee07aa03fc62300f312fc03f407780ee016453281bb00f202dc0dd816d02aa23d400e8c19147501e652e801d02aa244460c8aa480ef06ec00b805900f229b4526833100ee27842b58a6b08de03ba03cc1bb00b201e4075846f066203be2c982ed05ee0b3c26c83a481d702dc0aa8595003a243c60c8aa2816f00742e540798376016403c89df02aa00744778c1913d101e60dd8059002e01de198816880b3016400b81bb051a11cc0ec8067036a279c54e838900fe01dc25f807880cf11cc0f681ab061501660dd8017016e0a3423984fd0b260cc42328c81035e0f140f68067075e0164672842d05320c1205bc28d08e613f42c9833108ca32040d783c503da004c1d7408982c604bc2328c3880c3036c544801700c2036c00b800d12a629f445881f507b20224216843108662f242ee89e519d62a1a044c0db1162005c0068a7d1336080c481406195122984030895302ae0fec1138bb10112345c54340898aca2eec251831f090e30dc540406194c229f44cd8a891206018450b823700f501861468a8711622a2401b89e50bda01d4675835900c20f641b4836b09e202dc0bb8a850a2a026425f808909bd03a623e8005149e11cc067c7c90659030e23981870322304200bc1bb002e033c239847d0a8e0306239807f003f03bc18c8021018603041e5801e814711cc1ef83f708160cbc1d48417054e092428981fc813b13442cb82ac812b11cc08e409188e2032c0fb842b06221002022c4691501009601d84810315005e00b802381b600ec53f401794e601140118017133a2a544598955143208d43188a63120a0056051803916d2112400a4017804600940228095153e005c04e8091127e265c2878c40813b120402f80e302a20c7c5dd809d112624fc5f788e6813b145c11a83e106ea05f4054890c802f008c0128045012a22944a480df01e2284409b8159002e02746834017861a005c47a40df8902017c0718151013b0c7c0f34095808a008c04a809d01be2664318893e81bf0dd4480855111b902765098949054a0fea04aca2312c218c45364045804a008c54f804514e228541f0833100d6297c1528b51149e15a40614045804a008c035804481230dd4483406b89020cc4666836f059e0baa022c025038a008c54f80250662286c4cf823507c201145b4890116a223fa022c0c307022f42012c0db14de266c0118a171206036c544837514f9008e0dd812b004600944578951001e293c1078c40804b2a2c01181bb0256003c01288ad02ba13d445d88a11836025420b8102804b2a7c012806d05ee0274237852f01be0c7c197809107d2330401f806b0089037e23781e305f20ba204ec09d14b60c744af409d841605744ef4091865e040c20f80de804b01b424080e9063e0cbc04a810302ee0f9c153841704fa02441698395016e0bbc23180eb022a0274012890e81d712cc26f409581d20cbc17b83e9012a))) (q (q (ReplayFast.packedGroup 6 0x73c192832107b60bd42bd854e80d718c45708bf700c602841338aee80c711f46648aec80b3016445588990a0e231202cc059114e055c093888a80b30c9c31882df117e22541c28495118e332c464404d88d6236a008c04d132a0134008800300b21184238809f138211ac08489c480b3018c0268011000608d45ae82d708d62de44e489c5097a0a22026c0630022000c07c8495009a0b5c05180590c05018e00889cd0022000c026846108e20b5c04f801300b3075402c404d836601ac0cf8137044e325a008c01112820044026846d0c5a260c1da897a809b0044001804d08e211fc2b38984809b06cc23f8083033d0046008804d01a62702026c04d002206cc05b81b3033a072c018404d80220064008800300c611c405c89cb009a264205cc1b3016f11b40cf822708e202ec0b08d1103321e1459440638022018c0d98bf5092613aa031c46d17ea13e4249819d1402075c59940118006018c00840a38c060604308406388fe018c238809f8ace0206317863880c7018c113847f192e159c09b806b006207dc4e54063833e06840d981cb006211c44e58bf7138d00c608682b3043e020422683c906b90046001801108fe00c4238856704ea0e1c5044031844e325c05d813702a201ac23f846d0f92226c0ca88eb064e2fba008c0030022276c0428602802311fc001819f006211fc00182d7013a0042018c471006100463e4801080630d5416b819f036600c4187827480630e1c2c48bdf13a9000e031807500c6000c0318031001e2aac4ad88b71216017c04f8a6680c7018c0518afa816b08cc059c5e90251028e051806300622c7c106892c8147028c0318031162a02b60ea861c8147018c30e8adb013b0c6423c8d07020607741ec833706b60da41e040638062018c061847300aa18da02fc47300bd018e0318031013a048404fc1450089027623980c300aa004a031c03100c6023e23980c300aa18b2041c34100d5018e018846b08e6030c02a808309a224cc02fc05f02f6018a041c4730186234c02ac4790632008426084d30b4d00c602a803101d229ba02ac05500622bea02ac0550b2e00c431b405580620cb200fc47708e6007a018c03100aa29fa018c05512f20154018807d925a04e45d88b1880ab00c40518121008a072c239854708fa03040d082310ad9011623981ab194d00c60188afb00620274239847f019d00c6018800a8067003c4d140318062027456d403188fe00c423987c90a5e1042018c03101a6009c4de80f90c56151c58a843f011e0152018c1b31379005600b8471000212240198015008a01f40188ad280fb11ac06d4033816a00cc000801708e2162c04f80830242000400b813d002a11c40568149027601f41f18129016608dc0f889fd1376308c46640b58002005c2c58471013e005401980ad07e61802056c4c304d214d41b28bb708720cac18240158002005c2388489002e11c4000858b0062027c00a84d0813f130c04f4015815a00c406d8001041a11ac236893b06a60052056c01301b5027e23c810f07c60fac166857308b20e3c0db837c812b18dc019409188da191c1da8b3c802f005c00080d3008b04240004031820a000200bc017000200ec23680330089005e00b800101a6041401d8031027e0004069846b169e2d345798233183e283c06b85eb148900c60198a84802f005c0698000802f000400b84bd06f20b1c2d9821d0a4217c200bc001097a119c1bc84bd0136077c17f848f05aa0a5c14183c5057a149c21440158c6e0244301400b801e2a62001c00f14ed000600180950001000e00080170062000c00a800b0c310056018809e8017058c23f873b049e051c0058b7504a2118c65185570b5e138400a81068063000400b803108fe1cec25581cc8063005c000847f041200c40568b2308d62a1a056c00108fe082431c80da8063005c04c8001070a058c23f8131194631a45ea8030802f02b40018001016a005c05b8618816b027c056c017015a06ec00080b5016e18aa05ac099015b005c05a80ac816f11dc1468b89099208fc0c68557057e039427081a3002a0e6a05ac28d0002189c14f84770acd02b600b828d037618e43258000813f059400140998c3a01d60078a8280d706cc3a5824a802f005c0018165000205dc1fb8003013201d200bc06b002e000404cc099065a189c31b4099812e189c048409783b609ac156409188d61344135893280f30c5c22d84c080d7005c000806b00eb180c313856c80d7005c00081a901960f7c18f83f702ee11ac30e8bc71405005e0568017150501860078a8e808f003c555403788d624e2001c00314f9002e1108217020d0006005800d001600040b1848101c202ea009c46b16750006000800b801611cc0098037001e002c0098473053a059201bca8f053a13ca009c00b08e6164c198838119020b3c5f083048017004c023800b006d016614481648027002c009828909a1004e009800b01b60a3423580590bd60a245844059851228ea025c1390b81004e0058013008e00de144861c8027004c00582890331004e005828901b6191c06d86390016036c235860309a20a0459d400b8026011c005828d006e27fc58a8b1d071218745f08176808f01845414013808e11e418c8c3704b2004c18f82e300fd011e0cc80db0c8e036c005828d08d6104459d80b91671) (ReplayFast.packedGroup 6 0x1c00f8002800f001c0114003800e000c007895a8007000c00381ba80070094003800300ee00a40188044804b001c0dd8007004a003c50f4025804a04840228029000e009c007806113d60e2455440278396003c28189ea804b001c06d807508e6009c0038025006e298c5098a6b008a27840e58586806f11cc5bc4027800e036c53f8463000e009c01280318396003c0308033116e27ac5ca8aa8804f001c022800f1216017c45b40078006001c01386150099009e3168003000e00c40138bc5099d009e0138007000600c401b803903de310c11383fb140900c600180070596009c0018007006e00c4027804108d60134506404f8246013c02685fe809f055c1fd8237024e23ca018c4cb17120fc423e857f0a92089c1fd8090804f001c06980370062001c0268007000611b42358027008227e2013c02700b2283a01bc003000e0b2c02b8003000e00ec01b804f0062000c003806307020e2c652806507fa0152032c1df086d018e30a8bdf00aa01342358a4280ab01342358b4b009624e2027c003051a013c003800300aa091424084790c410156001800700ca0e0408d83d9009e034c02a8a2d123e06e44d840558062000c00385bf044e024c02a806280cb001c018804f01a601945ef8af680cb000c00383ad0b7e0f64113846b0126018e0268a4680ab01641c9404f88d600c402b8003000e00ec0698037009a150449c8af114860eb41ec81b9139d013601d81d4808301a4001403987e6178c01d85f506e20c12018c003000e1854018403787e6071c2fa830503360eda018c03b0159009e240806f03da009c2318383051e00dc0188219020d00c603781ed0bca00dc0558106804f01bc0f6810d02160acc10f85e5004d0066240814c800f001c4bd8007006200640208039164e000c23c82d715c2077461b8171066e12fc2de83c1098216040a581ac8083059400885570c3100c600c82d70072000c12a8030806f07b401b4025804a000a01cc00702c900de11d821b0565001e00f801901020134003801905ae000c316847906320044042894703da00dc0208463009d00de00181ed063211e42f08c75006e14ec01c85c4809b006402684610acd013e147858105aa0f0463182fa809b192c16b8041070a2f7c3234041800611e423384bf02e100e61818041170e126a003c003051a006416b800304aa00c40038638803300644bc8019011e000c264847316f618b201bc319058a320c183401f851a000a00cc01f003200dc03e8ada806f1874018c481000617940b882790956094c0de401f8032007a013c23b0669007e061847300aa007c0b28473024200a40618055004e190a014c0670005009e061847300aa0484001828d008a18e40e583890a06180c032822707f62f2c01b401f818611cc02a84d108e6000c5bc84bf003d00960f68030803f030c23980550821006600c801f0aae004200fc0190a8e11cc30e40198822007c3154011898216f403c40038006036c004c01900220d4c00c8025001211c429e4009800600240418025801218da00cc32d001300640088353004a00640088003004e11ac004802912fa08cc5e588e2805300a423c818101522612014c98904662f2c4724009801218b2013c025003225a4001897b090202a431681811309009600c802506a60042004c3f707be002419440258006009400c8011004e02cc1138233165a06641fb8cf8804f01ac23580b30466009c3178b4a804f009c0c6800906d20f7459f40278a8e11f42b38471169100960128ae10032009400184d105ae11e461b81dd03020214054833715ee27ec463891f04860f02012c0250032000c008802705ae12040548199095630dc2e781dd19ee23445938b2d165624c44e0834b066e13042b28039036618fc26e83c0804b000c00c84810152120416b8567013a18e200cc0110032000c16b80d302e211b401280d300c602ba00cc0190006004416b804d07ee05dc03940198006004416b8019005205c4046402987ee05dc04640198052000c008801905ae013c0b8846d00c711ac5a7823319ba2742027c06b08160c3434c846d127901360b88072805311b400182d7002200a40b8846b166d00a61fb8177004e02ba00cc2d700520fdc0bb8018805305c400cc46d009900460088a31002225c400c8003009e0044031401980320044001809700522c2a04bcb0501162492014c32702ae09b42a88bb101622fdc22184a70052029c0bc4019802200644b280970006004402c848112de02a42b38976812f0044092406380c62c2a027c011009d006600180110032025c04f8acf00c62b5204fc09f08d6163204fc0a90ace2b6204bc0110b1e006600c80110006016424080a908d62c24041cb0f03022c0a02cc0d3029d00660088019042a04fa00cc48100060b5c00c81dd186e0cdc22a845906fe0f0200cc13f002300644a580190022016404185eb05c21272041c0590032004400185eb12ce11ac4b58479030202a44b640598022025a00cc059013e020c0508355016608cc00c82e10bf902862b6809f8bd6020e02c801100060ab417085e700c717ec5ef40598006004402c80631472000c5158a3d00d70c9c0ab83fb17ee2f1c25380c50051018e04b806b00c617ac57040638bd6018c0d989ae80c72124266819d04ce020c0318af881072dbc1c28b671826)) (q (ReplayFast.packedGroup 6 0x1040088233004900465e5892c801f000c56d4007800e2aca006c001001300c406980228007001c002800d0006013c0dd4003801a00ec004800f0022004c00182c108da2c4c0c08b068007003400184810032006c22c8c61001a000c00c801b089a1164292857d000e00ec007801101f212042608177186e0c640c9849b00fe0504157823907a611d408c8017187e07fc26a8225018e00b401e401b8a4a14fc16683ef16ed006600680110026006c00c84c08037120400380050ab200bc00a4019801a12040038005002600d4630401380520032008c00d0006013415e8007000a00a40bb801900920042007c00d001e000a004c00d00060024007c007090200ec0028c3703ba0cac25a801f186e0cac18c84810a72115c0e182d50562126c1e283d10282108c00d850c801300240068003000e00ec0ae81b3163a30dc18f800709ea0b7c1c084f7033e072c1138c97017604dc01580f700e21172001c007001a00140278007001a00cc00180f9090230dc0ee8319066e16f402a83c08007001c0028013000e03e4036800d001e325c05d814102de0aa40a98003001a12040038005006a00dc010400f801a12e461f84cd001e001c07c806d09020014004803f0672113c67d8315096a0f646838345068e125c24d8141025a000c01a824d007a147c1e0836909ba010c0d9835b1605010e07c81190086014c112404381f2046410281cb0a12010c1ce8b6109f5010e3aa87590ec21d6c3af875d077205cc24f827e807f00342408319004100de18c800c801f00340078003003100d622a83150029003e0078033800e0014009c1710019003e01d800d801a004c0038005006618140058647001e010a019c00701f200da007c00d001e07ec06e83e100260034004800701f22da41138c9701760e0c6858463084a01b2006c00d0131004e0198007001600345fe82bb0c3a004c31c403391a611ac00788b6802712042d480a4801b0294001800d02ca036a006c0a50012001c06d8481000a003406e809509ea11ac00983751476191c50188d3048225fc148822719b9003606d80dd000e00140098009097e0e0c113807b0902053430180da801300cc320803f0902001c019846d001a002400280f9010a30dc0ee84b5138e264444b89c9002223a412080190ab2156c4a080d5136e14fc01a804709660e5c06381e90a19011e61b800d007e02140038481006600140ae89d5113a264c4768111048203f44a1815101aa00d201fc03f0c8200ca01fc9bd0077001c002804e801b2704004c00304de00ca003c007001a00ec55f4007801a001c004800d157900ee004802700b60036240800c801300241aa8000806f09540278481006e30e4044828a8013002455a800b08da2b0c1aa85cb0033006425f82550902013c18c8177002a11542078559004233bc02340098016065c0044017802e057a01cc0f5008100c600180a4803703b40d240078b92000e0ef83810062006c001852b097a0de401d8353000e026c16a83d903760bcc16e8421146a06c401c4007800614ac00384bd06f20bfc1b24039959a012c49140318062062400d803b002e015a018c0f9031212f401d847516f100be23d855b0179006e1bc8c8500360a3414380030a5600bc0df84bd091e0b842b0401b85c20de464284bd005e06fc001852b052e178c26f83c7003610b41c083e700720b5200dc19700760b8430e801a805f0de464284bd09c617441e382170a02149a001c33d000e0d4c163803f006212f41bc809b06c60bfc1f58301000600bc16a403f80620cf41bc8c6f002e0994003403180620cf45634031800a00c201cc2f305b900c601d802511b22a7c018804100b22bba018c11106f2014463780ff03a6282a011c47905c2008c170847906320b1c20e81dd031e00fc018803880b70b8414a40578012036c528402380460c6461b818f068e0082028c2bb168d00e618c8038809b01341238143018e02ea026c5cd010e325a023c247026a016c0d6400d8006082400680168087011c155801305ee0132012c005163d00861848cc3060d00561b6830880130084021800908e22fc400080250076058c00a862908e2084c00084c306f2077c1de8501057e160a021cab50b8e0084021846f0a5d010e02185c70022155c14a4043956e171c23d801103ba05dc18c80290a96104c1fc857d004e2b1c4d48085036627cc0cf822b044e050405d829102a603340b74021802e2ad401080170b8d0086010802982260142010c027002e00a417b81dd0042032414a4029802e010c1aa848103ba30dc18c833708aa16f41e08029031e015624b847509a5010e00b80570c4e010c02a4057986e0c7c00b8057135624545658abb178e27d41ba82df01b2289a02bc01703022ada021c181008501562368ab880530c6422c85bd078200a41bf404f85ee008c026c1dd01920082020c04104ae002a020c00b009a11b402781110bde2cf425f8040809f03cc49a404d911a04e45b288d4808b11e4168404197962fac07f403986e60b5201bc253026500b6068802c806b00d40168349032500c6008834d057e157a009c013153d00a623b8584804f000455e402580ba000a00ac0150005005e00b800280030004001402380420bc40e88011057e16e200fcc61031d001e17084bd06f2026c23383c1058e16cc15081de8007) (q (ReplayFast.packedGroup 3 0x1c00180fb001500160028002800f000c020800080070034003800a8003000c5328001001211ac00b40098032003c3178010800300240008007002626b44608111002a04dc07b81b315a100560048019001e00040038011000a134446086b302a202140bb831908f20c5c24d8413017e00545be89f6803300240008007000a013c2684017801200040038af11186184c4b54013802213440098017055a1344237853c802f002415684bf09a200040038005009e002400080448023002457040078b8e001c00880138c5e003a003c913000e172c560801d0116258a008c009004d003e004800f00022ada007c00f0376) (ReplayFast.packedGroup 1 0x16001c00080b5001200040058003000a00e444f4009800e000c000800b000a06cc01c888f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19267 : (runProg 6 (evenMask 217) (s19267,get4 s19267 0) p19267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h101 h116 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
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
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s19267 := ⟨⟨⟨⟨⟨⟨Z158,Z6246,Z158,Z158⟩,⟨Z1411,Z7380,Z1411,Z1411⟩,(R u48 Z2352 48),Z4736⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z6686,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1557 96),(R Z7534 u82 82),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u113 (R u101 Z2726 101) 113),Z4974⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R Z6947 u70 70) u82 82),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u101 Z1911 101),Z7704,(R u101 Z1911 101),(R u101 Z1911 101)⟩,Z3035,Z5202⟩,⟨⟨(R u96 Z1229 96),(R (R (R Z7159 u52 52) u116 116) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2189,(R u112 (R u96 Z3306 96) 112),Z5658⟩⟩,⟨⟨⟨Z310,Z6342,Z310,Z310⟩,⟨(R u96 Z1457 96),(R Z7409 u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2390 112),Z4768⟩,⟨⟨Z671,(R (R Z6765 u68 68) u82 82),Z671,Z671⟩,⟨(R u96 Z1602 96),(R (R Z7557 u82 82) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5062⟩,⟨⟨Z1042,(R Z6981 u70 70),Z1042,Z1042⟩,⟨Z1984,Z7788,Z1984,Z1984⟩,Z3094,Z5250⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R Z7210 u74 74) u82 82),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,Z2230,Z3465,(R Z5982 u68 68)⟩⟩,⟨⟨⟨Z379,Z6446,Z379,Z379⟩,⟨Z1500,(R (R Z7477 u52 52) u116 116),Z1500,Z1500⟩,(R u48 Z2457 48),Z4839⟩,⟨⟨Z739,(R (R (R Z6823 u52 52) u68 68) u116 116),Z739,Z739⟩,⟨(R u96 Z1650 96),(R (R (R Z7619 u52 52) u116 116) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2930 113),Z5096⟩,⟨⟨Z1125,(R (R (R Z7047 u52 52) u74 74) u116 116),Z1125,Z1125⟩,⟨(R u48 Z2050 48),(R (R (R Z7839 u52 52) u116 116) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3153,Z5280⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R (R (R Z7272 u52 52) u74 74) u116 116),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,(R u48 Z2261 48),Z3710,(R Z6074 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z6582,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1516,(R Z7503 u82 82),Z1516,Z1516⟩,(R u113 Z2511 113),Z4923⟩,⟨⟨Z777,(R Z6892 u70 70),Z777,Z777⟩,⟨Z1796,(R (R Z7667 u52 52) u116 116),Z1796,Z1796⟩,(R Z2994 u114 114),Z5144⟩,⟨⟨Z1185,(R Z7094 u82 82),Z1185,Z1185⟩,(R (R Z2131 u73 73) u97 97),Z3208,Z5351⟩,⟨⟨Z1388,(R Z7308 u82 82),Z1388,Z1388⟩,Z2314,Z3861,(R Z6154 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z6290,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1419 32),(R (R Z7386 u52 52) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2362 48),Z4746⟩,⟨⟨Z628,(R (R Z6715 u68 68) u70 70),Z628,Z628⟩,⟨(R u96 Z1561 96),(R Z7538 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2748,Z4996⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6954 u70 70) u82 82),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R (R Z7718 u52 52) u116 116),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,Z3045,Z5211⟩,⟨⟨(R u96 Z1238 96),Z7166,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2205,Z3335,Z5733⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z6378 u52 52) u82 82) u116 116),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1475,Z7425,Z1475,Z1475⟩,(R u48 Z2407 48),Z4778⟩,⟨⟨Z679,(R (R (R Z6787 u52 52) u68 68) u116 116),Z679,Z679⟩,⟨(R u96 Z1606 96),(R (R Z7562 u82 82) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2840,Z5066⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z6988 u70 70) u119 119),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u101 Z2004 101),(R (R Z7820 u52 52) u116 116),(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R Z3104 u116 116),Z5257⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R (R Z7221 u52 52) u74 74) u116 116),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2235,Z3564,(R (R (R Z6006 u52 52) u68 68) u116 116)⟩⟩,⟨⟨⟨Z471,(R (R Z6469 u52 52) u116 116),Z471,Z471⟩,⟨Z1504,Z7482,Z1504,Z1504⟩,(R u48 Z2471 48),Z4904⟩,⟨⟨Z749,(R Z6828 u68 68),Z749,Z749⟩,⟨(R u96 Z1657 96),Z7630,(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u113 Z2937 113),Z5101⟩,⟨⟨(R (R Z1144 u70 70) u82 82),(R Z7068 u82 82),(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R u112 Z2065 112),(R Z7844 u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3157,Z5299⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R (R (R Z7280 u52 52) u74 74) u116 116),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,(R u112 Z2275 112),Z3760,(R Z6090 u70 70)⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z6630 u52 52) u116 116),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1521 32),(R Z7509 u82 82),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u50 (R u49 Z2527 49) 50),Z4929⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R (R (R Z6911 u52 52) u70 70) u74 74) u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1812 u97 97),(R (R (R Z7674 u52 52) u116 116) u119 119),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2999,Z5160⟩,⟨⟨(R Z1196 u119 119),(R (R Z7112 u52 52) u116 116),(R Z1196 u119 119),(R Z1196 u119 119)⟩,Z2136,Z3235,Z5368⟩,⟨⟨Z1396,(R Z7315 u82 82),Z1396,Z1396⟩,(R u101 Z2330 101),Z3873,(R Z6174 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z263,Z6298,Z263,Z263⟩,⟨(R u96 Z1440 96),(R Z7398 u82 82),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2376 112),Z4751⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z6742 u52 52) u68 68) u116 116),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1576 32),(R Z7549 u82 82),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2775,Z5007⟩,⟨⟨Z992,(R (R Z6958 u70 70) u82 82),Z992,Z992⟩,⟨(R Z1948 u37 37),Z7724,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3050,Z5223⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z7182 u52 52) u74 74) u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2219,Z3395,Z5745⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6402,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1483,(R (R Z7438 u52 52) u116 116),Z1483,Z1483⟩,(R u112 Z2430 112),Z4791⟩,⟨⟨(R (R Z718 u70 70) u74 74),(R (R Z6797 u68 68) u82 82),(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1629 32),(R Z7566 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2887 u116 116) u119 119),Z5070⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R (R Z7016 u52 52) u70 70) u116 116),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u101 Z2016 101),Z7824,(R u101 Z2016 101),(R u101 Z2016 101)⟩,Z3121,Z5262⟩,⟨⟨Z1307,(R Z7236 u74 74),Z1307,Z1307⟩,Z2239,Z3615,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z6506,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1508,(R Z7492 u82 82),Z1508,Z1508⟩,(R u112 Z2476 112),Z4909⟩,⟨⟨Z764,(R (R (R Z6863 u52 52) u68 68) u116 116),Z764,Z764⟩,⟨(R u98 (R u66 Z1753 66) 98),(R (R Z7637 u52 52) u116 116),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,Z2965,Z5116⟩,⟨⟨Z1148,(R Z7084 u82 82),Z1148,Z1148⟩,(R u112 Z2076 112),Z3181,Z5305⟩,⟨⟨Z1370,(R Z7284 u74 74),Z1370,Z1370⟩,(R u112 Z2285 112),Z3764,Z6110⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z6646,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1533 32),(R Z7515 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2616 113),Z4936⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6928 u70 70) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z7678 u119 119),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5183⟩,⟨⟨(R Z1200 u119 119),(R (R Z7122 u52 52) u116 116),(R Z1200 u119 119),(R Z1200 u119 119)⟩,(R Z2162 u34 34),Z3260,Z5524⟩,⟨⟨Z1402,(R Z7319 u82 82),Z1402,Z1402⟩,(R u101 Z2338 101),Z3879,(R Z6190 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z6322,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1450 96),(R Z7404 u82 82),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2386 112),Z4758⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z6760 u68 68) u74 74) u119 119),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1582 32),(R (R (R (R Z7553 u52 52) u82 82) u116 116) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R Z2782 u114 114),Z5058⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R Z6973 u70 70),(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R u101 (R u98 Z1956 98) 101),(R (R (R Z7783 u52 52) u116 116) u119 119),(R u101 (R u98 Z1956 98) 101),(R u101 (R u98 Z1956 98) 101)⟩,(R Z3077 u52 52),Z5235⟩,⟨⟨Z1255,(R (R Z7203 u74 74) u82 82),Z1255,Z1255⟩,Z2226,Z3437,(R Z5958 u68 68)⟩⟩,⟨⟨⟨Z354,(R (R Z6426 u52 52) u116 116),Z354,Z354⟩,⟨Z1488,(R (R Z7468 u52 52) u116 116),Z1488,Z1488⟩,(R u112 Z2434 112),Z4814⟩,⟨⟨Z735,(R (R Z6803 u68 68) u82 82),Z735,Z735⟩,⟨(R u96 Z1645 96),Z7602,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u113 Z2921 113),Z5078⟩,⟨⟨Z1101,(R (R Z7027 u70 70) u119 119),Z1101,Z1101⟩,⟨Z2030,(R (R Z7835 u52 52) u116 116),Z2030,Z2030⟩,Z3133,Z5266⟩,⟨⟨Z1327,(R Z7243 u74 74),Z1327,Z1327⟩,(R u48 Z2247 48),Z3619,(R Z6050 u70 70)⟩⟩,⟨⟨⟨Z518,Z6526,Z518,Z518⟩,⟨Z1512,(R Z7498 u82 82),Z1512,Z1512⟩,(R u112 Z2481 112),Z4916⟩,⟨⟨Z772,(R (R (R Z6873 u52 52) u68 68) u116 116),Z772,Z772⟩,⟨Z1770,Z7641,Z1770,Z1770⟩,Z2985,Z5139⟩,⟨⟨Z1167,(R Z7090 u82 82),Z1167,Z1167⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3201,Z5342⟩,⟨⟨Z1379,Z7296,Z1379,Z1379⟩,Z2295,Z3832,Z6134⟩⟩,⟨⟨⟨Z590,(R (R Z6666 u52 52) u116 116),Z590,Z590⟩,⟨(R u96 Z1547 96),(R Z7519 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 (R u101 Z2713 101) 113),Z4957⟩,⟨⟨Z936,(R Z6935 u70 70),Z936,Z936⟩,⟨(R u98 Z1846 98),(R Z7684 u119 119),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3031,Z5193⟩,⟨⟨(R u32 Z1216 32),(R (R Z7139 u52 52) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u98 Z2170 98),(R u48 (R u32 Z3280 32) 48),Z5540⟩,⟨⟨Z1407,Z7338,Z1407,Z1407⟩,Z2344,Z3885,(R Z6222 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z6250,Z159,Z159⟩,⟨Z1412,(R (R Z7383 u52 52) u116 116),Z1412,Z1412⟩,(R u48 Z2359 48),Z4737⟩,⟨⟨Z618,(R Z6694 u119 119),Z618,Z618⟩,⟨(R u96 Z1558 96),(R (R Z7535 u82 82) u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2734,Z4979⟩,⟨⟨Z967,(R (R Z6950 u70 70) u82 82),Z967,Z967⟩,⟨(R u101 (R Z1918 u97 97) 101),(R (R Z7712 u52 52) u116 116),(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,Z3037,Z5203⟩,⟨⟨(R u96 Z1232 96),(R (R Z7160 u52 52) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2193,(R u112 (R u96 Z3309 96) 112),Z5694⟩⟩,⟨⟨⟨Z320,(R Z6354 u82 82),Z320,Z320⟩,⟨(R u96 Z1458 96),(R Z7410 u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2402 48),Z4769⟩,⟨⟨Z676,(R Z6777 u68 68),Z676,Z676⟩,⟨(R u96 Z1603 96),(R Z7559 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z5063⟩,⟨⟨Z1044,(R Z6983 u70 70),Z1044,Z1044⟩,⟨Z1987,Z7789,Z1987,Z1987⟩,(R Z3099 u116 116),Z5253⟩,⟨⟨Z1281,(R (R (R Z7211 u74 74) u82 82) u119 119),Z1281,Z1281⟩,Z2231,Z3467,(R Z5986 u68 68)⟩⟩,⟨⟨⟨Z389,Z6450,Z389,Z389⟩,⟨Z1501,(R Z7479 u119 119),Z1501,Z1501⟩,(R u48 Z2461 48),Z4854⟩,⟨⟨Z740,(R Z6824 u68 68),Z740,Z740⟩,⟨(R u96 Z1652 96),(R (R Z7620 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2933 113),Z5097⟩,⟨⟨Z1130,(R Z7051 u74 74),Z1130,Z1130⟩,⟨(R u112 Z2058 112),(R (R Z7840 u52 52) u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3154,Z5286⟩,⟨⟨(R Z1355 u82 82),(R Z7275 u74 74),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R u112 Z2269 112),Z3715,(R Z6076 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R Z6586 u119 119),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1517,(R Z7505 u82 82),Z1517,Z1517⟩,(R u113 Z2512 113),Z4924⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6894 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1797,Z7668,Z1797,Z1797⟩,(R Z2996 u114 114),Z5145⟩,⟨⟨Z1186,(R (R Z7101 u52 52) u116 116),Z1186,Z1186⟩,(R (R Z2133 u73 73) u97 97),Z3210,Z5353⟩,⟨⟨Z1389,(R Z7309 u82 82),Z1389,Z1389⟩,(R u101 Z2326 101),Z3862,Z6162⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R Z6293 u82 82),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1425 32),(R (R Z7387 u52 52) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2363 48),Z4747⟩,⟨⟨Z634,(R (R Z6716 u68 68) u70 70),Z634,Z634⟩,⟨(R u32 Z1573 32),(R (R (R Z7546 u52 52) u82 82) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2749,Z4998⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R (R Z6955 u70 70) u82 82) u119 119),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R (R (R Z7719 u52 52) u116 116) u119 119),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,Z3046,Z5213⟩,⟨⟨(R u96 Z1241 96),(R (R Z7174 u74 74) u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2209,Z3337,Z5738⟩⟩,⟨⟨⟨Z346,(R (R (R Z6380 u52 52) u82 82) u116 116),Z346,Z346⟩,⟨Z1476,(R (R Z7428 u52 52) u116 116),Z1476,Z1476⟩,(R u48 Z2411 48),Z4779⟩,⟨⟨Z680,(R (R Z6789 u68 68) u119 119),Z680,Z680⟩,⟨(R u96 Z1607 96),(R (R Z7563 u82 82) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R Z2865 u52 52),Z5067⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6991 u70 70),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u101 Z2007 101),(R (R Z7821 u52 52) u116 116),(R u101 Z2007 101),(R u101 Z2007 101)⟩,Z3105,Z5258⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7225 u74 74),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2236,Z3572,(R (R Z6014 u68 68) u119 119)⟩⟩,⟨⟨⟨Z472,(R Z6478 u119 119),Z472,Z472⟩,⟨Z1505,Z7486,Z1505,Z1505⟩,(R u112 Z2472 112),Z4905⟩,⟨⟨Z761,(R (R (R Z6833 u52 52) u68 68) u116 116),Z761,Z761⟩,⟨(R u96 Z1658 96),Z7632,(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2939 113),Z5104⟩,⟨⟨(R Z1145 u70 70),(R (R Z7076 u52 52) u116 116),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u112 Z2067 112),(R Z7845 u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3158,Z5302⟩,⟨⟨Z1360,(R (R (R Z7281 u52 52) u74 74) u116 116),Z1360,Z1360⟩,(R u112 Z2279 112),Z3761,(R Z6094 u70 70)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z6634,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1522 32),(R Z7510 u82 82),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u50 (R u49 Z2529 49) 50),Z4931⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6914 u70 70) u74 74),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z7675 u52 52) u116 116),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z3005,Z5173⟩,⟨⟨(R Z1197 u119 119),Z7113,(R Z1197 u119 119),(R Z1197 u119 119)⟩,Z2146,Z3236,Z5422⟩,⟨⟨Z1397,(R (R Z7316 u82 82) u119 119),Z1397,Z1397⟩,(R u101 Z2332 101),Z3874,(R Z6182 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z267,Z6302,Z267,Z267⟩,⟨(R u96 Z1444 96),(R Z7399 u82 82),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2377 112),Z4752⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z6750 u68 68) u74 74) u82 82),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1578 32),(R Z7550 u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2776,Z5043⟩,⟨⟨(R Z1014 u52 52),(R (R (R Z6965 u52 52) u70 70) u116 116),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 (R u98 Z1951 98) 101),Z7730,(R u101 (R u98 Z1951 98) 101),(R u101 (R u98 Z1951 98) 101)⟩,Z3051,Z5224⟩,⟨⟨(R u96 Z1247 96),(R Z7186 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2223,Z3397,Z5746⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6404,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1484,Z7439,Z1484,Z1484⟩,(R u112 Z2431 112),Z4799⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R (R Z6799 u68 68) u82 82),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u32 Z1642 32),(R (R Z7572 u52 52) u116 116),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2888 u116 116) u119 119),Z5071⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R (R Z7022 u52 52) u70 70) u116 116),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u101 Z2018 101),Z7830,(R u101 Z2018 101),(R u101 Z2018 101)⟩,(R (R (R Z3126 u53 53) u57 57) u189 189),Z5263⟩,⟨⟨Z1315,(R Z7239 u74 74),Z1315,Z1315⟩,Z2240,Z3616,(R (R Z6034 u70 70) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R (R Z6510 u52 52) u116 116),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1509,(R Z7494 u82 82),Z1509,Z1509⟩,(R u112 Z2477 112),Z4910⟩,⟨⟨Z765,(R (R (R Z6869 u52 52) u68 68) u116 116),Z765,Z765⟩,⟨(R u98 (R u66 Z1756 66) 98),Z7638,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,Z2978,Z5122⟩,⟨⟨Z1160,(R Z7086 u82 82),Z1160,Z1160⟩,Z2079,Z3182,Z5306⟩,⟨⟨Z1374,(R (R Z7287 u74 74) u119 119),Z1374,Z1374⟩,(R u112 Z2286 112),Z3829,Z6118⟩⟩,⟨⟨⟨Z565,(R (R Z6656 u52 52) u116 116),Z565,Z565⟩,⟨(R u32 Z1534 32),(R (R (R Z7516 u52 52) u82 82) u116 116),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2617 113),Z4940⟩,⟨⟨(R u50 Z896 50),(R Z6931 u70 70),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1818,Z7679,Z1818,Z1818⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5184⟩,⟨⟨(R u32 Z1210 32),(R Z7124 u119 119),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u98 Z2164 98),(R Z3261 u119 119),Z5526⟩,⟨⟨Z1403,(R (R Z7326 u52 52) u116 116),Z1403,Z1403⟩,(R u101 Z2339 101),Z3880,(R Z6198 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z300,(R (R Z6326 u52 52) u116 116),Z300,Z300⟩,⟨(R u96 Z1451 96),(R (R (R Z7405 u52 52) u82 82) u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2387 112),Z4760⟩,⟨⟨(R Z668 u69 69),(R (R Z6761 u68 68) u74 74),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1599 96),(R (R (R Z7554 u52 52) u82 82) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2783 u114 114),Z5059⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z6976 u52 52) u70 70) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R u101 Z1958 101),(R (R Z7784 u52 52) u116 116),(R u101 Z1958 101),(R u101 Z1958 101)⟩,(R Z3078 u52 52),Z5236⟩,⟨⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R Z7206 u74 74) u82 82),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,Z2227,Z3439,(R Z5966 u68 68)⟩⟩,⟨⟨⟨Z366,Z6430,Z366,Z366⟩,⟨Z1497,(R (R Z7474 u52 52) u116 116),Z1497,Z1497⟩,(R u112 Z2435 112),Z4817⟩,⟨⟨Z736,(R (R Z6804 u68 68) u82 82),Z736,Z736⟩,⟨(R u96 Z1646 96),Z7603,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u113 Z2924 113),Z5083⟩,⟨⟨Z1102,(R Z7028 u70 70),Z1102,Z1102⟩,⟨(R u48 Z2045 48),(R (R Z7836 u52 52) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3141,Z5267⟩,⟨⟨Z1330,(R Z7247 u74 74),Z1330,Z1330⟩,(R u48 Z2249 48),Z3620,(R Z6054 u70 70)⟩⟩,⟨⟨⟨Z519,Z6530,Z519,Z519⟩,⟨Z1513,(R Z7499 u82 82),Z1513,Z1513⟩,(R u112 Z2483 112),Z4920⟩,⟨⟨Z773,(R Z6875 u68 68),Z773,Z773⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7654 u52 52) u116 116),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2988,Z5141⟩,⟨⟨Z1175,(R (R Z7091 u82 82) u119 119),Z1175,Z1175⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3202,Z5346⟩,⟨⟨Z1380,(R (R Z7301 u52 52) u116 116),Z1380,Z1380⟩,Z2302,Z3858,Z6142⟩⟩,⟨⟨⟨Z591,(R (R Z6670 u52 52) u116 116),Z591,Z591⟩,⟨(R u96 Z1548 96),(R Z7520 u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2714 113),Z4961⟩,⟨⟨Z941,(R (R (R Z6940 u52 52) u70 70) u116 116),Z941,Z941⟩,⟨(R (R Z1869 u68 68) u116 116),(R (R Z7699 u52 52) u116 116),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,Z3032,Z5194⟩,⟨⟨(R u32 Z1218 32),(R (R Z7152 u52 52) u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u98 Z2176 98),(R u48 (R u32 Z3283 32) 48),Z5541⟩,⟨⟨Z1408,Z7341,Z1408,Z1408⟩,(R u48 Z2349 48),Z3886,(R Z6226 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,(R (R Z6270 u52 52) u116 116),Z160,Z160⟩,⟨Z1413,(R (R (R Z7384 u52 52) u116 116) u119 119),Z1413,Z1413⟩,(R u48 Z2360 48),Z4739⟩,⟨⟨Z621,Z6706,Z621,Z621⟩,⟨(R u96 Z1559 96),(R Z7536 u82 82),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u50 Z2745 50),Z4985⟩,⟨⟨Z971,(R (R Z6952 u70 70) u82 82),Z971,Z971⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z7714 u119 119),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,Z3042,Z5204⟩,⟨⟨(R u96 Z1235 96),(R (R Z7161 u52 52) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2203,(R u112 (R u96 Z3310 96) 112),Z5697⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R Z6358 u82 82),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1463,(R (R Z7417 u52 52) u116 116),Z1463,Z1463⟩,(R u48 Z2404 48),Z4773⟩,⟨⟨Z677,(R (R Z6779 u68 68) u82 82),Z677,Z677⟩,⟨(R u96 Z1604 96),(R Z7560 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5064⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),(R Z6985 u70 70),(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z1995,(R (R Z7818 u52 52) u116 116),Z1995,Z1995⟩,Z3101,Z5254⟩,⟨⟨Z1284,(R (R Z7212 u74 74) u82 82),Z1284,Z1284⟩,Z2232,Z3508,(R Z5994 u68 68)⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z6458,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨Z1502,Z7480,Z1502,Z1502⟩,(R u48 Z2466 48),Z4868⟩,⟨⟨Z747,(R (R Z6825 u68 68) u119 119),Z747,Z747⟩,⟨(R u96 Z1653 96),(R (R Z7621 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2934 113),Z5099⟩,⟨⟨(R (R Z1142 u70 70) u82 82),(R Z7054 u82 82),(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨(R u112 Z2061 112),(R (R Z7841 u52 52) u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3155,Z5293⟩,⟨⟨(R (R Z1357 u74 74) u82 82),(R (R (R Z7278 u52 52) u74 74) u116 116),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,(R u112 Z2273 112),Z3758,(R Z6082 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z6594,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1518,(R (R (R Z7506 u52 52) u82 82) u116 116),Z1518,Z1518⟩,(R u113 Z2515 113),Z4926⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6896 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1799,Z7670,Z1799,Z1799⟩,(R Z2997 u114 114),Z5146⟩,⟨⟨Z1188,Z7107,Z1188,Z1188⟩,(R (R Z2134 u73 73) u97 97),Z3222,Z5355⟩,⟨⟨Z1394,(R Z7311 u82 82),Z1394,Z1394⟩,Z2328,Z3863,Z6166⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6294 u82 82),Z261,Z261⟩,⟨(R u32 Z1430 32),(R Z7388 u119 119),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2364 48),Z4749⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R (R Z6725 u52 52) u68 68) u70 70) u116 116),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),(R Z7547 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u50 Z2752 50),Z4999⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z6956 u70 70) u82 82),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1924,(R (R Z7720 u52 52) u116 116),Z1924,Z1924⟩,Z3048,Z5216⟩,⟨⟨(R u96 Z1242 96),(R Z7179 u74 74),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2217,Z3339,Z5743⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6398 u82 82),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1477,Z7432,Z1477,Z1477⟩,(R u112 Z2428 112),Z4785⟩,⟨⟨Z681,(R (R Z6793 u68 68) u82 82),Z681,Z681⟩,⟨(R u96 Z1608 96),(R Z7564 u82 82),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R Z2866 u52 52),Z5068⟩,⟨⟨Z1070,(R (R (R Z7003 u52 52) u70 70) u116 116),Z1070,Z1070⟩,⟨Z2010,(R (R Z7822 u52 52) u116 116),Z2010,Z2010⟩,Z3108,Z5259⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R (R (R Z7232 u52 52) u74 74) u116 116),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2237,Z3589,(R Z6022 u68 68)⟩⟩,⟨⟨⟨Z475,Z6486,Z475,Z475⟩,⟨Z1506,(R Z7489 u82 82),Z1506,Z1506⟩,(R u112 Z2473 112),Z4906⟩,⟨⟨Z762,(R Z6838 u68 68),Z762,Z762⟩,⟨(R u98 Z1749 98),Z7634,(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2946,Z5106⟩,⟨⟨(R (R Z1146 u70 70) u82 82),(R Z7082 u82 82),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨(R u112 Z2073 112),Z7846,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3179,Z5303⟩,⟨⟨Z1362,(R (R (R Z7282 u52 52) u74 74) u116 116),Z1362,Z1362⟩,(R u112 Z2280 112),Z3762,(R Z6098 u70 70)⟩⟩,⟨⟨⟨(R Z561 u73 73),(R Z6638 u119 119),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1523 32),(R Z7511 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u50 (R u49 Z2531 49) 50),Z4932⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6915 u70 70) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7676 u52 52) u116 116),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z3006,Z5181⟩,⟨⟨(R Z1198 u119 119),Z7116,(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R Z2158 u34 34),Z3250,Z5459⟩,⟨⟨Z1400,(R Z7317 u82 82),Z1400,Z1400⟩,(R u101 Z2335 101),Z3875,(R Z6184 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z6306,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1445 96),(R Z7400 u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2378 112),Z4754⟩,⟨⟨Z660,(R (R Z6752 u68 68) u74 74),Z660,Z660⟩,⟨(R u32 Z1579 32),(R Z7551 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2780,Z5046⟩,⟨⟨(R Z1015 u52 52),(R Z6969 u70 70),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1953 101),(R (R Z7776 u52 52) u116 116),(R u101 Z1953 101),(R u101 Z1953 101)⟩,Z3052,Z5229⟩,⟨⟨Z1250,(R (R (R Z7196 u52 52) u74 74) u116 116),Z1250,Z1250⟩,Z2224,Z3432,(R Z5887 u74 74)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6414,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1485,(R (R Z7455 u52 52) u116 116),Z1485,Z1485⟩,(R u112 Z2432 112),Z4805⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z6801 u68 68) u82 82),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1643 96),(R (R Z7582 u52 52) u116 116),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2891 u116 116) u119 119),Z5072⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R (R (R Z7023 u52 52) u70 70) u116 116) u119 119),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2021,(R (R (R Z7833 u52 52) u116 116) u119 119),Z2021,Z2021⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5264⟩,⟨⟨Z1316,(R Z7241 u74 74),Z1316,Z1316⟩,Z2241,Z3617,(R Z6038 u70 70)⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R Z6518 u119 119),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1510,(R (R (R Z7495 u52 52) u82 82) u116 116),Z1510,Z1510⟩,(R u112 Z2478 112),Z4911⟩,⟨⟨Z767,(R (R (R (R Z6870 u52 52) u68 68) u116 116) u119 119),Z767,Z767⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7639 u119 119),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,Z2979,Z5127⟩,⟨⟨Z1161,(R Z7088 u82 82),Z1161,Z1161⟩,Z2083,Z3184,Z5327⟩,⟨⟨Z1375,(R (R Z7288 u74 74) u119 119),Z1375,Z1375⟩,(R u112 Z2287 112),Z3830,Z6122⟩⟩,⟨⟨⟨Z567,(R (R (R Z6658 u52 52) u116 116) u119 119),Z567,Z567⟩,⟨(R u32 Z1535 32),(R Z7517 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R Z2626 u116 116) u119 119),Z4946⟩,⟨⟨(R u50 Z901 50),(R (R Z6932 u70 70) u82 82),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1827,Z7680,Z1827,Z1827⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5185⟩,⟨⟨(R u32 Z1212 32),Z7125,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u98 Z2167 98),(R Z3262 u119 119),Z5531⟩,⟨⟨Z1404,Z7330,Z1404,Z1404⟩,Z2340,Z3881,(R Z6206 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z308,(R Z6334 u119 119),Z308,Z308⟩,⟨(R u96 Z1452 96),(R Z7406 u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2388 112),Z4762⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6762 u68 68) u74 74),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1600 96),(R (R (R Z7555 u52 52) u82 82) u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R Z2785 u114 114),Z5060⟩,⟨⟨(R (R Z1040 u68 68) u116 116),(R Z6977 u70 70),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u98 Z1962 98),(R (R Z7785 u52 52) u116 116),(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3081,Z5241⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R Z7208 u74 74) u82 82),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,Z2228,Z3456,(R Z5970 u68 68)⟩⟩,⟨⟨⟨Z377,(R Z6434 u119 119),Z377,Z377⟩,⟨Z1498,(R (R (R Z7475 u52 52) u116 116) u119 119),Z1498,Z1498⟩,(R u112 Z2436 112),Z4818⟩,⟨⟨Z737,(R (R Z6805 u68 68) u82 82),Z737,Z737⟩,⟨(R u96 Z1648 96),(R (R Z7612 u52 52) u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2927 113),Z5090⟩,⟨⟨Z1105,(R (R Z7031 u70 70) u119 119),Z1105,Z1105⟩,⟨(R u48 Z2047 48),(R (R (R Z7837 u52 52) u116 116) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3147,Z5272⟩,⟨⟨Z1337,(R (R (R Z7259 u52 52) u74 74) u116 116),Z1337,Z1337⟩,(R u48 Z2255 48),Z3672,(R Z6058 u70 70)⟩⟩,⟨⟨⟨Z522,Z6574,Z522,Z522⟩,⟨Z1514,(R Z7500 u82 82),Z1514,Z1514⟩,(R u112 Z2485 112),Z4921⟩,⟨⟨Z774,(R (R Z6887 u70 70) u82 82),Z774,Z774⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7655,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2991,Z5142⟩,⟨⟨Z1177,(R Z7092 u82 82),Z1177,Z1177⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3206,Z5348⟩,⟨⟨Z1383,Z7302,Z1383,Z1383⟩,Z2305,Z3859,(R (R Z6146 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z612 u68 68) u74 74),(R Z6674 u119 119),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1549 96),(R Z7532 u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u113 (R u101 Z2724 101) 113),Z4971⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6945 u70 70),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u101 Z1899 101),Z7700,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3033,Z5196⟩,⟨⟨(R u32 Z1219 32),Z7157,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u98 Z2179 98),(R u48 (R u32 Z3284 32) 48),Z5592⟩,⟨⟨Z1409,Z7352,Z1409,Z1409⟩,(R u48 Z2350 48),Z4733,(R Z6230 u74 74)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,(R (R Z6272 u52 52) u116 116),Z161,Z161⟩,⟨(R u32 Z1418 32),(R (R Z7385 u52 52) u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2361 48),Z4742⟩,⟨⟨Z622,Z6710,Z622,Z622⟩,⟨(R u96 Z1560 96),(R Z7537 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u50 Z2747 50),Z4992⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R (R (R Z6953 u52 52) u70 70) u82 82) u116 116),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),Z7715,(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,Z3043,Z5207⟩,⟨⟨(R u96 Z1236 96),Z7164,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2204,Z3333,Z5720⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R Z6366 u82 82),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1466,Z7421,Z1466,Z1466⟩,(R u48 Z2405 48),Z4775⟩,⟨⟨Z678,(R Z6781 u68 68),Z678,Z678⟩,⟨(R u96 Z1605 96),(R (R Z7561 u82 82) u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5065⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6987 u70 70),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1996,(R (R (R Z7819 u52 52) u116 116) u119 119),Z1996,Z1996⟩,(R Z3103 u116 116),Z5255⟩,⟨⟨Z1293,(R (R Z7213 u74 74) u82 82),Z1293,Z1293⟩,Z2233,Z3510,(R Z6002 u68 68)⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z6466,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1503,Z7481,Z1503,Z1503⟩,(R u48 Z2467 48),Z4870⟩,⟨⟨Z748,(R Z6827 u68 68),Z748,Z748⟩,⟨(R u96 Z1655 96),(R (R Z7622 u52 52) u116 116),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2936 113),Z5100⟩,⟨⟨(R Z1143 u82 82),(R (R Z7062 u52 52) u116 116),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u112 Z2064 112),(R (R Z7842 u52 52) u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3156,Z5298⟩,⟨⟨(R (R Z1358 u74 74) u82 82),(R (R (R (R Z7279 u52 52) u74 74) u116 116) u119 119),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,(R u112 Z2274 112),Z3759,(R (R Z6086 u70 70) u119 119)⟩⟩,⟨⟨⟨Z557,Z6598,Z557,Z557⟩,⟨(R u32 Z1520 32),(R (R Z7508 u82 82) u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z4928⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1808,(R (R Z7673 u52 52) u116 116),Z1808,Z1808⟩,(R Z2998 u114 114),Z5147⟩,⟨⟨Z1191,Z7111,Z1191,Z1191⟩,(R (R Z2135 u73 73) u97 97),Z3234,Z5357⟩,⟨⟨Z1395,(R (R (R Z7314 u52 52) u82 82) u116 116),Z1395,Z1395⟩,(R u101 Z2329 101),Z3864,(R Z6170 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z262,(R Z6295 u82 82),Z262,Z262⟩,⟨(R u32 Z1432 32),Z7389,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2375 112),Z4750⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R (R Z6730 u68 68) u70 70),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1575 32),(R (R Z7548 u82 82) u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2774,Z5001⟩,⟨⟨Z989,(R (R Z6957 u70 70) u82 82),Z989,Z989⟩,⟨(R (R Z1945 u34 34) u37 37),(R (R Z7721 u52 52) u116 116),(R (R Z1945 u34 34) u37 37),(R (R Z1945 u34 34) u37 37)⟩,Z3049,Z5217⟩,⟨⟨(R u96 Z1244 96),(R Z7181 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2218,Z3394,Z5744⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z6400 u82 82),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1481,Z7435,Z1481,Z1481⟩,(R u112 Z2429 112),Z4787⟩,⟨⟨Z697,(R (R Z6795 u68 68) u82 82),Z697,Z697⟩,⟨(R u32 Z1628 32),(R Z7565 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2882,Z5069⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7004 u70 70),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u101 Z2014 101),(R Z7823 u119 119),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3109,Z5261⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R (R Z7234 u74 74) u119 119),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,Z2238,Z3614,(R Z6026 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z6498,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1507,(R Z7490 u82 82),Z1507,Z1507⟩,(R u112 Z2474 112),Z4907⟩,⟨⟨Z763,(R (R (R Z6850 u52 52) u68 68) u116 116),Z763,Z763⟩,⟨(R u98 (R u66 Z1751 66) 98),Z7636,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,Z2959,Z5107⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R Z7083 u82 82),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u112 Z2074 112),Z7847,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3180,Z5304⟩,⟨⟨Z1364,(R (R Z7283 u74 74) u119 119),Z1364,Z1364⟩,(R u112 Z2281 112),Z3763,(R Z6102 u74 74)⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z6642,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1531 32),(R Z7513 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2615 113),Z4933⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6918 u70 70) u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7677 u52 52) u116 116),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z3018,Z5182⟩,⟨⟨(R Z1199 u119 119),Z7121,(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2159,(R Z3258 u119 119),Z5463⟩,⟨⟨Z1401,(R Z7318 u82 82),Z1401,Z1401⟩,(R u101 Z2336 101),Z3878,(R Z6186 u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z6314,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1446 96),(R Z7402 u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2385 112),Z4757⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R (R (R Z6758 u52 52) u68 68) u74 74) u116 116),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),(R (R (R Z7552 u52 52) u82 82) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2781 u114 114),Z5057⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6971 u70 70),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u101 (R u98 Z1955 98) 101),(R (R Z7782 u52 52) u116 116),(R u101 (R u98 Z1955 98) 101),(R u101 (R u98 Z1955 98) 101)⟩,Z3075,Z5230⟩,⟨⟨Z1254,(R (R Z7202 u74 74) u82 82),Z1254,Z1254⟩,Z2225,Z3434,(R (R Z5954 u68 68) u70 70)⟩⟩,⟨⟨⟨Z353,Z6422,Z353,Z353⟩,⟨Z1486,Z7460,Z1486,Z1486⟩,(R u112 Z2433 112),Z4807⟩,⟨⟨Z724,(R (R (R Z6802 u68 68) u82 82) u119 119),Z724,Z724⟩,⟨(R u96 Z1644 96),(R (R Z7599 u52 52) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z2892 u116 116),Z5077⟩,⟨⟨Z1095,(R (R (R Z7024 u52 52) u70 70) u116 116),Z1095,Z1095⟩,⟨(R Z2028 u119 119),(R (R Z7834 u52 52) u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5265⟩,⟨⟨Z1317,(R (R (R Z7242 u52 52) u74 74) u116 116),Z1317,Z1317⟩,(R u48 Z2243 48),Z3618,(R Z6042 u70 70)⟩⟩,⟨⟨⟨Z512,Z6522,Z512,Z512⟩,⟨Z1511,(R Z7496 u82 82),Z1511,Z1511⟩,(R u112 Z2480 112),Z4912⟩,⟨⟨Z771,(R (R (R Z6872 u52 52) u68 68) u116 116),Z771,Z771⟩,⟨Z1765,Z7640,Z1765,Z1765⟩,Z2984,Z5133⟩,⟨⟨Z1164,(R (R (R Z7089 u52 52) u82 82) u116 116),Z1164,Z1164⟩,Z2084,Z3189,Z5332⟩,⟨⟨Z1376,(R Z7293 u82 82),Z1376,Z1376⟩,Z2292,Z3831,Z6126⟩⟩,⟨⟨⟨Z588,(R (R Z6662 u52 52) u116 116),Z588,Z588⟩,⟨(R u96 Z1546 96),(R (R Z7518 u82 82) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u113 Z2712 113),Z4952⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z6934 u70 70),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R u98 Z1845 98),(R Z7683 u119 119),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3026,Z5186⟩,⟨⟨(R u32 Z1215 32),Z7126,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2168,(R u48 (R u32 Z3274 32) 48),Z5537⟩,⟨⟨Z1406,(R (R Z7337 u52 52) u116 116),Z1406,Z1406⟩,(R u101 Z2341 101),Z3884,(R Z6214 u74 74)⟩⟩⟩,⟨⟨⟨⟨Z309,Z6338,Z309,Z309⟩,⟨(R u96 Z1456 96),(R (R Z7407 u82 82) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2389 112),Z4763⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6763 u68 68) u74 74),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1601 96),(R (R (R Z7556 u52 52) u82 82) u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2796,Z5061⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z6980 u70 70),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨Z1977,(R (R Z7786 u52 52) u116 116),Z1977,Z1977⟩,Z3082,Z5242⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,Z2229,Z3460,(R Z5978 u68 68)⟩⟩,⟨⟨⟨Z378,Z6442,Z378,Z378⟩,⟨Z1499,(R (R Z7476 u52 52) u116 116),Z1499,Z1499⟩,(R u112 Z2437 112),Z4837⟩,⟨⟨Z738,(R Z6822 u68 68),Z738,Z738⟩,⟨(R u96 Z1649 96),(R (R Z7618 u52 52) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2928 113),Z5091⟩,⟨⟨Z1114,(R (R Z7039 u74 74) u82 82),Z1114,Z1114⟩,⟨(R u48 Z2048 48),(R (R (R Z7838 u52 52) u116 116) u119 119),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3152,Z5277⟩,⟨⟨Z1340,(R Z7262 u74 74),Z1340,Z1340⟩,(R u48 Z2260 48),Z3708,(R Z6066 u70 70)⟩⟩,⟨⟨⟨Z531,(R (R Z6578 u52 52) u116 116),Z531,Z531⟩,⟨Z1515,(R Z7501 u82 82),Z1515,Z1515⟩,(R u112 Z2487 112),Z4922⟩,⟨⟨Z775,(R Z6890 u70 70),Z775,Z775⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7659,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R Z2993 u114 114),Z5143⟩,⟨⟨Z1180,(R Z7093 u82 82),Z1180,Z1180⟩,Z2110,Z3207,Z5349⟩,⟨⟨Z1385,(R Z7307 u82 82),Z1385,Z1385⟩,Z2311,Z3860,Z6150⟩⟩,⟨⟨⟨(R (R Z613 u68 68) u74 74),Z6682,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1556 96),(R (R (R Z7533 u52 52) u82 82) u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2725 113),Z4973⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z6946 u70 70) u82 82),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u101 Z1905 101),Z7702,(R u101 Z1905 101),(R u101 Z1905 101)⟩,Z3034,Z5200⟩,⟨⟨(R u32 Z1221 32),(R (R Z7158 u52 52) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2185 u74 74),(R u112 (R u96 Z3300 96) 112),Z5603⟩,⟨⟨Z1410,(R (R Z7364 u52 52) u116 116),Z1410,Z1410⟩,(R u48 Z2351 48),Z4734,Z6234⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19267 ok19267)
