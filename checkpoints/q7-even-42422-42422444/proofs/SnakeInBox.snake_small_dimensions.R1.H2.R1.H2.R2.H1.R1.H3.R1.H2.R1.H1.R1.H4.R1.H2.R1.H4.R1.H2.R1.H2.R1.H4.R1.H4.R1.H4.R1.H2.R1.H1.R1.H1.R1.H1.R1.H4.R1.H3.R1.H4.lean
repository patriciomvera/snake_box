import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29206 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 8855247897879028072492) (lf 1204363) (lf 1204363)) (node (lf 31889461510195) (lf 93467145748516) (lf 31889461510195) (lf 31889461510195)) (node (lf 6040502355) (lf 747675610448707598) (lf 6040502355) (lf 6040502355)) (node (lf 2089087) (lf 909820590465564714) (lf 2089087) (lf 2089087))) (node (node (lf 9731956877) (lf 9372026952319524274228) (lf 9731956877) (lf 9731956877)) (node (lf 33539064487963) (lf 1157560355573907498) (lf 33539064487963) (lf 33539064487963)) (node (lf 52232909905995) (lf 1071950177184858132) (lf 52232909905995) (lf 52232909905995)) (lf 3440955)) (node (node (lf 85837127663781805736280076) (lf 8043744299713359953998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516153) (lf 8781289767206029213708) (lf 516153) (lf 516153)) (node (lf 106390194915959185433296928) (lf 765696606296424474) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 5829873772398985314328)) (node (node (lf 102266259726474) (lf 1157516373229092878) (lf 102266259726474) (lf 102266259726474)) (node (lf 59928551710733) (lf 9224173754562449391628) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305913909) (lf 108858631045156) (lf 66528305913909) (lf 66528305913909)) (lf 7822230222052832739358))) (node (node (node (lf 13624254603) (lf 7896125292435443646508) (lf 13624254603) (lf 13624254603)) (node (lf 64324987412517) (lf 115457378631716) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368595) (lf 9076689875064563744782) (lf 14564368595) (lf 14564368595)) (node (lf 9445881518900173848766) (lf 891810589734125618) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 3557007381) (lf 9150566945342316298294) (lf 3557007381) (lf 3557007381)) (node (lf 105015911276715) (lf 141300532576326) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003407855819) (lf 1071965570347876372) (lf 138003407855819) (lf 138003407855819)) (lf 3490125)) (node (node (lf 12819095695) (lf 9372081013107238862932) (lf 12819095695) (lf 12819095695)) (node (lf 2105529) (lf 1125976880844013580) (lf 2105529) (lf 2105529)) (node (lf 66528037642313) (lf 9076689881661633511450) (lf 66528037642313) (lf 66528037642313)) (lf 6862900449926877265948)) (node (node (lf 1433647) (lf 141298384551956) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 945832894810177548) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672183) (lf 115456506216484) (lf 140204444672183) (lf 140204444672183)) (lf 9298140884738121613342))) (node (node (node (lf 112709673787531) (lf 9298276000423524368428) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437260579666835947558) (lf 141303753916452) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 16577667287) (lf 84670180179988) (lf 16577667287) (lf 16577667287)) (node (lf 3547567) (lf 9224443991430813040690) (lf 3547567) (lf 3547567))) (node (node (lf 117659959279768) (lf 9298122885732774887482) (lf 117659959279768) (lf 117659959279768)) (node (lf 8389107765) (lf 141301337882706) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 1126015363751493652) (lf 6241820701) (lf 6241820701)) (lf 3506545)) (node (node (lf 30239724216359) (lf 9372081028500401651824) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393167559) (lf 891789696731217932) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 765703198936973348) (lf 1957999) (lf 1957999)) (lf 6862999529118679597084)) (node (node (lf 105015105904807) (lf 7784898580) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491851) (lf 945833992576466958) (lf 131406606491851) (lf 131406606491851)) (node (lf 113643749955257345633878072) (lf 1126035154961088548) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8855274917277769089064))) (node (node (node (lf 113809185431691) (lf 9150548926545760272430) (lf 113809185431691) (lf 113809185431691)) (node (lf 8120639541) (lf 1071947979437228070) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 801731996492808212) (lf 8120901717) (lf 8120901717)) (node (lf 3408159) (lf 945866980207509578) (lf 3408159) (lf 3408159))) (node (node (lf 87421711769747) (lf 9150548940839411433544) (lf 87421711769747) (lf 87421711769747)) (node (lf 8523341883) (lf 137449758998636) (lf 8523341883) (lf 8523341883)) (node (lf 6376054815) (lf 945840589646364698) (lf 6376054815) (lf 6376054815)) (lf 3441023)) (node (node (lf 10920940896786848227366) (lf 1157536164304470028) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 50033081294923) (lf 7305676342096147333132) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144046262788145326) (lf 93465736462372) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 8043708243428550230044)) (node (node (lf 7583703085) (lf 1157533966220705818) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 9076491716680959082510) (lf 7583965257) (lf 7583965257)) (node (lf 139654890217658) (lf 945847188998209574) (lf 139654890217658) (lf 139654890217658)) (lf 9298140890235679752232)))) (node (node (node (node (lf 303125) (lf 9371765739143089799212) (lf 303125) (lf 303125)) (node (lf 102816619602099) (lf 97865192325156) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410953375891) (lf 765690008958222350) (lf 120410953375891) (lf 120410953375891)) (node (lf 115457138711704186634747998) (lf 9224281857446180896810) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14026940557) (lf 8043618185729653817398) (lf 14026940557) (lf 14026940557)) (node (lf 34638576050203) (lf 1157536166854606898) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626072694859) (lf 891810587452260372) (lf 67626072694859) (lf 67626072694859)) (lf 3440961)) (node (node (lf 990895282853224602) (lf 9371909873022863589454) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788214909369626001440) (lf 76968230027276) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 801725403047018522) (lf 2105567) (lf 2105567)) (lf 8043492068447412797464)) (node (node (lf 59926403964965) (lf 1157533965415399438) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724082829) (lf 891789699281633292) (lf 114912724082829) (lf 114912724082829)) (node (lf 65978550091828) (lf 1107994367903711268) (lf 65978550091828) (lf 65978550091828)) (lf 8043618172535514284062))) (node (node (node (lf 11476885643) (lf 9371864818334892130348) (lf 11476885643) (lf 11476885643)) (node (lf 103366442524850) (lf 17247830052) (lf 103366442524850) (lf 103366442524850)) (node (lf 48934106587207) (lf 78073111052302) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056889) (lf 909824988243640370) (lf 1056889) (lf 1056889))) (node (node (lf 12282175635) (lf 9372062982216054931510) (lf 12282175635) (lf 12282175635)) (node (lf 138001260109995) (lf 108862456627270) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029675210) (lf 945866977925742612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359063)) (node (node (lf 270365) (lf 9150666042126304673878) (lf 270365) (lf 270365)) (node (lf 9445588753034933305504) (lf 6567734521552385032204) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 65978214719560) (lf 945840591123136538) (lf 65978214719560) (lf 65978214719560)) (lf 8855148809891132719132)) (node (node (lf 34637770743847) (lf 97867339808788) (lf 34637770743847) (lf 34637770743847)) (node (lf 52232104501263) (lf 1107962482066784268) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654621749430) (lf 7785480228) (lf 139654621749430) (lf 139654621749430)) (lf 8855211866882985787432))) (node (node (node (lf 918828891648401546) (lf 9150404811357684154414) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 135802102669491) (lf 1157518573862993958) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134471) (lf 93461307228180) (lf 14430134471) (lf 14430134471)) (node (lf 3457297) (lf 909835983628353606) (lf 3457297) (lf 3457297))) (node (node (lf 10330573028833030774804) (lf 9298140900131284402234) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12685107373) (lf 1157560358258262098) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 130849266565140) (lf 14832853197) (lf 14832853197)) (lf 3449251)) (node (node (lf 100617059377319) (lf 17247862817) (lf 100617059377319) (lf 100617059377319)) (node (lf 14362984647) (lf 76973061996556) (lf 14362984647) (lf 14362984647)) (node (lf 69826438094895) (lf 945847186716147748) (lf 69826438094895) (lf 69826438094895)) (lf 6863008536317934354460)) (node (node (lf 131403384971407) (lf 141303753916436) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 78073110364174) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056315) (lf 7305712385186817523750) (lf 2056315) (lf 2056315)) (lf 7600959370658021179432))) (node (node (node (lf 113811198828687) (lf 9372062977818008420398) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416639157) (lf 1157560355305472038) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 91266444738580) (lf 14564384981) (lf 14564384981)) (node (lf 3522857) (lf 1126010965705195594) (lf 3522857) (lf 3522857))) (node (node (lf 120409073885339) (lf 9372062992111659581512) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 1126030759531855982) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 84670180261914) (lf 17114587355) (lf 17114587355)) (lf 6346382602065745772560)) (node (node (lf 101166882300070) (lf 88520082227212) (lf 101166882300070) (lf 101166882300070)) (node (lf 6040436811) (lf 8781415867995595816972) (lf 6040436811) (lf 6040436811)) (node (lf 62129856946257) (lf 1125993373518610468) (lf 62129856946257) (lf 62129856946257)) (lf 9298140883638609985564)) (node (node (lf 11879702701) (lf 141297579819034) (lf 11879702701) (lf 11879702701)) (node (lf 16174948559) (lf 891790796242845710) (lf 16174948559) (lf 16174948559)) (node (lf 2072701) (lf 7453286339975785627690) (lf 2072701) (lf 2072701)) (lf 9372026945722454507560)))) (node (node (node (node (lf 13490266265) (lf 8855274919476792344620) (lf 13490266265) (lf 13490266265)) (node (lf 100067639189650) (lf 108860308766756) (lf 100067639189650) (lf 100067639189650)) (node (lf 119860996235410) (lf 801718805977251854) (lf 119860996235410) (lf 119860996235410)) (node (lf 140204578889967) (lf 9076743933653255077930) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1728659) (lf 9371846809433940754486) (lf 1728659) (lf 1728659)) (node (lf 67623924949035) (lf 1157555958064201778) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357961242) (lf 97863783038996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 34636696870927) (lf 9371927887421373104206) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 891789696731086860) (lf 1564833) (lf 1564833)) (node (lf 2105565) (lf 9076599809669085937690) (lf 2105565) (lf 2105565)) (lf 9371864807339775852568)) (node (node (lf 90673421238059478307602444) (lf 1157555955648282638) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832738445) (lf 9224263826554996965388) (lf 14832738445) (lf 14832738445)) (node (lf 69827109511223) (lf 111057922768932) (lf 69827109511223) (lf 69827109511223)) (lf 9371783745845017919518))) (node (node (node (lf 1155085) (lf 8855401020266358947884) (lf 1155085) (lf 1155085)) (node (lf 12617949362) (lf 130852689133604) (lf 12617949362) (lf 12617949362)) (node (lf 65427317907539) (lf 765696601867108372) (lf 65427317907539) (lf 65427317907539)) (node (lf 2105593) (lf 9224281861844227407922) (lf 2105593) (lf 2105593))) (node (node (lf 14429905049) (lf 8043699252721969889338) (lf 14429905049) (lf 14429905049)) (node (lf 9224227824150620029098) (lf 141300801011786) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224362949183415074970) (lf 111058459639828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3408225)) (node (node (lf 1319069) (lf 9372081014206750490710) (lf 1319069) (lf 1319069)) (node (lf 1745101) (lf 693631315676971020) (lf 1745101) (lf 1745101)) (node (lf 68727060930637) (lf 9076743924857162055706) (lf 68727060930637) (lf 68727060930637)) (lf 6420241642551826022428)) (node (node (lf 61026049810447) (lf 111061479538708) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405666967755) (lf 1125976880844800012) (lf 131405666967755) (lf 131405666967755)) (node (lf 2039929) (lf 7785512996) (lf 2039929) (lf 2039929)) (lf 9150368779262130241576))) (node (node (node (lf 25840603766799) (lf 9371783754641110941742) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 1157536166049300518) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577716439) (lf 115454224138260) (lf 16577716439) (lf 16577716439)) (node (lf 3424537) (lf 9224317901636362715206) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 9372026955618059157562) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 17247928424) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 1126030756914511892) (lf 16980353237) (lf 16980353237)) (lf 3375485)) (node (node (lf 12215189671) (lf 141296639574028) (lf 12215189671) (lf 12215189671)) (node (lf 1477229061658452038) (lf 1125976880844144652) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 69276682272814) (lf 91267250044964) (lf 69276682272814) (lf 69276682272814)) (lf 8043618171436002656284)) (node (node (lf 8781505959783715651750) (lf 88521021095962) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297806) (lf 6272586617472006963214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69827243499579) (lf 8781451911086266007590) (lf 69827243499579) (lf 69827243499579)) (lf 9371864816135868874792))) (node (node (node (lf 927837191354318991) (lf 8043708256622689763380) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416622761) (lf 891806193365336106) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 1107976775717404692) (lf 14564368585) (lf 14564368585)) (node (lf 3375413) (lf 1071972167417921618) (lf 3375413) (lf 3375413))) (node (node (lf 6862900449933387776138) (lf 9371927886321861476428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 141304022384756) (lf 12819325087) (lf 12819325087)) (node (lf 14967038111) (lf 7748380193164053757978) (lf 14967038111) (lf 14967038111)) (lf 6862900443329807499280)) (node (node (lf 3087368235) (lf 78067540328462) (lf 3087368235) (lf 3087368235)) (node (lf 119860593524939) (lf 7305712370893166362636) (lf 119860593524939) (lf 119860593524939)) (node (lf 111225898279995991730552880) (lf 97863514603556) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 8043537107742221467678)) (node (node (lf 11879686313) (lf 1157560354500165658) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 78072573624334) (lf 16174948553) (lf 16174948553)) (node (lf 114852675792889672658419772) (lf 7453376411968333201450) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 6862972516317008347180)))) (node (node (node (node (lf 13423149208) (lf 7896107278036934131756) (lf 13423149208) (lf 13423149208)) (node (lf 31339638579237) (lf 111059332055076) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972369429) (lf 7748524301755060109326) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310388927) (lf 1107978974741233706) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946361877) (lf 8855364996966898057270) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 909835987185123398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245066955) (lf 909835981346619412) (lf 122610245066955) (lf 122610245066955)) (lf 3490121)) (node (node (lf 10551960966121102983182) (lf 9372062995410194464846) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1548449) (lf 76973061865484) (lf 1548449) (lf 1548449)) (node (lf 1777825) (lf 891797395594592282) (lf 1777825) (lf 1777825)) (lf 6346391615862070296604)) (node (node (lf 96768634470540) (lf 88521021014036) (lf 96768634470540) (lf 96768634470540)) (node (lf 61028331806795) (lf 909804098328018956) (lf 61028331806795) (lf 61028331806795)) (node (lf 69277286588470) (lf 1126010965704917028) (lf 69277286588470) (lf 69277286588470)) (lf 9371873817837565493278))) (node (node (node (lf 42333143965709) (lf 9371927868729675431980) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508519) (lf 10805477412) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 945840589646282772) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 97864320352306) (lf 3449251) (lf 3449251))) (node (node (lf 14429905055) (lf 9298086856935755857978) (lf 14429905055) (lf 14429905055)) (node (lf 9224227823600260169882) (lf 141300801110090) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 115455969345556) (lf 8389369947) (lf 8389369947)) (lf 3514795)) (node (node (lf 3557105701) (lf 9372063002007264231514) (lf 3557105701) (lf 3557105701)) (node (lf 47284235075655) (lf 9224065668171392303116) (lf 47284235075655) (lf 47284235075655)) (node (lf 68177238007884) (lf 1125984577426096154) (lf 68177238007884) (lf 68177238007884)) (lf 9371720694350722990108)) (node (node (lf 97318524510375) (lf 8657928212) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 765690004797292558) (lf 131405666967695) (lf 131405666967695)) (node (lf 66528440295481) (lf 1108016358136594468) (lf 66528440295481) (lf 66528440295481)) (lf 9150404808059149271080))) (node (node (node (lf 42884040622095) (lf 8855364992568851546158) (lf 42884040622095) (lf 42884040622095)) (node (lf 3825655833) (lf 141298385092646) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 7784923156) (lf 5973401673) (lf 5973401673)) (node (lf 3375389) (lf 1126008766681907270) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 8855365006862502707272) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 141303216980076) (lf 16980091037) (lf 16980091037)) (node (lf 6376087631) (lf 765696601867190298) (lf 6376087631) (lf 6376087631)) (lf 3539325)) (node (node (lf 57727649128487) (lf 141296639705100) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646791) (lf 747674510937079820) (lf 1646791) (lf 1646791)) (node (lf 140203773255855) (lf 891806189405683748) (lf 140203773255855) (lf 140203773255855)) (lf 9371783744745506291740)) (node (node (lf 8781505959233624260750) (lf 1157518573057687578) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965263) (lf 693632414920163342) (lf 7583965263) (lf 7583965263)) (node (lf 69277487677498) (lf 909818391979180070) (lf 69277487677498) (lf 69277487677498)) (lf 8855392010868080934952))) (node (node (node (lf 44531361898509) (lf 9298113875234985246772) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622825) (lf 141298653528106) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 909820588183601172) (lf 1794139) (lf 1794139)) (node (lf 3506487) (lf 1126015363751772242) (lf 3506487) (lf 3506487))) (node (node (lf 8043618171440365453450) (lf 9298276018015710412876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325175) (lf 639588115316588556) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 6567806586843004485658) (lf 778329) (lf 778329)) (lf 8043618164838932889616)) (node (node (lf 102816082649227) (lf 78067741761550) (lf 102816082649227) (lf 102816082649227)) (node (lf 119860593516682) (lf 801717706734059532) (lf 119860593516682) (lf 119860593516682)) (node (lf 1153054011731607728) (lf 1107983372787269668) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8043555122140730982430)) (node (node (lf 16174686377) (lf 91268122460196) (lf 16174686377) (lf 16174686377)) (node (lf 50033618231379) (lf 1125977980355772430) (lf 50033618231379) (lf 50033618231379)) (node (lf 140754468946140) (lf 891806192492920874) (lf 140754468946140) (lf 140754468946140)) (lf 9150368781461153497132))))) (node (node (node (node (node (lf 1196170) (lf 9150395803058917769260) (lf 1196170) (lf 1196170)) (node (lf 3624304691) (lf 141298653020196) (lf 3624304691) (lf 3624304691)) (node (lf 120410953392339) (lf 8781397854696597929998) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243729007) (lf 8781559999676346351658) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 114908697059469) (lf 9298276004821570879540) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064422427) (lf 1125993376136511530) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909905947) (lf 93466273333268) (lf 52232909905947) (lf 52232909905947)) (lf 3522875)) (node (node (lf 85837127663781805736230924) (lf 8855401038958056620110) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516145) (lf 9076437672385918910476) (lf 516145) (lf 516145)) (node (lf 1827037) (lf 765696606833295386) (lf 1827037) (lf 1827037)) (lf 6862891440528599253016)) (node (node (lf 1417261) (lf 1157518572252381198) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7453376395475658784780) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727329169461) (lf 108858899480612) (lf 68727329169461) (lf 68727329169461)) (lf 8043591150937750011934))) (node (node (node (lf 10403045515) (lf 8855355984270085161004) (lf 10403045515) (lf 10403045515)) (node (lf 64324987412501) (lf 141301337702436) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832804051) (lf 9224263827654508593166) (lf 14832804051) (lf 14832804051)) (node (lf 2105473) (lf 8781541989675883348018) (lf 2105473) (lf 2105473))) (node (node (lf 46732801187861) (lf 9298140897932261146678) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001528610995) (lf 141300532609094) (lf 138001528610995) (lf 138001528610995)) (node (lf 120410684874907) (lf 108859436351508) (lf 120410684874907) (lf 120410684874907)) (lf 3359055)) (node (node (lf 8191210140627843104910) (lf 9150566962934502342742) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1450145) (lf 693631310845132812) (lf 1450145) (lf 1450145)) (node (lf 66528037642281) (lf 9224263834251578359834) (lf 66528037642281) (lf 66528037642281)) (lf 7600770212876601507868)) (node (node (lf 26941189349415) (lf 93461307203604) (lf 26941189349415) (lf 26941189349415)) (node (lf 61029271330891) (lf 8781596011980690964492) (lf 61029271330891) (lf 61029271330891)) (node (lf 136905775308983) (lf 1108000964973576228) (lf 136905775308983) (lf 136905775308983)) (lf 9371927861033094037534))) (node (node (node (lf 112711552835723) (lf 9372080991117006307372) (lf 112711552835723) (lf 112711552835723)) (node (lf 11437512784544570728486) (lf 137449758998564) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122609976631495) (lf 1107970178647539732) (lf 122609976631495) (lf 122609976631495)) (node (lf 3383707) (lf 9224480020227832070194) (lf 3383707) (lf 3383707))) (node (node (lf 117659959279762) (lf 9371909862027747311674) (lf 117659959279762) (lf 117659959279762)) (node (lf 8389107757) (lf 141301337915474) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 7248609300) (lf 8389369933) (lf 8389369933)) (lf 3539313)) (node (node (lf 3087335463) (lf 9372081032898448162936) (lf 3087335463) (lf 3087335463)) (node (lf 117661570236615) (lf 909804095509135372) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826572574799) (lf 801731996492808228) (lf 69826572574799) (lf 69826572574799)) (lf 7822230220953321111580)) (node (node (lf 96218744414351) (lf 10805477396) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439694991) (lf 78072305057806) (lf 122609439694991) (lf 122609439694991)) (node (lf 140754200477912) (lf 7305676356389798494246) (lf 140754200477912) (lf 140754200477912)) (lf 9150422822457658785832))) (node (node (node (lf 113811198713999) (lf 9371909855430677545006) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825541145) (lf 1157555957258895398) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 891803990382395412) (lf 8120901705) (lf 8120901705)) (node (lf 3490079) (lf 9224317903835385970762) (lf 3490079) (lf 3490079))) (node (node (lf 102814874558611) (lf 9298239987019668127816) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 141304022384748) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 84669374955546) (lf 8523603999) (lf 8523603999)) (lf 3506559)) (node (node (lf 10920940896786848227364) (lf 141296640262156) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 49483258363979) (lf 7453250294686092181516) (lf 49483258363979) (lf 49483258363979)) (node (lf 139654017433774) (lf 1071950177184858148) (lf 139654017433774) (lf 139654017433774)) (lf 8043735265026314502172)) (node (node (lf 3288670225) (lf 1157536165243994138) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 747675606019506190) (lf 7583965201) (lf 7583965201)) (node (lf 1144052860663316666) (lf 9076743931454231822374) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 9371927866530652176424)))) (node (node (node (node (lf 142938927693836) (lf 7527109346167288709164) (lf 142938927693836) (lf 142938927693836)) (node (lf 102816619585683) (lf 141299189956644) (lf 102816619585683) (lf 102816619585683)) (node (lf 119861130461395) (lf 765690009226657806) (lf 119861130461395) (lf 119861130461395)) (node (lf 115457138711704186634616894) (lf 945849387216158762) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7674638256168252850316) (lf 9297996782744185028662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67624193450027) (lf 1157540564901183538) (lf 67624193450027) (lf 67624193450027)) (node (lf 50033349713947) (lf 909824986230177812) (lf 50033349713947) (lf 50033349713947)) (lf 3473729)) (node (node (lf 8117414157133615939724) (lf 8855419053356566134862) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564861) (lf 747674506507747340) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 801725403315453978) (lf 1826977) (lf 1826977)) (lf 7822230218754297856024)) (node (node (lf 59927477723179) (lf 1157536164438687758) (lf 59927477723179) (lf 59927477723179)) (node (lf 14832738507) (lf 8781541968785162420236) (lf 14832738507) (lf 14832738507)) (node (lf 68177573347380) (lf 1126008766681628708) (lf 68177573347380) (lf 68177573347380)) (lf 8855274911780210950174))) (node (node (node (lf 13624369291) (lf 8855364991469339918380) (lf 13624369291) (lf 13624369291)) (node (lf 103366442524850) (lf 10805411876) (lf 103366442524850) (lf 103366442524850)) (node (lf 65426915254355) (lf 1125977980356362254) (lf 65426915254355) (lf 65426915254355)) (node (lf 1056881) (lf 8781560004074392862770) (lf 1056881) (lf 1056881))) (node (node (lf 14429659283) (lf 9372080996614564446262) (lf 14429659283) (lf 14429659283)) (node (lf 138001260109979) (lf 1157560357452955718) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191345281055680184474) (lf 111057654333460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3424599)) (node (node (lf 270361) (lf 9372026971011221946454) (lf 270361) (lf 270361)) (node (lf 14295867593) (lf 7305604284502109274124) (lf 14295867593) (lf 14295867593)) (node (lf 65978214719528) (lf 945840591391571994) (lf 65978214719528) (lf 65978214719528)) (lf 9150296715071022415900)) (node (node (lf 25841409253391) (lf 141299189956628) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 1107962482066817036) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144050661371592886) (lf 135247849914404) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9150359772062875484200))) (node (node (node (lf 918828892453707914) (lf 7600896323561772761134) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16577405111) (lf 801731996492808225) (lf 16577405111) (lf 16577405111)) (node (lf 16577650899) (lf 97859890610196) (lf 16577650899) (lf 16577650899)) (node (lf 3490065) (lf 8781560015069509140550) (lf 3490065) (lf 3490065))) (node (node (lf 1515673) (lf 9371927876426256826426) (lf 1515673) (lf 1515673)) (node (lf 12685107357) (lf 1157562557281550418) (lf 12685107357) (lf 12685107357)) (node (lf 16980353243) (lf 7785512980) (lf 16980353243) (lf 16980353243)) (lf 3473785)) (node (node (lf 100067236446375) (lf 141303216980001) (lf 100067236446375) (lf 100067236446375)) (node (lf 1646665) (lf 1071933684510392332) (lf 1646665) (lf 1646665)) (node (lf 69276749652046) (lf 91266444738596) (lf 69276749652046) (lf 69276749652046)) (lf 9371765730346996776988)) (node (node (lf 131404458746023) (lf 137449758998548) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297862) (lf 1107963581577723918) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827377979483) (lf 7748434242956652068902) (lf 69827377979483) (lf 69827377979483)) (lf 7896107275837910876200))) (node (node (node (lf 783713206245908618) (lf 9371765743541136310324) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416639145) (lf 1157562554328760358) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 91266713174036) (lf 14564384969) (lf 14564384969)) (node (lf 3506477) (lf 9224444004624952574026) (lf 3506477) (lf 3506477))) (node (node (lf 120409073901723) (lf 9372081006510169096264) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341855) (lf 1157562559160598638) (lf 8523341855) (lf 8523341855)) (node (lf 14967070879) (lf 1107970178647621658) (lf 14967070879) (lf 14967070879)) (lf 6862891436130552741904)) (node (node (lf 1400875) (lf 141296640360460) (lf 1400875) (lf 1400875)) (node (lf 120410416455883) (lf 765688910251900940) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722695761) (lf 891810587452260388) (lf 62129722695761) (lf 62129722695761)) (lf 9371927859933582409756)) (node (node (lf 11879702697) (lf 1157555956453589018) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 909805195020763150) (lf 14027448465) (lf 14027448465)) (node (lf 68727732084845) (lf 7748434245155675324458) (lf 68727732084845) (lf 68727732084845)) (lf 9298275998224501112872)))) (node (node (node (node (lf 11275534480) (lf 9150422824656682041388) (lf 11275534480) (lf 11275534480)) (node (lf 102266662445202) (lf 141300532297764) (lf 102266662445202) (lf 102266662445202)) (node (lf 119861130453138) (lf 801718806245687310) (lf 119861130453138) (lf 119861130453138)) (node (lf 140204578889919) (lf 9224317886243199926314) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12013756563) (lf 9371864823832450269238) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949019) (lf 141299190497330) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439179) (lf 1071954575231434772) (lf 121510733439179) (lf 121510733439179)) (lf 3375433)) (node (node (lf 52228882915343) (lf 9150666037728258162766) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 909804095509004300) (lf 2105535) (lf 2105535)) (node (lf 1810593) (lf 9224173762259030786074) (lf 1810593) (lf 1810593)) (lf 9372026936926361485336)) (node (node (lf 97318390292621) (lf 141296774578190) (lf 97318390292621) (lf 97318390292621)) (node (lf 990906280989769868) (lf 7748542315054057996300) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528440148023) (lf 1071967769371164708) (lf 66528440148023) (lf 66528440148023)) (lf 8043699237328807100446))) (node (node (node (lf 3020038157) (lf 9150548925446248644652) (lf 3020038157) (lf 3020038157)) (node (lf 12617973941) (lf 130850541649956) (lf 12617973941) (lf 12617973941)) (node (lf 65426781003847) (lf 801725399422943252) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105585) (lf 945853785262669874) (lf 2105585) (lf 2105585))) (node (node (lf 12282224787) (lf 9371864826031473524794) (lf 12282224787) (lf 12282224787)) (node (lf 9224227824150620029082) (lf 141300801044554) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956382669815962) (lf 1107996566926999572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440993)) (node (node (lf 1319065) (lf 9298239996915272777818) (lf 1319065) (lf 1319065)) (node (lf 14228750536) (lf 8781343810401557757964) (lf 14228750536) (lf 14228750536)) (node (lf 68727060930605) (lf 84669643948058) (lf 68727060930605) (lf 68727060930605)) (lf 6862963500321660567580)) (node (node (lf 61026049777679) (lf 141300800765972) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858300559) (lf 693632409685622798) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528440393833) (lf 135247849947172) (lf 66528440393833) (lf 66528440393833)) (lf 8855247895680004816936))) (node (node (node (lf 43432789811215) (lf 7600959373956556062766) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577388723) (lf 1157540564095877158) (lf 16577388723) (lf 16577388723)) (node (lf 16577650887) (lf 6979616788) (lf 16577650887) (lf 16577650887)) (node (lf 3473689) (lf 108858899759174) (lf 3473689) (lf 3473689))) (node (node (lf 32437673631771) (lf 9298276008120105762874) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 141303753916520) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 135247850012692) (lf 14832803997) (lf 14832803997)) (lf 3391869)) (node (node (lf 12215238823) (lf 693631310643806220) (lf 12215238823) (lf 12215238823)) (node (lf 1477237858288402505) (lf 6272640659568023879692) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 140203907735759) (lf 1107976775717404708) (lf 140203907735759) (lf 140203907735759)) (lf 8855274910680699322396)) (node (node (lf 8781442908838841073806) (lf 84671052677146) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125265038) (lf 6567734522651896659982) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69277555056730) (lf 891803992664358950) (lf 69277555056730) (lf 69277555056730)) (lf 7896134297435675148328))) (node (node (node (lf 927837191354310794) (lf 8855364995867386429492) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12416622745) (lf 1157533967294447658) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 1125991174495322132) (lf 16711885013) (lf 16711885013)) (node (lf 3424565) (lf 1071972167417954386) (lf 3424565) (lf 3424565))) (node (node (lf 8043492070650799079562) (lf 9150666036628746534988) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 1157562559697469558) (lf 17114325179) (lf 17114325179)) (node (lf 17114587343) (lf 747682207518474266) (lf 17114587343) (lf 17114587343)) (lf 8043492064049366286352)) (node (node (lf 3892674603) (lf 88520215658510) (lf 3892674603) (lf 3892674603)) (node (lf 981897982156300426) (lf 7453286323483111211020) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507191877809) (lf 97863783039012) (lf 132507191877809) (lf 132507191877809)) (lf 6420241643651337650206)) (node (node (lf 11879686289) (lf 1157562553523453978) (lf 11879686289) (lf 11879686289)) (node (lf 14027399313) (lf 1071934784022020110) (lf 14027399313) (lf 14027399313)) (node (lf 114852675792889672658288700) (lf 7748524317148222898218) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7600842279266732589100)))) (node (node (node (node (lf 9597722763) (lf 9150485875051465343020) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864371) (lf 141300800765988) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 891790798524825614) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445881521099734106334) (lf 1125993373519151146) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 29139004497941) (lf 9150512902146787754038) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399648939) (lf 1157536168196784198) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356819) (lf 945864778902454292) (lf 138003676356819) (lf 138003676356819)) (lf 3539273)) (node (node (lf 10551960982613844549658) (lf 9372081009808703979598) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 2105533) (lf 1071933684510261260) (lf 2105533) (lf 2105533)) (node (lf 2105553) (lf 891797395863027738) (lf 2105553) (lf 2105553)) (lf 6420178592157042720796)) (node (node (lf 846773498580123788) (lf 17247272980) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535523139599) (lf 9076707888363561631756) (lf 44535523139599) (lf 44535523139599)) (node (lf 65978684325942) (lf 115455700910116) (lf 65978684325942) (lf 65978684325942)) (lf 8043744273325080887326))) (node (node (node (lf 42334217707533) (lf 9150666019036560490540) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161715) (lf 8657993764) (lf 65425170161715) (lf 65425170161715)) (node (lf 135804250415315) (lf 84669374873620) (lf 135804250415315) (lf 135804250415315)) (node (lf 3482023) (lf 1071954575231909938) (lf 3482023) (lf 3482023))) (node (node (lf 100066162573458) (lf 9371873833230728282170) (lf 100066162573458) (lf 100066162573458)) (node (lf 4094124085) (lf 1157560357721391178) (lf 4094124085) (lf 4094124085)) (node (lf 6241869853) (lf 1071972167417741332) (lf 6241869853) (lf 6241869853)) (lf 3539297)) (node (node (lf 3557138469) (lf 9372081016405773746266) (lf 3557138469) (lf 3557138469)) (node (lf 5235081287) (lf 747674506507878412) (lf 5235081287) (lf 5235081287)) (node (lf 68177238007852) (lf 1071941381092376602) (lf 68177238007852) (lf 68177238007852)) (lf 6862972507520915324956)) (node (node (lf 131403519221931) (lf 17247862804) (lf 131403519221931) (lf 131403519221931)) (node (lf 122609439695047) (lf 801718802353127438) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528306077785) (lf 1126030756914511908) (lf 66528306077785) (lf 66528306077785)) (lf 9371765736944066543656))) (node (node (node (lf 42884040736783) (lf 9150512897748741242926) (lf 42884040736783) (lf 42884040736783)) (node (lf 8120639543) (lf 91270270517286) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 135247849357332) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 1071965570348187718) (lf 3391773) (lf 3391773))) (node (node (lf 49480036745243) (lf 9150512912042392404040) (lf 49480036745243) (lf 49480036745243)) (node (lf 4228341815) (lf 17247928428) (lf 4228341815) (lf 4228341815)) (node (lf 8523604059) (lf 801725399423025178) (lf 8523604059) (lf 8523604059)) (lf 3359103)) (node (node (lf 57728185999399) (lf 1157518572118163468) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712329) (lf 747674511205515276) (lf 1712329) (lf 1712329)) (node (lf 139654084813006) (lf 909820588183601188) (lf 139654084813006) (lf 139654084813006)) (lf 8043681221830785957916)) (node (node (lf 3288719401) (lf 1157522971104264218) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 693632415188598798) (lf 5436465169) (lf 5436465169)) (node (lf 140204713140443) (lf 945847188192903206) (lf 140204713140443) (lf 140204713140443)) (lf 8855401018067335692328))) (node (node (node (lf 82209907429036952849072140) (lf 9150548929844295155764) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622809) (lf 141298653560874) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278219) (lf 945849385739436052) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522871) (lf 9224480037820018114642) (lf 3522871) (lf 3522871))) (node (node (lf 8043618172539877081226) (lf 9372062994310682837068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 6567680478356856487948) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 7305676349792728727578) (lf 778321) (lf 778321)) (lf 9371864802941729341456)) (node (node (lf 102266259734699) (lf 88520215789582) (lf 102266259734699) (lf 102266259734699)) (node (lf 1679437) (lf 8781451896792614846476) (lf 1679437) (lf 1679437)) (node (lf 140753663295664) (lf 1125997771565187108) (lf 140753663295664) (lf 140753663295664)) (lf 7600842271570151194654)) (node (node (lf 16174686353) (lf 141298384551972) (lf 16174686353) (lf 16174686353)) (node (lf 49483795300435) (lf 7305658328797149446158) (lf 49483795300435) (lf 49483795300435)) (node (lf 140754468946108) (lf 9224263843047671382058) (lf 140754468946108) (lf 140754468946108)) (lf 9371729710346070769708))))) (node (node (node (node (node (lf 172045) (lf 9297969755648862617644) (lf 172045) (lf 172045)) (node (lf 3892740147) (lf 97859890610209) (lf 3892740147) (lf 3892740147)) (node (lf 118211795902611) (lf 747675611254013966) (lf 118211795902611) (lf 118211795902611)) (node (lf 69826975227999) (lf 909820591002435626) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14026940559) (lf 9372062981116543303732) (lf 14026940559) (lf 14026940559)) (node (lf 67624059232283) (lf 1157562554597195818) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909840411) (lf 1107978974740693012) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 121506572230797) (lf 9150548944137946316878) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056831) (lf 9224011624975863758860) (lf 1056831) (lf 1056831)) (node (lf 1827033) (lf 7305712378589747757082) (lf 1827033) (lf 1827033)) (lf 8043483061248158040088)) (node (node (lf 59926672416811) (lf 1157522970298957838) (lf 59926672416811) (lf 59926672416811)) (node (lf 12249124504285802504204) (lf 7748524300655548481548) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 68177774944340) (lf 1071965570347876388) (lf 68177774944340) (lf 68177774944340)) (lf 8043600158137004769310))) (node (node (node (lf 11476787339) (lf 9150503889449974857772) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 6979616801) (lf 64324987297813) (lf 64324987297813)) (node (lf 120960776315090) (lf 909805197034340366) (lf 120960776315090) (lf 120960776315090)) (node (lf 1056895) (lf 891810590539431986) (lf 1056895) (lf 1056895))) (node (node (lf 5704687637) (lf 9150666024534118629430) (lf 5704687637) (lf 5704687637)) (node (lf 138001528610987) (lf 1071965573770756166) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003407855771) (lf 1107994367903711252) (lf 138003407855771) (lf 138003407855771)) (lf 3375445)) (node (node (lf 1318945) (lf 9298140915524447191126) (lf 1318945) (lf 1318945)) (node (lf 2105521) (lf 6125012663782550487052) (lf 2105521) (lf 2105521)) (node (lf 62129453998121) (lf 7748542322750639390746) (lf 62129453998121) (lf 62129453998121)) (lf 7895918118056491204636)) (node (node (lf 26941189349391) (lf 93469293232148) (lf 26941189349391) (lf 26941189349391)) (node (lf 52232104534031) (lf 9224317869750525509644) (lf 52232104534031) (lf 52232104534031)) (node (lf 140204310192311) (lf 1126015363751493668) (lf 140204310192311) (lf 140204310192311)) (lf 9372026940224896368670))) (node (node (node (lf 112711552966797) (lf 7600869301964008489006) (lf 112711552966797) (lf 112711552966797)) (node (lf 101717107957927) (lf 141304022384676) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038163) (lf 1125984577425457172) (lf 14967038163) (lf 14967038163)) (node (lf 3408145) (lf 7748542346939895201862) (lf 3408145) (lf 3408145))) (node (node (lf 10330573028833030774804) (lf 8855419042361449857082) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8389107741) (lf 1157555960211685458) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 130849266532372) (lf 8389369885) (lf 8389369885)) (lf 3408249)) (node (node (lf 3624206375) (lf 88520216551438) (lf 3624206375) (lf 3624206375)) (node (lf 13826064583) (lf 945832893064970252) (lf 13826064583) (lf 13826064583)) (node (lf 69826572574767) (lf 891803990382395428) (lf 69826572574767) (lf 69826572574767)) (lf 8043591149838238384156)) (node (node (lf 131403384971431) (lf 8657993748) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 78072573493262) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153058410315055288) (lf 7453250308979743342630) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 9297996775047603634216))) (node (node (node (lf 113810124955787) (lf 8855419035764380090414) (lf 113810124955787) (lf 113810124955787)) (node (lf 8120639529) (lf 91270270582822) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 909818389160312852) (lf 5973286937) (lf 5973286937)) (node (lf 3522847) (lf 111057923014730) (lf 3522847) (lf 3522847))) (node (node (lf 120407060603027) (lf 9372026963314640552008) (lf 120407060603027) (lf 120407060603027)) (node (lf 4228309023) (lf 141303217029230) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 84669643391002) (lf 14967070935) (lf 14967070935)) (lf 3539327)) (node (node (lf 11879653543) (lf 141296640294924) (lf 11879653543) (lf 11879653543)) (node (lf 5235114059) (lf 7748398199865981878284) (lf 5235114059) (lf 5235114059)) (node (lf 1974385) (lf 93466273333284) (lf 1974385) (lf 1974385)) (lf 8855419025868775440412)) (node (node (lf 7583703081) (lf 1157540563290570778) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 765690004797423630) (lf 14027448525) (lf 14027448525)) (node (lf 138555311210682) (lf 91267250618406) (lf 138555311210682) (lf 138555311210682)) (lf 9150666016837537234984)))) (node (node (node (node (lf 11342651537) (lf 7600896322462261133356) (lf 11342651537) (lf 11342651537)) (node (lf 837769598330101906) (lf 108856349065249) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 981902380739747986) (lf 7453286324582622838798) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 115457138711704186097745982) (lf 945849387484594218) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1269907) (lf 8855337975369133785142) (lf 1269907) (lf 1269907)) (node (lf 67624193450011) (lf 141299190399026) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626072694811) (lf 945853783786012692) (lf 67626072694811) (lf 67626072694811)) (lf 3506497)) (node (node (lf 990895282853224588) (lf 9150566958536455831630) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564857) (lf 765688905285664780) (lf 1564857) (lf 1564857)) (node (lf 1810649) (lf 8781451904489196240922) (lf 1810649) (lf 1810649)) (lf 9371765728147973521432)) (node (node (lf 59926403964941) (lf 1157540562485264398) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758980237) (lf 891789699818504204) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 945866977925742628) (lf 2023543) (lf 2023543)) (lf 9150422816960100646942))) (node (node (node (lf 13624500363) (lf 9298086849239174463532) (lf 13624500363) (lf 13624500363)) (node (lf 103366442524850) (lf 17247862820) (lf 103366442524850) (lf 103366442524850)) (node (lf 65426915254343) (lf 84664811470868) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105599) (lf 909824989048946738) (lf 2105599) (lf 2105599))) (node (node (lf 12282224793) (lf 8043681238323460374586) (lf 12282224793) (lf 12282224793)) (node (lf 138001260044443) (lf 1157562556476244038) (lf 138001260044443) (lf 138001260044443)) (node (lf 9224371956933029675162) (lf 111057922768916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3539291)) (node (node (lf 270353) (lf 9298276023513268551766) (lf 270353) (lf 270353)) (node (lf 1679561) (lf 7748326142271943819276) (lf 1679561) (lf 1679561)) (node (lf 61579698176040) (lf 8781596019677272358938) (lf 61579698176040) (lf 61579698176040)) (lf 9297870667660967264284)) (node (node (lf 61026049810471) (lf 108862456250388) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 1071933684913651724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136356019486902) (lf 137447141605412) (lf 136356019486902) (lf 136356019486902)) (lf 9297933724652820332584))) (node (node (node (lf 918828892453732493) (lf 8043618181331607306286) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 105015642841255) (lf 1157522971909570598) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804653068487) (lf 108856349065236) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522833) (lf 9224281872839343685702) (lf 3522833) (lf 3522833))) (node (node (lf 1777817) (lf 9150666026733141884986) (lf 1777817) (lf 1777817)) (node (lf 16980091067) (lf 17247862888) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 130849669234708) (lf 14832853149) (lf 14832853149)) (lf 3506553)) (node (node (lf 100067236446375) (lf 639588115115261964) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729796874311) (lf 76973598867468) (lf 57729796874311) (lf 57729796874311)) (node (lf 69276749652014) (lf 91266713174052) (lf 69276749652014) (lf 69276749652014)) (lf 7600896313666168111132)) (node (node (lf 131403384938639) (lf 141304022384660) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191291231262545068174) (lf 1125977980355641358) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827377979451) (lf 801732000116785190) (lf 69827377979451) (lf 69827377979451)) (lf 9371846801737359360040))) (node (node (node (lf 927828394321764490) (lf 8043618184630142189620) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12416639129) (lf 1157522972178006058) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 1071947978161569812) (lf 16711885015) (lf 16711885015)) (node (lf 3359023) (lf 1107996566927343690) (lf 3359023) (lf 3359023))) (node (node (lf 120409073868947) (lf 8855365009061525962828) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325111) (lf 135250735710324) (lf 12819325111) (lf 12819325111)) (node (lf 14967038159) (lf 1125984577425539098) (lf 14967038159) (lf 14967038159)) (lf 8043483056850111528976)) (node (node (lf 32438747504683) (lf 1157560353560641548) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455051) (lf 9076563773175485513740) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129722695729) (lf 909824986230177828) (lf 62129722695729) (lf 62129722695729)) (lf 9372026939125384740892)) (node (node (lf 11879702673) (lf 88521021751322) (lf 11879702673) (lf 11879702673)) (node (lf 14027432137) (lf 945833992576598030) (lf 14027432137) (lf 14027432137)) (node (lf 68727732084797) (lf 8781451913285289263146) (lf 68727732084797) (lf 68727732084797)) (lf 9372062974519473537064)))) (node (node (node (node (lf 13423018128) (lf 9297996777246626889772) (lf 13423018128) (lf 13423018128)) (node (lf 102266796662930) (lf 111055640756257) (lf 102266796662930) (lf 102266796662930)) (node (lf 1744981) (lf 801718806782558222) (lf 1744981) (lf 1744981)) (node (lf 140204578824415) (lf 1071950177185398826) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 14161240211) (lf 7896134305132256542774) (lf 14161240211) (lf 14161240211)) (node (lf 67623924883483) (lf 1157560356110778418) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139091) (lf 97864319909908) (lf 138003542139091) (lf 138003542139091)) (lf 3408201)) (node (node (lf 52231030431771) (lf 9298239990318203011150) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 945832893064839180) (lf 1548473) (lf 1548473)) (node (lf 1777873) (lf 7453376403172240179226) (lf 1777873) (lf 1777873)) (lf 9372080980121890029592)) (node (node (lf 103915460059277) (lf 1157560353694859278) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 909804097522712588) (lf 1695823) (lf 1695823)) (node (lf 69826975031351) (lf 111058459639844) (lf 69826975031351) (lf 69826975031351)) (lf 8043708244528061857822))) (node (node (node (lf 5167521805) (lf 9298122878036193493036) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 141303216980004) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822162) (lf 891797393312530452) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3375365) (lf 945853785531105330) (lf 3375365) (lf 3375365))) (node (node (lf 14429708435) (lf 7896134307331279798330) (lf 14429708435) (lf 14429708435)) (node (lf 9224227824150619963546) (lf 1071967772794011722) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 1126010965704917012) (lf 6241869909) (lf 6241869909)) (lf 3473761)) (node (node (lf 1319057) (lf 9372026973210245202010) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 693631316213841932) (lf 1630279) (lf 1630279)) (node (lf 62129722466349) (lf 1071941381092343834) (lf 62129722466349) (lf 62129722466349)) (lf 7600833263271384809500)) (node (node (lf 91277957943850287122169870) (lf 17247830036) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 78067741655054) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528440393785) (lf 137447141638180) (lf 66528440393785) (lf 66528440393785)) (lf 7379517376979811090472))) (node (node (node (lf 43433863553039) (lf 7896134300734210031662) (lf 43433863553039) (lf 43433863553039)) (node (lf 16577388711) (lf 91266444738593) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571270) (lf 7248052244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490073) (lf 1071965570348154950) (lf 3490073) (lf 3490073))) (node (node (lf 50029859676187) (lf 9372062984415078187066) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 137449758998632) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 137447141703700) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 1384489) (lf 76968230133772) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 7305658327697637818380) (lf 14027399367) (lf 14027399367)) (node (lf 140203907735727) (lf 1125991174495322148) (lf 140203907735727) (lf 140203907735727)) (lf 9150422815860589019164)) (node (node (lf 8781505959783715651726) (lf 141297579229210) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092016033906830) (lf 7305604285601620901902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69277555056698) (lf 891803992932794406) (lf 69277555056698) (lf 69277555056698)) (lf 8855364989270316662824))) (node (node (node (lf 1187857) (lf 9150512901047276126260) (lf 1187857) (lf 1187857)) (node (lf 16711622837) (lf 1157536166317735978) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 801734195516096532) (lf 16711885001) (lf 16711885001)) (node (lf 3359031) (lf 115456506429522) (lf 3359031) (lf 3359031))) (node (node (lf 8043618172539944263826) (lf 9298239989218691383372) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819292335) (lf 639588114242846732) (lf 12819292335) (lf 12819292335)) (node (lf 14966972575) (lf 747682207786909722) (lf 14966972575) (lf 14966972575)) (lf 9371720687753653223440)) (node (node (lf 3892690987) (lf 78073982779406) (lf 3892690987) (lf 3892690987)) (node (lf 113263389532298) (lf 7748434228663000907788) (lf 113263389532298) (lf 113263389532298)) (node (lf 140753663541456) (lf 1071954575231434788) (lf 140753663541456) (lf 140753663541456)) (lf 6862963501421172195358)) (node (node (lf 16174686381) (lf 91262015537185) (lf 16174686381) (lf 16174686381)) (node (lf 16174948497) (lf 78073110495246) (lf 16174948497) (lf 16174948497)) (node (lf 114852675792889672121417788) (lf 891806191956049962) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8043564137036567134252)))) (node (node (node (node (lf 10403029131) (lf 9371846803936382615596) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299827) (lf 115454224138273) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 891790798793261070) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445881521099733975230) (lf 1071950177588068394) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 46731190542357) (lf 9371900852629469298742) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001394393267) (lf 945864784204152902) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003676356811) (lf 108858631045140) (lf 138003676356811) (lf 138003676356811)) (lf 3391821)) (node (node (lf 10551960982613844549646) (lf 9298239993616737894484) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1515697) (lf 76973598736396) (lf 1515697) (lf 1515697)) (node (lf 1712289) (lf 8781541976481743814682) (lf 1712289) (lf 1712289)) (lf 6641539521041959993372)) (node (node (lf 103365704237196) (lf 91262015512596) (lf 103365704237196) (lf 103365704237196)) (node (lf 52232104534087) (lf 9224281840953506480140) (lf 52232104534087) (lf 52232104534087)) (node (lf 69277219209270) (lf 115455969345572) (lf 69277219209270) (lf 69277219209270)) (lf 8855419026968287068190))) (node (node (node (lf 5167751181) (lf 9298239971626505338924) (lf 5167751181) (lf 5167751181)) (node (lf 65424633258023) (lf 17247928356) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384979) (lf 84669643309076) (lf 14564384979) (lf 14564384979)) (node (lf 3490053) (lf 1071954575634579506) (lf 3490053) (lf 3490053))) (node (node (lf 117658348617874) (lf 8043744288718243676218) (lf 117658348617874) (lf 117658348617874)) (node (lf 4094124061) (lf 1126010968322555978) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 115456506216468) (lf 6241820749) (lf 6241820749)) (lf 3457393)) (node (node (lf 28590255439909) (lf 9298276037806919712880) (lf 28590255439909) (lf 28590255439909)) (node (lf 5771952199) (lf 765688905285795852) (lf 5771952199) (lf 5771952199)) (node (lf 61579966644268) (lf 84670180851738) (lf 61579966644268) (lf 61579966644268)) (lf 7600842270470639566876)) (node (node (lf 97318524477583) (lf 130849265950740) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717255) (lf 891790796242714638) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955258445950812216) (lf 135247850012708) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7379535391378320605224))) (node (node (node (lf 87420906365067) (lf 9298086850338686091310) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825639465) (lf 141298385125414) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 137447141048340) (lf 5973401625) (lf 5973401625)) (node (lf 3490077) (lf 1107994367904022598) (lf 3490077) (lf 3490077))) (node (node (lf 49481915793435) (lf 9371873840927309676616) (lf 49481915793435) (lf 49481915793435)) (node (lf 4228341807) (lf 135250735710316) (lf 4228341807) (lf 4228341807)) (node (lf 6376087583) (lf 891797393312612378) (lf 6376087583) (lf 6376087583)) (lf 3383707)) (node (node (lf 57727649128485) (lf 891801246301208588) (lf 57727649128485) (lf 57727649128485)) (node (lf 1777865) (lf 8781397853597086302220) (lf 1777865) (lf 1777865)) (node (lf 139654084812974) (lf 945849385739436068) (lf 139654084812974) (lf 139654084812974)) (lf 8043699236229295472668)) (node (node (lf 3288719377) (lf 891797393312587802) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 8781343811501069385742) (lf 5436448841) (lf 5436448841)) (node (lf 140204578660539) (lf 945847188461338662) (lf 140204578660539) (lf 140204578660539)) (lf 9150548923247225389096))) (node (node (node (lf 10035389090458612408334) (lf 9150666023434607001652) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 1531963) (lf 1157555957527330858) (lf 1531963) (lf 1531963)) (node (lf 51133398278171) (lf 93465468026900) (lf 51133398278171) (lf 51133398278171)) (node (lf 3359035) (lf 9224480053213180903534) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 9372081008709192351820) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 639588119879991308) (lf 17114325167) (lf 17114325167)) (node (lf 778273) (lf 7748398207562563272730) (lf 778273) (lf 778273)) (lf 9372026932528314974224)) (node (node (lf 95669055742090) (lf 78073982910478) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928820162635) (lf 801717707270930444) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867093) (lf 909835981346619428) (lf 68727597867093) (lf 68727597867093)) (lf 8043564129339985739806)) (node (node (lf 1466419) (lf 93461307228193) (lf 1466419) (lf 1466419)) (node (lf 5772050515) (lf 7453232281387094294542) (lf 5772050515) (lf 5772050515)) (node (lf 1153060609606779068) (lf 7748542331546732412970) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6862999537914772619308))))) (node (node (node (node (node (lf 303117) (lf 7896026213243641315372) (lf 303117) (lf 303117)) (node (lf 3892756531) (lf 97867339808804) (lf 3892756531) (lf 3892756531)) (node (lf 120410819158163) (lf 7305676343195658960910) (lf 120410819158163) (lf 120410819158163)) (node (lf 69826975227967) (lf 9076707904856236048426) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879456909) (lf 9372080995515052818484) (lf 11879456909) (lf 11879456909)) (node (lf 34638576115755) (lf 1157533967831318578) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626341195803) (lf 1125993373518610452) (lf 67626341195803) (lf 67626341195803)) (lf 3408193)) (node (node (lf 846764701413228684) (lf 9298122896727891165262) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 499745) (lf 693631310173995020) (lf 499745) (lf 499745)) (node (lf 1827025) (lf 7748434236359582302234) (lf 1827025) (lf 1827025)) (lf 6862900447727854010392)) (node (node (lf 24741897609229) (lf 891801246435426318) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432139) (lf 891789699013197836) (lf 14027432139) (lf 14027432139)) (node (lf 68177774944308) (lf 108859436351524) (lf 68177774944308) (lf 68177774944308)) (lf 7600896314765679738910))) (node (node (node (lf 13624270987) (lf 9298077842039919706156) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 8657895460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 945833994053369870) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 7748542335944778924082) (lf 1056893) (lf 1056893))) (node (node (lf 10671562899) (lf 9372026953419035902006) (lf 10671562899) (lf 10671562899)) (node (lf 102816351084699) (lf 1157555959406379078) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407790235) (lf 1126008766681628692) (lf 138003407790235) (lf 138003407790235)) (lf 3391829)) (node (node (lf 270367) (lf 9371927891819419615318) (lf 270367) (lf 270367)) (node (lf 2105505) (lf 6272586616372495335436) (lf 2105505) (lf 2105505)) (node (lf 66527500509225) (lf 9076707896060143026202) (lf 66527500509225) (lf 66527500509225)) (lf 8043492070646436053020)) (node (node (lf 61026184060971) (lf 141298653020180) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197556239) (lf 1071933684510949388) (lf 61028197556239) (lf 61028197556239)) (node (lf 139654621749462) (lf 130849266532388) (lf 139654621749462) (lf 139654621749462)) (lf 7895981175048344272936))) (node (node (node (lf 918820095555379338) (lf 7896026214343152943150) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 12416639155) (lf 765703206922960934) (lf 12416639155) (lf 12416639155)) (node (lf 135804116164807) (lf 91262015537172) (lf 135804116164807) (lf 135804116164807)) (node (lf 3440913) (lf 909835983359918150) (lf 3440913) (lf 3440913))) (node (node (lf 1261056277933719577) (lf 9150566947541339553850) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107381) (lf 141301337981010) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 7785480212) (lf 14832853205) (lf 14832853205)) (lf 3424633)) (node (node (lf 3624255527) (lf 17247830049) (lf 3624255527) (lf 3624255527)) (node (lf 14362935495) (lf 76972793561100) (lf 14362935495) (lf 14362935495)) (node (lf 62129856700463) (lf 909818389160312868) (lf 62129856700463) (lf 62129856700463)) (lf 9371756723147742019612)) (node (node (lf 131404458746027) (lf 17247928340) (lf 131404458746027) (lf 131404458746027)) (node (lf 131406606491847) (lf 1071934784021889038) (lf 131406606491847) (lf 131406606491847)) (node (lf 140754200232120) (lf 765703203366191142) (lf 140754200232120) (lf 140754200232120)) (lf 9371783751342576058408))) (node (node (node (lf 113811198697611) (lf 9372026949020989390894) (lf 113811198697611) (lf 113811198697611)) (node (lf 8120639513) (lf 141298385190950) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 945847186716147732) (lf 8120901657) (lf 8120901657)) (node (lf 3424553) (lf 1071967769371443274) (lf 3424553) (lf 3424553))) (node (node (lf 102814874558603) (lf 9298276015816687157320) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341879) (lf 1157560360137310318) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 1071941381091786778) (lf 14967070927) (lf 14967070927)) (lf 5829873768000938803216)) (node (node (lf 12416524455) (lf 1157555955514064908) (lf 12416524455) (lf 12416524455)) (node (lf 6040420427) (lf 765688909446594572) (lf 6040420427) (lf 6040420427)) (node (lf 62129856946281) (lf 1107978974740693028) (lf 62129856946281) (lf 62129856946281)) (lf 9150566931048665137180)) (node (node (lf 7583703057) (lf 141297579786266) (lf 7583703057) (lf 7583703057)) (node (lf 14027448521) (lf 801718802353258510) (lf 14027448521) (lf 14027448521)) (node (lf 139654822838458) (lf 7305712387385840779306) (lf 139654822838458) (lf 139654822838458)) (lf 9298239969427482083368)))) (node (node (node (node (lf 13490266257) (lf 8043618180232095678508) (lf 13490266257) (lf 13490266257)) (node (lf 102266796671155) (lf 108862456250404) (lf 102266796671155) (lf 102266796671155)) (node (lf 117661972979858) (lf 7748434229762512535566) (lf 117661972979858) (lf 117661972979858)) (node (lf 115457138711701987074490430) (lf 945849388021465130) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1466515) (lf 9150485880549023481910) (lf 1466515) (lf 1466515)) (node (lf 32439015923739) (lf 141299190431794) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072629275) (lf 97863514603540) (lf 67626072629275) (lf 67626072629275)) (lf 3522881)) (node (node (lf 1302559) (lf 9298140911126400680014) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 801717702841499660) (lf 1564849) (lf 1564849)) (node (lf 1810641) (lf 801725403852324890) (lf 1810641) (lf 1810641)) (lf 8043618169236979400728)) (node (node (lf 59926403915789) (lf 141296774479886) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432077) (lf 9076689873965052117004) (lf 14027432077) (lf 14027432077)) (node (lf 69827109511255) (lf 111057654333476) (lf 69827109511255) (lf 69827109511255)) (lf 9297996769550045495326))) (node (node (node (lf 7453250302387237781643) (lf 9371873825534146887724) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12349513906) (lf 130849265975329) (lf 12349513906) (lf 12349513906)) (node (lf 52232641470535) (lf 747682203089190932) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105597) (lf 9076707909254282559538) (lf 2105597) (lf 2105597))) (node (node (lf 14429708441) (lf 8855337977568157040698) (lf 14429708441) (lf 14429708441)) (node (lf 7010609527555859234970) (lf 1157540566511796298) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 1071967769371164692) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3375457)) (node (node (lf 1319071) (lf 9372062999808240975958) (lf 1319071) (lf 1319071)) (node (lf 1745097) (lf 693631315408535564) (lf 1745097) (lf 1745097)) (node (lf 65977744687144) (lf 945840591928442906) (lf 65977744687144) (lf 65977744687144)) (lf 9371657643955939688476)) (node (node (lf 61027123585067) (lf 141300532297748) (lf 61027123585067) (lf 61027123585067)) (node (lf 114912858300615) (lf 9076870017950147264524) (lf 114912858300615) (lf 114912858300615)) (node (lf 139654554370230) (lf 130849266565156) (lf 139654554370230) (lf 139654554370230)) (lf 8855220874082240544808))) (node (node (node (lf 1171471) (lf 9297996778346138517550) (lf 1171471) (lf 1171471)) (node (lf 12282388647) (lf 1157533967026012198) (lf 12282388647) (lf 12282388647)) (node (lf 14967038151) (lf 111055640756244) (lf 14967038151) (lf 14967038151)) (node (lf 3408153) (lf 945864781184254022) (lf 3408153) (lf 3408153))) (node (node (lf 14564139161) (lf 9298239979323086733370) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 141303216980072) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1108016358136594452) (lf 14832804045) (lf 14832804045)) (lf 3539321)) (node (node (lf 11678318759) (lf 639588121557712908) (lf 11678318759) (lf 11678318759)) (node (lf 12101532535098593321030) (lf 1107962482066227212) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 61580100878382) (lf 1071947978161569828) (lf 61580100878382) (lf 61580100878382)) (lf 7896044218846057807900)) (node (node (lf 7010555477762724118670) (lf 84664811528218) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8781587041621250719886) (lf 693632410356760590) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727731871803) (lf 801732000385220646) (lf 68727731871803) (lf 68727731871803)) (lf 9150503887250951602216))) (node (node (node (lf 927837190414786698) (lf 9371864822732938641460) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622839) (lf 891806195512819754) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 91267250044948) (lf 14564384921) (lf 14564384921)) (node (lf 3457327) (lf 9224480033421971603530) (lf 3457327) (lf 3457327))) (node (node (lf 120409073868939) (lf 9298086866831360507980) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 141303753916532) (lf 12819325103) (lf 12819325103)) (node (lf 17114587351) (lf 7305658335394219212826) (lf 17114587351) (lf 17114587351)) (lf 9371648630159615164432)) (node (node (lf 31888924573739) (lf 1157562552583929868) (lf 31888924573739) (lf 31888924573739)) (node (lf 120410416439435) (lf 9224137725765430362124) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279995991998988336) (lf 945853783786012708) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 9372080982320913285148)) (node (node (lf 16174686383) (lf 141297579884570) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 78072305188878) (lf 16174948557) (lf 16174948557)) (node (lf 68727329366109) (lf 9224173771055123808298) (lf 68727329366109) (lf 68727329366109)) (lf 9372080988917983051816)))) (node (node (node (node (lf 13423149200) (lf 9371783753541599313964) (lf 13423149200) (lf 13423149200)) (node (lf 1482805) (lf 111061479538724) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 9224173755661961019406) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310388959) (lf 93466273873962) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14161436819) (lf 8043708257722201391158) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 1157562555134066738) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003542139083) (lf 1125997771565187092) (lf 138003542139083) (lf 138003542139083)) (lf 3457353)) (node (node (lf 10551816850933027127310) (lf 9372026966613175435342) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 1548465) (lf 76972793430028) (lf 1548465) (lf 1548465)) (node (lf 2105561) (lf 7748524308352129875994) (lf 2105561) (lf 2105561)) (lf 6198817663272125448220)) (node (node (lf 103365905588394) (lf 1157562552718147598) (lf 103365905588394) (lf 103365905588394)) (node (lf 44535523139655) (lf 8781559983183671934988) (lf 44535523139655) (lf 44535523139655)) (node (lf 69277286588502) (lf 1107996566926999588) (lf 69277286588502) (lf 69277286588502)) (lf 8855364983772758523934))) (node (node (node (lf 24740957921293) (lf 9298140892434703007788) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508531) (lf 7784923169) (lf 65424767508531) (lf 65424767508531)) (node (lf 12618104422856315822150) (lf 909811792090447892) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 3416479) (lf 8781596032871411892274) (lf 3416479) (lf 3416479))) (node (node (lf 14429905043) (lf 8043708259921224646714) (lf 14429905043) (lf 14429905043)) (node (lf 9224218816401005428890) (lf 1157555959674814538) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241869901) (lf 115455700910100) (lf 6241869901) (lf 6241869901)) (lf 3490145)) (node (node (lf 3020234789) (lf 9298276025712291807322) (lf 3020234789) (lf 3020234789)) (node (lf 47834058006599) (lf 9076491715581447454732) (lf 47834058006599) (lf 47834058006599)) (node (lf 68726792233005) (lf 84670180818970) (lf 68726792233005) (lf 68726792233005)) (lf 8855211860285916020764)) (node (node (lf 91277957943850287122137102) (lf 7248027668) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 114912858267791) (lf 747675606019375118) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440295513) (lf 130849669234724) (lf 66528440295513) (lf 66528440295513)) (lf 8855256902879259574312))) (node (node (node (lf 43433863667727) (lf 8043708253324154880046) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 91268123000870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 130849265975316) (lf 1777753) (lf 1777753)) (node (lf 3522841) (lf 108859436630086) (lf 3522841) (lf 3522841))) (node (node (lf 50031738724379) (lf 9371864833728054919240) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 141304022384744) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 747682203089272858) (lf 6376087639) (lf 6376087639)) (lf 3506557)) (node (node (lf 57727112241189) (lf 88520081571852) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564270279) (lf 7748380185467472363532) (lf 14564270279) (lf 14564270279)) (node (lf 132507191861423) (lf 801734195516096548) (lf 132507191861423) (lf 132507191861423)) (lf 9297996768450533867548)) (node (node (lf 8781505959783715618958) (lf 1157516374034399258) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436465229) (lf 7453178238191565750286) (lf 5436465229) (lf 5436465229)) (node (lf 68177976049722) (lf 7748542329347709157414) (lf 68177976049722) (lf 68177976049722)) (lf 9150512894450206359592))) (node (node (node (lf 26939175854093) (lf 8855392017465150701620) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416524441) (lf 1157540564364312618) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 891806189405683732) (lf 16711884953) (lf 16711884953)) (node (lf 3424567) (lf 1108000964973854802) (lf 3424567) (lf 3424567))) (node (node (lf 8043618172539944263818) (lf 9372026965513663807564) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819292319) (lf 5682236762817187397644) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 8781397861293667696666) (lf 17114587295) (lf 17114587295)) (lf 9371765723749927010320)) (node (node (lf 102816082665643) (lf 1157509776159227918) (lf 102816082665643) (lf 102816082665643)) (node (lf 119860459298954) (lf 801717706465624076) (lf 119860459298954) (lf 119860459298954)) (node (lf 140753663541424) (lf 97864319909924) (lf 140753663541424) (lf 140753663541424)) (lf 7379472335485979164702)) (node (node (lf 11879653521) (lf 91270269943844) (lf 11879653521) (lf 11879653521)) (node (lf 1728595) (lf 1107963581577854990) (lf 1728595) (lf 1728595)) (node (lf 114852675792886373586534460) (lf 8781541985277836836906) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8855220876281263800364)))) (node (node (node (node (lf 11476770955) (lf 7600977387255553949740) (lf 11476770955) (lf 11476770955)) (node (lf 29140480991253) (lf 115459526115364) (lf 29140480991253) (lf 29140480991253)) (node (lf 12544308438262711230484) (lf 8781541969884674048014) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9445881521099197104318) (lf 9224443987032766529578) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 46732801155093) (lf 9298122883533751631926) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001394393259) (lf 1157540566243360838) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003676356763) (lf 108858899480596) (lf 138003676356763) (lf 138003676356763)) (lf 3457357)) (node (node (lf 10671579279) (lf 9372026969911710318676) (lf 10671579279) (lf 10671579279)) (node (lf 1515681) (lf 1107962482066096140) (lf 1515681) (lf 1515681)) (node (lf 9445732885817342951584) (lf 891797396399898650) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 6715326497336932417564)) (node (node (lf 103365905588364) (lf 91270269943828) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 945832894541742092) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204444672215) (lf 1071972167417741348) (lf 140204444672215) (lf 140204444672215)) (lf 9150566932148176764958))) (node (node (node (lf 42334217805837) (lf 9372026947921477763116) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 135250735710244) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384967) (lf 1071941381091704852) (lf 14564384967) (lf 14564384967)) (node (lf 3514795) (lf 9076870038840868192306) (lf 3514795) (lf 3514795))) (node (node (lf 117659959230610) (lf 9150548933142830039098) (lf 117659959230610) (lf 117659959230610)) (node (lf 8389107771) (lf 1157562556744679498) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 1108000964973576212) (lf 8389369941) (lf 8389369941)) (lf 3482023)) (node (node (lf 1368103) (lf 9372063014101892137072) (lf 1368103) (lf 1368103)) (node (lf 5772001351) (lf 801717702841630732) (lf 5772001351) (lf 5772001351)) (node (lf 68177036410924) (lf 9224480007033692536858) (lf 68177036410924) (lf 68177036410924)) (lf 8043564128240474112028)) (node (node (lf 131403519221903) (lf 141303216979988) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 909805195020632078) (lf 113813078204559) (lf 113813078204559)) (node (lf 113643749955258445145505848) (lf 137447141703716) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 8043618178033072422952))) (node (node (node (lf 96216999387275) (lf 9371873826633658515502) (lf 96216999387275) (lf 96216999387275)) (node (lf 3825639449) (lf 1071947978161569825) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 765703198936973332) (lf 5973385289) (lf 5973385289)) (node (lf 3359007) (lf 1126008766682005574) (lf 3359007) (lf 3359007))) (node (node (lf 49481915809819) (lf 8855401035659521736776) (lf 49481915809819) (lf 49481915809819)) (node (lf 4228341791) (lf 141303753916524) (lf 4228341791) (lf 4228341791)) (node (lf 8523604055) (lf 909811792090529818) (lf 8523604055) (lf 8523604055)) (lf 3408255)) (node (node (lf 57728185999397) (lf 1157533965281181708) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 6567806579146423091212) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 93465468026916) (lf 131957436039342) (lf 131957436039342)) (lf 9371864809538799108124)) (node (node (lf 3288703017) (lf 891801247240732698) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 693632415725469710) (lf 7583965261) (lf 7583965261)) (node (lf 139654890217690) (lf 8781596026274342125606) (lf 139654890217690) (lf 139654890217690)) (lf 9371909852132142661672))) (node (node (node (lf 10035389090458612408332) (lf 9298239976024551850036) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 33539064487979) (lf 141298653626410) (lf 33539064487979) (lf 33539064487979)) (node (lf 67626206978075) (lf 93465736462356) (lf 67626206978075) (lf 67626206978075)) (lf 3391803)) (node (node (lf 15944730714125) (lf 8855392031758801862734) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 639588120148426764) (lf 17114325151) (lf 17114325151)) (node (lf 1056857) (lf 765696606027989018) (lf 1056857) (lf 1056857)) (lf 9372080975723843518480)) (node (node (lf 102266125508746) (lf 141296773922830) (lf 102266125508746) (lf 102266125508746)) (node (lf 59929625469003) (lf 9076599801972504543244) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727597867061) (lf 945864778902454308) (lf 68727597867061) (lf 68727597867061)) (lf 6862999530218191224862)) (node (node (lf 32439284441139) (lf 93469293232164) (lf 32439284441139) (lf 32439284441139)) (node (lf 6040485971) (lf 7748380186566983991310) (lf 6040485971) (lf 6040485971)) (node (lf 140754468700348) (lf 909820590197129258) (lf 140754468700348) (lf 140754468700348)) (lf 7822230229749414133804))))))
set_option maxRecDepth 524288 in
private def p29206 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eec31b86d30be122ae13e81729153007408448a78c5e18b411e8af3113b178415680649127297412b8891847a010a435c6310c5a23ec31788fd06420c6c2bf823310dd202632d86d50c9d1eee2e4862d0c5e23f4288850906360c4c15a84af1166173c478474b864a0c6c0cf801f032d03f607e81830a6600dc02689648d2f1afc34b4747813e02743a346f786420c6c11940438c5a18cc453862f11561eec56d853111261bdc3a585170a221094048800300863cda3ddc62d0c6222a431788ab06420c6c2bf823310d51bde3168633114e18c445486f71122148431788ab101214cc566474b8c5a18cc453863111521bdc44885210c5e22ac44e857d15a11c3604680028def18b431988a70c6222a47a385230f7618bc4558f450022003c38686f702560f8c1968893098614c43a5803100fe191431b869d07091d2e3168633114e18bc455853112ca00e479a874a9e9300ac0014f478c5a18bc4558633114e2b34298832d11253d160f281e70f76003c37b4f43891e2aba2fbc2c10bed3d0636a86d29e7f28a400489b49e7b190432b4f3b939216cc4da4f3994f625940c38a2c9e6f271c002896a9e6b1444193831b02193cce01480029e6302540014f2f86360c4c03282b29e5b0aac7884f2b94f62b640d68a5c9e532ab41cf8aea9e4f008c07d4f258c5e18b42ef84a500c93c8e22483489e43025478fc02300053c7631684f30a3d3c6e25d84d71ded3c66314845b09ae140277bcef702053c06284862d1e01039e18985090245038e07380e300053c5e0bb81969e2b00740244f1382620422788c09304293c3e000817e8d6f140435b841e9e1b14043078ef10d5d3c2e09880e5021111d623a85c78c62171a784c13105960bb419440f783d2066a07ac0f7000203d22bdc63307e215ea783c6330af53c162b3854e9e070f9c781851e9de73bcc1844f0386ae0f32780c55d07a53bfe10a82289dfb3bc432c4efb8522081a77cc6410d751b1e31c86c69def140432d86d50d613bd61c683cc8d6f1ac4350c6d50d4d19ae31f86b70a01064616181908a0b14141e64191898614dc0c883850cd61ae43504ef38d0a3bc636e86da854736942458d98849b0a8c12682149ddf25644ab83289487290c52283288ce71b243394eed859e08aa775c2cf03e20ca2774c3a10675291e5238a490651269e11a81a102a51f0e11a87c2934b26944d383289dcf111c2094ee58dba19f2771c09718a13b8615481809dbf18442d7460f8c4a183a76ec6d50cb53b6e313862b0a753b661bd83648d531b743544ec78dba1a8a760c1ab02e13af6010838d008d1f0e13e82148f8309f44d947bd8c6618bc316891b0a8a24523d8c6330c621f0c3de85210f81019609f86330c5e18b42888509064a0c4c03287b10bbe1784154855b0aba073c03383c509563aae04b8002936706ac0ba4961936600144b04e99872a0da274ac10f01bd24a6319863112511ec603286330c6218bc31685110a121ec42ef85e11d52156c2d385a904fa12ac1ca8427046a0ef4103833f150d1ec6032813f0c6618bc31685110a120c9c190831b0626095c2ad855d0bbe178413e82af0392048c74a8eb70f623a242554e95952a18bc31685e104fa3af2744c51b0a12128404883cd0892030a505c3a106d1229631986310a4a149c45247b1872a12841de87b1151524a6292852712511ece04880028f632a1c3d4c433067d0196317862d0bbe019476087a908f204fc319862f0c5a0c94190831b0bc205a43d882a91522282c1158a93151a2a3c2b381570f663b143f347b184fa1ec45678e8b14f11ec613e8e9506360c4c157813f064a074413e832102d218cc318862d1d3229f453f8e890ace1ec42d98ec715023aac3d947a9827e18cc317862d064a0c8418d8ac5151617841548a2302d2065c5608ac314ee055c0c485670f513b5e51a8ed5801226fa769c0ff01b922662a4854511313b4621384009d9f10cc2004ecd8ad614a2765c1550a553b262bf82049d8f16041ff4ec58b060ffa761c1ad02e13b06318862f0c5a178413e8207046a08f42d48ebd95de3acc5204e87884e169a3d5c1b3028d019623c813f0c5e18b419083130942178413e87ab05523aa412b8e8700ca3af275fc15702893af675e8eb715753af61b48eb715ce0e7c5554e87827e0c4c1908ea904ae11e40328e869d5318c43168ea89d770e041b34eb9847a080a75bc23d040d3ad600389609d6708841024eb184460812757c01b00dd21a62ca88689d5b16543d7c59312311eae18d8313055e025c13e87ab0f5e3a2c74449839436055c55847af9d160c84192813f02d20c6c0cb831303a218cc53d8a0314f2159c3d487af031e06cc4ad8e9313051ec631986310c5a1fb43f285450f613aae10485a88f5718c431687ab1d53112c2d347ab95b229f409f8631064a0c8418d8ae7032e28d40b48ae5159e06242d981570f553a9e11a81469d4b18c431684470b4d3a8e14782069d43006c74fc08100dd3a7604b821480cb146c284809108920d2406183d100ca000a74dc08f00053a6674581731d2f062451a4e9594f63a2c56c4e938036000a748c9110a8a242a747c39f067d3a36319862d038a1572745c1ad02e93a2653c815714053a1e5488a89150e3a161cf83689d0709442d44e8187c2079429285709cff0c94190814902d1) (q (ReplayFast.packedGroup 6 0xd6400c4637823e075a053c0a70ed61d6406c872e814f029c3c880d5119517de4f5856713cd17c64b189e701fe26d2270c62f0c5a1782160c2c109c20a4c14a8a6c89c32a141478a9688b703644f942c193b227cc14889da807303f4322803882330d6400b40a980ee18c431688d50a461f1a053c0d701a61e8a01fc29502e500ee319862d0ab500e63168325063625940cd80390dde00fc37a4039807200ec39c407994b22b4c11e8a8c80ef18cc3168511064e0c6c0548077021a1db203bc119015218cc316851b0a220c94190831b0626067c1c9883f00f20b04777818912b600b4001862f0c5a18cc4a080770c6e196c190831b014e023c38982290e962202160c0790c5a18cc054831b064a067c41f85110a3604641c98327006e06340c786fd1406022c016800302fa05fc046808f03863cbc4fd40798c5a18cc03b86370da618bc4a084c50c6224fc31185f700f1046605486330c5a0c9418d80fd033e20fc322803f12c9045e0168002815b009400140778c5a18cc03b80798dee220203bc6870cc2193c317862d0c6625041628129015218c449f86230a360c9c192826105821c4c03b84f908b6118c49588e5015e02c43d2804305ca0c2408e804f01161bf4319862d03c600443f440778c5a18cc318893f0c5e25042bf80a912d60c9c31686330c6224fc32782c10e2617c4130862f128215fc31186c50b7a1a1c33082c5025202a428d832501fe01e449580af01621e9402182e5022e0c2402780770c8501e635886610c5e18b43198941098a04a40548631127e188c28d8327064a164c02180ad0f4a13842808119009e01e4321c08b0df917c631686310c6624fc317865d12810b06130812908ce026c06240a98c5e18b431989410c6224fc01880a90e2604ac23382670be222043a3862d0c6619d43d280a90e2604ac288832706360424068801d01c60b0400188d10da2039416f8643126a197c26e811a858318bc3168633128218c449f85f1110215fc1608623003a038c00188d101ca24d425c85cf0be51d2e09584c501361d2a2f8c5f111ee3a6c31686330a220c9c18d801f00360074010810911f61db247bc5f10c5a18cc31789410c6224fc28b8511064e0c6c2be891f084a025c0018e93003a008408488f70ed923c64f385b313e122a679d89c690cf18c43168e82901302343e6c01d0005194636486508cf702cc00146758cf619d400147478eda131404d874b1012031236bc689061119ee193801b0f99038628883270636038408446758c5a18cc05487130c5e18b431989410c6224fc28b8511064e0c8418d808f0122023411684250212220448f87470cbb15fc4e3465982d2004a323c32102d1190609580c900fe040632886c90c8d02a608080a78c6618b431789410c6224fc31180a711e202ac054808f011a1e943b6892b008616ac22d859304b60b944f88a9501a63b2446885bd1e5e1b3c12186410cf5040601886330c5a14442848327064a0c8418d83130006007c00d801d004222a4073876d0f4a23dc33a8043016224ac270810101aa034c49a88d1095e0abc032824f039e260452388670aba18fe0d88a62820318bc316863312820b1426281290c460c6c18981010cb21974321863f0cbe1b5c08d85f305be172415a88d08ceb18bc316863312820b1426281290c46144428482e50cea040432c865d0c8618fc32f86d7023617cc26e85c9095e24d233ac2e50c5a18c4319893f04b618bc4a082c5098a188c288850906360c4c06a80d3126a234425782af0b9201940fe85f304821b4436e867491f718bc316863312820b14262832701ce1e94318893f0c461444284831b062627bc4c980d501a6044449a88d1095e0abc2e4806503fa17cc53386d1049e190c021867504b6090247bc62d0c660c9c07387a50c5e2504318893f0a2e14442848321063615f42bf891f1102109411688f70186104c1278209095e234403280d313ad23de3168633064e039c3d2851b0a12100c2248935079a035448b897713c60e844f048f18a220c9c18d808d021122a62888327063622a232ac6b90ca9235e0138002916718cc31681cd0ab9224e5508ab1073e2b3a437c2550b511d2e16281028bef15fc2fb47118c6618b438885210e951c46319862d0e222392421c8430d5d21ae32886c90d6518ee31d86488d5b190435648438dba197a414c2350b391f4614982068f7718c431687ba8f9b007407347bb88a6169a37dcaa3158610cc56f46458c6618bc31686450df625023afca8f15be0c8418988928e97149c3f447118a461f3237dc53510851916319862d0a6214dc41f463986360c4c0a4808d056606022f8c321063608a2161c6410c9903f616180fd0e96000a161c08f0c6218b447d863311ee0b0c3e88523151a28a4190831b136a08a42f842c381fa1d2c316863111f618cc47b80030586235c2908639011e2a3231cc321063607f411480fd0c6218b447d863311ee0b0c46b8521145221bc10f89b48be3087c43742c386360c940cf862d006218c447d863311ee003c00886fb0e2204b40f383e300fe119c13381e18c8e18e432880c681fb18b431888fb0c5e23f431988f7105214cc56685210a46235c3e8800f0df603f43af8f350c6618b447b86fb07c618bc47e88290a66252416181e10c4600c4024886b00fe007c010801d0c8a) (ReplayFast.packedGroup 6 0x229c54b48c395422b4c2198ac09173230c45c8aa6912318bc31685110a12242448388910b9a12b415388b48c7f18fc0d581b314f918fe31f8a4891a3293c2198a528f9729dc2198a728f3318c43cc87ca919b17ac04e48c3874e0eac54d48c18552178245dc43315951f6e553843315891e6631887db12521e6245cc3a1156d1f2e3ed88e10a461f2a450c60314c62a445628ab7047a2282457c8af1e862792457c48d0912278a3f1c6310c5a01dc49c85230fc5228e2888509095e025425448439086265a3a5c74b0e8e18bc021874b0b9a228a450c0430c621224450858f080122a6319862f00ee24cc2e688c4913f11e420048998bd6175a44aca35000e259a448c62f0c5a241c48485cb12011e46317862d0f221d1c46185cb1181223e2458900911b08cc10848698c6618b45738abb15920e7c2448868910f221c7948abe91171ea4529488795e61ea456548818c061762435c48f06d121a674888568f2318bc31687911179218e3e889e090c31004562485f891a100242ec3130642095c3178aeb14c62b9c5488ac5047a10cc021889f10b7172c200483f86260c8412b8aa7155a2aac527883f150d16ae3dc85aa90b318cc42c48558a8a244a3e3c6330c5a1f1c42a4859828e226402148538342051a2c8c8950b2224123edc6330fb5212612780c2908f06840ba47ed9562224c1b44561872a06842b047b18e2218cc31887590b9a1ec44668527115d1d6631986310c5e1d623edc7db1252237a388c6310c5a01dc38887ed0a4a23a2421c3130642095c4c88981132a261441fc603112120de046811f01851f7e318862d00ee24bc29187de903f023408f80fa8fdf15140ba47d78b22081a3dcc235040d1ed631986310f6a22944468523111d1ede579876d152d01e652c8079028d1ed631986310f6e1ee429087b48fab18bc316885f10ba172c1b447c98faa1f5c29087c88fdb18c431687110fd91fa630185508c9318c431686488fbb18cc318885b10b2148442947c79212151448146498c921f1c2c8858f108d1f1e31686310c92010c2c988628f4b047c03947a386420c4c12b807900851e6629087dc8f2f08f45454791924a1734493476f84fa05d23b6c23d028d1dae213833e8eb324f43f3852711c51d2e31780431112172c44547478ba2173c04e473988f20da2397c6c512221734487471595b20e7c5514713852a05d2362c62f0c5a22dc45d85cb11711a6e1a5833a88b71fdc2a187f280af0c94027831303aa0d7c288850906360ad4257845b00ae212c45b81b10da1015e1af85110a1212bc193804f01ce0e9c368878900ae213222dc35f0a2214242578327009e039c317862d0d8a06c41d3869b10be217442b85cd08b51bfe2e588148dfb259c1c08ad88deb203c2e688368ddf25bc1c08ae28da715242a380768da327ac2478aea8d8b27ac14a8aea8d5b014c02a877c8d3718cc31687990f2e15143bd4665891e0d9a32bc0fd0c6618bc47686538a86207c29988ee83e707cc045464d89d21882324c84910d221821f6c3ed0992147a2b8c62b0ae117d61f9808a821b04c408645f1812e104a248c2c50be90f6623584ed07ce147a0f2c12707ae015c0f0c5011086047208dc62908c21402084c11b09221ab433240c984420894644409f84ce119c280886b018902760f0804f0c5e18b4318894300ee0c9c288832106360f642f8892108c2195c290852311d61fbc007801103ca000c37f8715025a0f8c03e82670c921afc32980c9013e0274443876f045a024c08445f187b217c400189b515a218bc31685170a220c8418d8425012e1a6a2f8c3d903c2013c317862d0c62250c03b85170a22148429188eb0fde0cac00781e511fa000c37f83df025a01f432686910d7610942028407126224ec25b8f1887b30784027862f0c5a18c44a18077064e144418d801b0046042c3b781290be2148429188eb0fde003c0f280110dfe1c541f1826708ce01f432486bf0ca60f6406445f18c5e18b428881e100360c6c1938023021617c43b746bd8386060234dc22d151a088c4434699803e000a0f0c69906b2078234cc62f0c5a18c44a1807711d6148432bcad1145218bc316832106361a621a9cea508490786317862d0c62250c03b83530a42148c47587ef03ca004400787150dfe04ac133846707c6195c0f0807e8cd302543e64657806201dc316862f0c62250c1a9852111d6148c3f780110e2a0c94190816907b218bc316863112860c8418d88a9138e08cc4cd8867110e08844d543d98c5e18b4193851106420c6c08682330ede026c443435386a6079403b862f0c5a188c193851b0a120c944c78aa10d36195c2b883e307b20f7c37f891b11fa3bd4045465786a62b440f2862f0c5a18c44a1832106361af436186bf0d2219a432b871500221fbc13281630d3326d41198225110d195e32989470c5e18b4318894304ce119c06341e580ee18bc31681e503ce1fbc00786fe86a718bc3168631128601dc31188eb07c2118c32b8715131e2a841a986990d721b0434d85711d02079c3f7800d0dfd1a6e317862d0a3614242a083ab07a6246a32bc62f0c5a18c44a188eb08c601dc1f0812b04ce031c32b86910d360d4a325c6b90c9501ee0f383e300f51a1e318862d0b4d19d625183768cbf0074327465d831228a232dc4490179193e04980028c87))) (q (q (ReplayFast.packedGroup 6 0x1154193824f011e054c06181c301ce192615382148c8f145c284845500860c941908a5914d2234430181690fbd01e628b850908aa222c5678ae70fb601e431bc5b315c901e62e486310c5e18b42888509125a24bc2e685cb117e248c15384ac808718bc3168637008622745564043808618dc42c86310c5a16a411a85a7084e222c3888aea808718dc09f888b06420c4c323825700863c945798aeb114e024403c84270e2101e631b8f2515ae04fc1928321081e0cbc0b4879880871924021891b00c9010e44586470a2e142422a813f06260c8412b8637108620dc02180788c93145c2848455027e0c4c190864704ae18dc44588870c9220dc42188c380520ab40c048439176237c421488780ca221a323c647118218dc44d888b157e3ca43b5888b113618dc55f8f290a3614241e5809715ae04fc207832f1185191e31b889b1182191a42ec08f0429191e44588868c6f18c431686370c8e16a42d38235084e21745438ea9153e22461038747080118de44586310c5a18dc2d485a71d5208d4213871111221d1c43048918c6218b431b85a9046a21744458207152118de42e8637005a22440c087b31116192403c489190ba3cbc0218095112122861c6819e8e231c4419f489391fa0dda448c1170c6d217646086378c6218b431b8a9b0c8e169c2138ea9153e1d2e24484008c8f222c2e487968c6f172409f888b0c6218b428885090c8e169c213874b1d5212a442e872f0c6e2b1455b86d108012176318862d0b4e16a405b8f331e5d1d2e318862d11f6191a388c6d3028d191e32387110e961c443d8c0290f651c4632385c9027e222c28b850908aa2174021872e8c8f04fc45087b1012e191c3db851b111614241e585c90a2212bc36284111172224c197871111211ec63db87b080873cbc44586490085228644585090b92144415384af011e1ec4209842711420cfa461c6470f6922be11a82108f63222c04785110b92142425788af0f62228645c88a1073e02b44c548a19116224605689908f63145c28484550a36222c1e585c911221f6c3d888c290d3055c48b485980ca207e15684e08c6f0c941898029011a03ec31b81808f6318cc318862d1222243448585230a8a050a397c5110a121724254851b11160f2c36288b9073e2a244c58025103e144428485c9095218b445789e311520a4c2a188ca8d8b1b143a3872e8e231c442a187b0907f17ac568472f8c5e18b439747a380ee1e8c2b3875e8e9704fc4458065107e0c4c19082570a3614241e5874b157e2bcc79487af067d1d2e445813f06260c94048874b015a075a3a5c88b027e0c4c19082571e5e14440328509095e1d2c434851b079620fc0c080251086216445c88d890d32a4411e8ae690b7009403948598a22019428484af0a360f2c4f88995157622e40d9848f10ad1ede014864e8f2f2a9c5558aa1155a236c30180768c9304fc189832104ae145c2848455064a20dc0eb4079827e145c28484551116019441f8649034201e43db85090a220194256813f06260c8412b86330c621e443a5879713e22b2454a8293091a231c4628523028519262848511095a145c22a888b0c5a0c9c28d831b03020094016801f07a6039c443810b10d21e443ed84330c06029c4f2404391163cbc1568029008619241bc80eb01da04fc28b850908aa0c4c19082570185192609f83130642095c28b850908aa18cc28d88371e01010e09f85170a12115441f885d06260c8412b851b0796010c54b8af3047a2162021c5110a1212a409f885d06260c8412b88691142192402186d30f2e216a46ac62f0c5a2352493c7b90b51249652788d1067d222e28d862d0c66156c284855d03920f34445802d0e19246e317862d055a23a42f1479788661e5a480c2931d61222e480851b0c5a18cc2ad85090aba07241e6802d1d1a18c4317888b1d52246c52989210b4e177c213889e92433aa45268a5313ae296431885110a120c6c18982b314d612b4149848d06ee22a44638521065a22b248dc62d0c66157444581a1120d245e110813c920f18c43168ea70b51222e28d862d0c66156c284855d03920f341ca8e8d122e29a4527862f0c5a241c2ef84a11115245e480862d0c6615740d0891715561db454349178a3618b4319855b0a1215740e483cd1d1a2404032802d1e5e05fc189832104ae0c9c0738917084e144428483250636067c1c68377095a024406149178c5a18cc487c55b072a0cfa484c1570285241e5278a6b14b218cc318862f064a0c84533816914ba16cc2f5893d0fd6149419d49018c5a18cc2ae81c90a36156c28488c1079923f619884108c8f0c9432348fb84a616a2460c02d1d351e663cc8710913718bc31688c08f5f18c4316889b0f5e010a44dc58f0b2a226a46dcaa70ace2a8a46cc6310c5a3ab419f47c98b66166a3dac6330f921ed4293852311b11ed631986311226149446d47998f6a1e6247bc4a306f123be317862d11d712842ef47b58b2a1ed2474c4a700c9239638684ac916b18cc318862f0c5a22d44818909120a241c3e985230b9a2b5a2c8c59112111f6e3ed8ae690b718bc3168909120e1f1c562885b15d523863e3889115d51f2631986310f91237e0278313064a075c284851b07a6145c22a883f10ba0eac3e347cb8f962a0246ac4a70bbd22ee55688bb15e523464688a68914f) (ReplayFast.packedGroup 6 0x18d40b681468fa7006c04080488c6b3adc13e823d040619ec0b8863508f2179c3008599028a148c29d87a58bd217923d1c5650ab91e5e66e8791811a1cbe08f8f268c6b06ac20083ff06ce0da4218843307ae0e041d686a30dba18d4052800a8d0f0f241a44163847a19ec75b827f050e080c0a381a3028a2894513825d06121a24364866702c519ee0a28139040516461b3840106d20f541eb843108660eb476386a487ab0d9c20083ff06fe10ac20f43cf80461e92114cc09035a30020ecc3d50a0e0f3a0e9c1d3061e0762073c4af005203c2051c1a1030101e67688686808718c4317862d00f208a444d8a870bc209f4493888b00f2028c114862d0c5e177c250889b150e146c28483cb0bc209f40218a4f155619ec4c482070b2208d420480e68453222c03c8aad0146010c52786310c5a146c284822907a626243cb8867150e16a411a872f005a23dc431472f8e5e2a6a114c0a3008601e4527879710ce1e42051c04300f2293c318862d10de1f4c03c87a31312142428d888b07a62a7c1148a870a2e2aac22a8591005a0de423c84a713c20ffc051827d09c1028e10280dd014626ba2c8c62f0c5a2a6c45c8591046a081c13e87390bc51f4e03c87a31312142428d888b07a62a7c318862d155a1e5c3e9802d06f211e474384008fa72a6c45c87c789120da23cbc07911161e5a3d1c04300f2293c193823504522a1c2d586bc845301e44458043149e226c433879680f308a475480788f230c6c18980250d7a3cc4159472f9172081c3a383688d7b009435e45ab84fa081a114c079008618c4317862d0452177c2d485a708f2109c12a87dc845301e4318862d10de222c11480790166010c192831314c629ac52681d713020eac397827d0ed618c431685aa8e5f1cbc33bc02d030108a603c825b0452009403c80b300861c3449046398c6218b42d48235112108a603c822904b7095419342299116009403c80b300860c6c1898a6314d61f7c39740b38c6218b447d40798c5e18b43c880b311d602cc3d18791005a01e4021888b0a36142418d83130c7229aa059c791005a222c0598375114222541148ad31582263c121c3ab0f5108a64458791005a02cc1ba837908f2228444a82290756263476789948453222c02187910f4600b40598375114201e443087d3112a142428b84550f8e2b2419f842f152a18c4317862d0c460c8418d85e104fa0cb442a889d05ce182c37089c90d9219dc52082290486087c12d88748f8f00b41ba832d0f8d22561c688948fa71f4c57548a1816619ec430c791005a02cc1bc8479008623443eec40114a502ce44587910a12146c1e983950fba0c9c01681c3016605f242ac207152902ce0018325063602cc0358081033d210e23c85de8fbb010c49247a380f2010c44d8a6b0f46010c03c889b14d6222c57587910a3614243ee83d30fa7265c1d587d28fbb00b43d7c1c3064e0604105c20b00051e4603c8043111618bc316851b0a120f2c3d7884311421e4433d88611176177c2f0847904fa22d43ee8409000611e400f836912c11f762c882350122103c19787c7040e2a323e3c5910c6618c43da889d02921f1c3ee858f10a922ee55f836908f21dac447c09108251e46421804300f21ebc28d888b0a120f2c317862d0f2221843e9888f055a178245ac3691575229e2458368911f01e428d888b0a120f2c02187af10861e4443087d30c5a18bc28884ab0bbd1f4e28b850908aa18cc3188af315ae22ec2c889050f8e240c29181490fa51e4628d888b0a120f2c317862d0a221e4425585df0a3614241e58abf1e52223a450c04300f21ebc3d1807911362bcc42180430f5e146c44585090796145c22a88a110c222ec470888f0b22052415388b4911f142428884ab0a2e115455f8acb1176223c4f948a18a2e142422a851b11160f2c01281c31dc22afc45d8f2911c1210e02180790f5e146c4458509079618bc3168aeb156e177c23c867b141626423d7c88b0c5e18b45318a5114d61b461cf86c58e72177a2c8c7af0c6218b42c840799116146c284831b0626172403c86d10d8a00b442188a70c7318e4159818102fe070c1e98375064a0c6c45048a78d8a00b47558078913b18c431680771232148446e484380862964534860300ee159c52e46c58a221724284889d0a36222c1e586d10086210c33d88610d8a12bc01488a3000519ee01281c3064e19ec42d489d80f222742e4831b06261ec4159489d808601e4368851b111614241e588430f47025c3d1486191720e7c4c548438c6218b452c8a6914a2180c1cf89190b66299a368c07910861b443ebc02d0f6518e6016888b0a36142447b863907a51b464458a9115ce1724318862d0a22142418d8313156e1ec425782b313d61b4414988cb0fae231a421c079012e222c0218a630f471c4404b824f01cf054c0bc800280f3039c03c85c91116146c288850910c200b43d188430302070c1e988e506f1210e03c8861005a1724421488787560cfa31cc1c3064e053c31c80028f47010c53486030f45218607380790b920c6c189872f05662166014870c8f2300a40e187a481cf01e428b850908aa172444587db01ce21643c8847910c12166016884386360c4c3efc70d0565191e44f837881cf2b143a58ab680f301e407386468e23093c10a43278386054a073c5170a12)) (q (ReplayFast.packedGroup 6 0x8d431a835f084e10cc07c8d4516760e0433cc3490ce70e541b242e3855609060498212844f008c386413986b20052093c38106c9046e08d81271b9e04e411d8cf5034b0aac7968161846a18d209cc427086637540478349072a0da423c848b07f233d415582130bca085c2f4858b1bc9049e08d8189024e08d40b881731db60684171816104760694113827d0342172434a81390c02165a113cdd11e5a33da09cc23b0b6616e411385b9027a00240ed8401090204e2113c2bb05321a043398009044d06966e68f2d19e5058613e8235086610ac218859302c20c1c0d2885d1ba1069621381a5072a1a0c1b48365027a11ec1be800902be267433586790481049e0c4811b02e609f40b081270c691a562f385630d2711e474c412788660c1c0938691801231b2183c00918c5049e218842b084e06240b8817305ba068476d85c90d0604f400481db02be04e40d28599024e0e54183887506d104e609c8523057e14ea341c27d0b92085c15d8683011e084a341ca4b06920e541b48365091611ec1be82990d06140211dc48b0801046e08d8218846f0e8419f4219801231aa08dc189023605c20b0c00918d1046e08d8237047606240d081731db609f40ff827f027a076c00481610432100423c84810fba165c09ccedb0a4616dc09c853c843310cc21584310b2631b46318127884e06941ca8218823706242e4811b02e104260938108825304a477b412b82523c6a02bc16b00ad027e095809e8d1f00ac47b462980861f2a248c627092118361388eea8b8318a42e045bf8c5216fa081c1290205182e312860a8c13189430645bd8c4a1822096c6290b7901fe096807e818b04ac06240c78256031a2f9c6270be515be315856e8d071a44341400b8d72002a331c6b90cc51a3635f869e8cdf1afc337468b8d921aaa344c6d50d3919fe36a867e8a031aec28046858d6a140233ec6b30a0119b635885008ccf1abc28043098d1a0c2231ec68b0611002e31e800a80fb04b403e411d824e0472326c62d0c9907ce09a81f28beb04d42fa407b825a01ea310c2711dd9187e36987bc811704d404541078262041a085c131021515e631985788aef18cc2bb45758c6615d22ffc62f0bfd187631686208b8b18c42e245c38c62170a091c12f0245186e316861e8bfb18b430e45fb8c5a186a2fcc62f0bf9164631785fa896b18bc2fc43d5805a0de21a1c04314e5086609c8364834b157c1a18565069614a20b0ca5514ae058418486890d92199a09cc37f07a9046e0c4820704fa09fc143828f04060864110821f0b2218d409c8427086210cc2158a571ba6046c60084b50692069423d839507aa0d922c8c207051e0a1c13f827d19ee18d45308a5f086210ac25a847908f61e4460181a506120f54347853f0d221b642f944b587fe0d9c2c884bd034a0f5209cc27d0342062431a8427086210cc215811b027211e423d85e70c0216643148c05034a0f5429e836507c315941ca855e87ab0df41cdc99d036f0c242808ef90d1d04e60d0836706d20f541be83950d4e1b5409c869506a214b42b2855e8237013c2c884790f221a1c677410593f2352c6a489f51a8635346a7810502ea05c413e827f050e0a3c0c2818d19ae2cec07c83fd080212d423c848110aa08dc184867d0d1e2f8c34886bb188e10641cd850081f300744fd89f7084e10cc1f08d4506920d1c0468395078e0da423c80f8820b353c4fa89f9020a08ec11b869b030a062c18486850d1e1b7434886db0cda1aec0db869307fa100425a84810c1a165c08d839b87360df41b2469b846e08ec6a789f513f205cc13e827f051e335c33e8be3034a0c24342868f0dba1a4436d86bb0db21a4c1fe8401096a120430685970b66046c2f9837d0a7d1a4e4fa89f9084e10c4219842b0b2635141a48347072a0d2c1b48ecd08f6140233ec3e1113e1e42082c9fb13ee081c13e828f19ae18d4213843307c235141a48347011a0e541e3836906ca11e41c08b3b003a03e6781810501f10f8621384330d0e3512037c06f07c219ee6b686718012322a1f0c76d0cf606ac11e8d931b1a2fac75b827d07c218d62ce84010c0211e42f343e1884e10cc3438d7c80df058c0378d73075b0024648406f80de068e6b78009191901be03781a3035306240b841a3940a28240b88175030a062c0a3823f04720c24342868f0dba1a4433e86bb0532122c20083ff06ce10c421584bd06fa1402037c1a90356068c0c4817300de08e40a0813d0012323c15d83ad0802120424582990d0619f434886dd0dca19c411385b30a56165c315860c875b10c4219842b0b2614bc29583e106a21a4c36e86a30cfa0eb4453829880df06ac0d08ebf028a30440aa800716ee006c040806f0232005c1ca869b1c41068e0d581a9034606846b88d7517ce18d4200848b19b6222c11a808d023e20dc1e780bb08de13b41e4845491172824502859d0b3616e443ac60108f212042f3860d04fa1b6c0b986dd0316218e34283088c6b109c21986871ad5058e0b186350cf708f433d486186121a4434747df847a3afa31ac23d028e06ac5f881a11d6e09f41478ce50fbe18d242ac59d0fbb18042f3463586d20e541e74163847a19ec0b186351d6e0a3c670814704fa06ac5f687dd0fbf11e43c847dd83562fb401181a106ce0da41c083951d3e2d1231ac23d1d6e) (ReplayFast.packedGroup 6 0xfdc11d8ce706be17242c68da700de058c0498f2d0f9a08d45a5818d07021a040b986ab053108e61a88a2f14660fdc1af85c90b1a10ac218806f011e23ac5a588091d26339c5f9848b035626cc1b38143028e05c4141837f06fa077c11c439991ee01ba1a8c3f7031205c40d6835f0b92163403788f70edd069e0d8817081f3069407c8d4f034e3514219839f06ca08ec1c08cd7011a1f3459d41a7834a03e46a785b9066a352c0d28d4f0e2227e44fa8567093e181c0d383cf030a062c1b28367073211ec1a8471189020e8c1b446078b6e14a422f83fc8b730cd44fc89f5085610c46a585b9079f159c0d3849f030a062c1e745b986ca0d9c1ca83a708f2122c5f1869f19ad0f3e1bf83ce893f06bc303854c834f159c0b981710a7614f416e81a709860afc1e7c37d06a306dc34285b90d2e0d4429440f9923e1c440c4817101f2151c0c4817101f206c40d0817304fa08ec1bd83fd082a0ccc1af834b06b624846778bfb079e1e4424f83ca92430e7c19c4711923e06240b880f90e22151e1b285470a791c461bd83fd082a1c4246cc18911b1247e21987dd060d246e23d8239028d246642e8d6a8cc7198c18448b5916a0cfa488c395114108fe0d58146847308fc11c81b6921b10541fe490b86c21002482c27d0f21222e1838d448f83088410141a58a8203e40d2854106be0fdc2c685c900de23dc475890504761f02293c59b0a4e05123e0c88b19d22c8c2d9859b046a023c74982150f822f3a445cf2d012608d43e4888a920b23dc47584330fba2d040478e9317d2240e0d589b30f871f0c0a348f782ae062475f813d02e608d410b827d041d069647b854106be0fdc2c685c900de06942198d81011e06240b888eb03562e1c47dce93183523de2a0835f07ee16342e4806f0fba069611d81a491d706341c088d991b2239623c8366834b069467188e1801230ea46fc1891d8123762cd85970c4a0b9c353860887f710541fd48d982e614fc13e87a485330afc14c48bb8b3622ec11a88d182aa054245fc5b30b1120de1d083648d4b0a7410946a389160d9a33cc223040515ae0d0817087f30fe433c86a30ad63614219856d87fa315c20e8db68ad71a8c2b5818d16961a942b686de8d4b109c1a4839506d2122c4048ce68ad71a8c0b9817103420b740a9814f046a05542b5859b0adb16cc6db456b945e28cc213842b08620d1c1a4834b072a093c297852d06d235d42dc856d0ad611ec13f81b68d4717240c48edb02e605c40d082dd0d4620dc0a982350b3a166c2d985b700120ff43528400906f06842198153049e388c003828f1716202468e46a382a6053c11a8155027a002415d86a30b3a166c1fe84010b6616dc352c48108f6107c3048ef10d491a8e213842b08620d1c1a4834b072a14bc29683690b7215b42b5847b137a06da33cc76f1b4d18d66b5823717cd13f65e7823719b90fe631a867907f208ec41b88b9034205d4351823502a2055445d85b309fa33a245dc5970a5618042b285350ce719cc2ad48b982a6053c11a859d0c02158c2ae864587d2191241bc3f9106d22d61ca859d114318042b146df8b3608d40a881550a5e14ac1a585350cff19cc1a244fd831a228214cc59d0b36189417085b905323b9433f88630dbe13f430448a1811a1f3444585b30b3608d47968151167e05540ff88918a5614cc2c3464583f23c1a1fcc67908660fe4448818d168219140d0817504fa202466e889d851e1acc6b546458cf210cc1fc8644912305c40d0864582a6053c11a81550f4616cc6c343f9884e19e41a3834906960e541da83c706d20d9424583f9070222440c185350a6e14a429685b30b1e0554322814f0ab2155c48f894108e2134451c851e912305cc0b8827d0342054c34a82350c0216642d98ce9011a222e3e68b4c8cf319e40c48836905318044144679831205cc0b881a1084e10cc33c86bb02a6053c11a81550f4616cc44588908f47166429586010f4522461278e2491170a3c48b8d1e8cf310cc3ee82e3829e055409e8009042e0b8c0648ca28c6b18d433c8ce3091608ec1b4842708660e541a48d808cf318d433c8d8110eb10cc42ac3fd1b521074629483782e605c413e81a102c11b7611a81528cf318d433c818d023519e631a817302e209f40d0869502a6180411a859d084e19e41c0811a8c6b06240b9817104fa068436e88370c6a21540b0c16102a5215621986b91c4118d613e8189051e053431a84331a311b760c48171034205cc13e88550dba054c0a7823502aa04f410b863505c610cc71046dd84fa1b740a6c23503fe05340aa813c8dbb1b74219863490ab06240b881a102e609f441bc69502a6180411a859d0fbb109c35d47cb84760da421386828f7b3a641a2476f80123312388c35906651c360e6814e8dbb002464e43e182e20d9429e81a107c11b6e16b85fe8dab10741fe46c986f61afe20a83328d770d641a346b9849e054a35ac27d0d67023c38846b19ae2093c79646af82aa06840a7411b90122d1a07cc11b01f23532355c56d030a14f2353c66b0dc51a8e13e86348d3f0f3c3c881a10edd19be337863c8d3b17a42f1469b8b2e14a430085650ab51a0e1ca83488d0306341c0853e820b16cc2c285310a5103e608d835f07ee17246a7810501f2335c245823b06d2109c21983950692351207cc2ab1e5a)))) (q (q (q (ReplayFast.packedGroup 6 0x20760b981750b66050444848079d262f9a358c16b100e3c940a3869d0342109c2078413084211e41b3836906f60e54355855f0d621a7a34ec69d028d206e7498bee900f0d2c19e8427065e103a3d3c04703d20b540cb477787c20e640b18777012a025c6c38cdd1ad631343cbc28f1d611dde4758b410eee3a4c5f44777835626cc0a3827d046a08f448c406f82c6036c4758b4502c60f841cc80db1afe1ddc1af85c90b1a023c03747778f9a3a4c6708bed03560e8450589b30dbf036402d469d834222d21f0c39902c6351406d8d49012223ac59d8d4b07c211e42098411084e10546a885b30b0a165c2f486010bbd0f865058e9317c50e660b183e107311a4e349841287c30f8434dc35908920d1a34ac1a1114118561b285db872a15a224dc07502310f8606d8d9f07c20d941ca834506920d2c2138d9b0d3616cc6d043e181b60e045a2837b1b3e366c6d085b307c214d429b85290b0a0d2c35f43e182e206840d58bed0792006c7498073016a0d221ccc1631a9e036c6a48d4b0732126c1b28395068a0d241a5842707c21a6a24dc9f713f60dec29a835b069614a41f0c5b31aa10d6e1a283c706b50e6606d8d4913f627dc6a5817302e20f8413e81a106f61a5430a835b06960d5c1aa869f0732354421383410b661a6a1adc333068a108c21083b50a3d083e0048bb683cb0e84505833f030b11e4213841282c706140c4816b0b1a1a740b1817302e23b6c13e82dd041e001c36f8479094a125424d836706d201941bd837f06b6108420184070e22170c1ce85db065e07922edc58d0bb617842ff830b062e0c5416982d702d2084c3d382570282201a0f2c58d066e10b40f287770bc217fc16b881b0b1e20723bbc64d06160c3c17f81970eed0d6e199835b0edf0244207435b8696109c235833d154a0d6c28f45db8b1a18042ed864d0b2e1674185830d061e0be40a0823d032e05a410a813d0f5a15fc71e46df831205c40d5858d0dbd1c460048ca08dbf06240b881a102e609f41af88d90bce17941bd85650dbe108c2ff830b05b20b5c30e84ef09ee104c000807300962c0236fc09108211596279861d07960c2c28785fe841f06240b8817304fa23641bd8f250342083c23c8369072a157c2b2833308421ac478383230d3d15962bd83f106460d7434f420f8bce17942f4853b0aca18040d0855f072a223c213859d046a050411e833f027a002410b820f1911058e0b186908d3f125424d851e8a5b0244211841082c7061434e818911d623641bd8171034205cc13e869f0666108c21086df0bce1794447862d0c0218542f485ff084e14ec18c82d905ae165c2ce85650a3e14b42af83b907d6148c02681628dbf1084211847909360da41ca803b0abe1ac428f86dd86463c1a358c3f50ae6005c00a827702d11aae1918319026204d40cb804c8d3f06240b98171034209f434f803b0abe158c2b2857b07e2185429d83230bd2179424a835d0a3d1a7e1a5839506d211e41cc842706720c1a34ec18901b605c41af85c90b1a0b8c03781ab11ee309c4758b9f00363a6a171c00918cd061635d82e3030a110c0c4858d02e609f41ac8345072a0d941b4837b08f20ccc21185e70b6b17942ff830b0c390b8e35d87dd05c615a61ac834485c70f2422482e28a5b08d413e813d0012085c0ff820f18c10b8e0c48171034205cc13e80db06be17242c686950c02165c171849f9bb616cc6f043f999e20a3c6e54399865e102a171c1ab00de23dc613418581b60d7c2e4858d1bbe0e64738416395fa06ac5ac411b84fa227207ccb410f9a337206dc0db02c6061417183f9047603e4094818d02360d94303854903421b742ce43f98702036c0b1818505c603e411c85350476046c1bd83fd080210541b0854f0342053c0aa81a506a30d2c199411b8236338a171c433085610c46c08a0d14220f3c34e81b106ca0d9c5f4839508f2122c34f8cdc830b0b8c0c280f902c6036c1b28395068a0d2c42a85670c0e1abc296418585c603e40b180db047206140c585350e22127c1a887110a6a0df41bf83fd0802105c1b0854b0a9e18940d08153046a166c2da85b3144a06da1a8c33502c236a42db86de847305c40b981a104fa054c11a859d0c0215242a2823906d10b8e2138349072a0d9407c8427068e0d2c1a4839502c6036c171853506d2153c2a5848b02da16542c782070a521ac467142e3884e0d1c1a58349072a05c40b98369034206c413e84790916053c2b48155034905866d48a3714760f3a094c36702e205cc29f8479034209f42f481531052178a06dc0f902c606240b8817304fa06840b0818902e2151c0c4817302e206840a78155027a0aec2158433000e002413e8351035e3b6c388837f06fa0b8c09483f90916036c0f2836887f334644ee83ce85c710cc17143518342054c11a86bb084e167420086010a8a08e623c85e30bd214ea0d2c5670a59058e1fc80f9834a03e41a8823902c51a761b2836702ea0e9c23c848b04fa1e5c5f446078ace15341b381750a72180423c827d0d390a661aa8344847308e40d6823b02ea09f414c836506ce0e9c23c86070ace15a2303c5390a9a17a42dcc6010bc515a6671879117dd0a660d681710a6a242c2a74239835a05c40c2818b086210ac11c862b0ace15a429a8a2512360d9a11cc54d0b2a051a0b1c23906a2) (ReplayFast.packedGroup 6 0x156a447c1b30285219607687cc90bb05d4369836890ab3d04336482981263c7a041c0830a5d1fee00489cc8fbb1d1c0b947cb950a180c54047bd95ae180c56947b9873e0cea22dc6330c5a116a3d1c07f000a031239cc15702aa053c531445b8d6a116c3fd46b58da618cc316882b0a8a20ba355c57f15c90386040804700060384035469d8ab21872349c08b03ee0062341c4c7095d19fe0e9863583aa07ac0a842fb85f6048a29ec5670a7918562528095082118162d9852a88af06840b684568b730e7c1b245b786960d1a2b2c1ad028515261d3854783620d6e1ad817089fb06340b9449f847a051222bc7b902a5110e21385f0885b12941fcc09508250fbe1ca8f2287c30b3c0f48328879f179c2f084cb0f450ede2d9852e874716cc2c3437d87de3c1a1b0c43306790b661f4834481f33bcc30440db89161f2a041c34b084e0d1a037c2570175016e02d808301b601bc07c8171031a0b641adc3650a6a153a16cc39f074e0b6207cc05b0106036c03781b101f20d942a3839f031a0b665f48b4102c3024474940f981b602441c0805b0362020c06d806f01f23a4c1148b4081f308a45f440838c2a016c04181710a6a176c2a7408380b6020c0d08153046a03e41b283950a920d24213859c81f3036c041805b0342053c042815503620cd4037838101f2159c0d2852b0696118c2d98345072a152c302816081f32fbc7498b468107016c037808302ea09f407c86071a96051c11a823d10ba35c207cc05b010605c40c680db00de15040b585350a9e15341ca83a3074e0d8431282d9012201bc7498b4700de036c749895912aa255c02d8335079e115c14c80f885b3074c4bd897f068a0d5c1aa85750d3e219207cc8290846110a041c05b01b601bc0d081ad03622f8c4fd89f7012203e41b283670a8e0e5423c818d08222cec21184211d5e020c22140f987023a4c59d40db80de016c06d80f91afe04ae1cf836507022d146cd85670a9e06c45f68e93044e023c6708d6f18a20a3c094ceb11b4103e602d806f01b60cd450e8a2101f2366c2b386070a9e0e541d18345079e0d2c2db852881f3016c03780db01f2352419a8a1d144206840a7815302aa08d409484270b3616742a4860506ca366c2db83ce82530d1c6cd834b034903e603780db00b606b40b8818d168a05d413e80f917da006c0c18359010201241bd867e81f31eac11a823d10ba35ba037c06f00b603e4048818902e205cc13e81290a8e0e040d8812b00122ef411cce93162108a61cf836908f2104c0b1c4271d1d04a60c48547070206c40d681a102d604a42b3853b0bd2058c1cf83690a9611e42dc416397f62d5475083950e721792094cb591d2608a207cc06f00b603e4042c359010a10141a340f9831205c42a38381036206b40d080f90472109c349834881f30214211842100122c2c5db89a1133e110c1db8ea080df01bc02d818902e206b40b980db01f204a4095814d8012326a094c08f011a0fe207cc05b031205c42a38381036206b406d80f917fe2d5c6ed856706b2020424f8ecb002d01be02d818902e2151c1c081b1035a036c094806f029a04ae1cf836908f206240b8854706fa0e041bd81a102e609f476d854106be163411c814f085a0554004813d06760aec1a5812b066617942f384d10bfe0b642b282d70e69053660c8e93170904a602d818902e2151c1c081b1035a036c03780f98fba08e2037cbff1d262d5a02dc05b0122053407c81631b0a016c03781e517e63a4c5a5818d070204a40c2836682c703e40a6805b012228d45188da702c61054211842118ae110c6db83550b660d1c2c48427042e088c2cd88af1ae9058e208882908f20d543de411b882a104207cc05b012201bc0a6805b06b623ac34184fd0c6a105407c81e517de058c5fa83e10b12068411181750d6a2f9a07ccd871b0203e42d9811b108e0f82341c1cd1d262d3434e8b468c6b313458481e51d262ed227ec06f00b605341ad840f084e22e40d081cd02ea09f420784270822129427e828f0d6618d21adc05b11d605340b5808508461084198832f0d060d141ad86ab12ad20a6208840f08721a7a40ec3b50531110e34f851f0886104a0a6c14d0312016c037800902e605c413e81a1029e055409e82170d62324c48b8ccc903717942f082f90c99201e2f385df059a17fa3d1c2d30bfd1a0e23c84030d060da20a6c06f00b606240b9827d02e206840a78155027a085c3588007001205341f085b3163a3254147880918810536663814d191d0d6e1da835b1e3a18bc2ef46b1812e084a02dc06f01b61ac46cf80db1b4223ac5a28d9b0b660f840d081cd02ea05c45f688bb084e1e8c6bf83a11416016c40480d919c11e8e1a48347072a0d2c1b285350a511ac63588777801232ea358c18902e206841cc8009196e1a762d983e1829e054c0aa82350f450536110814d04050e660048cbc810b0d641a2839506ca0dec199406f810a01ba0b1cbef0b662fd2042c091010a058c1cc8d8503ca2fcc47581059d262d2a042c3e102c61ddc04888eb03ca1ac457c8105168e021411a823d167e0854108827d042e20745a6408592ae3c940a2869d02aa109c2078413002e1084042869e820b0d2c19e8427081e104c20a8479169a0d9c0828b468d63079440d86b1046a08f4403821504223a4c13e821717ea)) (q (ReplayFast.packedGroup 6 0x20620c5c16b021200e444e84c10ad6197437d84330315197608186330c5a19744878ad88cbb15ac31981890c5a243c0818a34835f040c01c86330c5a06bc330865d0ab919860b5862f06360c4c33080b309c22a441588aeb05222052330c62f0a2e142422a87db106919760d7856a898318c4316886e87bf197456641af82d6144418d88b900420e341bb804b1e16000a0cdce9715b1062e0c48a40821300e40818ac5112218b43198ac3008629dc2ae81a1035e05c2081c03907be040c084819b02120f7c01c818b0ace2b020c5c103021200e40c5818307be14e41bd85f714ee06be0c48a2282130f7c081818b030613040d785670a720dec2fb8109117200841bb847900f117de01685f682130f7c26081af0ace040c29c837b00ee180c0c581830b92150401c85110a1229040c4818f021225b4016817f0c470ddc43284ac8bef05fc1bb85b784fa11e42eb44c182060f7c0d7856700ee180c2f58aef0ace01dc2e58078897f219c1154431805a05f20d7c10307be18c431681af0c062b4c2d384270c7202cc546418b82060f7c0d7803907be040c0c58ac10ace14ec0cdc5eb158d062e0c5819b02060f7c03c85cb0a7d066e081862d0c62062c2d3842706f6227c2e4862f064a0c6c18983770056008401682b503361bd43a386fe8317040c1ef818b0416180c57785eb15a6159c29d420b80ee14c404e418b8316180c0d7c077013a159c41f418b8a7a2b4a081c3df0c5e18b408185df035e062c54285410a120c9418d83130056009c01089f302460ad44cb81d512de066c0d8818d0ee61fc406c87f483170ddc1bd88bb031506be081862d0c5e177c5228103005a0ddc1bd862d0c5e177c1ef818b031e0e344b7418b8a7a2b5a081c80b0b6e12fc23c83df007218bc31685110a1212b42f088e91136040c53b8a5304fa00e40ba81a103622634013820b02a5040e13e862304fa15043e5810313ce17dc4f788f10c0a14a40aa834b0c5e18c4319893d08023b14213887d04121e62081c40102ea0ffc0b980df01ba10c40d881af0982062c0c68189023a198476e8103083a28f23e5c6330c6218bc53f8a790ace16cc03b893d1d8a21f43028529080208242ca88a48c4727c45408aef15a6159c03b80df01ba0ffc0b982eb09c6107420d818b031a182c77e81028b6f12fc23c83df007218bc31685110a120c6c189880b095a1784474827d055e010c2db8207040a08d43118ac914a62b0456381510ace055430246238c6618c4317840107fe188c2b380770b2a2bbc76285811279188e5688ad31d8a165404e45b7952a2a2c5468a930802159c2d984270b6e14a225fc479007218c431685a7084e10ac2008aca88571eec059804309c10f7e318862f0c5a1f2c57185df11d2297443780390f962b8c46a862d0c5e177c2f0827d15862b7c57189e911d2297423c85090626100421386fb06920f7c1df85950246081c547808f10910f7e04e807708f22524311840107fe109c2158431097e0d241b580fd07be19b406e8f4109211f2e01c8ac30a2214242e4880b13d212b424687cb14f6010c1ea87bb072a2b7c301888104fa19dc0d08550901702347a447ef913e177a3e5c16b01a218b4288850906360c4c2e4848d052a12b415a88cb0fde22a2399c1b102e91aae251809511fa19d60158674898700b40bf42c18042000a084ca850f96233453f403b831205ca01cc8ef062600e4347831b1e46010c15a803b064203dc45c8109021708cc358410986360c940cb8313056a18cc318862f0c5a0c84160822b101a205c4088813102a1ff42a186aa81ef00841c683748073024447783f70c6618bc28d85110a120c9418d831311d6112402188db0562000c015802700420db41b782c11e02048c04580f7021600e445c880b102a1ccc40787750986136c2e580d505d60422475c09108260dbc00148db8dee1124021809111de0c6c18986b11e920ad2353c6a711b30e7c3698343104f06a450946a78a820d7c28d85090796159c02186330c6218bc192831b122a244c2be88ff1e0a06840cb845b066214dc47646078d6a05c22decae71d4a2b122ddc5bb0c0e0e044af45bb80860c9418d819b0b760e7c46986568b770c9418d819b0c6218bc31189670dfa29f44a58365031a03f41cb839d104e20942f585ef0b6616ec35385bc91a718cc31783250636159c1cf89150a6e065c41546078c6618bc1a188db154e23d447685eb0da6181c79448cf88660ff23eec51b0a120d1c1a2842707a21f2411a83268b370c94190831b0626159c3ee83471e0a14ac21381a102aa166c0a7814114a2016c52348bb864a0c8418d831315c6290c0c48a8491733ce445c8a03031a256245cc189031e256a45ac51b0a123a340e183d0915f3a4c4c845978c06165a3eec395068915863ee86330c5a05c42b083688fd70a440ba46c58c5e18b43624525869618c431787590a4a14843f5481f80863a9428885090952207c25547e1849e3a223e2c5b3157502a63e280a90e8e1f8a071c5110636038c78947ad8c6618bc3d6852310791f1631986310c5e1f843a385cb119e234c29187c48fc318bc45488af0a461f842e687be915f18c431789370b9a231a450c325062605440e847cb8f9629f244ec6330c5a0c9418981d1039e0f142ad44e186360c4c27088d5055d2246319862d077a) (ReplayFast.packedGroup 6 0x14241e586570ca6062c0b7819a80f301dc192832102d200e428d8509063601e45168a35147a28a43538345072a0f440598a0301da0386084819e816728b4192832106360c4c1ad836503420dec1c08eef0036038203cc077064a0c840b48079030603b40598a7d03122b62059c07700f20c941908169030603b40598009117204244dd86a71369042601c851b0a120d141a383d101023a4c081c0ab002903b601c851b0a12010c1a283d1116a00940be40b395b6062453f407980123b5403c89c6813b122c1ff407980ee055409e8009137626d42b3852b0afe14ea03bc10300ee02cc2b38f3e80ef01dc0858109066a18cc318862f0c5a24f448a87e704ca02742c685a70682238c3ac84630b7e1b2c34b80ed00f223d2076c3dd069d027628d80390a1218bc3198077021624541e88109020602cc01c86330c5e0c9418d807911ea02740188381033e286c0c7883c813b0d6404e862f0c5a1d641a389630f7a3a4c07685de80f318cc317832d06621d640d7891c80ef04240818039016618cc318834300ee2ac455c85eb157e01e455d85b30fca260c1ac8a510fba166a03cc62d0c5e177c23c80390c62169c752842708022aba03bc34300ee042c08480b3045601e43628af080f3180c2e58aef1d4a01e4563422b8166040c084810b068608ac2f586c5148a3c140d086330c62145c288814f14d6055c3f286050afa2bcc1a987d8845700e4319862f0c5a0c8418d8a2915a217ac56b85e106c629e444d82ad151a08ac032822114b221cc45a814e86c718b431785e104fa177c23c885c8687042c0818039016618bc31685670a622ac456885eb15ae177c23c836281db00e4317862d0a22142420488a3095603b42f041af8c5e18c4319893d15a2160437b887e82df0624411410b872a15a4084c103007202cc317862d0212178413e810b0da6062c0cd818902dd066e0218a75073e0d0a0c5ca1b073e284a085c31b064a010c0cb80390a3614241e58103016618cc317810b105a24542b3818a82170c6c1928043032e00e428d85090796040c059810b0a6e195c19687b503170f7c53c410b8c5a18bc08485df08f20c6c1928043032e00e428d85090796040c05986331056159c3f6410986360c9402181970072146c28483cb020602cc317862d0626042450d8a75157e062422d88a103a2042c416882f049e1734158880c8217040c01c8043021229d450d8189157e0c6c19281970166042c2f58ab8821718cc317810a8213040c05988d90211042e04e85431079042618d83250086065c01c851b0a120f2c08180b302121ad430f88bb0a6e17ac32b832d0f6a2b42084c043020602cc1ad8f0514f1040e01c80b30a36142419283131566040c02183cb0e2a29ec08486c515c61f5445081d1046a1fa456f88671df62a3a084c1a1029e3caa081c0b30212040c57141098166042456f80391566144428485c90c06062c0cd810b09521f8c566410b82122b7c01c8ab30336220413e860306420c6c0858a8f0ebe0a44791814f116a29ea0cdc4790912123c56183f913d1062e01c8ab3033612240c5419b884e10040c5c4491585042601c8ab30c6218b42d38ea5084e2b0c084874b15c50426561862f0c5a1fba081c039156618bc31685110a12177c2f0847904fa217453d82ad09560fbc1b440b395b228d40598a7d03120422059c0b315ce040c57586310c5a169c2138039156e010c3a585bc821302cc5738a3502062bac5678039156e14442848a7d115602a423c84a911463a945538a0b06ce22bc37e41038c5a2b6401c862f0bbe178440f827d007629f2059cacf15b218cc318862f0c5a0c9418d8a3515ca16cc05981030a6e17ac2988aeb107614ac2f0819702ee1ce2081cacf146a2b941d18225137d02ce5678ad915ca16cc318862f01660cb40818aeb0bd61494473410380722adc317862d11ca177a059cacf15ca16cc51a8ad90c6618c4317862d064a0c6c47c87cf11e617ac39c853315d6209478b85e0807300e4021889102063b5a01cc039064a0c6c0cb4039807218cc31680b3021222442ad855d00860d0c1ca889d098218a419f41098166040c53e8ad90c6618c43178321063628d4572810903162bac44d8a9104560884441887d0a66200a0c5c10902062b9451a80b314fa2b64318862f0bd621040c785f7071a259a084c10315ca2b3c51a80b314fa00b40be817f15b200e4318862d0a2214242d98ae70b5239fc2158aeb0bd61eb40c78967071a188a059c103016622440848ae7031618dc567418b816622440818ad9033618c4319883b0c5e062c42041098166066c081889115b218cc318862f0212210441d818b8a6222544124109816622440818acf021202cc44881030316066c57283fd0c5e0c94190831b0afa16043d68805097e05a20cdc1031122066a0c5c1030166224456c8e970166224408184270c5a18c42d38ae706922b64317818b0b1e082c07e836b0bbe20e40b9874715d5062e0598891064a0c4c0b58427020618c41a483bf03aa26441a3834b0ff218fc0a781550a5e2b3a059c0b30c6618b40818aa70aba06844138aa2816705ac08481030c6618c4316818b0aba06bc2d380b309c2109c548863915d506be08186330c5a062c2ae8ad9007206bc28b850908aa1f6c0cd88310a62208431888330c6620c4567832d0a42))) (q (q (ReplayFast.packedGroup 6 0x9a410a431387ca0c4c20984090821197609a8131008d156e308855a8cb707142af46598cb22a72036c135025e0efc03646598946277a2b8c21f040911ae09781330122196a222c31f026a0c8c099865887e717ac29f42f78ca21b5a0cec27104d20542031c4c709ca018a0ccc199062e0672178c019002611ac1f9822a8203079c1f18570818f099c23380c7020201f205cc097017208541788123088a197205cc09705ee02e4091865d89d6104a32bc48d07fd194e2388469068d1916281850f07a118fe01383bf06e90b662bd82d91e0d18e61e283748c6f0fa42ba463385fe13dc091463185ea0bb433b462f89e60be42fe462d8ab618a62b1862383de3c1a30fc5bb07aa18361a28349056f139415b46078bd6162a302c8550be5135624483fe821b135408645f78bd617522dfc1cd02a516f622980be8b7700b41ba459b87ca0f422c7c5a90b5e11b623685c68ad713cc34e456182ce052a29bc4e709da104a29ac0250386132626486bc8a5f1284209452583020b240be451f800200b4014840f0d06104a0dcc1b90a3707e40a74517838a05f215bc46b056d144614f817e8983053c26081808a130e2c1ab822a89c300b433b84c9829e13060be82ed04d6118a25fc18108c605f224dc3a706d111de00f819e88c707c4164820a879b0d041e640e1825e04cc070445b826a04bc224c1c300d503c615880f088570fc42ba440988d20fe6276822a87df18442d343ed8aba158c322814e87c312841bb43df803602043e983d9808e0d8e16a8f1286a7009c1bb434f8122112c207434384f2171a130c2610afe04b2192c4ef06490ca605c8070864b0be42d285fc8643114c1a4431b88ee171a189c4c9099e104201cc03907c10ae601c869e856f00e41f6426580720f62118c0390c1908be01c8f08845700e428f420b80720ca20d7c291052a30ca0cdc2b706160ae20c5c231062a08ba0bbc189122d05c60d08f0482df010c3d0410b81aa1d5a084c84f10a2172c42640fd85220812076c41d07fd038e21386d481673bc430440a98eba1e4c06988b080f3025425280f280cb1c643bc80d70ee9018e20184aa80af0ab40bf404b86d20e547688348808723240698768807300e4021804b15761eec01c804300962aec319862d00ae15740d0855b0a3614241e688b3120e2942025c0390086015c316863300963a3453a8ab30aba06840b881891435012e01c804300ae18b4319855d03422944025876d1511012e01c804314a2015c31686330c5e012c2f08abf0aba0684288850900c612a40a1815501522ac2031c0390086294402b862d0c66157402581a11d4e3a72025c0390086018c0258a750c5a09f43198057108e1572031c03900862acc02b86310c5e0c9418d8313157e286c5588ab90bd6018c7468a750562065c0c488670f8a2102031c039008618cc31680570aba068452889830285010e03280430c5a18bc2f08ad7008618cc31680570aba018c7468a6b064a0c8418d8313148601de0d0890880cb010c319862d00ae15740318e8d03420c94190831b0626012c5358ad71212290a025c16b055a0192021c0770096015c0318e8d064a0c840b486330c5a15740e480430342156c1ca8079131e126c02c40798b9201e407680a8809701e4031801f0c6618b402b855d02ee038c025407786f601da031c6330c5a015c2ad83951db218b431980570ab60e54362832506420c6c18980630ff6290a031c62d0c66015c2ad8395016621ac03c806313d227540c4856081db00e4288850911461f3425740b380f202cc190831b064a0c4c4d28a7b0c6618bc0318a03032e29fc11986690662089453b841d10ee21e429987fe816702cc03289d90cca2a12059ca7b00f200e4319862f0a221424192831b06260dec105819714fe02cc54285eb00c612bc15a89d9091e24cc29a86f480c70c6c19281970c6618b402b855d0ab600e428d85170a22142478a8063079a0d6433480e9884a0cca059c62f0c5a177c2f08065003a03a402540798c6618b402b855b072a1b1403c40658c5a18bc2f085df0c66015c2ad80390a221424192832106360c4c03284ab01660abc52388b302461f82059c5110c5a18bc2ef80390a1212ac31980570aba156c19083131d1a072444d881f0246095c744407980ee1bbc03c8adb070225aa03cc079145a2b340598a7b1172158402b40b38c6618b402b855d03423a344848a5c80f317ac1c0831306360c841928eef033e18cc317823312a20894402853510fd01de31686330ce6015e03c8077065a1444192831b001e03b40cb80571172013478a8f1280af146c03c8077021200e428483cb06360c940768197001e0cb4317862d01661f4c0248f1501fa000455b8a7d154e22bc505884300ad02ce28d807900ee042401c850907960c6c19280ed032e0c840b4832d0c6218b4085845b029216a4059860714f502ce085851b0a120f2c18d8325032e18cc31880b302de2ac455c8abb0ace16cc41d416f8702258c469895e8217146c28483cb156e2b6456785bb15c904261ac807881db01e41ac804281c3093c05d407980f20c6c192819701c2010a03cc077064a0c8403c80ed02d101e601c807914ea2acc55b8a1b031203f4084837b0a7a2ac2084c03900f2286c3e98eb481fb146c284832506260f440ea845a816703f4319862f0a36) (ReplayFast.packedGroup 6 0x29c39d8749086a0a243a9856f07c6031a01bc0370a3a0c8c2328133006e1c3c14288c700e204c43a881350df204bc3c481250632144c02181e708ce099c162807b022a044c184864b0caa0a3203dc2c5098a0f8c0f3846704ce06dc2808111058601ec07f809e80e300dc28e83230c561192021c5ff008500de0848135025e0494098816f0152034c15e86f3006e13e427f845d08ce1e6c3cf807100fe029c04d812d05ee2182096c519025e098c1a187708137146418f86e50c1616342e2407f8a320c7c2cf85c480e304bc09882db05c21e1414480a6806f04bc05480d3026a1bcc15e816f02120c7c0988319025a1dc40f1826300fe029c038879d07c600dc320809b04661e0a01bc12f02620c641918031006e067c0324071826a04bc37981250a3a0c8c2bc8553086a1e54038877d07b61ab416e89450c7901fe0b78263026a04bc06986f303c60af4092851d0646189417082df10c20c2407f86e50c9601fc27d83e30c121e742a08578825b04bc05480d3026a1bcc0b78109024a04c418c8513065604b4180825904ce1e143cf811d0f3a0f8c14480a7052e16342d1879b09be182c371866b0bfe074214bc519063e1712144c519063e16842e2412d8152034c097810902620a5c16e82e105121df405384350f3a11fc3d084610ab2121c28583110259121e3088ae1150614c41ea836715791186285831108c111fe18c85130bfd11862f2861a886b147419185550af10a5e05480d3026a04bc379829705ef079c17b42978152034c0978519052e0d0c3cf42978152034c097812506560af408e879d10c63b9443086d90632144c2ff80a9057a034c084812f02620c6419181d10f4212442f9857f0a661e0c032862103fa065c0b58296818b031407f807e865704bc31582f7823a1e72054c1310632144c05485ff0ed10b7e0f182f7018907762f385f8815304bc098872705be05bc15f82850ece099c23387a50c4e04c409a86ed025e1c9c084850b024a1474191831115c202a42fe80a709c60774783876503ce159c07c41dd825e04c439384e30c4e04d4376812503ba1d940f383e310c206dc36785ef0b81077609781310e4e138c31381350dda049428e83230af2150430486e10dc61b9436388610b8207742f7873f0cd6155c1ed8760815316340848ae10c4e04c409a86ed025e049428e83231e0e2b543b281e70a4214c4430875b01521b3c230832b0ec50a1628c831f0b8d04b62f285fc8213142c09783110266172408485fd025a16842cf80c084bf19f43458434825b042428983190b9217e4097813104be04b406c80d70b9e1cb2096c5c90a160c442fe858d0c3604d4098856f050a04b42a180d50dd60f8c1ed87530aa61d32096c30508ce099c28983190b9217e40858627090e11fc09a812502621474191866b0d9a3c1c09685ed036e151406a86eb03ce1d4a2a2c135025e1bc40f3878a850b144c18c85c90bf2042c182850b0622186c2a085fd0b1a1514142456f825e04c43c680d50ea9042e09781310215151609a81310a86035417486eb0e760f8c2aa87528a8704d409786f107c60f6c3c585530f0d0c16097813102661c0c06a8706850b0c0c1808305090e11fc09781250262147419184670cd61b343608f07025a17ac2b7878b01aa1d4a12fc5c90a160c44084861b0a8217f42c68513063217e409a812f024a147419181331e0e151414287890df2232438788c7118a189c162826708ce079c1f1825f05863cf44308111051b01ec07f80c4850b04d40978125050a0a340b780d30f3e1e8437985430f39151609a8125026204cc3a887690ece1bb43828765050a0a342a1c62704ce119c0f383e310c2097e36786c3025a17ac2b741d181a613143d0416f825e04c4099870901a61c12084c513063217242fc8135025e04c428e8323014e05bc2e586f9021207440f3846483a304c43a88513063217242fc88c9098a0b14097878909c60bac31281250a3a0c8c0e888610dca183c2c6825f08cb3c1c462425f824a04cc38781350df2146418f83e3036e119c2e288c683a304cc387851904ce097c463869f10d9047628e86dc8213144c18c85c90bf204bc09880a702de172c3a888c9098a0b143c484e305d604cc38781350df2189428581250a3a0c8c2a08579118a15140f383e30a86042445b811d0cc60f2c1e8804f03a201f6342863b00f9074622e8465117a0d04456411d82661c3c09a86f9025e1e240928323062207440ea804f023a22240a487bf04c618f603e863b0c79198e28983190b9217e40b785cb0a3a0c8c2a08579118a150c2a286030a260c642e485f902de172c45b81350df214741918579118a079c097878902621d4446482c509c60bac099870f0c4a142c09286ef07a6013c0e1811d0cc617ac0a38a648cc7051c52d411d84b2198c08e46ef825e0c8c1888133077e075c37a85eb0dde2b7237ac12f02662bb4377c45304aa03020b7c12f026217442e6816e8b9704bc09885cb0217042c3c746d7826a04c418c8323032e067c00f80468da718442d48edf08db09d4236456b89420f542b585e68d9710cc36a46c58ca608aa0f4c1e9033d0d8e26683628d6b0a6c78782128d4f06c42a7457d800e0e12230c4610afa04b234fc2750b8d1a760e481808d2f09542df4673868e0f9c1a4466186ee0f941bc44098426)) (q (ReplayFast.packedGroup 6 0x12741e940a981ee0e34054400b80160c221c4c389038a14760a9826b029d1446308855c8a1f02346194509851e05ca281c08d185914060468c4089ff0a440b944fb811a336a27cc08d19c5138e0468c3c8993023461d4485811a30fa203c10b0387070c264832685ab00041ba80a9872a019423c833b06961afc1ff4045800202a4024804705aa0112054c00101510f7e04683df032e1214203838d099a0b1424344cd80021972262c2931d65101e5f6897b058b0e3403284990926101c162822b095b0d74199448580020fdc1ef84c5099a03dc1c68395018a019427383d3090a0ccc161842508e612b423483ef0f522f2a242c395090913361ef800909890f7e1c680810002019426683de898b2fd42628bb4829b05346bf44e1801232621a8c37b06a11376154817e89b7020400087a70fa51336266804689b31844314855a898f07240be44c5871a130603284bb88f203b225ccc29184a2f0c259c41d013912c60768bf4892307140a9448780122f02242c34b00120cec5de40459e2601142668064832b065435a42a18542085417a818088ff0a6c167817e88cf062c11982a904d23a72232c2531e59118617a8038871300041ec81c502de054c0c082ed04150b16010838906ea0fac16240d785da1182038c46500e21c7406b878280e3036403844658e8221b406a877e88c30bbc0a9445d8872194c207445b851e3aca1fcc3790cc20fe2224c6110bbd10d60b3815087c72f5c5ee839f17a90cae1cf886a85930cac5e4821f18290136164804c83bb007c0ee43db899612d21ecc1c50a490d0e30085d48607025c181432b844208945dd431b851e0812189c6110b510c160e2814e860709441084301877a0de4306837485ef09543088edf02a216a4220834285d7093c04f42e9835a2422172c09704210b7e14a8e8a858b0f6402442c3898e133c1bb42bf8bd60a4c2eb42bd867e0e54323429785521ac2146c4a107c20c4c1bc4289898e08aa142c4790be10906153824084cf114c1a342639d622ed2130c2911d65096610380a3828e09f405141e782fe09f475941e38b12109c11a85b10b59078611a86010b5d07760ca851083a30e540d08562836f0a4c102419797d2064e0048bbc82df064c0dd817c825b132c36d41258ad619da08ec3550a1104562608152818b0f94062411389c2054a088c5350b7d042e012845a81c3023c0704109804a112203ec08f00f901ee179807a8203009434e406d804e01b207ac27b0635015e014805681d3025c20740e587d6022a063c02d06ed0316287851507ce03a2054cebd01ca0dda04fc08f0421026e2598503096101fe12a815280fb094c108407b8bba13a430d407181a61d12032c02106ed014e1e2837880a3180c2ce4037826204bc07a803713a200244cc404389120d9a01bc519063e04d4097812502620c642898133021200dc02180d901ae1c04373811d0e5218ac1f1805100a6150403280a70bce0b842fc86090e5a3bc425c866708ce171c395406580a615040288131006e010c06c8135025e035c373811d0e520f8c31581250632144c038806502021b0403d866a80cb00dc02180d901ae01c40298051026204d409786e7023a1ca41f181e70c5604cc38081090a320c7c09283190a260c8c03e858d0c2217e4570872d09720afc299867d0cd6019436385c70e56099c291826106121c5c38e82db0c421c7c128816880fb04c409781330e02146418f83190a261714395826700fa01ee25c807a80fb01c40988135025e1b9c1f181e70c5604cc38081250cfa1a14328863b0f45014e09880370086036409780d7023a1ca408483190a2617fc04f805280e304c409781330e021174233872500fe1caa028c037026204bc28583190a260c4426d80a700e204c401b804301ae036409783190a26014415f807b8bfe1cb2028c043006e036406b812f0262136c05384d90e46156438d82dd02661c0426b872500fe1cac13384f9026a1b9c08e872907c6079c31581250612192c32a87a2808704d4097851d0646010c378807b023a00dc18282850ade119c092812f0262010c39084bb00a201f405384db013501f628e83231e0e04bc0218051006e0c14142856f08ce04c439084bb024a01f404dc50104ce04d437885451e7a0b0c062407d806e04bc098804302120c642898323090a13643c3807d0f16027c2ac809b0bf22b8455e810b0a6619dc0cb806480e301c430d407d8a3a0c8c2a9857880a304bc021851d064618ac028407b87c60146783878a80870c64289805103ba010c098803701aa04743a980510212014e2f18ae115d2159c56a4043826a04c401b80d50dd604743a983e3025e014405386250086137418281090a320c7c09283190a26150430486e30bce17e408584b90cd6119c2e3856e80a304c401b80d50a3a0c8c0288f070ea5014601b812f0266014c028856f051201fc0604051826a04c406a86eb0e7601441f181e70c561374182812508ce01ec03e409f8a160c4404f4053808600dc285831100a6027e30d809b8632144c038c5ff0bc9014e09a813101aa1bac1f1862b09ba0c1409285590e9a014c03d80710ade01fc3a7845d03c101c6233807080f704c418c8513097217fc3ab4071826a04c437583e303ce18ac092807c808704d4098803701aa1bac182812f06060bac08882e905ca) (ReplayFast.packedGroup 6 0x7ec0fc801684b309640ae839780120e5a12cc08f001201140ae84071916122c1b48a0b06ce001c1ca839f06f609645dd8c931d4212e426d440782ba0024287426f84de171a1e9c09107a50e6e0468cf8872f02442aa4389812a30ca0dccc8b012630da0aec1b9072e05742f941b9872e05741cd86090aae06e404887971ab906e6048815d072e0e6c30482230aae06dc00080450c423ac413e81810342080c11a8d9b1b4a06e46a4823d1b460e243208d9e8713040476f8bed03e3109c11b41b982ba0e5c50f8d9b02d607f4304818b0736088c0228621066a04fc20381f10372172c0ec8d9f07420e222abc0910ad50e6e0488da0872f05741cd83971b6231546b08223011a0c6c67243978736057402283970aae122c1ff836706d210541bd8395073e08ec19984330af602940768205051e35922bdcc5718b20afc62d8c5d0ab613642b9857a8aaf313c259cd5b0f2e36521cbc15d008a0e5c140439b82ba01141cd8db118aa364404684b319c90e6e1cd815d072e122c2ab80ed06d2282c1ca839f18ae12e45da455782ba0da45058395073e2fd46db84b9839218ea1cbc15d083e023428180ed072e1224676441f811a33a21cdc04502ba0a046278d95057e36641cbc223083a14d21c4c56710e50a060468cde82bb057414080090bf10a06004815d09c6332c02289b9136e32b424583ff06d20d9c20d8417072e0e742be868d0d09057620f815d050200242ab845b05b7024463d4281801205740af815d083e08840008eb3040609f411a817f0302060c0d08917121205540a8809118cd057e0488cb682bb00242c4841f044201140ae815f0916148415f820306d208d41cf823b084e10cc6428c871dbe32020afc45b18f105762c4841f044200041c4848b09723acc10183ff06d209f416d8281046a106c20b8397073a05fc0c081830342245c76d890902aa05740af8151073512e62c483890916107c0228eb314160da413e84b9073e04046624389883e08840fe8045031632ac1c485e318c90e260228cab13620cd409f840703e218a41c445e382ae178c0c189168bc700040f345898bc600242c44641873e3c122c4c41f0442132410182350b1205dc31ec08d186116260aa81570b11178e004841f044200042648eb3040609f411a817f0302060c0d08917121205542c4c1510b11107e00480450c7a32c4280848b06d20d9c1ff8397073a0dfc11d8429083e1a842f1463d812232f231dc0010302216c13e8e948c570e54039462983b232bc0dc8567075621ca1c4cc65080e2efa0dcc1b90aed07c61c481f08c4f0e84453462181223632307c091195118260488c508bf3024465c45f3812236722f7cd9d012a33922abc0910aad17b60468c368bc727144e0866c8b4731540028b48808b024402240ab969a001462c4045808a02ac2d185dd968a001462845cb9aba35242038bec8b8b002458a45a3800e02ac02280090b451706048808f16e9168e0488b148ab30e543b540ab811e02aa2a2c6110bcd02ae2a280450156153e59f8005189515361c588068a8b01140558531800e14ae0048b0e8a47002458c444180122c3202bc057055a230c25381e905ae17921aec08d1a1509660478b0e815702ac2ac8523000a140c14784fd18a903960fb80e48157156402280ab02832cf40028c488157148c0028559008a314c62c8c550a9e140c1ae84270866316c15f8c5d0156315c2b38259046a16b42d785b10c0214ac0a0854c8157000429880aa857f123415f435d80020af2055c611015602dc12583ef0b8e143428a835d100e13641b5854481573b7c18980ab0882171c18e82790b43004c2fa80188a9f156462a80450002168462381f118ae159c15e83ab0866153c2a18c5a83e300040f84523808a15645a68b09083a088c0468b230a462d4429ac3ff0a6a3ac22d0cc47080e2ed22cfc1f51e0d15660038009008a2c7458b8b190b3e2c3422d85588b3f011458e82210002156415e81b7084e10cc5908b1f04420004759820304fa08d40c08edf0b5e068458d86010ace15322c4c08d185d15660468b06899b087c58e43df8c2207141f643d98442087c6414399846a124216acdc7031e2d4a162c1c500fd07c60e283d902fa053c0f8819e808b0e342668045012a0b12022c2d5008a15bc00482d50aaa011602283df05aa0e64147855902ea05cc4d984571a91156616a80450732002422d8cbc87330e3403283990ab233842538c511b4a15fe1488eb08ab30e3403280091872129c1308cc0808b0b5402285590adf023c6b7455985aa01140048555811e32321e9c0770012155203bcc8d012630e2022c2d501ee0e3403284e707be013c19a80c507a613340008559073201146ae838902de034407b80c5071a019427384cd18a2088c0db8da5092e08ac1ae80cd066600642348169061a09ac09180c0808b0b5407b838d00ca139c1ef804f066a03141e98399044200242ac84cd008a31ec65b8087071206dc6338cc100ee3ae465f455985aa15642b5c08d19c1156600482d50aaf023461c4399873236822aacd6f012633821efc33507bd096600082588aa7129c1bc454588e60cca2a1c1a100fd14d613e853388f21e942c544078002101a298c3c5020207241bc85dd0ac5148e0db80a50cad01de783861100ee1572290c1890a110b561c682d48613))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11161978445068d11761d087c687e30f9c1f8855a838f085410880d7058e082a00ec01d038d111600e871487f300743794339803a1982191c01d07f10c7e00e8460863300742aa428d803a0a32180c01d06010bc600e82f0856f007415b4311803a12fa15cc01d08c5047600e811c8563007430f4113803a044a08ac01d022900e600e80388513007415c4265803a099212bc01d1e3908c600e823084570074115420b803a082a116c3cf042507ce00e834909ce19cc207845d0511054623980f50b8e092c05f414984aa05442d6827908e6171a09ec2530429014e0138052826b022c0f986f68267111c1a44131804e18e2097c1870a1104961ca868e81e30aa410a40e785523a72070c157027901e600f8e9a803b01e400e4099874e229a03cc0e1088901be11a827d1d39007600e8a07003a00244d4401d825e04cc04c809108d6052405d823500de29bc00e822d094a3a8c4ef4037830e05ca00ec149013211ac0378a6f012204cc09780bb046a0fdc0fe831906220ac401b801d1d46196200ec09900de07f418c8311056200dc0a4846b141e142c2898079095e0074003895c80df04d40a48099026604bc04880bd089611ac28581310a2601bc12b803701e2045c07340f1806e11e44c38311024a2a640788319064607140c0847702f5095e04c8133025e024405d82350b5508b604c8091045a1c2a09ac099012207f418f812f062204cc28c80bc821308f433c406f813202440fe831f026a04bc1888133021201ba0a4c09901221c2c0a4822d865e10420a4c099012204cc09780bb046a0524251822c82930264048870b026604bc05e84270696052439182570e420e8419c4257846e26c20a4c09901221c2c099812f017608d409a8013017a07f418f83110896095c0a486d70a160c642898323044e12bc39280091332269422d89c28e4b28fc50b89ff00b628aa36bc32d0dae16ac0bd472392e600244bd47218012285a28cc0bb0896095a116c203040e09f401b84a1045a087c4e58293133108b618f831906460c44521829313a103c6078836881330264116851908891c2e09a813300291466097813304aa011405d422d81320cd402285190a1604bc09984550179026604c87211359026604c822d044620240028968845b02340978133017608d410140d384fa081204cc1fd06320c7c11685130a32109439181310266034c4f68223083a1d0c04c870a81a71c8c069821f044628e2069c1fd06320c7c11685130a32109409a813301a6107409c8aa881a704bc09887430f02034c1024723953a1c86099813502711c7e1c0818d07e51c760d887e881e303c454c871d154903c61d083ab156901e638f807901e11c7e28583190a260c4438f40f18a160c642898311056212a401b4079825e04c418c8311012a01e4078471f856a12bc01b471d873e0e9c4c3471b85e60ad22c8c6030a9512562c885ff092a1344381471982a207ac0a9464d82ca06f40a7461d8c3a193427785f08e2f0a541488cda8e2b11a4268822a85eb0bd4177830d06163bfa362c7151a2a1b1472247158e2a39442478d168e2b122c2448d228e1f011400146f783da05f21fac3f50ded1c26269842489bb268c00489fc88c309a426e84611dc1149e219823d0a4e0d820cac01f08fe0652375c25502a102d601280b50005071e0e386ea8e0f0a8c6768ce10912337a151c2a3091e12346c647059b76339c2478d928e07025c20846f385861bca37fc0970dfd1c0612985ae8dff112c12980c28dfb33942f58ce8848f091c13980ba8df30aec37c457987ea15e237dc4d31e251be612e88628def07ec04546f587de09bc76f46f388d20fe2330c6611e3a0de2378cd410ddf002462f456f805600b466c416f803e05ba2a9c02b0add044601585528217042c08846ed8102005a375c1bb04151b9e308844d0bce12ac2f041f983f20b621e2c32507d907d601681c9078a05f42af85bb03ea0df232ac655040d1b961de83488cab19540a341c3821600940e1406d804e01b21dfc3bf06910d76047835c8dc7023c6b646e1811e322236ece8b188d1b6e2e8854a8db3023466e46cf811a30d2366c39f114d1b1e1cf87a88d8b123472646c38866217a360c6030ba51afe0478c908147028c75b42ff85fe187235ac08d19ad1ab60468ce48d5308f411f44378d5210da350c08d00d11a7e14a89b28c3713bc30d439b811e0e6a34ec48d0d170a54440467d811e324a335c08d19d5198e0468cd88cbb02346764655834209f433b4651811e322a325cc75012630c2306c2230c0d0bee179861c80d3183403f8069064213d417d4647851e0a4c6b446418446361a034c3210c1a01a403f463f88a61a1a31dc08f189513ee04784fa8c53114c2d6462181223572306c25508a6183413340b58792072434380b510b518360a880110181172e1d383288b130a3c399457d874e3c12255c4cb095515ee0d58908889b11341e383488adf129c1bb456b800201b2287c0011386143c5e4432983663c12007c687079207342df870d0652003c1a244db851e3a2a036c63f077e01b426d4457851e142422b817482e30e540b8455580020b0c362450f8c7e0efc26dc60d06f112e6048856e808b023c0224259800a2d120aec6d519d1011612c815d008a35b427d8c4b012235bc24580ed1aed10ae2bb842b080f) (ReplayFast.packedGroup 6 0x166a046c0b718fe15a404681c30bda30f41648cb90c16036c65683bb084b0d6435d875506590b261fb85f8816f17b40fe8045001202dc11083d90c8213ac66681c305921094000811503423c146664425872a0e9c15b8cb0816f023405b41c188de04e205bc009008a02dc63b8ca3186a13141018ca7000e08d458881530e3210d40ee81c0816f002421280b718fa1016101823502a605c42b440b78bda02dc20244258bda02dc0048c81080b070c1ac832d80020ccc1a283470ca6101421282c30c8902de00485ed008a0cb405b8c811942070c1a2834707ca13b41e8838d0e7d02de04880090bda001c05b837b008a326c61a8b110d460e3464c40b7865a0d141a3860b072a13b405b843f0456054c1c581a10b363c140e18c7c8eab10fc392c38b0455143e0aa80090eaa17b428787251999143e3aa81890eb21c940228ca3034e143a3aac0090ea91d6602287590eb61d760048c9e8eb701143ac80090e4a328a071c0e30d751d66004875b0eb2116c66547598312116c65880db0eb232f43a88cd28eb7138c28087258442080c11a88d102ed17b600485ec84f30c4c13c858e8bdb145c02285ed19461b3e63b845b0d9d1bb60c484fe8bdb145c2b483950bda1bb463f8c7d19061d4c64285b31d660da4392827d08f217a42f585e5190d1bb637685ed199606243ac875319a51d6602d84ff19a91bb6376875588ae138a3a9c4530d751bb622d818909fe1bb40468c448ddb17b422d86a100b6023462145ed80020c0428b8cb118f2116c2f64155801205540228c6300020c0463283590d760d14213839506ca0dec1998415080a0ff46334155801231bc6348c6b008a318c0008c6d1d6609f41ac8345072a3c140d0818118be06c40038177176e2c2c0aa86ec8ea3111c35d447581c63b7a125c45304ce3b7c1f7824b08e91d3e20e85ac8e9b06240d345ad87fa109c1a3834906960e542d681a48e9306343944747835a3c12051c23d01450de611e87c08383070410542b7868a00041a48379056e0dd218ac31d062a067c159817e8c93124c11540838b66020c3e4436386c60852176c4af05da2d7c1498b6e879b13b41e6460b818a0a62086c0950219091e047824681d7023c07544f78126192205ec08d01790b9e173860a87930f241a2413d811e04f217fc4f705fd040e1a3810300051a4e46b8003002a0084349451780020ae624881c50a2e053c28e82b903011cb6396818703122bfa3a2cdaf1b220e7c6c142f185e200521f4c3e90ac51cee111873a8e870624761474180122ee2178c22b08de022c0fb82f08e7f001c58d4579831a3b0a064c6411c4a03246b541fb83f615e239dc21f1b6d13360048cce844b1cac2668225167d146628c818703122c62320c641043e088465146418c82313238ec00918e9139e0048c70855f0a2420941cf85de073c1574437886e199a17ec2fd05de178217dc4ef05f5125e2738497075e08aa30fc3ab0e3911fe04b8253027a112c03d85ae84d30c0c128861e8413184438d401d84d2082423f801d03011ce6073831f052d1cb657c818d17e11b7e1d386df09351cae0fe84cd044608845844729870214f229cc5670a710a9e04982a7007118b6283862c8ba317442a841239b42088c6b740c1818202fc04681228e4f001c58346258c4a3c32316c3c10c59117e1ee84bd08bd03e631280f88e4b08842c344cd969a13345be46f989121762059c62505c202cc37c47238122093c30f82108d5f0e1c115461f86c63a7230dc3af053116b63578f0485e716b42d482f30c350d8e38c8153033a187a146c02705190126211822a808f011c1b180488d2b094479646158c2a025408685528a97159c2a5443d87660dd2066c091087a033405f43c780421a521dac3c707691c8610382f9934e05d20e5c1cb07da0be40a945478742151a33bc1ad0f8605d2318cd311a56016c69245058a2a1412087c10f084e030a019c03300b10db6199836d068907ce22381f283d707ac18e830f062115ce0048c7e837b06f40a541cf86160c5c0e744f5855200e6109803904290b2e208840f092610ec115410d89460e341c3838b00561084115810d09ea1a3a086c0fb01e60b2c086403984d219dc26186310071156e104881a86fb18442ad862d0ae60df238acd1500422caa385c02d05191bde22585ac8a9b129c2a986110a991bce2258149069d0f160e283c5092107ce0f984128daf12842084695871a0dda132c40f09260992239c3ef08e61bd21fcc5f107f21c0a120c0291e5a0c7c120460b89be182a340c1ed0115198627383d085670acc0cd82ef02f911de10f822319d10bb6593847716710ae617682b8859b0b34105445f88be1ada235c46b164633640c68ce4809b0b2c026460b8b2a182a32cc6610cb237d40c78b608cc3360c5a0818d1ab119660c48187171118e602288d68c3f0b1c177820a8b9f063434085cf02e5171e2ec869502e902ee08f80ba876b0ed411545ab801232122aac22318a9146662a818d1611144e0048c44844b0894587450b892e0dda278ccb1043e38b2275c4eb043e089471c44eb998e088464744bf830e2d6a257c47717020a3c59c4477852a0a44594446b88d6063c0c38d0088d72cc40c48b26817b047c05e40eb8dfe112c09e80eb0be1118e27584f10be1118601480250c65059e0b281670415)) (q (ReplayFast.packedGroup 6 0x16f407a862880330064009805f03da17d21a4c097092a0b4c35241bd82ca06f2192c3250c5e0d221d6c3a10f510d8e03b800286a3093c0c0432180fa094c3694319871e0cca166c36304210ade17782cc80e7008c039428198160a44609426d84d609c4172414f82ce053a118c07704da09cc10841c782f608c410941b989b2145437a41a584a206020cec5b30b31060638c8077038e0674108417188da16a20afc6a5042209141054129800a311a091c3ad189904565a7800518b5034e0028b3e81830f0c115409d988e001459d407780ee06e40608281022a36a427c8091011e182c6b8809d1b1e15ac069409d837201dc08a8da90122366c20e809d09f104561408077022a13ec25c815f024604a20afc0c100ee023c6ba4123811e0a0415b83950ad601dc08a84b90372057c6bb83c117cd045614081b902be01dc00081fd022a155c0d280911b42048c18c82031a923ac426d823d04fa35746d1818102e20c820d2c0c100ee02446cf4115850203040dc815f00ee00040d2873b0446159c20f80db1b2a15ac15b8bf5072a3c1419486a70342354408a8d64834b06e40af807706a20a04060815f00ee36dc20f80db080a36546a8856b056e06945fa4351840a09f420e88bf03c6162c1a085eb1b810a060dc815f00ee011436c8d870122023c6bf8d6b057e107432085351b15030602280c100ee02446bf86d90372361c0478d6b1202362c1408d450a2e0c0622b8d588503042433c83511b110306000830100ee030427d84b90253036c37140c1837201dc09482810182107c2ab86b5083a042426a86790cd60d4432e40c1886a04a40dc8077012236846a48679046a08f40608da2886b036c140c12900020c040dc815f00ee0a046ca8d470122363415f81091b32092c6cb412980020c040dc80770a2e04a425982808253145c0af80770252198c2ab804b0cba016c350866a8253145c06d8435051e06e403b8091025110d603b8620837301dc02280010c12140c62681b918ae0c0406d8c4e837301dc304863b18b20114626850318a6057c0dc80db188e313c2b582b7072a0ca45da43c187820ca46a1442586ae10e41a343c18e9e057a1d6c0051681078e111841d0cf2078c36a438986b20f221a8c23508e9038e0718c488633057c111840481a71e5c0698d5e8373057c20285670b5a16042c184150a520d4429c415f80ee315403b80451b06057c5f8856b1b221ab406d85f282bf01dc0228d831b62013c0af8d610122023c3058d7306b2034c13385171b6604246a6415f80ee01146c18db102be038c2f7415f80ee36c40af87971ae5057e03b80451b0636c404b80e31b3905561c68130811b001c588407780ee023402280090dc1040e0048c88810b0f04115408181b631e203bc08f011a0eb40408189010a0234004838900ee0d6435d8345084e0e540dc8001060215ac64981a7177502060428081011a00243254085820602341b5808d0ad619c4046800901b60212081c00902aa02340818085810a3232081c15506be0344046810282ab0204046800918ea023400486bf0312069c04680010cfa0c04328404b8912012a081cc3301b6322a040c08d072e0d641a283950d76109c040815f00120004180808d0ca10206047808081a700041ac86bb068a13b41e8831906660e3409a810281030024040815501a602342128359068a0e545dd8c9306523242212c3590ad60d1c1a28427072a057c32841b982be06e2069c0d3011a023c205c00918c10cb60048c6485b70024637408185b6023400385c100020d64040810285b7023416d832d06d700245dd432d812e121a16dc0d305b6023c048832c865f06cc484432d811a372c7198e3503663c141ca83a7056e389a16dc777011a025c0048c928593123407641e7831e1ca2096c48b091a38c2069c0d30c16070c0964177991e00145bb412d86b21aec1a284ed084a10d2069c1c301a6186c15b83bb06b21aec19684390e49034e0e1856905920d1c339832f0cc2102a05bc3590d760d14213839502bd0236022812d016e023400486ce811b055404685e3025902de0aa808d025a088405b800102ee0c042b582b7072a00240f389090342034c0c041e783ce320422d848483cf3c140d981ad177105de16d8155011a055c0968221016e000407081770012060c0f38c7885b705540468157025a02dc0008eb3028609f40d081770012060431e80db05b505fe0048cb28183114c22686290c7e16bc07a86190181057e1fe86c906c905560aa80010012057c0bf86bb06b20d141ca84ed114e32ac30d8319066610fc1c5836b064505fe0228c9c82ab0024264412d825a0024663412d811a04b40048500825b05540bf8359025905fe02280911c9d04b61a3842704ce05fc11e812c82ff024473b412d80123a8c16d80011d6e167413e82930c0205fc66a85e7025a17820d2c3950651055602284e3016e055c0aa8347069606940048001199a036c275415587ee07f4022800102aa08f43e8800919aa328c305844f087e08ac10180db09e20e2c28544eb860232c20aac04502aa138e0048ca282ab114c0048cd2816f02dc0aa808d044200240708183040a138c000827d051e05fc63f43418a660ffa0aac009198502de0048cca811b01140aa850f016e1d74004808c85930d04164443586b21aec164c32d09da) (ReplayFast.packedGroup 6 0x2414e8c411d66245c13e8183028606840bd429d80120b92139cd131a0a12240038a0b00ee11fa123cd371a7212240768c3a80bb04240418337053a017405f824702ae09cc188c611028a050c11a81a11dbe15642b14247848e01dc1888007015a1a645958b3307862bda188c1571a76223c0568bda80bb0a74041810900260fdc6718d191a6e3424110820300ba3acc11a827d07360c443088edf0a8a178422884aa8737007c387429d8ea6020a138c39f0f8d091e0048c3105d230fa118cd0b0ace3432009c083002601f409e81711d360b1c23082470465004e009807d027a05c4163871a817f337405f8ce880bb0e6c671401380fa04f40b88e9b053a08cc1188271048e004c02e863287f706b41d7c39f06b50c466718d3319fe1d0c69a4195821202dc19b4109832a020c1888337021201dc1d788e087870e7c19443af82ae0d3c2258151076e1bda084cce319ba155c672810919ce140405681e5179d0c4604183c30a66020c1888077088e3b9c2078421075e1a0a188c083088e1094339828906210f0e3a88ce0868709f41a143b7846a05121d7c4e904dd0bce5058443046d04261cf8329024e0422172cc45186630c43768c3c85430bcc10a420b882a0d3a0cac53319c105be00f816f032a0a84105426d842e01f20b8c07d04a605c438040cd88960332041c08301d3335c0048c2e810710bc041826d01d20cdc172851309120ebc0ab804306f60d7407683b7186a0d2c21983fb06650ebe61d8d190d9634da172c0e9066e020c136804b0a2509b6074859501d2020c299826d1d7e2382139c009186909b604b823505ca3a7423a8233061a0c741368273056a02b403c85a086bb002462040e981060cdc67680e9091233a40768c2c81d3020c67080e919b608f42af40e999c633b467485b30dfa0e8c2c28217082a0b9407482350a9504265918e93179d020e08483af02120cdc1e1859503fa143c041800906ba30f402d800719f62c9c1d6852c8a1f0e4c03b8235063e007c75f839a88f7001c1e0408383fa160c2878157076e0d2c1ae834501060e5411a836504220dec10b8333082a22fa1cdc007165d0d761cd805b06b90f0e0848337078611ec2cac59506f20eca2cacd370fbe343a23dc5951a5234ac697856b08f5165604b83490b320aa405685e500f211e42ca858106ce15ac1c08b2e8b33002461e805b1861165668f8a0b17bd0f0e08483c30d3616521e1c0770d3634a46978631078633f22cacd2f06f2341a2c1cd3d00b6340a2c0c0091879042619b8ceb19c6339402d8cd919d204242b5c077078504260848cda8ad30e7c0d681750ba20da22afc50b19d1152e21387c88a6b11d429a453785ca3a741638535856a0c341194533801230e2296ce9317a1110e23c84428a532f547498b2a863f0aa418f82128a1f33fc02d8d3288ff2f4c7498b2888f7016c67e4109821230b2217cceb075f002462142ff85fe33621c9c07701e10bfe02d8ce4859b0944166426b84d605a203dc5f101d23a742d784e900f6184434140cd8be203a423f82530dfe3b7c1d740c3812208d406680c30b8621ec2ca888505fe16fc319433799be002461b40bf817e0b9e36a8c2c817f0d7c1fb89d3139e109c21784290a1e02fc61680ed08f61c1c24483931dbe0d3419b8ce70cce19b400285b91de21a241c282e70a9502fe2878427017d146e1d08ce70d2e2f3a05fcc2d0cf2336c27d807d08ea02fc06582328a1f08d41298cdb0a1719e4616450388661f221c9c7b906760d8419e8ce7072a0e4c675450199ca3364674850106be01dc25c8bcf074220dc11b8a0b06760dec21384790696104c1998ce10e0e11cc2198cea8a032c8c235838107e633b41b3853f00b611e42f4844919d50e4e21381b8837b001461641678ade11ac760414b985a001459140199d2606f40b380030416052c139801886730e4c2108339100d13e63888d8489e3002466a44eb852226ca271c009190d13660048c308993191c66c44b589e617ea24ccbe10742349a231c189030e2de21f5c489091e341a1edccdb0767002461943b198f600246ae43af88c61a0a1bac4b507b6108c381426f8b4e09bc2d743718ad20d6435d8077075e02c43494323862e075a165c2cb09321042042c371076202120cfc0210d560c8c0cf804707d60dd2191c42108460c8c2f8426586660f9c13240c18766030225cc0771d25124e249852c895b1084256444d86ea0ddc1d8844c862301dc7734039812e00e20cfc42108990126234804882fb0c440be8525061e067a259c4711742061c6ce4471831a11c45a2449780ee0b021aacf070c46146a14cc35506660f9414c4495900e0bec2da438b87161aba063c5bb092e031a243c2910e65121627284ed06e110f6013843c879f2cec0048b0a87870aa410a8213079e08d41e143bd852a12342ec411d877a1b941a2811d06e111d610a82c7042111c60c7818916c9113e3c7875701aa2322226c4990c91047608e84ef0c590f2e1de8568859f311c0038b0a827704ec10242c3812e0a32132c077059e0f2c161826508210b3e03b853685870b0c238822a85370a6c167443f8aba157c27985fc859f0b3c0bd41c780ee0a6c0e3405f84a6017a0c0c235030110e60048b10886b00b41fc441f84ea08ca1e1c60103390f062918b4883db0c742d0405f80ee))) (q (q (ReplayFast.packedGroup 6 0x101406d842591be3972202c3df07ca016c2bd80db1ca50f9600480db18ed0f7e0048007002e095c00b8009120631e21c5c009190109e602e801f1635095e02e81af803e2c4a0a5c57b1cc90476714857b1bd1044600f805c818f1d1c6ce405780ee0a3200bc497002e089c0d780c70295005e0d780c700ae005c57c8b23035604441db8395167e2d243b68b4f168e3c142a68b4a802f047400b81bd80561c3a08ec1af018e06f202bc0c7035e15bc3878017835e09e40d7805702220e5400b8af907be2d241948b46802f005c02b84a7035e0e2c12b811d02450e2e1f1872d1d85095e09f801702d6074c0d780570aa604441f281ab0716048a02bc017035e031c5e78b230776339200bc1af018e005c0368cdd00ae356200bc1af002e044402b839504ad005e09f80c7035e15bc66e801719b10ede015864e8627001c5b840c7818e12e4189435d847a1952189c3130c72031a189c35d018e09e60368122818f125c06341ed808a0b02063c35d07660edc1ae80c7051e1aa411f8235022a0d7407a873307a903d6308827901e9031e1ae81ed0e1e031a0f6c02d028103d630883130b1e03d40f643eb8446316a063c0c7076d0d5e14789b2818f125c063425787b6357c5f283291ac1031e1ae813f04ae0f7c1f18357018e0f6a1abc35d07760fac6d7425786ba04fc06384db0281031e0168123002f186c09a80c706ae005a063c257018d0fae1e58d8287c72fa41e58bf287bf2d041e58b4a87b735641e58d6287ab2d2c0028c56857b10cc15e43b784de125c1ae854f06ba0ecc1db83d380ee240a1e1cc550777063476043b7853e0d740a043b395f200145da438b82820f2c0028c5318ae066462a85190aea159c3fb40c78716031a1cdc1ab035232e21aec497035d0a86147813a835f06bc013870f054106be15081af067300b4387432580ee1c2a0d7c1af063f001c0048af4835f06bc173430387560ca20f5c00918f901261c384cf0942012400083388093128429781eb00910bee1d581b30fe507ae2778806826f04dc76140cf8866221c5b44017802a005c06781eb02d10a8617d82a085ff04dc76042fb8796186c1ac86bb00ee0d14001869307760dbc1b680f506e211142ef85e50c520bea173c00708810b9603b80ac8543125c14e429f80ee13d214ec007087109be03b88d684af0eec24e83d484a3001c5ba424780ee045a118c0070b8907ce0038b64835f001c46f83c08267001c5b441098dae14bc23484a10662108c04240c3800e2e3205fc025098d020e1bd853c80f70edc0784013802606bc04182c5002606bc04181c3017e042403d8247066e06940618337026601fc0d0851303e60e8438787c7003e0c7a0f9cbd917ba0f8c7828bda817f042403d8083066e02fc6704109848e06bc0098109078a1aea084c24700f6004c04181a5035e070c19b80c302120b9c05b82e48213091c03d8013064a06ba061cd0d17a6344c1f5849a80f7020c12381af002601ec28b81c5078a0fb400186170a3d01ee00981af0106070c12380c3066e01ec084813300122ecc0c2c3a1046e0da403b81848267348c68c8d1f17aa346c68e849b1d66159c1d386da821333746738bcf00ee042203dc013048e020c1ed82510606025c03d846d0541030e0e1842503e6111c09985170ce609bc32282568107030c1188247035e004c19b81c301060a746908d3f1a6212643e3429d85fe070c14e8491046a080c110835c853b0a741ae822107460a7c2f58512853b2f6468c83ad1a51020e0618247066e020c1ac86bb06ba0d142138533072a0a72041c013035e091c0618083064b0cdc0e18707179e126c67342ff85fe33aa061c1af00260244001801f066e08c434d82f90186002439340c383fa33ac66e8ce3179e33a42d9818b185a08dc33c822301850be601287b2853f34ec69586c71a3508c612381af00260cdc192829f1a2634446828d0904622f4c1d683d305f108c60858d0d04620c9e1cf859085ff337467082ff0d8e042c6734325848e06bc009833703860a7c6898bd30d36020c1f5849b1a190c7e6948d2b1a5a079c59642ff99d633745e783ad19c1091e0d7824700ee00240038003003e2c1a17ccd0517a6342c41b83810d322ca2061c42701850b966968d2b05ca34ba173c077000e000c00f8b2e848f06bc009833705ce339403b825b179e0f7c67383a7024e091c00142e7835e004c19b8ceb19c60b9c66e8ce905f2140c11a83ad064e2f3a17cc2f919d233842ab81c3185a2f3c5058477023711e408d88be85cf1a6c6708ce90d76109c17342f999d2336c2b58ce285cb0884202420185220be477d40bf817e338a0d7c20100260cdc37982e505fe0c7c0d281af00fd0c7e0348ced19c233743e3839f0a350bfe034807f03420bdc17f81a90b010bfe66e8ce5075e339a139c291027506be0d08009035e144a100c273053e004c17282ff0a260c7c100835c863f343c28983b30403088414887eb134e080217fccdb19da33a438b81750342054c11a850a85cb136466c429f86a2004a14ec7c70daa3112139c337085e166417f41af835e05d2123c01f164507e614f814e832b0e9c3e3413b827605ca084c3a1110e06141b440e984a203c2041c305092207140fc83250ab9017618f80f0802703a40848083066e004c02e8195048e02fc123815704e6) (ReplayFast.packedGroup 6 0x9340af40cd80ee1a62063c0eb019901be1f383cc803b007c00e405180a201bc399403580ee01ec01a8d6f018e2fb42ee800300f6005c00f88091aba0d5c00940c780f60e3a01ac07b00ee117c03d80c71b3e086c5f683a70366005c02c8089006a2d1440480130dbe3a2a10ec7cd1689086e03d8077071d031e03d8a1d0b9215041168d6f018e368c6d080f9847a080c10387c9033a051410e821b05c2137c0ac80f8818f092c063435b92062fb2063c07b1afe01dc0638d9f06b635741cf80ad17da06cc23b435b873e01ec0d6835b1b39031e03d80c71ade35fc03b847f1b4612646ae80ad17da367441b83810146007c5a2449980f6016c6ce447f80f6031c6b78077002e367424c80ad08fe357224ccd7f03e22fb223fc16b00063a4c011847108c3142400940c780f635fc1168d9f073e01dc03d8461018e357223bcf051b39118603d827901e22fb411a87aa845b01ec1168da31b42367402d856b1ab9117e6ae842f80ba101600f85dc845b01ec03b8611045a09f41548d5d13662fb41c7cc51000a3a4c5a2416d811e35e203dc009000e05b403d838f1e4210ba1c7c07b00ee02b403b801700260024003838f03fa01ec17f8e93080910be03b840687d3001c1f44397800e10ba1c7c16d072e0e3c003807b07d33a4c295438f802e0fa403d845f0012001c1c7807b1d26005c0888009019a2c7c749805b1631117e03d82790883001c749844087d305b403d83a5800e0024203423980122c6a0bbce93174505b603b807b015a05dc03d8007001208e40b682fe8473001c0bb807b002e08e4174c2a108bd05b60ab816c84733a4c5b3417780f602b400383e908ee05dc0ab8239074a0ba403d8e9316f611841888b7e88ef08e41f483a500f611b67498451800e2d7a0bbc23907d20e9403d8e9302ed0e9603d8451000e002417f82e90012001c03d8e9308c201ec7498b1f06420e92230c05b0a45114603d801708a2117e78f801288a3001c03d86cd09163a4c5d383211d9e2ea211cc07b015a08e2223c2ad002508e603d8007001208e47498b0d00f63a4c004800700f62c5c0ab83590792159458d42398012001c11c807a8873122c00941b58cde06d221bc009196110be7498b74884b3a4c5b244079d262c52202cb1d08b62c3a1f7c00716e50fa60048007002e0e3c03d43df886608ea09bc1370ac90e967498b1a871f3a4c58942ff9d262c3216cce9316d909e6012805c80f701dc00b807b0026202413c416d8276050c0a281ff02da038213cc31f023a005c03d80130f9a00240038f33161906be23c8e84823b06ac08e4111894a0aac1a485e480f701dc03d4089874e0d9203dc08900f6001c0048af517761a6417f407b802e01ec044827901a207f40668007001204440d7427980122efa0d7cbcb1772016c5e240f58c220fa4288408981ea0d5c0d7807b01ea0b6413c83a1066a002400383a4808f02241c7801f008d0e961d28699163e112c0a88413163611e424d43a583fa005c09f85ab02a232040e981d903160f640d9884484f30024003835704f10b6600480070d5208f416c869906f33afc58b42d99d7e31f213cc2790d321a6c58842798d3631da0d7c01704f2001c00481ae84f303d400b8009039f0b6463c415188960d3c0a883ee81eb03d40e7800700121a6458741f183e206e20e7c07b01ea0a5c078823508ce214c14d40f581ea01ec00b8009030a31e42bd8caa81eb01ec003800901ea1a6c6448739003e2c4207ac4050d3601ee004807b178209e403d8009000e005c0e783a5177e122c34c894d15fa253c0ab833d06d205141bc839f046a2c0c07a8b00874b002417fc2a11771073e03d8009000e0bfc03d801700122efc24580db039d044657a811117750cf61b3836907fe0f5c1ce84bd08be0cf421486b684f301ec004800704f20bfe001801f15e909e603d800905fe09e20e7cc1b180e055c60e805b05d2308460f8611039d0bfe5dd8bb917862f1402d82e917960c845e3427980f6002400b8bbe80f709e403d82fe8737109c0dc42ff8012001c34c8b1484f301ec004839b0761047617f814280f701ec313811d0012001c00b81af835e000a08ec017001209e408e82d988b632c20dcc6f50a0a06e213cc11d0012005c4818c8a823b002408e4257801231e208ec01718f101ee08e80db00f6074600480070d322c420e7c36903a2050a0a5c6110a8a178426585fe80f7047403d80db039e16340a582570af6116c72b4257891613745388df91bea0d9c1ff836907ae0dfc11d8417074a10da0e7c009029631dc3548424829738842bd8de6823b052c03d8017023a073c12580070006007c5b98b9b06f22e620e7c0070d322e0a08ec14b00f6034400b813f04f204741ac86e7039e144420382d8823b005c03d800918f20474354845b1cd9052e03d814b04ae02641ef87530e210f7e12b80990d32001c5bd8baf0fbe2e9a12bc009002e32bc0d98699000e24245ca414b802e0f7c0a5407b80f60c8412b440580120f9446f8c9e87cb002463b42799be2237c72442578012001c00b8257013209e400b825707bf02641f280db07bd0f9606d8df687bf15ec72a42578012001c12b814b87be0f9446f814a87cb37fc7018e010366176c78243df9c8e392c1748df080f7001c1ef83e501b6017400f8b8702ae01ea1f2c3df07ca)) (q (ReplayFast.packedGroup 6 0x9941c68065097636f2132cdab1b7236cc62d8d67169e06346de80ed0a7a069c23c837b06a62fda12ccd631aba10cc44388d717c9067e010819e82e33a4c0a0415591ae2f3a000c265000235f46b58d45002e362c0aa8d7f02e201dc12c8d871b0617ac20085d70ba6109c13e86010426169c10b85b10b0d096600b8d8b00ee11e4246805319ba2fa415389031ab105c66a28d6b02aa31346c080171b1635fc6c48d870b6610742c285eb1b0505566a284df11820fcc6ac400184ca00046b681551b1a07d46cb8d6d1b22365419081711b3107d662786cb1b2905566a38c4f012e05545f58e9306a9055604b89031ab6001403c8b4280030004086cc4b00ee00141608b3e800304340008c4703ea05546a941f59aa235341908d5502e317ac0b841558d963542086c00100ee096400b8155021a07d43db8bf917ea2ed41648bce82ab005c1368bb518ba315462c813102aa17ac1bd85190a7d09b600282c115f22d3425d8052804f1b2c15e802717e905c609e834302e1096600b8117120604366b48c4907fa0af46b08d671aca10742f5826d0b15000612c8d431ade00045f381550a9d0006086800106e5043600b8d7b021a336c34f8d57005a0dce6258005167e0e341adc4ad08990436251868f0cea0e54086840d067d096612c8d491d56008404e425986b623041b983f319c20fe45f688d702aa096477143f9802e1a7c6d243f3802e025c46b8903179e2fe414a83f300420eca1f9c09711ae2fd41fc847907e511ae04b890287e722645f843bb800a2be21b9cd5d012e0b040a0435b89be024c1538d5d11ae0d6a132c37304ca0eec6c98d6d00ee19da1ddcd5b1ada0ed603c845284cb0dcc00b83f304ca35c46718da71b5a230416f8d5e84cb0dcc1328d6b077635d2132c3f306e6099467388c11ac63a6c00b8dbb052a009c4d98bf284cb0fcc1b9801704ca33746c588c105be3562132c3f306e609941378017076a0d8c01081ad02d605d4761829508d509961b9826f04c911a662e8435800a2d42132c8c104c90ff6010814087e70dcc1db8d6b1aea35c41ddc26f07762f9a1e8c37b07e509965f283031ac1030625187030be211a40158423021a03020cfc38d033e099407b43bb860635ca1dacbf9060636d201cc5eb007216dc21a4373876a351a060c0c106e50ed66a1808f058202721c8c0751e290bc606d8012854b00a4009426786be07f4097402f80ee00440978d6d005e0cdc3e683ee80df10740374011805e04bc19b801104ce21646ad8077005e0cdc3e680031686008c5f5829987763642008c12f0d36099c6c68d471b1e01dc6ca8c4f083a088c00888bf1b2d099e017812f066e01dc3e68251800e002458941a382d20462097c0b7025e0d641a283950d36001c0bbc36507023672097c077005e004c34d87cd0b8a2d1207cc187034d03461d381a7007a0d92037c223117d004613386eb04aa00442de404188de1434178402f82ee19ec01782e50ea605dc02081a306b21aec1a2842709da0ff442f841505320f442a0806f1b2e28546c780f91b2901be03d84c6805f01040bb81a3005e0d641e480770d763a4c213885f054a01ec097402f834603441ac802e80830104172804102ee01bc0e0c32d1a8d01be1ac869b00de148a020c17704a20a8c6a3402f8d760d1403b8427000600bc48684ed06b20a6419983d1072201040e083b488a7313c1aac00516850a966ad84db1b250a8e22b8d5a84a305dc1288dc5051e13a2128c45704ad068e0bb869b1c4e01dc6c68e6108b637f434c8007172505de06d869b034605dc1ac8345068e0e5403b869b04a21a6403782a508a600d41b482a3091e08f473d42a59a92001c5ab406f86b2207403b834707920d54037425186b21a6c1288035054a0a3c75b82671b463acc73b42a59aba383c2628e1284a31a6c12884570a6a3522128c69b076105de34d81771c6e35bc1528deb0d3601dc34c8250854b1a6c6b7869b00ee38d43a68397181d05de296806705ca0d6434d8077068a0a941ca812702ed14d6147857118cd019e1ac8347068a01dc001806700c2054c0588138806b00d403d8d9a8a671ddc6cf42a386d2123c15187c11cf114b634d852b86b2148e1a3834509da03141e84425891e384a0bbce930d3610940bb84db16ad147e0c68508854b377473984db1c1907e628b869883b70a940e281f880df124418286990cb602c4072806f002902ce0ed80b28a37380c6c98e6b0dda399a097cd991c1204bc5ce4513891e3aea287c17506d2068431544c3800e2dfa218c5eb04460e8a191c05b1ae50bbe62486791ac90ace016843109860bbc19182b28a17001c5ae450580ee14ba280c007173913a67598dd889bf128c01583f8899f06c438944cb8402356a263c009196912ce0038b808957087c0db44a780122f32206c427081912766b486470e6512665fe807b17d511fe6cb8d470d52356a23bc53504210b765db800917c50aee15d80090446354215dcc47044231ba12ec2911d1506d60ed82dd057609740da447381462f9a238cdbd0bd636ca22fc48f09350f9e11088be879b06842be437580b62fc2142c4730edd01460288427050a126a1abc5930b0d0b861ca886a82a302440a8424b86b21a4a116c16b0965086e0b5847080930e34024416f80ee05ba0e3c34906e9057e18581c681d7) (ReplayFast.packedGroup 6 0x2b400c420b805a0c2c18b81d70a4907b61cf83ab17d5075601a8d8c8303216400c41778032045c0c08d8d073e000c00f81771689060608b8f330026000c00f818108661b346cb41819d1e114a02ac02500a903be08b801881073ccc0094055804e020c6e040278866221c013403389ca12a42868454804f1b1c5f5401980ee015401380331ac603bc00c80ef1a9e0f54749890317e503be6ba8d9301de004c6db879718ad03be79080ee80ab01dc02a40ef97e61f3407740558066367c0138d930302339c245805516963aec6d741819e3e2fcc40480ef96960e841b283811b5d0156749862717e500ce013803300aa356c6ab839f01de025c04981ef1ab903be013805501de07b46ae40ef804e01546ad820b004e01546ad839f0066355c19a8f1f03b22f940c08d4103a606cc3638d671d36119409e80ef1ad2122442b4181834a1b1c6b3405580ee0154114818080330bac127847504660c3418e8561003207520c0c181004e0d446a38c4f000a2d0c749890317d5060601380331ada312c0028b3f1d26060212cc3231af106065f381b1075e35ca0b1c44b082503461cf836908f2058c2f8405580ee01541cf8033004e03446b7818100260d446a4886b025506063e685dc81a3082c0688809044e060409e846504fa3a14399848917f1060612c818081a3202411380d084b300143638b4e81a32cfc0688be684171b3400941fb834a06063638c5a80ab00cc01380771b1a35b419a8001059a363c6cb8d950302140a019c02700aa00cc03b81ed8452356a019c03300aa009c04881ed03f6004c147820b1d2609643998bb484b3136c10dc7971aa1082e14786dd000a136c59d41fb804e015401981ed073e0cd4790880903b2074c0fd8005176a151c62a41fb83fa062c57c872b036221120f6c39f03f607b404887cd04162c24629874918a9082e3e6800515f206c41d783c083f70e7c79081ed80261bcc43581ed18ba316c02d8c5483db07b43cb8db100b636f20f6c7971b7d00ce013805503f607b4790866917d600cc5a141ed88ae0cda0aec235021d04ae01a8da480ab05740138d8d073e01546a4812b10121772095cd8d006a04aa0aec055004e07b46a0815d17ca009c6ad839f1ac20ca46af415d82ba356a0f6c0550416009c36680131012089c0f685470b45082e02a81fb804e351c19a8d9103f620241138b4303322fac0ec81d3031a0bea0fdc4db066d07b65f183fb17e10576742848b044e004a095c70706d1015601380551ab635846ae839f024e1b3459e8cd90cc61f3202ac02700aa36340958d9c80ab0574013833500aa36443a283690916004c4048227169200cc5f8405580aa016c2a383af034201fc1cf81ed03df10e41b441ed844e2fda02acd8f0ace115c0098055044e2faa0aec02702ba08046d2415d82ba36646da8dad073e1d241b48b5110121c1a0aec271052203fe6ca8eb1189d020e1388d96804f020c07f80271aea358c405845719cd03167588c56810707bc0ae80ff010603145a4838d1b6207b46da855308ae33920f6c2910aaa0812062c0330c722fc2019c3ab036200cc0d34083841607bc0ae833503da03140fd825904fa0a3c10d825d18a614640418c2c84bb088c20e83408437338410d8d9b0107020c2a941fb9b522d340c6853d0a120dec2a98ce883db009c0c581ef02ba07b40cc81fb04b210ac1488dad18ba2d442b38223031a2002105c1ef02ba082c6d88c5504461e5c1028ce5052218546da42599d6208b628c8172841707b40f7815d0416314c62c85190ace14240838c2d0c2a3172105c07701fe082c28284a10dae0a340248423090a125440385a50c2618d40a9420b83f63ac4148828f1e9233b20fdcb4d1b7e063427f41ef82ba31240a08d65071a008475884c11aba0f846b482930d5633620aec027189607b406941078bd614ea07fc33506be000408380ff1a9e315c39d801701fa36ea07fc15d066a0d7c00080ff188e35246a88d4d1a963ac4076856704fa0a3c23c8cd700aa1e445f140ff82ba0cd41af8001002e07bc07f8c5d1b5a36946da84db01da0c0c7588ced08f224145fc40ff802e0a4440580ff1d62315415f8c2c83df06b43f58dbe82bb0cd41af800102ba311c6a88eb105220a3c6aa861519ad057600b825d18ba36b46da84db000a33b41818b51012a3a4c5fc4107804e355c6a081071aba312400b8d691ac235940aac41d0c19041e6248d5f002e35a46b08d65086217ac1118d670416162a07fcd4919c20b7c6d240f788ee0852013c0f7066a009a07bc1fd06be03ae19a800080cb106c20b834d0906237202ac3ab0d4d009e032815d00ee1c8c01388751b35009e1db872300aa10cc013856d086603ac07b8c55000a03145a440f78866221c0aa8401119e11e41e388d7080211f42418567176a25f44bc872d15f21b5420c853d02e614ec1c182830c0903ae44388d717f1009e2198d631892221c01340559b3e36946ce856700aa0316010838d097203dc1bb80c5061101566708c511aba06645a2822d01fe01542bb80eb0e6e0b44083405599c231445a280ff062e041c39b81fb0c6e15d40f786e90e6a0e1c21e873100aa2fb20aec065076e1c8c03b825904ca05743618ce682bb09942198603077a057461642659b3e3674670861f17da00fc749821a80cb1c8c0d28da318b6)))) (q (q (q (ReplayFast.packedGroup 6 0x6cc62780770d320d520d9c5410082018414f8163836615040b181690026036c03441b38a8205a403083b5008105a61238060813b016c6d140618a8201a404e80610a59035e1ba8bf6811f02dc6a340618a820104047806901ae000c1ac86bb068a018408c813904ee05a405883171119035e04e854100d214ac2a0806700d102762a080d7092e005c04e854100d204bc06b416381ae1edc02040d781ae35746d2816319c206cc2678bec8367035c0b18ce11b4a01a41378d8d0bb621aa0b1c0d718a203be02080938126001410e40d782c606cc06b8d6917ca3364246849b1ab6125c0a040d78366035c0b181e901de0d7c009870703fe126c0fd41ff81322fe2077c0ef0082035c0b181b303d20f4c0fdc2df179d07a66aa8cd7099e2f8a0d9c163036601040f4848903f6126c5da41fb808207a42448093000a126c3e68af883d3024c62e80050f9a2d420d9c0410126202c62780050f9a2d0a0b1c06902c606cc1af82f08367058c06b81b304de356a0d9c0ef04de351c16f801281df31746cc84970869035e03480d706be03bc0d982f081df035c1af806902c60bc206bc041011e010407780d68367010404980d7849e1ae433f80d705ea0832077c041105201dc16688d71b32356c6cb80130e0e1a2a034c041018a35fc03681b31afa01a41208cdd091603bc078c07704f101a606280f11a8a06cc6be804100da35fc6ac81e919ba122c03480ee83db3a4c09141e9835a3a9c79640f1818a06cc6be806d1afe01040788d590552090435e8cdd01322fa2078c0c5036635f40368d7f008201a45f480f1018a1a540ebcd8903ab016c6c141b380ee03140bec2c10245058e414804082a707f4000406d818a01b46bf8d8b1afa046e24480e7989a03b46c3406d818a01041238d8b1ab201b45f481b1076e1c4c66e406d9ab2362c6bf882919ba360c14a848d1132361a020c06d0d3603140b18be90082039c6a280171afa36042e58d8281cf01b434d80c502c62fa46b58c4d008236040738d59064a35f408d86f31b11046e048869b1b0e032408d849a81cf031434d815301ce35f20a9c69b0c2a054a0b1c06d0d3603146268d6b0d3603140b182f91ab1058e062869b1e42054e66e87971b0d04d6048816280db0104036802f1016091c0178497002e04bc6a08d431a9a2cec28f8cd6825f186c1378359068e0d14276836306da0dc4222815305fa19fa074c27d08f21cba036c0c51afe01b46be80e905ca2fa442c80f181323372074c0c500da35f46ac806917d2039e06285491b0501b612380c5008235ac6ac806917d2162466e806d034d01be5da8bf517de01bc5fb40a78036143a036c553071a1962034c0c50972048a020c0c500821a6c6b5806d018a1a6c0348c4c80db0314020806d10b21a6c074406d9e420102034c0c50d3603c2020c0e7025e01a46bd80411a8601b46ab802f005a09bc09a406d8e2e3a2a020c12f005e091c0348d7b01ce336c6b7812f005e066c6ab8717008200bc1df842710bd01a6097802f02fa01b40d980a7048e125c0ea806917da121c6ae41d598922ed462383c3161101a624682931da601a2053c12f005e091c097817d03660a4c036802f01ce066c0204069967a133c57c404186b2186c24b86bb068a01dc276804106c6092c115836d06de02bc268806909a6113c25a80a70c0611c20d9c17d00da2fe4097802f048e1272036c06d025d05f6097802f01ce33b403681b30ade0d8a09ac20b056600bc30d8497062a07a409a817d023106ce5e787170e6506061338d8c825f039c0628c4d1ad603c66c58cdd1202361a036c06d005d03be24d8be881cf0314073835f025e31346c58d7f09aa10746c340e7818a202c07340e99ad6362c6ac848717d1039e0178d7c818b009c023809700320314073829708ce034613c830b062e0a6c16981d701d2156a062c05501e22fcc023802700320cd41ea819f1b261edc3828a0a80ab011c01380d1008e009c00c87d70769011e03b804700a901fe0238dbb1aea0604673829300fe1c146db88991b5d01fe0138019064a011c00c80271b6e36ec0168d75018a01fc1498ce6808f006401380ef00ee08a419280ad17d60c943d88887084e104c2078c4f084200141578047168503be01380ef01ff01dc11440ef803203bc6cc8d6d10b2004c14980fe81e30064012870e81df00643eb802680ff02542518892804f01dc01380558032000c00f83d4804f01dc03f8019004e01542178d6e80ab01fc013801900aa13d4120801301e208d413c80ef0d9a2fac3d58d4681df0aa4359405580fe006434c854e804f009c6b780ef00a9043e3db801280ab36346d280550656004a02ac7b70031009e02a801901de009c0d9833504a604f427b827d00261c1c0008e8f021e037a0d9cd7b04e235b202ac0ef003206cc02a8e9a804f03bc00c8027034a35ec6b6825b0912126c5f340278366000c012801f004e2d3c00281fb189d06ce6bc86c71ad901fe03b807e82ef352404dc01703a901fe0778177013609740d98d8d17da366c01a8d4900fe0f346ce41b38032000c34c802900261b34229409b84ba006404d84050005026e0f6833503b200640018029003e004c383809b03fe11a414988b702f2215c13281b304e22faa0ffc1fd04aa01fc44b8179116e062c0ff887084cb351c22e8be284bb) (ReplayFast.packedGroup 6 0xdc102821f163501a6114800c80cf003404880ad001a0244033800d0d3601a406c8d6a80d303a41af8067022601a411380131d2611442598295010101a608980e906be019c11380131d2601a46f7832b1bd901a61af8013024239040348b7a82430d7c009832b0965044e03380e906be35cc6bd8e931e3e2cfc289801280cf003404880ad00ce044c113800907b2058a089c0e906be01fe11384570025019e006869b00ce03a41af807f0b7e08d411381128103123c04040678216019a089c0130c8e081a074c077029a048408985bf046a054c3e080e9001a044c2df8235021605346ad8457040e004c13e84a50e5d044e0068153029a1a6c0898671015a05c4700822700261e5c6564171815a095c006852102d33c8400940e9801a02440a9814d01d2042c2df823502421f046cc8efb1ab503a60a9814d001a1a6c0898671015a03a473482611c0103a628d81691c12381c26285eb0c060cdc36080e90ba905a600486ed1969058e64381b71861054e0a684371b290536006809111ad044e0238d7c80ff003434d806780fe0442006c067001901560208d92804f07f4008400d83860032011c1d51af900361a88077001a008c1cb8d6e8047003401380231ab9009e46b80270b7e08d478f8112804f00341d2805480473a4c0f9400d8046235c0068027024205342368d56829b07340a681531d26001c5bc415380b60734749804d098505360268258824335b474983ee804f008c01388d70cf63c7c009812101b3001c06c41219d26122c3668e3b1d762dea013c0271ad5008e01188d7001a04840e6804d00d601cc004811f823e31da090c02302223a4c14e411f993e016c652407383ae3562035c4e11af9008e09088d7001a05340e68023009b18441f640238b7e08d40e680230026013424582a107da18040968e1906ce0e0416c404d8046004c2df82351d263a8c0a940238e1a16fc0e6851d0046047c035807303ee0e54026847906d2047c00481cd00e60e543d48cb2829b048446b814d1e3e004c12b848b1d0a38541b383811d262da20a9c00716c5053646b82e90243009c2df8235001a073409083ed0c0218446b3812d88661672090c02711ae16fc11a822702273a8c009411180823612082c0411b3d03ee0208dba81e7001c11c40ef800e03560048b20817b0024668400d80ee0032053cdeb04ce37f2040c2e10b8d01860c08d6e80ab009c6bf400f804a1eba006c1c300aa00346288007080d0036006800f00aa14cc004804080ab0034007806111ae029c009805501020b3406d8cb3195e1a7465a405580120152053c82900c3003446b802e80ab003400780411ac636ec62b805511ae364c244882900260a54769810480ab003400780411b76358c1008d74801b0184053800d059a0f9402a40a780c200341668055059a00246538201191101566c58d5900aa35ac2df82351df50036030814d00c20034044c3e51ab1003603088d70112029c0e6800d0026002465380bd1931003600680a791ae018404480a701aa004c3628069052a03bc4408e93171503be7498b8e81ab20a406a40a781aa235c03080891c9a3c7c362824f042a11d413e82b5000e04840538b9081ab235c03080d501de32846528c891932180c14886f881df035446b80610112089c0098069095603667498b7081ab018404480b98012329a044cd8b00aa16fc11a8efb049e35aa030c06101720ec2030cf1f11ae018400980b901121a5c06a848d04ae00247428c8081ab38243668e1e817301841668f1f11ae004c04482a107d1022634b802680c301841d2838e80c33c7c46b80610112004c2d586c309c502260b8806191ae3c7c04480610172093c2df40d18012001c58f40bd914e24441de40b991ae3c7c04480b900260f7c05e8271099902f62458e851cf902e619b817f0d86131a030c0610b7e004c11a80b905420f7c05e40b99d4638bc3618e3080c302e400982a100c102f672180691d262dfa030c8a7073e018205cc337017204b47178e2b0d1638c205cc0b91cde12ac65940b98866217c749850081133c7c46b80270b7e08d412780131d4635e43618d7a80eb08ec2198114801b235c0064033852215c2006c1cd0a3a1c342df864d0046047c026806b0066003405e406d8526081c0f085d880d3061c01f40619c8238fc3618d0c80ab01b46c240518a3231fc0c78b0c809b03ec11780f28083150402a804100c21a6c028804d0e72007c091404d8a820154030869b008201440888cdd1ab203446a281ad002e35f40348be90172074c0ec83a70ef6016424d808901aa0364091807508f20dec39e884b009a1bec38140d18a820d44020405180a2018434d854100aa010404b809b8d32048a028c5410082018434d805500d22fa4028809701363562028c0610d36150402a806917d235646c58041012e0b346c4805102fa35f204dc9031a89026634d815280d3018434d854100aa010404b81ec80c302640348d49013602640b48d8d01a21c1c030849b17d90186172806081a30264628854101dd01a60308541008201a41548393048a01dc10980d1046501a604c8541008201840e18bed18a236940348d8d074e024c4358ce080d302642a0804100d2018408982b1034a06841ca87e91b4502662a0804100c2058c12081b3002603c40f48099091612c45da41e980c2)) (q (ReplayFast.packedGroup 6 0x3362040c45700d333946768b230e2e13f2032c0110056019403480c5015e01140f282a3002619a42294069818a02bc0e581f9038a076c0a7817b05ae179423c8a0b08a501960158011018a17242a080cf00ca0bdc0408069022628546ca8d8f0212365a034c0cf00ca0204015801101b2004401580c505ee01a46cb80f9169d03661d681f4810300ac0408d5c80cb202c008802b018a0bdc24b80cf0b92150403280050282115c61640cf802200ac062804d03f2071424883ed046a180406783a101b2080c1b283810e55036601580111b3a04b403440cf81b2313a04ecb511b3203e46da40818056363400880c51b3a0bdc04e4069802200ac06282f71b650146008802b018a037c2488069002500ae028802b06d50146028835f019e020433480130056002415080cd1771033e028802b00120044040835f17820484150848b17723a140fc8bc6810300ac18f40518056002418f8497177d00ae028802b001200440408497030a322a028c011001200ac028808106be044c6464081805614c2028c02b0012001c5878497191500ae028802b030a0042028c02b00a2002404082510cd207e40e78012810300ac028800904a219a4009808118f21624657408187ee183c34c402b810200ac02880070022047c09383a1019e049c5d2820106d22d9424780e8824f2e4c73181f9040237f208fc02b00a2004408f811307421f1c077411f810200ac0288009000e004408f81f9196a080463c411f973a047c5cd82c504e62d8a08fc2010d862d8c074c0df002502060158051002200240038081162a32a4067c3a106d201dc34c87cd01d2004c22d84248103020406781138742034603b87cd03dd033e0408009019a047a040c251074203441b4870f09160a92015c01100a200ac067808105ee044c0048c7908ae048640480128057033c040805100220024015811f074208dc1b2842706f63ba41a581490665047e63c8cad0e9a32ba015c0090056044e1d0836500ee0dec77487cd0696004c19982a1114e10547058e0f07ce3842067c08100a2004406782f701a30024003825105ce2c642a38b1a819f001c040805107820944173805b01a10206066885900a200440098009000e09443138b1480a3020402886ab0012001c24b8b07163a1314077405189421aac19283c70012001c58382e700a21422040c4970022020419c82e704e603ba040c0110206033c003804505820f047a482f7022606240d380811665044e5b38b690756150c78240cf802206f40818007002201dc2e482c1019e1504032c0650226115c59b411388ae2cb45978953166a042646783610f5210cc2d9841b082e0d341d488dc80cb13745b28b6d164e2d9c5b58ecf119e10cc1b085b300c9033e0678109175e1d345d54109821204ec219828f1659033e5b280cf16d9042609d8887051e2cca081c339002100ae0158ca881f30e84093402b805632ca074ce751c1e148469740df80520ae2061c09503c902f622484d1100d02be022810880ff0e84435402b848632ba008c011005601fc0578d6b1b16356414887211ab102be008807f189a044400280e9057101fe0388011005e01ce02083cb07a9004600881030022064c008807f005601cc0578669053902be057801300120a8463b40af89c202e4004829d003e19a415c801308be3282039c0af04e600441f280af002201fc00480731936326400f82b9032a3282057c02b002202e203fc49700e7004414e404d8a2e045a008c011009a00ac0398c17181a1a6c0258c0e80e7125c08f404d809a01c624b802e809b0044026802f0d360f2c0388b7501f238da038c6bb06b201dc2138003121a0db2026c011005e01dc08b871c8023013410080710056004424b8007160901c6008804d005601c410083cb017901c600481a7092e1462033c293091a217c103815d01bd0136008861b0d3600ac35d835900ee0d1408b80031e921a4c1b7836d033611bc38483d909b2062c05780708057019c015804d1ad5019e0268103005701fc0268067005635f40b5807305ee01fc026811080ff01dc033802b00fe0a843e68012805701dc015407f809a0a72015c067009a01fc1608b41000600ac66e828f09fa360a03fc04d0582019c1af8003005601fc003871480ff116c061404d80ce05ac026406780ee01fc0898de70d32019a089c1130099047e0038afa8227045c017407f80ee01fa04dc04107b501fe03f809b009a3562074c01f1681026e04d8247002103660208d951b260e6433c407f80fe036400883e481b301fc24b82e680ff045c00881d0809b00bc1e5812e804b011401280479d2614c42a7402580ee00dc012804d008e01fc0e184408103116c5d6407f804a003402b807e809b0734026402580ee03a406c88d71d263c7c0018013004a0a4c22b8eb3010103a606c8e9301dd036601b8697018901a611a87d0806f01dc056803680cf0c4c6b54037806e3a4c0338b5f000e355a033ce93006e019c0748259000e2dfc02d83c0806f00dc074835f001a1a6c03485bf046a089c009830100123a8c63b4069806e003403380e906be3a4c790801300d20a8434d8b61000a047a034c69b022100de07480370b7e08d4749822700d20d7c0098ea304060884040c00716d501a61af801308ae0bba01bc0e9001a3a4c790806906be004c00c8133051e) (ReplayFast.packedGroup 6 0x31404180d68047000c5fc800b17d22fd45da806d17d602a41dd400b80062f940088be30016005c24c8bf500822ed45f980ed08f2122c5e7802f0022000c5f1801709320aac2a280d68017000c5fc833500822ed41f18beb091212c2001c0030046002c6ae8c51000a03345a2400b8046000c0058d7f020a0f2c6c680111a9204ac0018023001635fc08283cb002235240d5806118a21c4c04980128007002c00880030082353c6a283cb011d000e00580550222000c034800b00aa048c02680a51b12027466e81dd055a052a04ec0171afa122c04dced1037101a6005805500d235ac6ac812301920c6c4048cdc81070e6c36a4069801601541e98d5880ab000c02a808300d101560018011002e015404bc02f002e09041784083819a000c008805580aa005c017405580ee240c07180968007000c05b80030016046c6c54027808236da001c02700aa000c6cc8d5b1ada06ac0ba827d052a08fc00982351e21000e02a8083092e0f2c0018dbb1ad236d42bc8b5080070d6403b8f4900060db420a865702cd020e01380c280ab03341238452804f009c02a80cf01f6002c275809a80ab009c1238054804f002c04180271af9020e00583cb1b16002c6c38d8300160554626405988f2122c223854480170164011801102ee031402c83350022002c0418d4300020eb41908d52810700440058d5100b2020c6a989f5018a17242a081091a95020e00580111aa2078c623400b8106004400580eb013a0eb46bc8d6702da240a04ec01100b2005c00580bd01d5002e00583a1013a016400b80d0801702740418059002e365400b8d5b035600c400586a91b2d002e00b8d5b142a286406283350372109c6c786d502ea050c13f828702b2056c005409d80b2020c05783a101b202741d083ad06ca359c01e8ec081b3005c05ec0c5066a07c2057c0171ab62d0c00b829881070334041409d8f522d3a041c059002e01a41d088a700df01dc0414069802e114a02cc06f00d2008c00880591a9236942758d5c80b301bc0348023002202bc02c8d5508ba351a02cc09d017a35a46cc81ab1d820e841b4883700b2060c383837b0721027604e80bd89d611746ad40af802202bc09480a9167502be054806900de0504275846880df091c034806f01be02bc6cc8d9102aa313a057c06f07421f1c6da8365070203345a8406f8022008c034806f0b1a288450e8d8d07420d9411b8369096e135c77483dd08b2097a037c0af00de351c6cb85271b1d01be1d083ad00dd02be42c80bc812f35444818d6480d301a419a8011015e025c06c8d7b08ba35b206cc0d91a8e0f4c6ad40d987421f1c4538d551ad213ec48140af80d2008c00880af1a9101a619a80230022036404b833500020e843e3836900d235ea06fcdbf08ba365206cc3351ade36943db800100fe338205ecd8d0e0e282a057cd6f07a6357204bc35f000101be3e38dc080d31edc38340238d3600440348d4500de025c6ac80231b121a6c0088d45002e037c08840238d36005c01140a59ad608f4064820280df01a434d8d8b0022351404b8d59035601bc3f58d6a80df1a6c034801100de351204bc0690d36033409140818b660e8c052858480d3004405780bd00d2005c30a83251a82311c10d8cd680d302f406280af0022020402286ab012e00b401081fd028201a4284828f0a3226cc10d4097812e0b2c28a83870899025e2108331089902060408011017a025c6a08d551aa215fc6234097810202f404b8d6709d6370204bc0af017a1aac35484c91d6d020605e8011015e025c6a98d4d1aaa354462382bb0bd619e475883570526020419f4097817a02bc06c86ab012d0366057835d0179025e04b8cea8187004400040af815e0614229801f0f65025e6e080971b7902f60088185017902be062869b002202bc06180d901bf112c0dc40d9830a351c067cd5b09d63662061c18508fd02be062869b002202bc06181b9084e08dc00040c380221a6c00083a105e6030a057c69b015e036400080cf08d6096206cc0d9019e356a06cc0af01b211ac6b640d9874211ac061cd7b10d6030c00940cf85e6355a05ec69b000102be6a382f31a85025e1f581b68103049466b406f812e06ac3f589031ad501b624480ec80cb0314088405d8412107c2d4404d803e0132008c3510021013603b805c80230044015804d17ce01b403281851ad901b6015804d17ce35bc00880651ada0e8403687c71af501b6008802b009a2f9c0328d6d1ade03141d682f71af10196026802b02190136015804d00de2f94036802b009a01bc0328be480df0044015804d018a145c34c83b280cb00ac026806517d6004406282f701ad0196026802b02062f9400880c500ca02bc0364065805601340818be500ca01b61008bf880cb00ac0268bed0022031417b806e80a3184405e8410809b00ac032804d00a201b40088185099606146cc4051802200ac062804d00ca07e4028846880db00ac032804d00da004406780811012080404e40cf80560194026806d0022004c22b80819ab635a422e8d5c80db00ac032804d0022031406f83050026059406280df0e0e03140e281f9078a072c1f6806d0bfa141c2798f070cb501b6036809c809b0194008802b018a033c24b804d0d5602040a040cf802200ac0628065009a125c40580811ad235746b08d65057e))) (q (q (ReplayFast.packedGroup 6 0xbe05a802e814f002c4454081803e1a6c6a24035802e00d404040a5830a0702051c00918c20074644405980b2023a04ec05d1b91026e0c282dc81330b6c6a8409784de000a048c2d5031212fa042c291194d01e601e80790005000622d800080f301a403c84c506d501e604b84a680d301a40018079063d01a600882dd000607f402e8740807b00f4001406184fa1ac474e8217046a0e8c2e6819c8093024425080690dae14bc24980490842021403040978022000c107808f80f6000a040cdd700f63632036c0811b85015603d80f1000500ae0158064809f042c008400596b60014635404d80163502022c0451ad201346ae8c4900da3592026c0451ad2000c1af8c491aca088c0db8168808b013402a807b011e35740628a0109ba1504001804f0b920d7c04c8d670c220c440228097046a3b7c2d48427067e08ec2008395002611e42b180bb0a8a11240df827b056d025e10380970405026611e8ecf08663adc24f8eb9028e1204059859c811f01ec02680551402137406285410006013c0478d67047a3adc1018145012f06d40a3408f809a01ec19a80590005015603d80c5000602fc0e48055011e01ec0628003020209f475b800302c20452047c35f00f6031400181c91186004c05f803509163b3c25c808e809b013403d809585ca000a026c07b000617240fe835f010201340208d630d0e109c62486d51ac9023e03d80c500aa0452046c2e3003d021e6c0807b1cb102066ac807b1bf501f6139805c805f01046a7402b80fa00bc12d802a805f102c0408247005d02060408247065902063488081060e03fc1cf835f010e004c15688c30342154430081af0bcd021e36682e281031a44183808101070024639408184e20e7c0408ddd1bb6378419d82210bd6181c1a586c90a7102061af832b00260254114407d80fa00bc00684e700fa0034183869101021b1c1964081865a0b8c0488009015a07945db407d801a125c03ac009059d01ce03b811700ee01ec01c816f04920854108827d04ea16a43008009195a32d42fb8cb080e30b94014405d80e60004038853100b901ce000805d00e601ec0b5807480e7000402e807300fa01dc481831e80fb09bc4148359079201ec003801301b62e5c16f8b9c80e7000402e807b02d601cc03ac65f027e1aec03b80f7016204e4321808704d501ce34d823080bb000402e849700e50176000807500ba010405b8d9280eb000434d810500bb00041c48002800301d4000805c80eb008c000836b0005008e01180010006047403b800305820c7a010c38d00420d6a01ec0091791008e03b8001004600f202ec11d000500f648181968047000401e800300460474001804780f6129a011c003023a010c5e08bbf12e225d4011800280870024001403d9206000c0048bc5007609f474e82351d7e2f0a000c07700020fa401e40238086122400383ff0e96002425e842900460cf201ec081000300f402380011d26235c03d82311e3e0174362808d000e03b45c6405d80f600240038b1f16421b0c58340019d26235c023803d1e3e004c09f85dd0002122c03a80e6808f235c01e8e931e3e011c009807b046200e400380090126122c58e82950105011e0b5806500fa094c09e82c700b900f603b803d008d02066258e9301a500f646b808f027e3c7c749803d00f6000403d8e93022a016c2d1403d82d614dc11a803d000e00241bc403d82d614dc11a80130072024c14a848f028a19941b4817307ae00f40ef8080811f09bc047805980f60194028c07700a20a142018058811f12e40638f21011e05ac0cd818b03322cfc11284af08c61ff2047c0071af635b40478d72812703bc2344023891215a402187c707ae0e743a5868508661a340118384811f0e042e7836681072c8444c8b18810306442eb4069894204d2031cc7707963202030c80709de125202cc43b05120ee41f8837d0665015628880f50b3d013634d80a68073094422940378d36067a016c0f307a900a61738140804b0a74091401f8016352200ec0250021003601b80108017003400840038022000c5f1801d00162fb45fa869b17d203145da801f17ce19e411e815117ed007e0018bf100222f8c00e80170932002c5f680290e720aa41a4801f0bca2be423c8eba8053000c0058bed003a1a6c5f480c517ca00445f1801709322fc402d8bf7008a014425284790372018c21d828907e20c6475d8af8803b000c0148be5003a2fac5fc802d0006002c5f68bf500222f8c5f885eb00722f9c5da8223014601342c5401d80062fe40148be500062fd40088be300162fb45f885eb003a2f9c5da82230cf2162c11e804d882a0d3c5fb401d8006002c5f6869b17d203143db8bcf091e226475d827d15f21ac400e8e9c8053000c5fc800317ea00a4001800b17da00445da80990afe2f9a014c00317ea00a45f3829104c500a60018bf517e217ac5da802917ee02045f740298006002c5f6835f018d008e2f5889906ce0da42e9828b06fe0e74312400b8022000c5f1804d17d2008c00b8499001601545fb843304762f3c120802908e50156001801117c601345f48023002e1264062800b00b2026a026c01100062f8c01180170932025c005402380062fc4005800317ea2ed45fc80ed091a2f3c0aa87b717cd002e0018bb517ea2f940088be30046005c24c800b17d2) (ReplayFast.packedGroup 6 0x7c04c800301da089c1378cd709160702005c00b012a002c007807b0012001c01680090016001c006801505263acc063400d8022002c00680cd0a61005600a824700150056037800a80230254005400d801600ac005800f001a015405a86bb06b2033440e83450022005408c808b07ea0c3c02f843e802b03340af80e5002a032c0588233013d00461b1881d019a02d4007813f037605e434080a903450036005800d0006004402182470002005c007802b00aa32a465a87b7066e1b0c0398cb280230d7c005800f001a005c02a8043021e000400883a100fe229c66040118016000c066831e801700041d8800100160134001801b1aca358c62480ed08f2014c6ad80450021006e020800b805200041d880090002006c00b800b003200c403d8c87003a030c5dc401d88ba125c63c401b8002002c00c807b066a12e40048c8718fa2ee40ab888f00c6012c63c4019801231ac00d801d0382006405b8016803b125c13782dd0032005c1e5801d0312069c2854019803a0cd400c818900ea12e416e817304fa04f424b81c107420484000801d031200fc041805b114e378a00ec00f0ddd00660048c610032070403a800905420e34617855318d61bb4041401b80020b8a00cc07501460d7c1508120802f0094000808d003237cc00b800b00da122463b80ed1bf1006600d80d300fa006c069807b0171005e00d806b002e02340444017802e017400e8d81023a01dc00c401d802e007403e8096803b04fc6c5800701b615ec25c8c2280370004053401980322e440198b108033061c0b980090109004602e800d897201c2002c00b0003003400d8011005e00240148001004200340178c78800300140c28000800b00bc002800d00f22f444048028801b0034011801b000a006400e804680031a6c017800107ca006a000c00d00361a6c0278009092e20240098001019d008e002800d011e006c017802300d2304c6158c0b050204ea011c01b005e15cc00ec00d023a006a006c01b000a0034008802f000e007401b802716a6026c0114037803600240068c6a804f006c00e8007001a001416e8011004e02ec01d8295030a070435580211649009e00e800d000a026c02481c0803b006c004800d0039008e01081c0803b1a6c631401b8006001601784b9000a00a200cc6ed00b9001600e8005003601ec02e801909721bb406a401d800e006e002805d003212e400d829109fa2d347588b088037001402e84b900362d4439580591d722d3a00dc019031a001402e84b90126005c1138460803312e42d184b908f5001625c800d000a00bc00686f1001a12e400d801d004602ec02d80191aa5008e0068b3b0e3e026200ec4b9001a006c59d818d013200440e0805707a204c200dc4b9001a01d200cc0510021003637987230019004600c801b015a1a6c008801d060e008a00ec69b0022037c012401b8d36004407140198022039c34d80110036396c72980191baa06b44848d8280371a6c00884f90d36004400c809d003600740328027013201ec72f40278d3614840c48221000e069c05f80e1044e03a200ec09d0d36020200dcdd3010e1bb46c040198de60032008c019002212e4062826f04a203fc01340198036009c00e803701b2006c0628219003600640e080c500120074013801b006e031463481e70191006600e80270032006c01b80c5005e0d7c02b803d0122002401f806118d6159c08340619b9a0304679403d804e006c00e84b9006f031416e803d036200bc0d381a90122373c01b80a4807b121c09d888701760a3c213842d0a0a004a00dc027003a04dc0624019805e006404c801d00ba006c01e80af01a1009e00e8061017a0264013807d01a102f60178019003a018405e8189001231b4662886900b902f606280091991018606280df01e500760178019005e03ac06b80f1071600740e380df04d2004403080bd0c3a1b44161802f04ad018601780f51c32386c2d980610b2e110c44040f5805e159c13780f516de2d8c1938b6c81eb159c0f3818f020e3822078c011005e387470b80df16d6079c1378e0481af00bc1c580f101ae00bc0ab888f0e8103c601784b905cd03ae062802f03d503a600882dc81cf1a6c071c02f0111037e25c801081b72d5403e8b90819312e45854081819203f2011c1fd005e1a6c1fb8d590046020206cc02f0032006c0fe801d000e12e41e7401b9e42031401783630036001c03d81fd05da3acc5d8807d16d5019634d806481af00bc37740d38972000a068c07b09e1015e0e0805701750276017869b013a379a063c0cd163900be063802f030a0b9401e80950012034c007802f06be216400980d1012a031c03d82e5192e01fc5dd40d3805e031c0c282e500d1034604a8009012a003c03d80d1098a001c01640d1805e0d7c03740cf8d36328a063c69b011b0334012404f8d360092017c247019a00e2016c0cd164100ae066800f005a0104172800700120c7c1978b16801f00bc008800f00161a6c027802a805f00bc063808c805f216401782470382004c2458a0b05ca0b72017c02f019a01d2017c88b005e000a063c69b1116091c0e082e5013501de03b88fa80cf01dc03340c380ee0bfa05fc0770a5102f603b824c8177020c6aa40b3811e2f32057c4eb00b900d609f803480b31a6c02c40ad83fa0172054c0770811)) (q (ReplayFast.packedGroup 2 0x34003821f001e0a44590400f800a002c09d8000800f001c000400d800601ec0004005800601740054003800a0064000c0010016003402e80030972089c1378013051e00e40078035091602ac076822c801f000400184b90026024c383800b0002003402e828f00ce03740db80a118a100360008005188e) (ReplayFast.packedGroup 1 0x1c00280030016000409d80090522047400184b90165001e002800b000e03f4000800d01dd001e00080050016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29206 : (runProg 6 (evenMask 217) (s29206,get4 s29206 0) p29206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 54] [15] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h53 h57 h68 h74 h75 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u114 (R u113 (R u98 Z2551 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2554 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2556 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2558 98) 113) 114)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u135 := (R Z3384 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s29206 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z5439,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),(R Z6355 u82 82),(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7101 u116 116),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3211,(R Z7662 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z380 68),Z5649,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1472,Z6488,Z1472,Z1472⟩,⟨Z2306,(R Z7234 u74 74),Z2306,Z2306⟩,Z3593⟩,⟨⟨Z695,Z5823,Z695,Z695⟩,⟨(R u32 Z1628 32),Z6897,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2471 48),(R Z7429 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4904⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z6120,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1934,Z6991,Z1934,Z1934⟩,⟨Z2962,(R (R Z7533 u82 82) u116 116),Z2962,Z2962⟩,Z5240⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5475,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1316,(R Z6375 u82 82),Z1316,Z1316⟩,⟨(R u98 Z2164 98),Z7143,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3262,(R Z7699 u116 116),Z3262,Z3262⟩⟩,⟨⟨(R u2 Z476 2),Z5699,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨Z1503,(R Z6580 u116 116),Z1503,Z1503⟩,⟨Z2338,(R Z7261 u74 74),Z2338,Z2338⟩,Z3677⟩,⟨⟨(R u75 Z767 75),Z5852,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1654 96),(R Z6916 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2645,Z7459,Z2645,Z2645⟩,Z5062⟩,⟨⟨Z1148,(R Z6184 u74 74),Z1148,Z1148⟩,⟨Z1990,(R Z7017 u118 118),Z1990,Z1990⟩,⟨Z3032,(R (R Z7549 u82 82) u122 122),Z3032,Z3032⟩,Z5305⟩⟩,⟨⟨⟨Z277,Z5506,Z277,Z277⟩,⟨(R Z1381 u11 11),(R Z6396 u82 82),(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u75 Z2225 75),(R (R Z7199 u74 74) u122 122),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3339,Z7729,Z3339,Z3339⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z5741,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1532 32),(R Z6632 u116 116),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),(R Z7277 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3831⟩,⟨⟨Z941,Z5871,Z941,Z941⟩,⟨Z1796,(R Z6950 u82 82),Z1796,Z1796⟩,⟨Z2787,(R Z7489 u82 82),Z2787,Z2787⟩,Z5116⟩,⟨⟨Z1185,(R (R Z6221 u74 74) u122 122),Z1185,Z1185⟩,⟨Z2017,(R Z7046 u74 74),Z2017,Z2017⟩,⟨Z3078,(R Z7566 u82 82),Z3078,Z3078⟩,Z5369⟩⟩,⟨⟨⟨Z330,Z5574,Z330,Z330⟩,⟨(R u32 Z1426 32),Z6435,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R Z7216 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3462,(R Z7800 u122 122),Z3462,Z3462⟩⟩,⟨⟨Z645,Z5776,Z645,Z645⟩,⟨(R u32 Z1576 32),(R Z6686 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2408 48),(R Z7404 u82 82),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3883⟩,⟨⟨(R Z1014 u4 4),Z6072,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1873,Z6973,Z1873,Z1873⟩,⟨(R Z2838 u115 115),(R (R Z7507 u82 82) u118 118),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5167⟩,⟨⟨(R u32 Z1216 32),Z6316,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),Z7080,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7615 u122 122),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5410⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z5453,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z1281,(R Z6359 u82 82),Z1281,Z1281⟩,⟨Z2122,(R Z7112 u116 116),Z2122,Z2122⟩,⟨Z3232,Z7666,Z3232,Z3232⟩⟩,⟨⟨(R u68 Z392 68),Z5658,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1480,Z6504,Z1480,Z1480⟩,⟨Z2312,(R Z7239 u74 74),Z2312,Z2312⟩,Z3616⟩,⟨⟨(R Z720 u74 74),Z5827,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1642 32),(R (R Z6903 u74 74) u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),(R Z7438 u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4932⟩,⟨⟨Z1102,Z6136,Z1102,Z1102⟩,⟨Z1954,(R Z7004 u118 118),Z1954,Z1954⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7537 u82 82),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,Z5263⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5480,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1354 u74 74) u82 82),(R (R Z6380 u82 82) u116 116),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2191,(R (R Z7160 u116 116) u122 122),Z2191,Z2191⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7706 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u75 Z541 75),Z5706,(R u75 Z541 75),(R u75 Z541 75)⟩,⟨Z1510,(R Z6590 u122 122),Z1510,Z1510⟩,⟨Z2342,(R Z7265 u74 74),Z2342,Z2342⟩,Z3716⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5857,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1658 96),Z6935,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7468 u116 116),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5069⟩,⟨⟨Z1159,(R Z6190 u74 74),Z1159,Z1159⟩,⟨Z1995,(R Z7025 u116 116),Z1995,Z1995⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R (R Z7554 u82 82) u116 116) u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5323⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5529,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1390,Z6404,Z1390,Z1390⟩,⟨(R u75 Z2230 75),(R (R Z7203 u74 74) u82 82),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3395,(R Z7771 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z591 u4 4),Z5745,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1547 96),Z6648,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R (R Z7283 u74 74) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3861⟩,⟨⟨Z967,(R Z5934 u118 118),Z967,Z967⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6954 u82 82) u118 118),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2807,(R Z7494 u82 82),Z2807,Z2807⟩,Z5127⟩,⟨⟨Z1190,(R Z6228 u74 74),Z1190,Z1190⟩,⟨Z2022,(R (R Z7050 u74 74) u122 122),Z2022,Z2022⟩,⟨Z3105,Z7579,Z3105,Z3105⟩,Z5374⟩⟩,⟨⟨⟨Z346,Z5585,Z346,Z346⟩,⟨(R u96 Z1440 96),Z6444,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),(R (R Z7221 u74 74) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3515,(R Z7811 u118 118),Z3515,Z3515⟩⟩,⟨⟨Z654,Z5787,Z654,Z654⟩,⟨(R u32 Z1580 32),Z6698,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R (R Z7408 u82 82) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4753⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6090 u122 122),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6978,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2843,(R Z7511 u82 82),Z2843,Z2843⟩,Z5185⟩,⟨⟨(R u96 Z1229 96),(R Z6332 u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2064 112),(R Z7086 u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3158,Z7635,Z3158,Z3158⟩,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5460,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R (R Z1304 u81 81) u121 121),(R Z6367 u82 82),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z7122 u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3248,Z7671,Z3248,Z3248⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z5671,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨Z1484,Z6520,Z1484,Z1484⟩,⟨Z2318,(R (R Z7243 u74 74) u118 118),Z2318,Z2318⟩,Z3620⟩,⟨⟨Z738,Z5831,Z738,Z738⟩,⟨(R u96 Z1646 96),(R Z6908 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2479 112),Z7442,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5028⟩,⟨⟨Z1121,Z6156,Z1121,Z1121⟩,⟨(R u98 Z1968 98),Z7008,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3006,(R (R Z7541 u82 82) u118 118),Z3006,Z3006⟩,Z5267⟩⟩,⟨⟨⟨Z247,Z5495,Z247,Z247⟩,⟨(R (R (R Z1358 u74 74) u82 82) u122 122),(R Z6386 u82 82),(R (R (R Z1358 u74 74) u82 82) u122 122),(R (R (R Z1358 u74 74) u82 82) u122 122)⟩,⟨Z2201,(R Z7190 u74 74),Z2201,Z2201⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7711,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u75 Z548 75),Z5720,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1514,(R Z6608 u116 116),Z1514,Z1514⟩,⟨Z2346,(R (R Z7269 u74 74) u122 122),Z2346,Z2346⟩,Z3759⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5862,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u114 (R u98 Z1755 98) 114),(R Z6941 u118 118),(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2748,Z7472,Z2748,Z2748⟩,Z5088⟩,⟨⟨Z1164,(R Z6202 u74 74),Z1164,Z1164⟩,⟨Z2006,(R Z7035 u122 122),Z2006,Z2006⟩,⟨Z3052,(R (R (R Z7558 u82 82) u118 118) u122 122),Z3052,Z3052⟩,Z5337⟩⟩,⟨⟨⟨Z308,Z5541,Z308,Z308⟩,⟨Z1401,Z6420,Z1401,Z1401⟩,⟨(R u75 Z2234 75),(R (R Z7208 u74 74) u82 82),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3434,Z7781,Z3434,Z3434⟩⟩,⟨⟨Z618,Z5749,Z618,Z618⟩,⟨(R u96 Z1557 96),(R (R Z6664 u116 116) u122 122),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),(R Z7289 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3873⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6036 u74 74),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1840 u4 4) u34 34),(R Z6958 u82 82),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z7498 u82 82) u122 122),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z5143⟩,⟨⟨Z1196,(R Z6294 u82 82),Z1196,Z1196⟩,⟨Z2027,Z7070,Z2027,Z2027⟩,⟨Z3121,Z7584,Z3121,Z3121⟩,Z5389⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5627,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1450 96),Z6459,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z7225 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3563,(R Z7819 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z665,Z5810,Z665,Z665⟩,⟨(R u96 Z1601 96),(R Z6708 u122 122),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2434 112),Z7416,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4773⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6101 u74 74),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6983,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2865,(R (R Z7516 u82 82) u116 116),Z2865,Z2865⟩,Z5203⟩,⟨⟨(R u96 Z1238 96),Z6344,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2073 112),(R (R Z7090 u82 82) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3180,Z7652,Z3180,Z3180⟩,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z5467,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨Z1309,(R Z6371 u82 82),Z1309,Z1309⟩,⟨Z2140,Z7138,Z2140,Z2140⟩,⟨Z3255,(R Z7680 u118 118),Z3255,Z3255⟩⟩,⟨⟨(R u2 Z470 2),Z5683,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨Z1489,Z6570,Z1489,Z1489⟩,⟨Z2332,(R Z7257 u74 74),Z2332,Z2332⟩,Z3658⟩,⟨⟨(R Z746 u11 11),Z5836,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1650 96),(R (R Z6912 u74 74) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2483 112),(R Z7455 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5058⟩,⟨⟨(R (R Z1144 u82 82) u118 118),(R Z6174 u74 74),(R (R Z1144 u82 82) u118 118),(R (R Z1144 u82 82) u118 118)⟩,⟨Z1980,(R Z7013 u122 122),Z1980,Z1980⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7545 u82 82),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5291⟩⟩,⟨⟨⟨Z262,Z5502,Z262,Z262⟩,⟨Z1369,(R (R Z6390 u82 82) u122 122),Z1369,Z1369⟩,⟨Z2217,(R Z7195 u74 74),Z2217,Z2217⟩,⟨Z3333,(R (R Z7720 u116 116) u122 122),Z3333,Z3333⟩⟩,⟨⟨(R u75 Z557 75),Z5730,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1518,(R Z6620 u122 122),Z1518,Z1518⟩,⟨(R u48 Z2351 48),(R (R Z7273 u74 74) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3763⟩,⟨⟨(R u2 Z897 2),Z5867,(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),Z6945,(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7478 u116 116),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z5101⟩,⟨⟨Z1175,(R (R Z6215 u74 74) u118 118),Z1175,Z1175⟩,⟨Z2013,(R Z7041 u74 74),Z2013,Z2013⟩,⟨Z3061,(R Z7562 u82 82),Z3061,Z3061⟩,Z5360⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5562,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1419 32),(R Z6428 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R (R (R Z7212 u74 74) u82 82) u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3451,(R Z7786 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z634,Z5764,Z634,Z634⟩,⟨(R u96 Z1561 96),(R Z6676 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2403 48),(R Z7399 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3879⟩,⟨⟨Z996,(R Z6048 u82 82),Z996,Z996⟩,⟨(R u98 (R u68 Z1848 68) 98),(R Z6965 u116 116),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨Z2833,(R Z7503 u82 82),Z2833,Z2833⟩,Z5147⟩,⟨⟨Z1200,Z6304,Z1200,Z1200⟩,⟨(R u48 Z2038 48),(R Z7076 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7609 u122 122),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5399⟩⟩,⟨⟨⟨Z357,Z5636,Z357,Z357⟩,⟨(R u96 Z1457 96),(R Z6472 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z7230 u74 74),Z2295,Z2295⟩,⟨Z3578,(R Z7831 u122 122),Z3578,Z3578⟩⟩,⟨⟨Z669,Z5814,Z669,Z669⟩,⟨(R u96 Z1605 96),(R Z6887 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),Z7423,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4854⟩,⟨⟨Z1082,(R Z6113 u82 82),Z1082,Z1082⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6987 u118 118),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2890 u118 118),(R Z7520 u82 82),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5217⟩,⟨⟨(R u96 Z1245 96),(R Z6351 u82 82),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2084,(R Z7094 u82 82),Z2084,Z2084⟩,⟨(R (R Z3205 u118 118) u122 122),(R Z7657 u122 122),(R (R Z3205 u118 118) u122 122),(R (R Z3205 u118 118) u122 122)⟩,Z5428⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z5440,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R Z6356 u82 82),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2110,Z7103,Z2110,Z2110⟩,⟨Z3222,Z7663,Z3222,Z3222⟩⟩,⟨⟨Z383,Z5650,Z383,Z383⟩,⟨Z1474,Z6490,Z1474,Z1474⟩,⟨Z2308,(R (R Z7235 u74 74) u122 122),Z2308,Z2308⟩,Z3596⟩,⟨⟨Z697,Z5824,Z697,Z697⟩,⟨(R u32 Z1629 32),Z6899,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2472 112),(R Z7431 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4910⟩,⟨⟨Z1095,Z6124,Z1095,Z1095⟩,⟨Z1940,Z7001,Z1940,Z1940⟩,⟨Z2965,(R (R Z7534 u82 82) u118 118),Z2965,Z2965⟩,Z5242⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5477,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1317,(R Z6376 u82 82),Z1317,Z1317⟩,⟨(R u98 Z2167 98),Z7144,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3264,Z7701,Z3264,Z3264⟩⟩,⟨⟨Z478,Z5700,Z478,Z478⟩,⟨Z1505,(R Z6584 u118 118),Z1505,Z1505⟩,⟨Z2339,(R (R Z7262 u74 74) u122 122),Z2339,Z2339⟩,Z3680⟩,⟨⟨Z774,Z5854,Z774,Z774⟩,⟨(R u96 Z1655 96),(R Z6932 u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2646,Z7460,Z2646,Z2646⟩,Z5065⟩,⟨⟨Z1149,(R Z6185 u74 74),Z1149,Z1149⟩,⟨Z1991,Z7018,Z1991,Z1991⟩,⟨Z3035,(R Z7550 u82 82),Z3035,Z3035⟩,Z5306⟩⟩,⟨⟨⟨Z283,Z5508,Z283,Z283⟩,⟨(R Z1385 u11 11),(R Z6398 u82 82),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2226,(R Z7200 u74 74),Z2226,Z2226⟩,⟨Z3341,Z7732,Z3341,Z3341⟩⟩,⟨⟨(R u75 (R Z564 u67 67) 75),Z5742,(R u75 (R Z564 u67 67) 75),(R u75 (R Z564 u67 67) 75)⟩,⟨(R u32 Z1534 32),(R Z6636 u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z7278 u74 74) u116 116) u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3832⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5872,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6951 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2795,(R Z7490 u82 82),Z2795,Z2795⟩,Z5120⟩,⟨⟨Z1186,(R (R Z6222 u74 74) u122 122),Z1186,Z1186⟩,⟨Z2018,(R (R Z7047 u74 74) u116 116),Z2018,Z2018⟩,⟨(R (R Z3099 u116 116) u122 122),Z7569,(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,Z5370⟩⟩,⟨⟨⟨Z336,Z5576,Z336,Z336⟩,⟨(R u32 Z1430 32),Z6436,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),(R Z7218 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3465,Z7802,Z3465,Z3465⟩⟩,⟨⟨Z650,Z5784,Z650,Z650⟩,⟨(R u32 Z1577 32),(R Z6688 u118 118),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R (R Z7405 u82 82) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3885⟩,⟨⟨(R Z1015 u4 4),(R Z6080 u116 116),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z6974,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7508 u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5173⟩,⟨⟨(R u32 Z1218 32),Z6320,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),(R Z7082 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3155 u117 117),Z7616,(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5411⟩⟩⟩,⟨⟨⟨⟨(R (R (R u2 Z61 2) u4 4) u34 34),Z5455,(R (R (R u2 Z61 2) u4 4) u34 34),(R (R (R u2 Z61 2) u4 4) u34 34)⟩,⟨Z1292,(R Z6360 u82 82),Z1292,Z1292⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7113 u118 118),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3234,(R Z7667 u116 116),Z3234,Z3234⟩⟩,⟨⟨Z403,Z5661,Z403,Z403⟩,⟨Z1481,Z6508,Z1481,Z1481⟩,⟨Z2313,(R Z7240 u74 74),Z2313,Z2313⟩,Z3617⟩,⟨⟨Z721,Z5828,Z721,Z721⟩,⟨(R u96 Z1643 96),(R Z6904 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R Z7439 u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4984⟩,⟨⟨Z1104,Z6140,Z1104,Z1104⟩,⟨(R u98 Z1955 98),Z7005,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7538 u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,Z5264⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5484,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1355 u82 82) u122 122),(R (R Z6382 u82 82) u118 118),(R (R Z1355 u82 82) u122 122),(R (R Z1355 u82 82) u122 122)⟩,⟨Z2192,(R Z7166 u118 118),Z2192,Z2192⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7708,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u75 Z542 75),Z5707,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨Z1511,Z6596,Z1511,Z1511⟩,⟨Z2343,(R (R Z7266 u74 74) u116 116),Z2343,Z2343⟩,Z3719⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5859,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u98 Z1749 98),Z6937,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7469 u118 118),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5070⟩,⟨⟨Z1160,(R Z6192 u74 74),Z1160,Z1160⟩,⟨Z1996,(R Z7029 u118 118),Z1996,Z1996⟩,⟨(R Z3048 u121 121),(R (R Z7555 u82 82) u116 116),(R Z3048 u121 121),(R Z3048 u121 121)⟩,Z5324⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5534,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u75 Z1396 75),Z6405,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2231 75),(R (R Z7204 u74 74) u82 82),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3397,Z7772,Z3397,Z3397⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z5746,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨(R u96 Z1548 96),Z6652,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z7284 u74 74) u118 118) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3862⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5938,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1818,(R Z6955 u82 82),Z1818,Z1818⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R Z7495 u82 82) u116 116),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z5137⟩,⟨⟨Z1192,(R Z6230 u74 74),Z1192,Z1192⟩,⟨Z2024,(R Z7051 u74 74),Z2024,Z2024⟩,⟨Z3108,Z7581,Z3108,Z3108⟩,Z5376⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5597,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1444 96),Z6448,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R (R Z7222 u74 74) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3533,Z7814,Z3533,Z3533⟩⟩,⟨⟨Z660,Z5788,Z660,Z660⟩,⟨(R u32 Z1582 32),Z6700,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2431 112),(R Z7409 u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4757⟩,⟨⟨Z1042,(R Z6092 u122 122),Z1042,Z1042⟩,⟨Z1899,(R Z6979 u122 122),Z1899,Z1899⟩,⟨Z2852,(R Z7513 u82 82),Z2852,Z2852⟩,Z5186⟩,⟨⟨(R u96 Z1232 96),Z6336,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2065 112),(R Z7087 u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3163,Z7636,Z3163,Z3163⟩,Z5415⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z188 u66 66) u67 67) 68),Z5461,(R u68 (R (R Z188 u66 66) u67 67) 68),(R u68 (R (R Z188 u66 66) u67 67) 68)⟩,⟨(R (R Z1305 u81 81) u121 121),(R Z6368 u82 82),(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7123 u118 118),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3250,Z7672,Z3250,Z3250⟩⟩,⟨⟨(R u65 Z449 65),Z5679,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1485,(R Z6524 u122 122),Z1485,Z1485⟩,⟨Z2326,(R Z7244 u74 74),Z2326,Z2326⟩,Z3652⟩,⟨⟨Z739,Z5832,Z739,Z739⟩,⟨(R u96 Z1647 96),(R Z6909 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2480 112),Z7443,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5053⟩,⟨⟨Z1124,(R Z6160 u122 122),Z1124,Z1124⟩,⟨(R Z1974 u118 118),Z7009,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3009,(R Z7542 u82 82),Z3009,Z3009⟩,Z5280⟩⟩,⟨⟨⟨(R u2 Z259 2),Z5496,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨(R (R (R Z1359 u74 74) u82 82) u122 122),(R Z6387 u82 82),(R (R (R Z1359 u74 74) u82 82) u122 122),(R (R (R Z1359 u74 74) u82 82) u122 122)⟩,⟨Z2203,(R Z7191 u74 74),Z2203,Z2203⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7712 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u75 Z550 75),Z5724,(R u75 Z550 75),(R u75 Z550 75)⟩,⟨Z1515,(R Z6612 u118 118),Z1515,Z1515⟩,⟨Z2347,(R Z7270 u74 74),Z2347,Z2347⟩,Z3760⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5864,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6942,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨Z2749,(R (R Z7474 u116 116) u118 118),Z2749,Z2749⟩,Z5091⟩,⟨⟨Z1167,(R Z6204 u74 74),Z1167,Z1167⟩,⟨Z2007,(R Z7038 u74 74),Z2007,Z2007⟩,⟨Z3054,(R (R Z7559 u82 82) u118 118),Z3054,Z3054⟩,Z5348⟩⟩,⟨⟨⟨Z309,Z5543,Z309,Z309⟩,⟨(R u75 Z1402 75),Z6424,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2235 75),(R (R (R Z7209 u74 74) u82 82) u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3436,(R (R Z7782 u116 116) u118 118),Z3436,Z3436⟩⟩,⟨⟨Z621,Z5750,Z621,Z621⟩,⟨(R u96 Z1558 96),(R Z6668 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),(R (R Z7290 u74 74) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3874⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6041,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1844 u4 4) u34 34),Z6959,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨Z2821,(R Z7499 u82 82),Z2821,Z2821⟩,Z5144⟩,⟨⟨Z1197,(R Z6295 u82 82),Z1197,Z1197⟩,⟨Z2028,Z7071,Z2028,Z2028⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R Z7599 u116 116),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5391⟩⟩,⟨⟨⟨(R Z352 u67 67),Z5628,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1451 96),Z6460,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R Z7226 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3566,(R Z7823 u118 118),Z3566,Z3566⟩⟩,⟨⟨Z666,Z5811,Z666,Z666⟩,⟨(R u96 Z1602 96),Z6712,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2435 112),(R Z7417 u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4779⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6102 u74 74),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R Z1919 u97 97),Z6984,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2876,(R (R Z7517 u82 82) u118 118),Z2876,Z2876⟩,Z5208⟩,⟨⟨(R u96 Z1241 96),Z6348,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2074 112),(R Z7091 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3181,Z7653,Z3181,Z3181⟩,Z5423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5470,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1311,(R Z6372 u82 82),Z1311,Z1311⟩,⟨Z2142,(R Z7139 u116 116),Z2142,Z2142⟩,⟨Z3258,(R Z7681 u118 118),Z3258,Z3258⟩⟩,⟨⟨Z471,Z5684,Z471,Z471⟩,⟨Z1497,Z6572,Z1497,Z1497⟩,⟨Z2333,(R Z7258 u74 74),Z2333,Z2333⟩,Z3660⟩,⟨⟨(R Z747 u11 11),Z5837,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1651 96),(R Z6913 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2484 112),(R Z7456 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5059⟩,⟨⟨(R Z1145 u118 118),(R (R Z6180 u74 74) u82 82),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1981,Z7014,Z1981,Z1981⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7546 u82 82) u116 116),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5298⟩⟩,⟨⟨⟨Z263,Z5503,Z263,Z263⟩,⟨Z1373,(R (R Z6391 u82 82) u122 122),Z1373,Z1373⟩,⟨Z2218,(R (R Z7196 u74 74) u116 116),Z2218,Z2218⟩,⟨Z3335,(R Z7723 u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u75 (R Z559 u67 67) 75),Z5731,(R u75 (R Z559 u67 67) 75),(R u75 (R Z559 u67 67) 75)⟩,⟨(R u32 Z1520 32),Z6624,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2352 48),(R Z7274 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3764⟩,⟨⟨(R u2 Z900 2),Z5868,(R u2 Z900 2),(R u2 Z900 2)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6946 u82 82),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7479 u118 118),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z5104⟩,⟨⟨Z1178,(R (R Z6216 u74 74) u118 118),Z1178,Z1178⟩,⟨Z2014,(R Z7042 u74 74),Z2014,Z2014⟩,⟨Z3066,(R Z7563 u82 82),Z3066,Z3066⟩,Z5362⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5563,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1420 32),(R Z6430 u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),(R (R Z7213 u74 74) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3452,(R Z7787 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5765,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1573 32),(R (R Z6680 u118 118) u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2404 48),(R Z7400 u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3880⟩,⟨⟨Z998,Z6056,Z998,Z998⟩,⟨(R u98 (R u68 Z1857 68) 98),(R Z6966 u118 118),(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7504 u82 82),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5152⟩,⟨⟨(R u32 Z1206 32),Z6308,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),(R Z7077 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3134,(R Z7612 u116 116),Z3134,Z3134⟩,Z5404⟩⟩,⟨⟨⟨Z377,Z5640,Z377,Z377⟩,⟨(R u96 Z1458 96),(R Z6476 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2300,(R Z7231 u74 74),Z2300,Z2300⟩,⟨Z3579,Z7832,Z3579,Z3579⟩⟩,⟨⟨Z670,Z5815,Z670,Z670⟩,⟨(R u96 Z1606 96),Z6890,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),Z7425,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4875⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6114 u82 82),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1924,Z6988,Z1924,Z1924⟩,⟨(R (R Z2892 u116 116) u118 118),(R Z7521 u82 82),(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩,Z5227⟩,⟨⟨(R u96 Z1247 96),(R Z6352 u82 82),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z7098,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R (R Z3206 u118 118) u122 122),Z7659,(R (R Z3206 u118 118) u122 122),(R (R Z3206 u118 118) u122 122)⟩,Z5430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z5441,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R Z6357 u82 82),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2113,(R Z7104 u122 122),Z2113,Z2113⟩,⟨Z3228,(R Z7664 u122 122),Z3228,Z3228⟩⟩,⟨⟨(R u68 Z386 68),Z5651,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1476,Z6492,Z1476,Z1476⟩,⟨Z2310,(R Z7236 u74 74),Z2310,Z2310⟩,Z3614⟩,⟨⟨Z706,Z5825,Z706,Z706⟩,⟨(R u32 Z1631 32),Z6900,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2473 112),Z7435,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4916⟩,⟨⟨Z1099,Z6128,Z1099,Z1099⟩,⟨(R Z1950 u34 34),Z7002,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7535 u82 82),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,Z5253⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5478,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1327,(R (R Z6377 u82 82) u116 116),Z1327,Z1327⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z7146 u116 116),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7702 u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u2 Z479 2),Z5702,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1507,Z6586,Z1507,Z1507⟩,⟨Z2340,(R Z7263 u74 74),Z2340,Z2340⟩,Z3707⟩,⟨⟨Z777,Z5855,Z777,Z777⟩,⟨(R u96 Z1656 96),Z6933,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2647,Z7461,Z2647,Z2647⟩,Z5067⟩,⟨⟨Z1151,(R Z6186 u74 74),Z1151,Z1151⟩,⟨Z1992,Z7021,Z1992,Z1992⟩,⟨Z3044,(R Z7551 u82 82),Z3044,Z3044⟩,Z5309⟩⟩,⟨⟨⟨Z293,Z5513,Z293,Z293⟩,⟨Z1388,(R Z6400 u82 82),Z1388,Z1388⟩,⟨(R u75 Z2228 75),(R Z7201 u74 74),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3393,Z7769,Z3393,Z3393⟩⟩,⟨⟨(R Z588 u11 11),Z5743,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1535 32),Z6640,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R (R Z7279 u74 74) u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3859⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5883,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6952 u82 82),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2796,(R Z7492 u82 82),Z2796,Z2796⟩,Z5122⟩,⟨⟨Z1187,(R (R Z6223 u74 74) u122 122),Z1187,Z1187⟩,⟨Z2019,(R (R Z7048 u74 74) u118 118),Z2019,Z2019⟩,⟨(R Z3101 u122 122),Z7570,(R Z3101 u122 122),(R Z3101 u122 122)⟩,Z5371⟩⟩,⟨⟨⟨Z341,Z5577,Z341,Z341⟩,⟨(R u32 Z1431 32),(R Z6438 u122 122),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),(R Z7219 u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3467,(R (R Z7803 u116 116) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z651,Z5785,Z651,Z651⟩,⟨(R u32 Z1578 32),(R Z6692 u122 122),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R (R Z7406 u82 82) u118 118),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3886⟩,⟨⟨(R u68 Z1021 68),(R Z6084 u118 118),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6975,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2840,(R (R Z7509 u82 82) u122 122),Z2840,Z2840⟩,Z5183⟩,⟨⟨(R u32 Z1219 32),Z6324,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R Z7083 u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7624 u118 118) u122 122),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5412⟩⟩⟩,⟨⟨⟨⟨(R u68 Z184 68),Z5456,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R Z1301 u81 81),(R Z6365 u82 82),(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R Z2131 u97 97),Z7120,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3235,(R Z7668 u118 118),Z3235,Z3235⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z5668,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,⟨Z1482,(R Z6512 u116 116),Z1482,Z1482⟩,⟨Z2314,(R Z7241 u74 74),Z2314,Z2314⟩,Z3618⟩,⟨⟨(R Z723 u74 74),Z5829,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1644 96),(R Z6905 u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2477 112),Z7440,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z5001⟩,⟨⟨Z1105,Z6144,Z1105,Z1105⟩,⟨(R u98 Z1957 98),(R Z7006 u122 122),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2999,(R Z7539 u82 82),Z2999,Z2999⟩,Z5265⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5486,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1356 u74 74) u122 122),(R (R Z6384 u82 82) u118 118),(R (R Z1356 u74 74) u122 122),(R (R Z1356 u74 74) u122 122)⟩,⟨Z2197,(R (R Z7188 u74 74) u82 82),Z2197,Z2197⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7709 u122 122),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u75 Z544 75),Z5712,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1512,Z6600,Z1512,Z1512⟩,⟨Z2344,(R (R Z7267 u74 74) u118 118),Z2344,Z2344⟩,Z3741⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5860,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u114 (R u98 Z1750 98) 114),Z6939,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),Z7470,(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5071⟩,⟨⟨Z1161,(R Z6198 u74 74),Z1161,Z1161⟩,⟨Z2002,(R Z7031 u122 122),Z2002,Z2002⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7556 u82 82) u116 116),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5325⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5537,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1397,Z6408,Z1397,Z1397⟩,⟨Z2232,(R (R Z7206 u74 74) u82 82),Z2232,Z2232⟩,⟨Z3399,Z7775,Z3399,Z3399⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z5747,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R u96 Z1549 96),(R (R Z6656 u116 116) u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R (R Z7287 u74 74) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3863⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6029,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1824,(R (R Z6956 u82 82) u122 122),Z1824,Z1824⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z7496 u82 82) u118 118),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z5140⟩,⟨⟨Z1193,(R Z6232 u74 74),Z1193,Z1193⟩,⟨Z2025,(R Z7052 u74 74),Z2025,Z2025⟩,⟨Z3109,(R Z7582 u116 116),Z3109,Z3109⟩,Z5381⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5603,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1445 96),Z6452,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R Z7223 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3536,(R Z7815 u122 122),Z3536,Z3536⟩⟩,⟨⟨Z663,Z5792,Z663,Z663⟩,⟨(R u96 Z1599 96),(R Z6702 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2432 112),(R Z7410 u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4763⟩,⟨⟨Z1044,Z6096,Z1044,Z1044⟩,⟨Z1901,Z6980,Z1901,Z1901⟩,⟨Z2853,(R Z7514 u82 82),Z2853,Z2853⟩,Z5189⟩,⟨⟨(R u96 Z1235 96),(R Z6338 u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2067 112),(R Z7088 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3165,Z7639,Z3165,Z3165⟩,Z5416⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z189 u66 66) u67 67) 68),Z5462,(R u68 (R (R Z189 u66 66) u67 67) 68),(R u68 (R (R Z189 u66 66) u67 67) 68)⟩,⟨(R (R Z1306 u81 81) u121 121),(R Z6369 u82 82),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨Z2136,(R Z7125 u122 122),Z2136,Z2136⟩,⟨Z3251,(R Z7678 u118 118),Z3251,Z3251⟩⟩,⟨⟨(R u65 Z450 65),Z5681,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1486,Z6528,Z1486,Z1486⟩,⟨Z2327,(R (R Z7245 u74 74) u122 122),Z2327,Z2327⟩,Z3653⟩,⟨⟨Z740,Z5833,Z740,Z740⟩,⟨(R u96 Z1648 96),(R Z6910 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2481 112),Z7453,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5056⟩,⟨⟨Z1129,Z6164,Z1129,Z1129⟩,⟨Z1977,(R Z7010 u116 116),Z1977,Z1977⟩,⟨Z3018,(R (R Z7543 u82 82) u122 122),Z3018,Z3018⟩,Z5287⟩⟩,⟨⟨⟨(R u2 Z260 2),Z5497,(R u2 Z260 2),(R u2 Z260 2)⟩,⟨Z1360,(R Z6388 u82 82),Z1360,Z1360⟩,⟨(R Z2212 u11 11),(R Z7193 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3329,(R Z7713 u118 118),Z3329,Z3329⟩⟩,⟨⟨(R u75 Z551 75),Z5726,(R u75 Z551 75),(R u75 Z551 75)⟩,⟨Z1516,Z6614,Z1516,Z1516⟩,⟨(R u48 Z2349 48),(R Z7271 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3761⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5865,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,(R Z6943 u122 122),Z1765,Z1765⟩,⟨Z2750,(R Z7475 u116 116),Z2750,Z2750⟩,Z5094⟩,⟨⟨Z1172,(R (R Z6212 u74 74) u116 116),Z1172,Z1172⟩,⟨Z2009,(R (R Z7039 u74 74) u82 82),Z2009,Z2009⟩,⟨Z3056,(R (R Z7560 u82 82) u118 118),Z3056,Z3056⟩,Z5353⟩⟩,⟨⟨⟨Z310,Z5560,Z310,Z310⟩,⟨(R u75 Z1406 75),(R Z6425 u116 116),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2236,(R (R (R Z7210 u74 74) u82 82) u118 118),Z2236,Z2236⟩,⟨Z3437,(R Z7783 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z622,Z5751,Z622,Z622⟩,⟨(R u96 Z1559 96),(R Z6670 u116 116),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R (R Z7291 u74 74) u122 122),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3875⟩,⟨⟨Z989,(R Z6045 u82 82),Z989,Z989⟩,⟨(R u98 Z1845 98),Z6962,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2822,(R Z7500 u82 82),Z2822,Z2822⟩,Z5145⟩,⟨⟨Z1198,(R Z6296 u82 82),Z1198,Z1198⟩,⟨Z2029,Z7073,Z2029,Z2029⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7600 u118 118),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5393⟩⟩,⟨⟨⟨Z353,Z5629,Z353,Z353⟩,⟨(R u96 Z1452 96),Z6464,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2285 112),(R Z7227 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3572,(R (R Z7824 u118 118) u122 122),Z3572,Z3572⟩⟩,⟨⟨Z667,Z5812,Z667,Z667⟩,⟨(R u96 Z1603 96),(R Z6884 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2436 112),(R Z7418 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4812⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6103 u74 74),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6985,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z7518 u82 82),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩,Z5211⟩,⟨⟨(R u96 Z1242 96),(R Z6349 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2076 112),(R (R Z7092 u82 82) u122 122),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3182,(R Z7655 u118 118),Z3182,Z3182⟩,Z5426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z225 65),Z5472,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1314,(R Z6373 u82 82),Z1314,Z1314⟩,⟨Z2146,(R Z7140 u118 118),Z2146,Z2146⟩,⟨Z3260,(R Z7682 u122 122),Z3260,Z3260⟩⟩,⟨⟨Z472,Z5692,Z472,Z472⟩,⟨Z1499,Z6574,Z1499,Z1499⟩,⟨Z2335,(R (R Z7259 u74 74) u116 116),Z2335,Z2335⟩,Z3672⟩,⟨⟨(R Z749 u11 11),Z5848,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1652 96),(R (R Z6914 u74 74) u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2485 112),Z7457,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5060⟩,⟨⟨(R (R Z1146 u82 82) u118 118),(R Z6181 u74 74),(R (R Z1146 u82 82) u118 118),(R (R Z1146 u82 82) u118 118)⟩,⟨Z1988,Z7015,Z1988,Z1988⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7547 u82 82) u118 118),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5303⟩⟩,⟨⟨⟨(R u2 Z266 2),Z5504,(R u2 Z266 2),(R u2 Z266 2)⟩,⟨Z1375,(R (R Z6392 u82 82) u122 122),Z1375,Z1375⟩,⟨(R u75 Z2219 75),(R (R Z7197 u74 74) u118 118),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3336,(R Z7727 u122 122),Z3336,Z3336⟩⟩,⟨⟨(R u75 (R Z560 u67 67) 75),Z5738,(R u75 (R Z560 u67 67) 75),(R u75 (R Z560 u67 67) 75)⟩,⟨(R u32 Z1522 32),Z6626,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),(R (R Z7275 u74 74) u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3829⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),Z5869,(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6947 u82 82),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R Z7480 u118 118) u122 122),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z5107⟩,⟨⟨Z1180,(R Z6217 u74 74),Z1180,Z1180⟩,⟨Z2015,(R Z7044 u74 74),Z2015,Z2015⟩,⟨Z3075,(R (R Z7564 u82 82) u122 122),Z3075,Z3075⟩,Z5363⟩⟩,⟨⟨⟨Z328,Z5564,Z328,Z328⟩,⟨(R u32 Z1424 32),(R Z6432 u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),(R (R Z7214 u74 74) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3456,(R Z7789 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5767,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1574 32),(R Z6682 u118 118),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2405 48),(R Z7402 u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3881⟩,⟨⟨Z1002,Z6066,Z1002,Z1002⟩,⟨(R u98 (R u68 Z1859 68) 98),Z6967,(R u98 (R u68 Z1859 68) 98),(R u98 (R u68 Z1859 68) 98)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7505 u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5160⟩,⟨⟨(R u32 Z1209 32),Z6313,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z7078,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3147,(R Z7613 u118 118),Z3147,Z3147⟩,Z5405⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5647,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1466,Z6480,Z1466,Z1466⟩,⟨Z2302,(R (R Z7232 u74 74) u116 116),Z2302,Z2302⟩,⟨Z3589,Z7851,Z3589,Z3589⟩⟩,⟨⟨Z671,Z5816,Z671,Z671⟩,⟨(R u96 Z1607 96),(R Z6895 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2460 48),Z7427,(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z4900⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R Z6115 u82 82),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1927,(R Z6989 u122 122),Z1927,Z1927⟩,⟨Z2958,(R Z7531 u82 82),Z2958,Z2958⟩,Z5230⟩,⟨⟨Z1254,(R Z6353 u82 82),Z1254,Z1254⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z7099,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3208 u118 118),Z7660,(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z5448,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6358 u82 82),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2116,Z7109,Z2116,Z2116⟩,⟨Z3229,Z7665,Z3229,Z3229⟩⟩,⟨⟨(R u68 Z391 68),Z5652,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1477,Z6500,Z1477,Z1477⟩,⟨Z2311,(R Z7237 u74 74),Z2311,Z2311⟩,Z3615⟩,⟨⟨(R Z718 u74 74),Z5826,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1634 32),(R Z6902 u74 74),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2474 112),Z7437,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4926⟩,⟨⟨Z1101,Z6134,Z1101,Z1101⟩,⟨(R u98 Z1951 98),(R Z7003 u116 116),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R Z7536 u82 82) u122 122),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,Z5260⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5479,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1330,(R (R Z6379 u82 82) u116 116),Z1330,Z1330⟩,⟨Z2189,(R Z7152 u116 116),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7705,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u75 Z539 75),Z5704,(R u75 Z539 75),(R u75 Z539 75)⟩,⟨Z1509,Z6588,Z1509,Z1509⟩,⟨Z2341,(R Z7264 u74 74),Z2341,Z2341⟩,Z3708⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5856,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1657 96),Z6934,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2648,Z7466,Z2648,Z2648⟩,Z5068⟩,⟨⟨Z1152,(R Z6188 u74 74),Z1152,Z1152⟩,⟨Z1993,(R Z7023 u116 116),Z1993,Z1993⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7553 u82 82) u116 116),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5321⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5526,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u75 Z1389 75),Z6402,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2229,(R (R Z7202 u74 74) u82 82),Z2229,Z2229⟩,⟨Z3394,(R Z7770 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z5744,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1546 96),(R Z6644 u122 122),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R (R (R Z7280 u74 74) u116 116) u122 122),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3860⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z5930 u116 116),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6953 u82 82) u116 116),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2797,(R Z7493 u82 82),Z2797,Z2797⟩,Z5126⟩,⟨⟨Z1189,(R (R Z6224 u74 74) u122 122),Z1189,Z1189⟩,⟨Z2020,(R Z7049 u74 74),Z2020,Z2020⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7573 u118 118),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,Z5372⟩⟩,⟨⟨⟨Z342,Z5583,Z342,Z342⟩,⟨(R u32 Z1432 32),(R Z6440 u122 122),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),(R Z7220 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3510,(R Z7808 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z652,Z5786,Z652,Z652⟩,⟨(R u32 Z1579 32),Z6696,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z7407 u82 82),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4751⟩,⟨⟨(R u68 Z1023 68),Z6088,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6976 u116 116),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2841,(R Z7510 u82 82),Z2841,Z2841⟩,Z5184⟩,⟨⟨(R u32 Z1221 32),(R Z6328 u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2061 112),(R Z7084 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3157 u117 117) u121 121),Z7634,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5413⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5459,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R Z1302 u81 81) u121 121),(R Z6366 u82 82),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R (R Z2133 u97 97) u121 121),Z7121,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3236,(R Z7670 u122 122),Z3236,Z3236⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z5669,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨Z1483,(R Z6516 u118 118),Z1483,Z1483⟩,⟨Z2315,(R (R Z7242 u74 74) u116 116),Z2315,Z2315⟩,Z3619⟩,⟨⟨Z724,Z5830,Z724,Z724⟩,⟨(R u96 Z1645 96),(R Z6906 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2478 112),(R Z7441 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5007⟩,⟨⟨Z1114,(R Z6148 u116 116),Z1114,Z1114⟩,⟨(R u98 Z1963 98),Z7007,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3005,(R (R Z7540 u82 82) u116 116),Z3005,Z3005⟩,Z5266⟩⟩,⟨⟨⟨Z244,Z5487,Z244,Z244⟩,⟨(R (R (R Z1357 u74 74) u82 82) u122 122),(R Z6385 u82 82),(R (R (R Z1357 u74 74) u82 82) u122 122),(R (R (R Z1357 u74 74) u82 82) u122 122)⟩,⟨Z2200,(R Z7189 u74 74),Z2200,Z2200⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7710,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z545 75),Z5713,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1513,Z6604,Z1513,Z1513⟩,⟨Z2345,(R Z7268 u74 74),Z2345,Z2345⟩,Z3758⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5861,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u114 (R u98 Z1752 98) 114),(R Z6940 u116 116),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7471 u122 122),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5072⟩,⟨⟨Z1163,(R Z6200 u74 74),Z1163,Z1163⟩,⟨Z2004,Z7032,Z2004,Z2004⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7557 u82 82) u118 118),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5336⟩⟩,⟨⟨⟨Z300,Z5540,Z300,Z300⟩,⟨(R u75 Z1400 75),Z6416,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2233 75),(R (R Z7207 u74 74) u82 82),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3433,(R Z7779 u122 122),Z3433,Z3433⟩⟩,⟨⟨(R u68 Z611 68),Z5748,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u96 Z1556 96),(R Z6660 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R Z7288 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3864⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6031,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1839 u34 34),(R Z6957 u82 82),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7497 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z5142⟩,⟨⟨Z1195,(R Z6293 u82 82),Z1195,Z1195⟩,⟨Z2026,(R Z7068 u82 82),Z2026,Z2026⟩,⟨Z3115,(R Z7583 u118 118),Z3115,Z3115⟩,Z5387⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5624,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1446 96),Z6458,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R (R Z7224 u74 74) u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3540,Z7817,Z3540,Z3540⟩⟩,⟨⟨Z664,Z5794,Z664,Z664⟩,⟨(R u96 Z1600 96),(R Z6704 u122 122),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2433 112),Z7414,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4767⟩,⟨⟨(R (R (R Z1064 u17 17) u53 53) u149 149),Z6100,(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨Z1912,Z6981,Z1912,Z1912⟩,⟨Z2864,(R Z7515 u82 82),Z2864,Z2864⟩,Z5192⟩,⟨⟨(R u96 Z1236 96),(R Z6340 u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2070 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3175,Z7642,Z3175,Z3175⟩,Z5417⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z5463,(R u68 (R (R Z190 u66 66) u67 67) 68),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨Z1307,(R Z6370 u82 82),Z1307,Z1307⟩,⟨Z2139,Z7127,Z2139,Z2139⟩,⟨Z3254,(R (R Z7679 u118 118) u122 122),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z452 65),Z5682,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1488,Z6532,Z1488,Z1488⟩,⟨Z2329,(R Z7247 u74 74),Z2329,Z2329⟩,Z3656⟩,⟨⟨(R Z745 u11 11),Z5834,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1649 96),(R (R Z6911 u74 74) u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2482 112),Z7454,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5057⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z6168,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1978,Z7012,Z1978,Z1978⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7544 u82 82),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5288⟩⟩,⟨⟨⟨Z261,Z5501,Z261,Z261⟩,⟨Z1364,(R (R Z6389 u82 82) u122 122),Z1364,Z1364⟩,⟨(R Z2214 u11 11),(R Z7194 u74 74),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3331,Z7714,Z3331,Z3331⟩⟩,⟨⟨(R u75 Z554 75),Z5727,(R u75 Z554 75),(R u75 Z554 75)⟩,⟨Z1517,Z6616,Z1517,Z1517⟩,⟨(R u48 Z2350 48),(R (R Z7272 u74 74) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3762⟩,⟨⟨(R u2 Z895 2),Z5866,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨Z1770,Z6944,Z1770,Z1770⟩,⟨Z2754,(R (R Z7476 u116 116) u122 122),Z2754,Z2754⟩,Z5098⟩,⟨⟨Z1173,(R (R Z6213 u74 74) u118 118),Z1173,Z1173⟩,⟨Z2010,(R Z7040 u74 74),Z2010,Z2010⟩,⟨Z3060,(R (R Z7561 u82 82) u122 122),Z3060,Z3060⟩,Z5359⟩⟩,⟨⟨⟨Z320,Z5561,Z320,Z320⟩,⟨Z1408,(R Z6427 u116 116),Z1408,Z1408⟩,⟨Z2242,(R (R Z7211 u74 74) u82 82),Z2242,Z2242⟩,⟨Z3439,(R (R Z7784 u116 116) u122 122),Z3439,Z3439⟩⟩,⟨⟨Z628,Z5760,Z628,Z628⟩,⟨(R u96 Z1560 96),(R Z6672 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2402 48),(R Z7398 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3878⟩,⟨⟨Z993,(R Z6046 u82 82),Z993,Z993⟩,⟨(R u98 Z1846 98),Z6964,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2823,(R Z7501 u82 82),Z2823,Z2823⟩,Z5146⟩,⟨⟨Z1199,Z6300,Z1199,Z1199⟩,⟨(R u48 Z2032 48),Z7074,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7605,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5394⟩⟩,⟨⟨⟨Z356,Z5634,Z356,Z356⟩,⟨(R u96 Z1456 96),Z6468,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R Z7229 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3575,(R Z7830 u122 122),Z3575,Z3575⟩⟩,⟨⟨Z668,Z5813,Z668,Z668⟩,⟨(R u96 Z1604 96),Z6886,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2437 112),Z7419,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4848⟩,⟨⟨Z1070,Z6112,Z1070,Z1070⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6986 u116 116),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2888 u116 116) u118 118),(R (R Z7519 u82 82) u122 122),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩,Z5212⟩,⟨⟨(R u96 Z1244 96),(R Z6350 u82 82),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2083,(R Z7093 u82 82),Z2083,Z2083⟩,⟨Z3184,Z7656,Z3184,Z3184⟩,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z226 65),Z5473,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1315,(R Z6374 u82 82),Z1315,Z1315⟩,⟨(R Z2162 u34 34),Z7141,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3261,Z7684,Z3261,Z3261⟩⟩,⟨⟨Z475,Z5696,Z475,Z475⟩,⟨Z1501,Z6576,Z1501,Z1501⟩,⟨Z2337,(R (R Z7260 u74 74) u118 118),Z2337,Z2337⟩,Z3675⟩,⟨⟨(R u75 Z761 75),Z5849,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1653 96),(R Z6915 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2487 112),(R Z7458 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5061⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R Z6182 u74 74),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z1989,(R Z7016 u116 116),Z1989,Z1989⟩,⟨Z3031,(R Z7548 u82 82),Z3031,Z3031⟩,Z5304⟩⟩,⟨⟨⟨Z267,Z5505,Z267,Z267⟩,⟨Z1378,(R Z6394 u82 82),Z1378,Z1378⟩,⟨(R u75 Z2224 75),(R Z7198 u74 74),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3337,Z7728,Z3337,Z3337⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z5740,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u32 Z1523 32),Z6628,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),(R Z7276 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3830⟩,⟨⟨Z936,Z5870,Z936,Z936⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6948 u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),Z7488,(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z5110⟩,⟨⟨Z1184,(R Z6220 u74 74),Z1184,Z1184⟩,⟨Z2016,(R Z7045 u74 74),Z2016,Z2016⟩,⟨Z3077,(R (R Z7565 u82 82) u122 122),Z3077,Z3077⟩,Z5368⟩⟩,⟨⟨⟨Z329,Z5565,Z329,Z329⟩,⟨(R u32 Z1425 32),Z6433,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z7215 u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3460,(R Z7795 u122 122),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5775,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1575 32),(R Z6684 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2407 48),(R Z7403 u82 82),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3882⟩,⟨⟨Z1004,Z6068,Z1004,Z1004⟩,⟨Z1871,Z6971,Z1871,Z1871⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z7506 u82 82) u116 116),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5164⟩,⟨⟨(R u32 Z1212 32),Z6314,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),(R Z7079 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3152 u117 117) u121 121),Z7614,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5407⟩⟩,⟨⟨⟨(R Z379 u4 4),Z5648,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1471,(R Z6484 u122 122),Z1471,Z1471⟩,⟨Z2305,(R (R Z7233 u74 74) u118 118),Z2305,Z2305⟩,Z3591⟩,⟨⟨Z676,Z5819,Z676,Z676⟩,⟨(R u96 Z1608 96),(R Z6896 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2466 48),(R Z7428 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4903⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R Z6116 u82 82),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1932,Z6990,Z1932,Z1932⟩,⟨Z2959,(R Z7532 u82 82),Z2959,Z2959⟩,Z5236⟩,⟨⟨Z1255,(R Z6354 u82 82),Z1255,Z1255⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z7100,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R Z3210 u118 118) u122 122),(R Z7661 u116 116),(R (R Z3210 u118 118) u122 122),(R (R Z3210 u118 118) u122 122)⟩,Z5436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29206 ok29206)
