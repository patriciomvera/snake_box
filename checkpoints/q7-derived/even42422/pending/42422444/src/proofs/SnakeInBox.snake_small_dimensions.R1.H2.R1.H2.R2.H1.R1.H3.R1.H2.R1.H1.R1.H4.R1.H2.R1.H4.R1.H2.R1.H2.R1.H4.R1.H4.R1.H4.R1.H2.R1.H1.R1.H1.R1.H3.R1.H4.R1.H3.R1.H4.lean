import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s36973 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3408193) (lf 9002956971651933814852) (lf 1138821)) (node (lf 11879686309) (lf 8855364983772758523934) (lf 11879686309) (lf 11879686309)) (node (lf 1679437) (lf 1157532865903755278) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 7453232281387094294542) (lf 8255266891) (lf 8255266891))) (node (node (lf 113809185431691) (lf 3539313) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915996995749) (lf 9371756733043346669614) (lf 103915996995749) (lf 103915996995749)) (node (lf 48933972369429) (lf 1157540563961659428) (lf 48933972369429) (lf 48933972369429)) (node (lf 1675405039931916340) (lf 7748380189865518874644) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 50029859676187) (lf 9371765723749927010320) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845873339) (lf 9371846809433940754486) (lf 16845873339) (lf 16845873339)) (node (lf 67626341195859) (lf 1157559260625666158) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732002875) (lf 9224173762259030786074) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 160532187676709) (lf 8855256896282189807644) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548465) (lf 9371927887421373104206) (lf 1548465) (lf 1548465)) (node (lf 17114587351) (lf 9002812825677532119052) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 9003083054849314373668) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490266245) (lf 3162443) (lf 9076743951245441122378) (lf 13490266245)) (node (lf 16040452239) (lf 9297942731852075089960) (lf 16040452239) (lf 16040452239)) (node (lf 61028331806795) (lf 747686058761961492) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574827) (lf 8560172033800502018062) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10035389090458612408334) (lf 3539321) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 9002857884217955877012) (lf 8043708253324154880046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 1157559255793827878) (lf 134704738771141) (lf 134704738771141)) (node (lf 9298262528114529304756) (lf 8560172037099036901396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 981886983952629915) (lf 7379409281792660979736) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094009373) (lf 9372080996614564446262) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 9002650696090946486284) (lf 138003676356819) (lf 138003676356819)) (node (lf 138005018534075) (lf 9002956948562189631514) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 100617059377319) (lf 7822338307344378200092) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 9150666044325327929434) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 8560235083095773691916) (lf 1827033) (lf 1827033)) (node (lf 3408153) (lf 9224254833649393369126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624270987) (lf 3424597) (lf 9076870056433054236754) (lf 13624270987)) (node (lf 11879686289) (lf 7822320299542938452008) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 1125988427461771284) (lf 5436448841) (lf 5436448841)) (node (lf 139654084813006) (lf 9003056021156922195982) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 99516339658901) (lf 3473791) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292327) (lf 9372026949020989390894) (lf 12819292327) (lf 12819292327)) (node (lf 14564384979) (lf 1157560356110778418) (lf 14564384979) (lf 14564384979)) (node (lf 136905775308983) (lf 9003056024455457079316) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8117288054694580748428) (lf 7379409283991684235292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8523341883) (lf 9150566947541339553850) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 6567734521552385032204) (lf 8389369947) (lf 8389369947)) (node (lf 16980598973) (lf 7748380198661611896868) (lf 16980598973) (lf 16980598973))) (node (node (lf 11879653543) (lf 9150341752166807830558) (lf 11879653543) (lf 11879653543)) (node (lf 57730333745221) (lf 725157614727577612) (lf 57730333745221) (lf 57730333745221)) (node (lf 1982692) (lf 6567707501054132387854) (lf 1982692) (lf 1982692)) (node (lf 3178789) (lf 9224443984833743274022) (lf 3178789) (lf 3178789)))) (node (node (node (lf 95118293049477) (lf 3309923) (lf 95118293049477) (lf 95118293049477)) (node (lf 133053122248883) (lf 9372062974519473537064) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728595) (lf 1157555956453589018) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 9002704743684521541652) (lf 16846332147) (lf 16846332147))) (node (node (lf 14362591384) (lf 7379409277394614468624) (lf 14362591384) (lf 14362591384)) (node (lf 12416622761) (lf 8855364995867386429492) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 1157552661139882058) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 6567788572444494970906) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12819095695) (lf 7379472334386467536924) (lf 12819095695) (lf 12819095695)) (node (lf 17114325151) (lf 9298239987019668127816) (lf 17114325151) (lf 17114325151)) (node (lf 16980353181) (lf 9076536751577721241612) (lf 16980353181) (lf 16980353181)) (node (lf 2105473) (lf 9002893903664964468772) (lf 2105473) (lf 2105473))) (node (node (lf 12483674284) (lf 9371765731446508404766) (lf 12483674284) (lf 12483674284)) (node (lf 15638077641) (lf 1157552656979132428) (lf 15638077641) (lf 15638077641)) (node (lf 1621361844068098120) (lf 8781343811501069385742) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3522861) (lf 8781596032871411892274) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1351813) (lf 3522881) (lf 9003056050843736145988) (lf 1351813)) (node (lf 1433647) (lf 8855419026968287068190) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1157536164438687758) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980517037) (lf 9076545759876487626766) (lf 16980517037) (lf 16980517037))) (node (node (lf 96217938911371) (lf 3309941) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 7896026214343152943150) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1157559255659610148) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 9076545763175022510100) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1270064576834273307) (lf 7822338300747308433424) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12550824091) (lf 8855392018564662329398) (lf 12550824091) (lf 12550824091)) (node (lf 67626072694859) (lf 1157562559563251828) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243499579) (lf 8781532969282489057306) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517413499013) (lf 7379535384781250838556) (lf 99517413499013) (lf 99517413499013)) (node (lf 1515681) (lf 9372062995410194464846) (lf 1515681) (lf 1515681)) (node (lf 17114587295) (lf 7748515293456293724172) (lf 17114587295) (lf 17114587295)) (node (lf 3260685) (lf 7748434242956652068902) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13490266265) (lf 3293515) (lf 9076843030437243453514) (lf 13490266265)) (node (lf 3288719377) (lf 9150395800859894513704) (lf 3288719377) (lf 3288719377)) (node (lf 14027448523) (lf 882794047583322132) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574767) (lf 9224254820455253835790) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11879456909) (lf 3277179) (lf 11879456909) (lf 11879456909)) (node (lf 65424633258023) (lf 9371873826633658515502) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206549) (lf 1157532868319674418) (lf 134705007206549) (lf 134705007206549)) (node (lf 69827109511223) (lf 7748542319452104507412) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15944730714125) (lf 9371765728147973521432) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107373) (lf 9298059835337991585850) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855819) (lf 6124985642184786214924) (lf 138003407855819) (lf 138003407855819)) (node (lf 1135045111048782010) (lf 9003056027753991962650) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1384489) (lf 9371873816738053865500) (lf 1384489) (lf 1384489)) (node (lf 1026937276964864197) (lf 9372063002007264231514) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810649) (lf 9224317869750525509644) (lf 1810649) (lf 1810649)) (node (lf 3522841) (lf 9002920926362240368678) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1155085) (lf 3318163) (lf 9076897093423981297774) (lf 1155085)) (node (lf 16174686353) (lf 8043735271623384268840) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 1157516374034399258) (lf 5436416017) (lf 5436416017)) (node (lf 139654017433774) (lf 9224443971639603740686) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 117110136348821) (lf 5829873768000938803216) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 9371765743541136310324) (lf 3825655861) (lf 3825655861)) (node (lf 16577650899) (lf 1157540566109143108) (lf 16577650899) (lf 16577650899)) (node (lf 140204310192311) (lf 9076870022348193775636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 7895918118056491204636) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9298239979323086733370) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 8781343810401557757964) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 9076545771971115532324) (lf 2089087) (lf 2089087))) (node (node (lf 15637749927) (lf 6862972508620426952734) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 725164211797442572) (lf 14027399365) (lf 14027399365)) (node (lf 15638241445) (lf 8559955861018387841038) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 7748515314347014651954) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7527046286980976582794) (lf 3309929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538661834773) (lf 8043600165833586163756) (lf 33538661834773) (lf 33538661834773)) (node (lf 185823505580115) (lf 1157560354500165658) (lf 185823505580115) (lf 185823505580115)) (node (lf 16577880275) (lf 6567779561946705330196) (lf 16577880275) (lf 16577880275))) (node (node (lf 1253401) (lf 9150341744470226436112) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 8855392017465150701620) (lf 16711622809) (lf 16711622809)) (node (lf 16711885015) (lf 1157562556744679498) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 8560036932408750424090) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270367) (lf 7527055294175667142684) (lf 270367) (lf 270367)) (node (lf 499769) (lf 9372081006510169096264) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 7453232280287582666764) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 8560199067492894195748) (lf 1056881) (lf 1056881))) (node (node (lf 1417261) (lf 7822257243650597011486) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627659) (lf 1157560353560641548) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136904835899593) (lf 6125057700878335901710) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227955) (lf 9003056040948131495986) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 13221601413) (lf 3260741) (lf 9076870048736472842308) (lf 13221601413)) (node (lf 11879702671) (lf 9298239963929923944478) (lf 11879702671) (lf 11879702671)) (node (lf 14027432139) (lf 1157555955648282638) (lf 14027432139) (lf 14027432139)) (node (lf 15369609389) (lf 7748434229762512535566) (lf 15369609389) (lf 15369609389))) (node (node (lf 927828394321764490) (lf 3252619) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 134702591025301) (lf 9371765740242601426990) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 801732003941990438) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641074869) (lf 7748434233061047418900) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 102814874558603) (lf 9372026932528314974224) (lf 102814874558603) (lf 102814874558603)) (node (lf 9224227824150620029082) (lf 9150566945342316298294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 5682236762817187397644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946297033705294348346) (lf 7748542322750639390746) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1026915284316102788) (lf 8043618171436002656284) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105505) (lf 9150666041026793046100) (lf 2105505) (lf 2105505)) (node (lf 761945) (lf 9076680866765797359628) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 9076599816266155704358) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109962438312068) (lf 3490125) (lf 9224444004624952574026) (lf 109962438312068)) (node (lf 3288670225) (lf 9150404808059149271080) (lf 3288670225) (lf 3288670225)) (node (lf 16040714443) (lf 1157540562887917588) (lf 16040714443) (lf 16040714443)) (node (lf 69826438094895) (lf 9002920913168100835342) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639143) (lf 9150548926545760272430) (lf 12416639143) (lf 12416639143)) (node (lf 9003002018649834406036) (lf 1157536166854606898) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1684415537923153974) (lf 9076707892761608142868) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 51129237069837) (lf 9372026936926361485336) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 9371864826031473524794) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 7748299120674179547148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227619420) (lf 9076870025646728658970) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 57727649128485) (lf 9298140883638609985564) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026937276964839556) (lf 9372081028500401651824) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1777873) (lf 9003083041655174840332) (lf 1777873) (lf 1777873)) (node (lf 3326235) (lf 8781596026274342125606) (lf 3326235) (lf 3326235)))) (node (node (node (lf 42334217805837) (lf 3473761) (lf 42334217805837) (lf 42334217805837)) (node (lf 168228903354419) (lf 9371900844932887904296) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948559) (lf 1157532866709061658) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991730552880) (lf 6051225691885624573972) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087519273109) (lf 6862891436130552741904) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 8120639541) (lf 9150422829054728552500) (lf 8120639541) (lf 8120639541)) (node (lf 1827031) (lf 1157559257807093828) (lf 1827031) (lf 1827031)) (node (lf 1144050661371592886) (lf 7231862351899992031258) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10551816850933027127310) (lf 9297870667660967264284) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819325103) (lf 9372080998813587701818) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 6125057699778824273932) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186097745982) (lf 7748434241857140441124) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15637815465) (lf 6862999530218191224862) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 747686058225090572) (lf 15638077641) (lf 15638077641)) (node (lf 16443547845) (lf 9224038647673139658766) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 9224254840246463135794) (lf 3309863) (lf 3309863)))) (node (node (node (lf 3154255887) (lf 3260783) (lf 3154255887) (lf 3154255887)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 133605361377491) (lf 801730904430362660) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 8560027921910960783380) (lf 16309182643) (lf 16309182643))) (node (node (lf 10330573028833030774804) (lf 7527055287578597376016) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 67624193450035) (lf 9150666023434607001652) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 1157559258746617938) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812229816) (lf 9224119719063502241818) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 9371729701549977747484) (lf 1319071) (lf 1319071)) (node (lf 1056817) (lf 9371900864724097204300) (lf 1056817) (lf 1056817)) (node (lf 8523604047) (lf 9002758782482003574796) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 9224281854147646013476) (lf 2105585) (lf 2105585))) (node (node (lf 11879686309) (lf 9150422816960100646942) (lf 11879686309) (lf 11879686309)) (node (lf 120410416455883) (lf 725164211931660302) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835670185) (lf 7748371179367729233934) (lf 136904835670185) (lf 136904835670185)) (node (lf 3391797) (lf 7748542345840383574084) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 319503) (lf 3408201) (lf 9224480030123436720196) (lf 319503)) (node (lf 11745419407) (lf 7600842277067709333544) (lf 11745419407) (lf 11745419407)) (node (lf 13758980237) (lf 1157562552718147598) (lf 13758980237) (lf 13758980237)) (node (lf 131956697825452) (lf 9076599803072016171022) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 6936804533563976614036) (lf 9371783754641110941742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 121510330785941) (lf 945847192018108454) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 9076599806370551054356) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 120407194820747) (lf 6862891440528599253016) (lf 120407194820747) (lf 120407194820747)) (node (lf 8389107771) (lf 9298239977124063477814) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139083) (lf 7453124193896525578252) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067229371) (lf 9076707896060143026202) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 30239724216359) (lf 9371783744745506291740) (lf 30239724216359) (lf 30239724216359)) (node (lf 178125984563269) (lf 9372062998708729348180) (lf 178125984563269) (lf 178125984563269)) (node (lf 1056849) (lf 8781559983183671934988) (lf 1056849) (lf 1056849)) (node (lf 3178773) (lf 8560172046994641551398) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155211) (lf 3277139) (lf 8781695129655400267858) (lf 1155211)) (node (lf 11879702697) (lf 8855274917277769089064) (lf 11879702697) (lf 11879702697)) (node (lf 14966972559) (lf 1098966829697499156) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735759) (lf 8781596013080202592270) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243022086335823893) (lf 3539325) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819292339) (lf 9150566940944269787182) (lf 12819292339) (lf 12819292339)) (node (lf 1761367) (lf 1071954578654478386) (lf 1761367) (lf 1761367)) (node (lf 136905775538391) (lf 9002956945263654748180) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 121506572230805) (lf 6420178592157042720796) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980091037) (lf 8043735281518988918842) (lf 16980091037) (lf 16980091037)) (node (lf 9224362949183415074970) (lf 9076464693983683182604) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14020102025498824769596) (lf 9224480007033692536858) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 97318121824421) (lf 9372080982320913285148) (lf 97318121824421) (lf 97318121824421)) (node (lf 1753288) (lf 141302814277665) (lf 1753288) (lf 1753288)) (node (lf 1712289) (lf 9224470992137856385036) (lf 1712289) (lf 1712289)) (node (lf 3359007) (lf 8781695105466144456742) (lf 3359007) (lf 3359007)))) (node (node (node (lf 95118293049483) (lf 3162467) (lf 95118293049483) (lf 95118293049483)) (node (lf 133602945179827) (lf 9150666016837537234984) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432081) (lf 1157540563290570778) (lf 14027432081) (lf 14027432081)) (node (lf 16175194289) (lf 7453178241490100633620) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429708441) (lf 8043483056850111528976) (lf 14429708441) (lf 14429708441)) (node (lf 12416639157) (lf 7822338320538517733428) (lf 12416639157) (lf 12416639157)) (node (lf 5973401625) (lf 945866983227408458) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393817) (lf 8781388854094412939290) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10551960982613844549646) (lf 8043537106642709839900) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819292319) (lf 8855419050058031251528) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 7748371178268217606156) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106302) (lf 7453367401470543560740) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745468555) (lf 7379517371482252951582) (lf 11745468555) (lf 11745468555)) (node (lf 1908937) (lf 882794047046451212) (lf 1908937) (lf 1908937)) (node (lf 66528037642313) (lf 7231817309306648477710) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522857) (lf 9002920932959310135346) (lf 3522857) (lf 3522857)))) (node (node (node (lf 5301854223) (lf 3441009) (lf 5301854223) (lf 5301854223)) (node (lf 93091568025198314593222676) (lf 9372080991117006307372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 133055538446547) (lf 1157536165915082788) (lf 133055538446547) (lf 133055538446547)) (node (lf 68727597867061) (lf 9224110708565712601108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12416393365) (lf 6863008529720864587792) (lf 12416393365) (lf 12416393365)) (node (lf 11585104751533025091610) (lf 8043618185729653817398) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9150562459341049888920) (lf 1157555961688080488) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827377979499) (lf 8560090975604278968346) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1351717) (lf 6863008536317934354460) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 9372062994310682837068) (lf 1564849) (lf 1564849)) (node (lf 14967070927) (lf 7453286323483111211020) (lf 14967070927) (lf 14967070927)) (node (lf 3285391) (lf 9076743930354720194596) (lf 3285391) (lf 3285391))) (node (node (lf 1417381) (lf 7600977379558972555294) (lf 1417381) (lf 1417381)) (node (lf 119860593524939) (lf 1157516373229092878) (lf 119860593524939) (lf 119860593524939)) (node (lf 1117020815994978472) (lf 9076536752677232869390) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506491) (lf 9076707919149887209540) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 1130628) (lf 3440961) (lf 9076743947946906239044) (lf 1130628)) (node (lf 103915460010125) (lf 9371873817837565493278) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 909805195020738574) (lf 44535388921925) (lf 44535388921925)) (node (lf 16980517093) (lf 7748380186566983991310) (lf 16980517093) (lf 16980517093))) (node (node (lf 96217938927759) (lf 3178869) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996995733) (lf 7379517380278345973806) (lf 103915996995733) (lf 103915996995733)) (node (lf 51132995625029) (lf 1157552658589745188) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407238955171892) (lf 8560036929110215540756) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 50031738724379) (lf 8043618164838932889616) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325107) (lf 8043699250522946633782) (lf 12819325107) (lf 12819325107)) (node (lf 52232909905947) (lf 1157560360137310318) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727731871803) (lf 7453367395972985421850) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 9150404801462079504412) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 9150666037728258162766) (lf 1548449) (lf 1548449)) (node (lf 14967038111) (lf 9076599801972504543244) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 9224443983734231646244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342651537) (lf 3195211) (lf 9224317903835385970762) (lf 11342651537)) (node (lf 131404458746023) (lf 9371729708147047514152) (lf 131404458746023) (lf 131404458746023)) (node (lf 52232104534031) (lf 1157516373631746068) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856929871) (lf 8781532962685419290638) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10035389090458612408332) (lf 3187075) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 9002857885867424645268) (lf 8855364992568851546158) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 1157560355305472038) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298276040562678857908) (lf 8781532965983954173972) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 981886983818403978) (lf 8043492068447412797464) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 8389107757) (lf 8043681238323460374586) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 9076437672385918910476) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052860663513306) (lf 9076743924857162055706) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 11678318759) (lf 8043699236229295472668) (lf 11678318759) (lf 11678318759)) (node (lf 112713432342661) (lf 9298239996915272777818) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 8781596011980690964492) (lf 1827025) (lf 1827025)) (node (lf 3424537) (lf 7748542329347709157414) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1269899) (lf 3539285) (lf 9224444009022999085138) (lf 1269899)) (node (lf 16174686381) (lf 9371846801737359360040) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 1157562553120800788) (lf 7583965261) (lf 7583965261)) (node (lf 139654084812974) (lf 9076842997451894620174) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 117108525703317) (lf 3539327) (lf 117108525703317) (lf 117108525703317)) (node (lf 16577454263) (lf 9298276001523035996206) (lf 16577454263) (lf 16577454263)) (node (lf 16577667287) (lf 1157562555134066738) (lf 16577667287) (lf 16577667287)) (node (lf 140204310421719) (lf 9076843000750429503508) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939732) (lf 7526983236581629083676) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4228309039) (lf 9298140900131284402234) (lf 4228309039) (lf 4228309039)) (node (lf 6241869853) (lf 7231817308207136849932) (lf 6241869853) (lf 6241869853)) (node (lf 16980549853) (lf 8560036937906308562980) (lf 16980549853) (lf 16980549853))) (node (node (lf 128104984289447) (lf 6715389548831227346974) (lf 128104984289447) (lf 128104984289447)) (node (lf 1477229061658452036) (lf 1157503178955145228) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1908965) (lf 7231790287708884205582) (lf 1908965) (lf 1908965)) (node (lf 3195173) (lf 9224471006431507546150) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112711552966797) (lf 3342691) (lf 112711552966797) (lf 112711552966797)) (node (lf 133053390684339) (lf 9372080988917983051816) (lf 133053390684339) (lf 133053390684339)) (node (lf 50033618231379) (lf 1098966830100152346) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 9076491719979493965844) (lf 16443662547) (lf 16443662547))) (node (node (lf 14362787992) (lf 7526983229984559317008) (lf 14362787992) (lf 14362787992)) (node (lf 16711622837) (lf 9150512901047276126260) (lf 16711622837) (lf 16711622837)) (node (lf 8120901657) (lf 1157555959674814538) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955257345633878072) (lf 7231871359099246788634) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14966579343) (lf 8043555121041219354652) (lf 14966579343) (lf 14966579343)) (node (lf 516157) (lf 9372026963314640552008) (lf 516157) (lf 516157)) (node (lf 6376087639) (lf 9224110704167666089996) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 9076680879959936892964) (lf 1056895) (lf 1056895))) (node (node (lf 11678351498) (lf 7379535385880762466334) (lf 11678351498) (lf 11678351498)) (node (lf 15638143177) (lf 1157555955514064908) (lf 15638143177) (lf 15638143177)) (node (lf 1621361844068098088) (lf 9002704740385986658318) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457327) (lf 9002956961756329164850) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1613957) (lf 3547567) (lf 9076843027138708570180) (lf 1613957)) (node (lf 61026049777679) (lf 9150566932148176764958) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458444) (lf 945844441963970574) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16174915757) (lf 9224119712466432475150) (lf 16174915757) (lf 16174915757))) (node (node (lf 113810124955787) (lf 3342709) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573461) (lf 8855256906177794457646) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158293) (lf 1157560355171254308) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 9224119715764967358484) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1270064576834289691) (lf 9150503874056812068880) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16845856947) (lf 9150539923744552026166) (lf 16845856947) (lf 16845856947)) (node (lf 50033349713947) (lf 1126035157578367094) (lf 50033349713947) (lf 50033349713947)) (node (lf 67627146502203) (lf 9002893898167406329882) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 125906229502117) (lf 7527109337371195686940) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105529) (lf 9372081009808703979598) (lf 2105529) (lf 2105529)) (node (lf 778333) (lf 8560172032700990390284) (lf 778333) (lf 778333)) (node (lf 3293453) (lf 8560090982201348735014) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92369178460292) (lf 3342667) (lf 9224416983027188301898) (lf 92369178460292)) (node (lf 7583703087) (lf 9371756729744811786280) (lf 7583703087) (lf 7583703087)) (node (lf 16040730831) (lf 1157532866306408468) (lf 16040730831) (lf 16040730831)) (node (lf 62129856700463) (lf 7748542316153569624078) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14026940557) (lf 3309947) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579666835947558) (lf 9150539919346505515054) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 134704470204565) (lf 909824986230177825) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528440148023) (lf 8560199058696801173524) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025429) (lf 8043618169236979400728) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685107357) (lf 9371846811632964010042) (lf 12685107357) (lf 12685107357)) (node (lf 120410684874907) (lf 6567707499954620760076) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052310303523002) (lf 9076843004048964386842) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 26940786663461) (lf 8043735265026314502172) (lf 26940786663461) (lf 26940786663461)) (node (lf 954875284611965060) (lf 9372081016405773746266) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1810641) (lf 8781695091172493295628) (lf 1810641) (lf 1810641)) (node (lf 3244315) (lf 9076707902657212792870) (lf 3244315) (lf 3244315)))) (node (node (node (lf 24740957921293) (lf 3375457) (lf 9224471046013926146158) (lf 24740957921293)) (node (lf 1466419) (lf 8855392010868080934952) (lf 1466419) (lf 1466419)) (node (lf 7583965201) (lf 801729254693158938) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 9076897040647423164430) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 6420169578360718196752) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 7600896326860307644468) (lf 3825655833) (lf 3825655833)) (node (lf 1761491) (lf 1157552660737228868) (lf 1761491) (lf 1761491)) (node (lf 1144050661371822294) (lf 9224443974938138624020) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 34636696870927) (lf 8043492070646436053020) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 9372026955618059157562) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 9002704739286475030540) (lf 6241755165) (lf 6241755165)) (node (lf 69827243729007) (lf 9224119724561060380708) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 11879653541) (lf 7379481342685233922078) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 738678858970333196) (lf 14564270277) (lf 14564270277)) (node (lf 2007269) (lf 8781316789903305113614) (lf 2007269) (lf 2007269)) (node (lf 3162407) (lf 8560172053591711318066) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7527046286980976582788) (lf 3342697) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 29140480991253) (lf 9150404810258172526636) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823505596499) (lf 1125988427864424474) (lf 185823505596499) (lf 185823505596499)) (node (lf 16577880243) (lf 7231862348601457147924) (lf 16577880243) (lf 16577880243))) (node (node (lf 1261038684137005076) (lf 6420241635954756255760) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 9150418326558640242840) (lf 9150539922645040398388) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384921) (lf 1157552661676752978) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238713) (lf 8781397861293667696666) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270365) (lf 7600842270470639566876) (lf 270365) (lf 270365)) (node (lf 499761) (lf 8043708269816829296716) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 7748380185467472363532) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 8781559996377811468324) (lf 2105599) (lf 2105599))) (node (node (lf 11068316686594672459788) (lf 7896044219945569435678) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246156383649867) (lf 1125988426924900364) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905372803273) (lf 6567779558648170446862) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277107) (lf 9003083062545895768114) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 11074183301) (lf 3293509) (lf 9224444001326417690692) (lf 11074183301)) (node (lf 16040468655) (lf 9372026940224896368670) (lf 16040468655) (lf 16040468655)) (node (lf 121509793849541) (lf 1098966829294845966) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980222125) (lf 8560090969007209201678) (lf 16980222125) (lf 16980222125))) (node (node (lf 927837190414786698) (lf 3277175) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 103915996881045) (lf 8043618181331607306286) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530437) (lf 1157522971909570598) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 8560090972305744085012) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 120407060603019) (lf 9372080975723843518480) (lf 120407060603019) (lf 120407060603019)) (node (lf 4094124085) (lf 9298140897932261146678) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 6051171644292049518604) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946306040904549089338) (lf 8560199061995336056858) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1026919682362613892) (lf 8855274910680699322396) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 9298239993616737894484) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 9224254819355742208012) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 9224173768856100552742) (lf 3457297) (lf 3457297)))) (node (node (node (lf 109962438312080) (lf 3162451) (lf 9076897073632771997770) (lf 109962438312080)) (node (lf 7583703081) (lf 9371765736944066543656) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 1044923634168954900) (lf 13893197967) (lf 13893197967)) (node (lf 13503584177088541573166) (lf 9076707889463073259534) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669479) (lf 9298122879135705120814) (lf 135802102669479) (lf 135802102669479)) (node (lf 9002984002601856041108) (lf 945853789087875122) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684412239320891446) (lf 9224281845351552991252) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 85837127663781805736280084) (lf 9372080980121890029592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091061) (lf 8043708259921224646714) (lf 16980091061) (lf 16980091061)) (node (lf 8191345281055680184474) (lf 8559955859918876213260) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619388) (lf 9224443978236673507354) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 57728185999397) (lf 9371927859933582409756) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430101705) (lf 9372081032898448162936) (lf 14430101705) (lf 14430101705)) (node (lf 2105561) (lf 9076870017950147264524) (lf 2105561) (lf 2105561)) (node (lf 3391773) (lf 9002956955159259398182) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1207006484530167821) (lf 3490145) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 168229171789875) (lf 8855419032465845207080) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448465) (lf 909815645750247450) (lf 14027448465) (lf 14027448465)) (node (lf 13577380161131920359472) (lf 6125012668180596998164) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 954862087250813060) (lf 7379400270195359711248) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 3825541145) (lf 9297996781644673400884) (lf 3825541145) (lf 3825541145)) (node (lf 2023639) (lf 1157560357318737988) (lf 2023639) (lf 2023639)) (node (lf 1144050111280234678) (lf 7453223280784909303834) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10551960966121102983182) (lf 9371657643955939688476) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819325087) (lf 9150503904843137646664) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 6567779557548658819084) (lf 16980353243) (lf 16980353243)) (node (lf 140204578889967) (lf 8781451909986754379812) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 15637881001) (lf 7822230222052832739358) (lf 15637881001) (lf 15637881001)) (node (lf 1712329) (lf 747674512614801420) (lf 1712329) (lf 1712329)) (node (lf 16443547813) (lf 6051225688587089690638) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 7748542335944778924082) (lf 3326247) (lf 3326247)))) (node (node (node (lf 25840603766799) (lf 3285391) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661720085) (lf 9150503889449974857772) (lf 33538661720085) (lf 33538661720085)) (node (lf 119861130461395) (lf 1157522971775352868) (lf 119861130461395) (lf 119861130461395)) (node (lf 9224480056519836713138) (lf 8781388850795878055956) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253525) (lf 8043564121643404345360) (lf 1253525) (lf 1253525)) (node (lf 67624193450011) (lf 9372026952319524274228) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 1157560358258262098) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 7231925402294775332890) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 6862999529118679597084) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9298140910026889052236) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6375989279) (lf 9076545758776975998988) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 8560235096289913225252) (lf 3187075) (lf 3187075))) (node (node (lf 1450157) (lf 9297996769550045495326) (lf 1450157) (lf 1450157)) (node (lf 113813212455051) (lf 1157509776159227918) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621449416) (lf 8560027918612425900046) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408183) (lf 8560199085085080240196) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 13490069637) (lf 3424585) (lf 8560235117180634153034) (lf 13490069637)) (node (lf 16040452263) (lf 8043564134837543878696) (lf 16040452263) (lf 16040452263)) (node (lf 13758931085) (lf 725164212334313492) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 9224173755661961019406) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 26939175854093) (lf 3449251) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 8855337970971087274030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 1157540564095877158) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513076) (lf 9224173758960495902740) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 120409073901723) (lf 7379400274593406222360) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074925) (lf 9372026953419035902006) (lf 4094074925) (lf 4094074925)) (node (lf 121510733373595) (lf 7748272099076415275020) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067032763) (lf 9224281848650087874586) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 3154452519) (lf 7527172387765978988572) (lf 3154452519) (lf 3154452519)) (node (lf 178126521434181) (lf 9372081013107238862932) (lf 178126521434181) (lf 178126521434181)) (node (lf 663585) (lf 9002920912068589207564) (lf 663585) (lf 663585)) (node (lf 3277077) (lf 8781532975879558823974) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13624254603) (lf 3293523) (lf 9003056058540317540434) (lf 13624254603)) (node (lf 11879702673) (lf 9150422822457658785832) (lf 11879702673) (lf 11879702673)) (node (lf 16040714383) (lf 1157559254585868308) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735727) (lf 9002956941965119864846) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1243039678521868309) (lf 3359103) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12282388647) (lf 9298140893534214635566) (lf 12282388647) (lf 12282388647)) (node (lf 65427317907539) (lf 1157555958064201778) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775538359) (lf 9076743921558627172372) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 103914386137229) (lf 6641539521041959993372) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228341815) (lf 9150539925943575281722) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956382669815962) (lf 9224038646573628030988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 6567788577942053109796) (lf 16980599029) (lf 16980599029))) (node (node (lf 101716168335525) (lf 6862945487022662680606) (lf 101716168335525) (lf 101716168335525)) (node (lf 1753294) (lf 141303619682337) (lf 1753294) (lf 1753294)) (node (lf 9445732885817342951584) (lf 5682263785514463297550) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408159) (lf 9003056034351061729318) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112710479093899) (lf 3195235) (lf 112710479093899) (lf 112710479093899)) (node (lf 133603213615283) (lf 9298239969427482083368) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948553) (lf 1044923634571608090) (lf 16174948553) (lf 16174948553)) (node (lf 16175145169) (lf 7748326146669990330388) (lf 16175145169) (lf 16175145169))) (node (node (lf 14429905049) (lf 6346391609265000529936) (lf 14429905049) (lf 14429905049)) (node (lf 12416639145) (lf 9150503893848021368884) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 1157540566511796298) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393785) (lf 9002749782979330211866) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671579279) (lf 9371702679952213475356) (lf 10671579279) (lf 10671579279)) (node (lf 17114325175) (lf 9150566955237920948296) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 8560027917512914272268) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 7748515306650433257508) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12550774923) (lf 7527091324072197799966) (lf 12550774923) (lf 12550774923)) (node (lf 128107132035269) (lf 909815644810723340) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 7453178238191565750286) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 9076707909254282559538) (lf 3391789) (lf 3391789)))) (node (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 7822230230848925761582) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 945846087204503585) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 6567788569145960087572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14564139161) (lf 7527091316375616405520) (lf 14564139161) (lf 14564139161)) (node (lf 12685107379) (lf 9371783759039157452854) (lf 12685107379) (lf 12685107379)) (node (lf 1794139) (lf 1157559260223012968) (lf 1794139) (lf 1794139)) (node (lf 69827377979483) (lf 8781451904489196240922) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1315079681447624741) (lf 7527091322972686172188) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1564833) (lf 9372081008709192351820) (lf 1564833) (lf 1564833)) (node (lf 17114587355) (lf 7748434228663000907788) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 9224317882944665042980) (lf 3318163) (lf 3318163))) (node (node (lf 1548461) (lf 7822338308443889827870) (lf 1548461) (lf 1548461)) (node (lf 113263389532298) (lf 801729253887852558) (lf 113263389532298) (lf 113263389532298)) (node (lf 1117024664621220008) (lf 9224110705267177717774) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3522875) (lf 9224281871739832057924) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1155205) (lf 3473729) (lf 9224317900536851087428) (lf 1155205)) (node (lf 12684992677) (lf 8043735266125826129950) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921869) (lf 909815644944941070) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175112365) (lf 8560036925811680657422) (lf 16175112365) (lf 16175112365))) (node (node (lf 113810124972175) (lf 3195253) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460787) (lf 7600878309163263246382) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672045651) (lf 1157555957124677668) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664576213) (lf 8781397857995132813332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 50031738740763) (lf 7527172381168909221904) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001528610995) (lf 8855364996966898057270) (lf 138001528610995) (lf 138001528610995)) (node (lf 52232909840411) (lf 1157562559160598638) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827243630683) (lf 7748515301152875118618) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 95119098552453) (lf 9297978754052024352796) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 9298239990318203011150) (lf 2105533) (lf 2105533)) (node (lf 17114587343) (lf 9224173754562449391628) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 7231925408891845099558) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490135185) (lf 3244363) (lf 8781695125257353756746) (lf 13490135185)) (node (lf 131403384938639) (lf 6715425583125804515368) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 801729254290505748) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856929839) (lf 9002893891570336563214) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9731956877) (lf 3219847) (lf 9731956877) (lf 9731956877)) (node (lf 1499191) (lf 9150512897748741242926) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1157562554328760358) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023543) (lf 9002893894868871446548) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952621706) (lf 7379481339386699038744) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8389107741) (lf 8855337977568157040698) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 9224011624975863758860) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663513274) (lf 9224317877447106904090) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 12215189671) (lf 9150503880653881835548) (lf 12215189671) (lf 12215189671)) (node (lf 117111747289221) (lf 9372026973210245202010) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105567) (lf 9002956940865608237068) (lf 2105567) (lf 2105567)) (node (lf 3473689) (lf 8560199068592405823526) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624369291) (lf 3359063) (lf 9076897078030818508882) (lf 13624369291)) (node (lf 11879653521) (lf 9371864816135868874792) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 738678859909857306) (lf 5436448785) (lf 5436448785)) (node (lf 131957436039342) (lf 9224416950041839468558) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108257235077) (lf 7379382255796850196496) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577388711) (lf 9372062977818008420398) (lf 16577388711) (lf 16577388711)) (node (lf 1777879) (lf 1157536168062566468) (lf 1777879) (lf 1777879)) (node (lf 140204310421687) (lf 9224416953340374351892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8117414157133615939724) (lf 7600770212876601507868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 9371927876426256826426) (lf 4228309023) (lf 4228309023)) (node (lf 8389369941) (lf 7748326142271943819276) (lf 8389369941) (lf 8389369941)) (node (lf 16980353213) (lf 8781397866791225835556) (lf 16980353213) (lf 16980353213))) (node (node (lf 12416524455) (lf 6862963501421172195358) (lf 12416524455) (lf 12416524455)) (node (lf 1477237858288402505) (lf 725160913262510092) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 16443580645) (lf 7453151216593801478158) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 9224480013630762303526) (lf 3260709) (lf 3260709)))) (node (node (node (lf 6346382602072256233604) (lf 3178857) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 133053390700723) (lf 7527055302971760164908) (lf 133053390700723) (lf 133053390700723)) (node (lf 1522266157846528083) (lf 1157559254988521498) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16443662515) (lf 9224065672569438814228) (lf 16443662515) (lf 16443662515))) (node (node (lf 117659959279768) (lf 8043492064049366286352) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416524441) (lf 9371873829932193398836) (lf 12416524441) (lf 12416524441)) (node (lf 14564384981) (lf 1157559258209747018) (lf 14564384981) (lf 14564384981)) (node (lf 136905775554793) (lf 7453232287984164061210) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8191210140627843104910) (lf 9297933718055750565916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 9298276015816687157320) (lf 516153) (lf 516153)) (node (lf 6376087631) (lf 6567788564747913576460) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 9224254832549881741348) (lf 1056893) (lf 1056893))) (node (node (lf 12483657866) (lf 7527109338470707314718) (lf 12483657866) (lf 12483657866)) (node (lf 1663051) (lf 1098966829160628236) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 9076491716680959082510) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3162419) (lf 9224317890641246437426) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 10000375941) (lf 3178821) (lf 9224416979728653418564) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 9298140884738121613342) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249052440094493409292) (lf 1157540562485264398) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980418765) (lf 7231925395697705566222) (lf 16980418765) (lf 16980418765))) (node (node (lf 113811198828687) (lf 3162487) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973625493) (lf 9150404811357684154414) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 1125990077601628196) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 7231925398996240449556) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 87421711769739) (lf 8043708236831480463376) (lf 87421711769739) (lf 87421711769739)) (node (lf 138001260109979) (lf 9371900852629469298742) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694811) (lf 1157562559697469558) (lf 67626072694811) (lf 67626072694811)) (node (lf 13946306041455445885018) (lf 9076680874462378754074) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 810742502202318980) (lf 7600896313666168111132) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1450145) (lf 8855419056655101018196) (lf 1450145) (lf 1450145)) (node (lf 778329) (lf 8781532961585907662860) (lf 778329) (lf 778329)) (node (lf 3375377) (lf 8781451911086266007590) (lf 3375377) (lf 3375377)))) (node (node (node (lf 109961364504708) (lf 3391821) (lf 9003083075740035301450) (lf 109961364504708)) (node (lf 3288703017) (lf 7379517376979811090472) (lf 3288703017) (lf 3288703017)) (node (lf 14027448463) (lf 1157536164841340948) (lf 14027448463) (lf 14027448463)) (node (lf 69826438324303) (lf 8560199055398266290190) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107957927) (lf 9298113871936450363438) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 909824992068845618) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 8781559987581718446100) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51129237069845) (lf 7822338305145354944536) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091067) (lf 7822338323837052616762) (lf 16980091067) (lf 16980091067)) (node (lf 138003407855771) (lf 7231790286609372577804) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 9224416956638909235226) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174565) (lf 8855419025868775440412) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649892996) (lf 9298276037806919712880) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2105565) (lf 9003056020057410568204) (lf 2105565) (lf 2105565)) (node (lf 3277083) (lf 9224281855247157641254) (lf 3277083) (lf 3277083)))) (node (node (node (lf 42333143965709) (lf 3408225) (lf 9224480053213180903534) (lf 42333143965709)) (node (lf 32439284441139) (lf 9150539916047970631720) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 1157522971104264218) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 9224470993237368012814) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 810733705035423876) (lf 6641530507245635469328) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8120639543) (lf 7822257255745224917044) (lf 8120639543) (lf 8120639543)) (node (lf 16577650899) (lf 1157555959272161348) (lf 16577650899) (lf 16577650899)) (node (lf 1144050661371822262) (lf 6125057707475405668378) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52228882915343) (lf 8855148809891132719132) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 9298276008120105762874) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 9076491715581447454732) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227999) (lf 7231925407792333471780) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416524453) (lf 7600842271570151194654) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 1157515273583230988) (lf 15638012101) (lf 15638012101)) (node (lf 1876165) (lf 9002677718788222386190) (lf 1876165) (lf 1876165)) (node (lf 3211559) (lf 8781532982476628590642) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171471) (lf 3211631) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 9371765739143089799212) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 1157562553523453978) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 7453223277486374420500) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330573028833030774804) (lf 7379472327789397770256) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1531963) (lf 9371900851529957670964) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1157555960211685458) (lf 14564368585) (lf 14564368585)) (node (lf 136905641107641) (lf 9002758790178584969242) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270361) (lf 8043564128240474112028) (lf 270361) (lf 270361)) (node (lf 466993) (lf 8043735291414593568844) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 8560036924712169029644) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 9002920925262728740900) (lf 2105597) (lf 2105597))) (node (node (lf 1351112876781576204) (lf 8043618172535514284062) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1486246157188956235) (lf 1157562552583929868) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803241) (lf 7231862345302922264590) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309875) (lf 9076870038840868192306) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 13221666949) (lf 3342661) (lf 9076897070334237114436) (lf 13221666949)) (node (lf 131403519221927) (lf 9372080983420424912926) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980293) (lf 1157559254183215118) (lf 13758980293) (lf 13758980293)) (node (lf 138554573095116) (lf 8781451897892126474254) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 927837191354318991) (lf 3309943) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460773) (lf 8855274920576303972398) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530389) (lf 1157532867514368038) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664461493) (lf 8781451901190661357588) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 120409073885339) (lf 5829873772398985314328) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 9371927874227233570870) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 6567680478356856487948) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204713140467) (lf 8781559990880253329434) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1026919682631049348) (lf 9150422815860589019164) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 9372026969911710318676) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 7748542315054057996300) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 7453367402570055188518) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597722763) (lf 3195219) (lf 9224471026222716846154) (lf 9597722763)) (node (lf 7583703057) (lf 7379535391378320605224) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717199) (lf 1157552657516003348) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666798638) (lf 9224281842053018107918) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (node (lf 16577405111) (lf 9371909855430677545006) (lf 16577405111) (lf 16577405111)) (node (lf 9003002017000365523092) (lf 1157540564901183538) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1684415537855774774) (lf 8560235087493820203028) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 85837127663781805736230924) (lf 6198817663272125448220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12684992669) (lf 9298086856935755857978) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029675162) (lf 8781316788803793485836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 9076897047244492931098) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10920940896786848227366) (lf 9298239962830412316700) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14362984648) (lf 88520082333708) (lf 14362984648) (lf 14362984648)) (node (lf 1777825) (lf 9224443970540092112908) (lf 1777825) (lf 1777825)) (node (lf 3473693) (lf 9076743931454231822374) (lf 3473693) (lf 3473693)))) (node (node (node (lf 86321394720907) (lf 3514795) (lf 86321394720907) (lf 86321394720907)) (node (lf 168229171806259) (lf 9298140890235679752232) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432137) (lf 1157536165243994138) (lf 14027432137) (lf 14027432137)) (node (lf 16175194345) (lf 6567734525950431543316) (lf 16175194345) (lf 16175194345))) (node (node (lf 954862087519248516) (lf 7600761199080276983824) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8120639529) (lf 7822320306140008218676) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 1126007669787672644) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 7748371185964799000602) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844549658) (lf 6862945485923151052828) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325179) (lf 8855392028460266979400) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 7231862344203410636812) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824415) (lf 9076599815166644076580) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8560118009301034123428) (lf 8043591150937750011934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638143177) (lf 1157516373094875148) (lf 15638143177) (lf 15638143177)) (node (lf 15369543845) (lf 6125012664882062114830) (lf 15369543845) (lf 15369543845)) (node (lf 3424553) (lf 8560199075189475590194) (lf 3424553) (lf 3424553)))) (node (node (node (lf 43432789811215) (lf 3309935) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 8043708252224643252268) (lf 64324987297813) (lf 64324987297813)) (node (lf 133055269994707) (lf 882795697723179044) (lf 133055269994707) (lf 133055269994707)) (node (lf 2007157) (lf 9002749779680795328532) (lf 2007157) (lf 2007157))) (node (node (lf 1515673) (lf 7822230214356251344912) (lf 1515673) (lf 1515673)) (node (lf 67623924949019) (lf 9372062981116543303732) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564270233) (lf 1126015366369067090) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 7453286331179692605466) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 7822230220953321111580) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9371927886321861476428) (lf 1564861) (lf 1564861)) (node (lf 8523603999) (lf 9224119711366920847372) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 8781596025174830497828) (lf 3219847) (lf 3219847))) (node (node (lf 12684992677) (lf 9371783745845017919518) (lf 12684992677) (lf 12684992677)) (node (lf 120410282221707) (lf 738678859104550926) (lf 120410282221707) (lf 120410282221707)) (node (lf 1117024664621449384) (lf 8781388847497343172622) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359035) (lf 8781560013969997512772) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 11342651525) (lf 3457353) (lf 8781596046065551425610) (lf 11342651525)) (node (lf 12819226767) (lf 8855220874082240544808) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 738678859507204116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138553767592108) (lf 7453367389375915655182) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 44531361898509) (lf 3473785) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 9150485876150976970798) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1157552658723962918) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618382004) (lf 7453367392674450538516) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 837756402579759242) (lf 8043483061248158040088) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4094074909) (lf 9298276005921082507318) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139035) (lf 8559928838321111941132) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578857147) (lf 8560235090792355086362) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 3691323431) (lf 7822320292945868685340) (lf 3691323431) (lf 3691323431)) (node (lf 178126521466949) (lf 9372026971011221946454) (lf 178126521466949) (lf 178126521466949)) (node (lf 106390194915959185433296928) (lf 9076707888363561631756) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293461) (lf 9002893904764476096550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403045515) (lf 3342675) (lf 9224416987425234813010) (lf 10403045515)) (node (lf 16174686383) (lf 9297996775047603634216) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 1107974028952256532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191861423) (lf 9076743918260092289038) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1243039680132481045) (lf 3383707) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 135801968418983) (lf 9371927869829187059758) (lf 135801968418983) (lf 135801968418983)) (node (lf 1540282755513507922) (lf 1157559256599134258) (lf 1540282755513507922) (lf 1540282755513507922)) (node (lf 140204444672215) (lf 9224317874148572020756) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 121508719730837) (lf 6715326497336932417564) (lf 121508719730837) (lf 121508719730837)) (node (lf 4228341807) (lf 9298113878533520130106) (lf 4228341807) (lf 4228341807)) (node (lf 6241869909) (lf 6051225687487578062860) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245757) (lf 7231871364596804927524) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 11342766245) (lf 7379454321087469649950) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 134151224172660) (lf 1646665) (lf 1646665)) (node (lf 2900074) (lf 6051198666989325418510) (lf 2900074) (lf 2900074)) (node (lf 3473695) (lf 9224416963235979001894) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112710479126669) (lf 3228003) (lf 112710479126669) (lf 112710479126669)) (node (lf 133603213631667) (lf 9372026945722454507560) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027399313) (lf 1157552657918656538) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464106941382832) (lf 8559982885914686996500) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14429905055) (lf 6715326490739862650896) (lf 14429905055) (lf 14429905055)) (node (lf 12416639129) (lf 9371864822732938641460) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 1044946171204288545) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955258445950943320) (lf 9076536759274302636058) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12819095707) (lf 6715389547731715719196) (lf 12819095707) (lf 12819095707)) (node (lf 12819226783) (lf 9298140907827865796680) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 8781388846397831544844) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 8560172045895129923620) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12550791307) (lf 8043600158137004769310) (lf 12550791307) (lf 12550791307)) (node (lf 14564270277) (lf 945844441829752844) (lf 14564270277) (lf 14564270277)) (node (lf 62129453998121) (lf 7748326143371455447054) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457325) (lf 9224281861844227407922) (lf 3457325) (lf 3457325)))) (node (node (node (lf 87420906365067) (lf 3482023) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 8043591159733843034158) (lf 101716973740181) (lf 101716973740181)) (node (lf 48933972369477) (lf 945846092506480676) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 7231871355800711905300) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 8043600150440423374864) (lf 1269787) (lf 1269787)) (node (lf 138001394393267) (lf 8855337975369133785142) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 1157560359734657128) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827377979451) (lf 9002812833374113513498) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 160531650773029) (lf 7822239228152575868956) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105535) (lf 9150539936938691559502) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 8560090967907697573900) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 8781695104366632828964) (lf 3350935) (lf 3350935))) (node (node (lf 1417357) (lf 8043699237328807100446) (lf 1417357) (lf 1417357)) (node (lf 119860459298954) (lf 1157522970298957838) (lf 119860459298954) (lf 119860459298954)) (node (lf 8255299691) (lf 6567788565847425204238) (lf 8255299691) (lf 8255299691)) (node (lf 3350935) (lf 8560235113882099269700) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1220741) (lf 3506497) (lf 8781695121958818873412) (lf 1220741)) (node (lf 11611185293) (lf 8043744273325080887326) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 909805198712061966) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517069) (lf 9002758783581515202574) (lf 16980517069) (lf 16980517069))) (node (node (lf 113811198713999) (lf 3277173) (lf 113811198713999) (lf 113811198713999)) (node (lf 99517816152213) (lf 7822239238048180518958) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135158341) (lf 1098968479837356068) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 9002758786880050085908) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1270064574955225115) (lf 7600977371862391160848) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16845889723) (lf 9150512902146787754038) (lf 16845889723) (lf 16845889723)) (node (lf 67626341195803) (lf 1157560360539963508) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243630651) (lf 8560172040397571784730) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 99517145063557) (lf 9371765730346996776988) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515697) (lf 9372026966613175435342) (lf 1515697) (lf 1515697)) (node (lf 14966972575) (lf 7453367388276404027404) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 7453286337776762372134) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13490266257) (lf 3260747) (lf 9003056054142271029322) (lf 13490266257)) (node (lf 8781505959783715618958) (lf 7822230227550390878248) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61029271330831) (lf 1157522970701611028) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574799) (lf 9076680867865308987406) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026940559) (lf 3244411) (lf 14026940559) (lf 14026940559)) (node (lf 34638307680295) (lf 9298086850338686091310) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330671253) (lf 882803394304573490) (lf 121510330671253) (lf 121510330671253)) (node (lf 69827109511255) (lf 9224254823753788719124) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 12685107381) (lf 9150485882748046737466) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356763) (lf 6051198665889813790732) (lf 138003676356763) (lf 138003676356763)) (node (lf 1144052860663316666) (lf 8781695098869074690074) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 12215238823) (lf 8043708243428550230044) (lf 12215238823) (lf 12215238823)) (node (lf 125907840311429) (lf 9298276025712291807322) (lf 125907840311429) (lf 125907840311429)) (node (lf 1826977) (lf 9076743917160580661260) (lf 1826977) (lf 1826977)) (node (lf 3490073) (lf 8781559997477323096102) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1663115) (lf 3391835) (lf 9224444021117626990696) (lf 1663115)) (node (lf 16174686377) (lf 9371873823335123632168) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 747686059164614682) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788145326) (lf 9003083042754686468110) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 117110136316053) (lf 8043465042451602014224) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 9372080992216517935150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038163) (lf 945863684692525124) (lf 14967038163) (lf 14967038163)) (node (lf 135805995245751) (lf 9003083046053221351444) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414157133615890572) (lf 7822131141761518780444) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8523341879) (lf 9150666026733141884986) (lf 8523341879) (lf 8523341879)) (node (lf 6241820701) (lf 8559982881516640485388) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345000124) (lf 9002758795676143108132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521160359) (lf 8043555122140730982430) (lf 128105521160359) (lf 128105521160359)) (node (lf 12101532535098593321028) (lf 1157506477490077708) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 15638241477) (lf 7748299121773691174926) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 7453367409167124955186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7527046280383705464964) (lf 3211625) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 6863008545114027376684) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 1107974029354909722) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846348531) (lf 6125057704176870785044) (lf 16846348531) (lf 16846348531))) (node (node (lf 14362787998) (lf 8043537100045640073232) (lf 14362787998) (lf 14362787998)) (node (lf 16711622825) (lf 8043735278220454035508) (lf 16711622825) (lf 16711622825)) (node (lf 14564384969) (lf 1157560357721391178) (lf 14564384969) (lf 14564384969)) (node (lf 136905775554777) (lf 7748380193164053757978) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1318945) (lf 6862972507520915324956) (lf 1318945) (lf 1318945)) (node (lf 516145) (lf 9372062992111659581512) (lf 516145) (lf 516145)) (node (lf 8523604059) (lf 7231871351402665394188) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 7748542328248197529636) (lf 1056889) (lf 1056889))) (node (node (lf 12483674250) (lf 7600896314765679738910) (lf 12483674250) (lf 12483674250)) (node (lf 58829979623499) (lf 1157559254048997388) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598065704) (lf 9224065669270903930894) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195187) (lf 8781695112063214223410) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 11074117765) (lf 3227973) (lf 9003083072441500418116) (lf 11074117765)) (node (lf 11879702695) (lf 9371927861033094037534) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 1157552657113350158) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980418733) (lf 7453286324582622838798) (lf 16980418733) (lf 16980418733))) (node (node (lf 783713206245908618) (lf 3211639) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702591025317) (lf 9297978763947629002798) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 1157562554194542628) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205941) (lf 7453286327881157722132) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120407194837147) (lf 9371873810140984098832) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845856923) (lf 9371909859828724056118) (lf 16845856923) (lf 16845856923)) (node (lf 67626072629275) (lf 5460875833932270125068) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445884986) (lf 9224254827052323602458) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1026919682631073957) (lf 7822257242551085383708) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 9150566961834990714964) (lf 2105521) (lf 2105521)) (node (lf 778321) (lf 9002893890470824935436) (lf 778321) (lf 778321)) (node (lf 3408145) (lf 9002812839971183280166) (lf 3408145) (lf 3408145)))) (node (node (node (lf 109962438246532) (lf 3457357) (lf 9076870052035007725642) (lf 109962438246532)) (node (lf 3288702993) (lf 8855256902879259574312) (lf 3288702993) (lf 3288702993)) (node (lf 14966972619) (lf 945844442366623764) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324271) (lf 8781559984283183562766) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 12416639155) (lf 9371900848231422787630) (lf 12416639155) (lf 12416639155)) (node (lf 8117540287063797563540) (lf 909824989921361970) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1684415537923154006) (lf 9002920916466635718676) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 33537051025421) (lf 9371873814539030609944) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 8043699252721969889338) (lf 12685058221) (lf 12685058221)) (node (lf 138003407790235) (lf 7453151215494289850380) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084829) (lf 9003083049351756234778) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276696404100) (lf 9372063014101892137072) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1810593) (lf 9076842996352382992396) (lf 1810593) (lf 1810593)) (node (lf 3293467) (lf 8560235097389424853030) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378133375436881971) (lf 9298113868637915480104) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 882794047985975322) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 9224480000436622770190) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 954848893111279748) (lf 6715317483540607893520) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3825639449) (lf 8043618184630142189620) (lf 3825639449) (lf 3825639449)) (node (lf 16577716439) (lf 1098986072023400516) (lf 16577716439) (lf 16577716439)) (node (lf 1117028513516011702) (lf 6567779565245240213530) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52231030431771) (lf 9150296715071022415900) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 9372062984415078187066) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 9224065668171392303116) (lf 14832853205) (lf 14832853205)) (node (lf 115457138711704186634616894) (lf 7453286336677250744356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15637749925) (lf 8043564129339985739806) (lf 15637749925) (lf 15637749925)) (node (lf 1646789) (lf 747674506507853836) (lf 1646789) (lf 1646789)) (node (lf 1876133) (lf 9076464695083194810382) (lf 1876133) (lf 1876133)) (node (lf 3260711) (lf 9002893911361545863218) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2080514063) (lf 3244399) (lf 2080514063) (lf 2080514063)) (node (lf 64324987412501) (lf 8043618180232095678508) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605092925651) (lf 1157516374705487908) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 7748371182666264117268) (lf 16846315699) (lf 16846315699))) (node (node (lf 1261056277933719577) (lf 7600833256674315042832) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 67624059232283) (lf 9150548929844295155764) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711885013) (lf 1098993768604794962) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 9076545766473557393434) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270353) (lf 8855220867485170778140) (lf 270353) (lf 270353)) (node (lf 1056825) (lf 9150539935839179931724) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 8781397853597086302220) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 9076707901557701165092) (lf 2105593) (lf 2105593))) (node (node (lf 11068316686594672459788) (lf 8855274911780210950174) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246157188972619) (lf 725160913396727822) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789159081) (lf 7453223274187839537166) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326259) (lf 9224443991430813040690) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 13221798021) (lf 3375433) (lf 9224471022924181962820) (lf 13221798021)) (node (lf 12819226791) (lf 7379481348182792060968) (lf 12819226791) (lf 12819226791)) (node (lf 14832738507) (lf 1157560353694859278) (lf 14832738507) (lf 14832738507)) (node (lf 138554573095084) (lf 9002812826777043746830) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 927837191354310794) (lf 3408249) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702322458773) (lf 9297996778346138517550) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510330785989) (lf 1157536166049300518) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664330421) (lf 9002812830075578630164) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102815008776331) (lf 6715317487938654404632) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124061) (lf 9150666024534118629430) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439131) (lf 7231763265011608305676) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067229403) (lf 9002920919765170602010) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1368103) (lf 9297996768450533867548) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 9298276022413756923988) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056857) (lf 8560199054298754662412) (lf 1056857) (lf 1056857)) (node (lf 3522833) (lf 7748515307749944885286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10403029131) (lf 3227987) (lf 9224480033421971603530) (lf 10403029131)) (node (lf 11879702701) (lf 8043618178033072422952) (lf 11879702701) (lf 11879702701)) (node (lf 16040845519) (lf 1157555956050935828) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538449985582) (lf 8560235084195285319694) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801187861) (lf 3506557) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841255) (lf 8855419035764380090414) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834291348) (lf 1157552659529269298) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204444672243) (lf 8781596016378737475604) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 103914386186389) (lf 6346391615862070296604) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091053) (lf 9371873833230728282170) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029609626) (lf 9002677717688710758412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227422780) (lf 9224470999834437779482) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10920940896786848227364) (lf 9372026939125384740892) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1687752) (lf 88521021857818) (lf 1687752) (lf 1687752)) (node (lf 2105553) (lf 9076897039547911536652) (lf 2105553) (lf 2105553)) (node (lf 3490077) (lf 9224317884044176670758) (lf 3490077) (lf 3490077)))) (node (node (node (lf 112709673787531) (lf 3539297) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816619602099) (lf 9371927866530652176424) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948557) (lf 945844442769276954) (lf 16174948557) (lf 16174948557)) (node (lf 16175194321) (lf 7231817312605183361044) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282224793) (lf 7822122127965194256400) (lf 12282224793) (lf 12282224793)) (node (lf 8120639513) (lf 9150485879449511854132) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 1157562556342026308) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 8560027925209495666714) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86441664369572614550798350) (lf 7822176177757792567324) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 9150539933640156676168) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 7453223273088327909388) (lf 14832804045) (lf 14832804045)) (node (lf 140204578824383) (lf 9224173767756588924964) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12550791341) (lf 6863008537417445982238) (lf 12550791341) (lf 12550791341)) (node (lf 1777865) (lf 801729253753634828) (lf 1777865) (lf 1777865)) (node (lf 1908841) (lf 6567734522651896659982) (lf 1908841) (lf 1908841)) (node (lf 3457321) (lf 8781560004074392862770) (lf 3457321) (lf 3457321)))) (node (node (node (lf 43433863553039) (lf 3408241) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 9372026947921477763116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133055538430163) (lf 1157532867380150308) (lf 133055538430163) (lf 133055538430163)) (node (lf 68727597867093) (lf 9076536755975767752724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1777817) (lf 8043591143241168617488) (lf 1777817) (lf 1777817)) (node (lf 11584834534455804051482) (lf 9372080995515052818484) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711884953) (lf 1157562557281550418) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 7748434236359582302234) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 8043591149838238384156) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9372026965513663807564) (lf 1564857) (lf 1564857)) (node (lf 14967070935) (lf 7231925394598193938444) (lf 14967070935) (lf 14967070935)) (node (lf 3252619) (lf 9002956954059747770404) (lf 3252619) (lf 3252619))) (node (node (lf 11611185293) (lf 8043681222930297585694) (lf 11611185293) (lf 11611185293)) (node (lf 120410416439435) (lf 1157515273717448718) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992018976014504) (lf 9002749776382260445198) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3391803) (lf 9002920942854914785348) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 13490135173) (lf 3490121) (lf 9002956974950468698186) (lf 13490135173)) (node (lf 16040583343) (lf 9150368779262130241576) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 1157515274120101908) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7748515294555805351950) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9002839869819446395028) (lf 9371846805035894243374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319253) (lf 1157555957258895398) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150688575524852891828) (lf 7748515297854340235284) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 981871590655615114) (lf 6862900447727854010392) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 8389107765) (lf 9372062982216054931510) (lf 8389107765) (lf 8389107765)) (node (lf 122610245066955) (lf 8781289767206029213708) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578660539) (lf 8781596019677272358938) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1324087980348211239) (lf 8043681221830785957916) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9372081014206750490710) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 9224281840953506480140) (lf 1827037) (lf 1827037)) (node (lf 3326229) (lf 9076680881059448520742) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171595) (lf 3391829) (lf 9003083080138081812562) (lf 1171595)) (node (lf 11879686313) (lf 9371783751342576058408) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157560354097512468) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 9224317870850037137422) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1243039680132513813) (lf 3408255) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16577388723) (lf 9150666020136072118318) (lf 16577388723) (lf 16577388723)) (node (lf 14564384979) (lf 1107983375673507890) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672183) (lf 8781695095570539806740) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6936696433977169445004) (lf 6862900449926877265948) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4228341791) (lf 8855419042361449857082) (lf 4228341791) (lf 4228341791)) (node (lf 6241869901) (lf 6125012663782550487052) (lf 6241869901) (lf 6241869901)) (node (lf 16980599005) (lf 7453232293481722200100) (lf 16980599005) (lf 16980599005))) (node (node (lf 128104447402149) (lf 8043537107742221467678) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 137449759055994) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 6124985643284297842702) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 9003083055948826001446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 3260771) (lf 112711552868493) (lf 112711552868493)) (node (lf 102266796671155) (lf 9298275998224501112872) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948497) (lf 1071945232335880218) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 8781343814799604269076) (lf 16577896691) (lf 16577896691))) (node (node (lf 12215107736) (lf 6862900443329807499280) (lf 12215107736) (lf 12215107736)) (node (lf 16711622839) (lf 7822347327737772490804) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1044946172882255946) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 9224110711864247484442) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14966579355) (lf 6862963500321660567580) (lf 14966579355) (lf 14966579355)) (node (lf 17114325167) (lf 9371927884122838220872) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 9002749775282748817420) (lf 14832738461) (lf 14832738461)) (node (lf 9445881518900173848766) (lf 8781532974780047196196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102266259734666) (lf 9150404802561591132190) (lf 102266259734666) (lf 102266259734666)) (node (lf 15638012101) (lf 1157540562351046668) (lf 15638012101) (lf 15638012101)) (node (lf 66527500509225) (lf 8559982882616152113166) (lf 66527500509225) (lf 66527500509225)) (node (lf 3506477) (lf 8560235103986494619698) (lf 3506477) (lf 3506477)))) (node (node (node (lf 96216999387275) (lf 3506545) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025331) (lf 9150395804158429397038) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610195) (lf 945846090358997028) (lf 64327403610195) (lf 64327403610195)) (node (lf 1675407239156768820) (lf 7453232284685629177876) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 32437673631771) (lf 9150404794865009737744) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 9150485880549023481910) (lf 12685107355) (lf 12685107355)) (node (lf 52232909905995) (lf 1157562558757945448) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732002907) (lf 9076599809669085937690) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 160532187643941) (lf 8043600157037493141532) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548473) (lf 9298140911126400680014) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 8781451896792614846476) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 9003056033251550101540) (lf 3416479) (lf 3416479))) (node (node (lf 97318390243469) (lf 8043708244528061857822) (lf 97318390243469) (lf 97318390243469)) (node (lf 119860593516682) (lf 882794047180668942) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449960523) (lf 7231871352502177021966) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 8781596042767016542276) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p36973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d42634c7050df22d0a5a9c40716a5303620f90748efb1df440a43f787ee1f4e3b6876b0cde0c2c392477b8efa1f4a1fbc3f70ee21dbc3b6876b18d2199c391872520d2190c36586cd09f60bb425c82a504421dec8598019181931a61fb81970ee21db43b5838b06fa0b1c63485bf0c82190c39182210b4a0df41c8816507ee16b466084310a65330626580e698d30fdc3b8876b0c820fdc3b8876d0ed631a439390d10c8531a61fb84310b5a16944128532989b002c0014b198ee21dbc2ee85df162d209633685c08fd31dc43b586408ef700645fe4775912220921fbc1970ee21db43b585b30b5a0e2c1be83f70e4e1c8c2df86610cce19b433782c70eea12b43f48cbd196a32a424386150c2e1de420081e903ae31cc1ce88130ef61f1c0be819b033a2a1a3f4c2ed16320bb43b8876f0eda185430b8779080207a462687e919121f943b987c102fa06a42fa9076989b426c6458c4d213e203445187e4989b1f3c63b477585da1dd465a8b1999e233cc84f87e50ee61f043b8876d0c2e1de40f48c810eef09b40c0477585da43343ba883710761ddc3bd88250fda1fa4626909f0ee21db430a90c908022c6465885ff07d9313666090910ef2322a3f4d0a119791dd617690cd0eea1fa465e82a91a0d1fa662682a918d21fa48648ce68fd317fc285846908f6122c61f8015076210041f688250eee1de43f49091191531363b7876b1982432458c846b0d561ab45d4477585da43341be819707160b1c869906d08d6119c8648b190eea33942858c64963332c42858c4c8eeb1dc43b682550fce1dd444786b50d6619dc84586211631434e3b7876d1982341c63490c919ce142c58890b9162543460eb8616a19b065c1be838b058e32ec6808d03055209543f387ed0eea1dec447883b144e41b468187710ede1acc36b8ad119f141b625c8b0b879e0ee2513cced1a021dbc3b585b30b5a12b4666848708ce2c2c3538b0c87ef1db43b5906d07ee433486885bf0e4a0c2c5134a4f890e2c72526c77d0f91289e2e58cb51952065c3b7876d0b6616b41c7838b070a12b465e84870b9e170c639829b196e07540d78a27149e19e452650d1a19a0fdc83684fb0ee21db42e086610cde32d465e8ca9090e11a44198773101a1854867c401073943362d685a520da14cc865c5cd21931dc43b68b3ca18f1dcc3e08180a18b121c861c46921830e7485fd06f10651de63b8876d0ef11e664518798a17b04a40844b058c6218a458250bb897211aa85cc6790cee42de12990b108d142ae424883a90bf217c2de4b1d8b7a11a442fc85f107321cc41c477983f2185a1fbd06d0b5a169429990ab0cc2199c390877919e233b40cb837d071e2c741fb8433044e079a58eccf30552065c125837d07160b1c1db8b1d0dae0f646754b1d8ee21dbc3b58b1f162e189c5834ad1879a17ca3bcc5bf0b5a169429984fb0ee21db43bc861508020fc420a8cd120b211ac4198773101a0e64512c3bd076d1de62d685a50a6616fc568819704960df41c582c70ef11f3e243839c8ef313ec58e877910221f3c2df87710ede1db402381e503ce08240cf81a90bea2894234883b0ef61fb4128826d0c2a07e42008415073a31da512c24b0ee21db41c583850c2a07e420a829b14492c763b7876d0fd620e41288b1d08d142b63bc883908d52b4627d82a91a0e2b44126804703ca42b43bc883908d2121c2458cd3187e42d600a8002a15b07a43e281f90302322a59ec4150c292b461548d071a0613ec3b8876f0ed62b448568469107220ec3bc877b10be1fb41298b3d169e2d1c31085bc967b1dc43b6876b0cf216f45a8862116912cee3b7876d167619e459e50ad88f6121c669801707622b4e1fa800295a3341c125876f0eda0e2c1c28c8b0536424413687ed15a22b4c3bd8677107611a2855d06d09f61dbc3b6876b0e4a0bb42e090ad054a0aa43668cf3215611a42e585cf1076341c645877b0fda4242859c46b04aa42c641d88490fd942b63b7876b04aa1f943f687730ef61f0441d90b108d642b425c86caa163172c2e785c319e23204675826d215f06bc0bf50ad84aa1fb43bd883b08d211ac0cb824b06fa0e2c16390ab0496065c3b7876b071e0e2c1c285cb0b9a173c2e1829b03aa289483b8a310d4e28ca512c38b071e065c0ea848718ee41ec1368a24a157172c2e68d07090e334a836c1970eda1dac1c5837d0cda14a4392830b20d20b1c83650a98552422e2de908b04a9429e0088002963b19ec33e8b1ca14b000c0ed8194a14704a405f50a19a0e427e1548254a13b217c2de509b84da424484cc1810fca425e45187c0a12b4244849d08b0b7942461368252a11f415c412508d8b7a094c845c85f211321cc3f55087880241e2842c6ad158941d683a83eea1070fb4840d071073141fe4248828a0fb31e40d78ce0a0f731dc0d78ccaa0f341d41f65077991206bc67d4a598ee21dbc3b58a6114b218a450f5075a0be2092839c3ed073a41c6410906f91462032836c5b70b4a132c1dc83bb01c6039c21e808b20d7007c00150698ede1dac26686caa0cf1dc43b58ab7157a189c1f750658252014a831c00520c300d4001505f8eee417642e85bca0b7132c23c505989720eea82bc89110b91f3645287cca0ab1dc43b5821b0c85414e3b8876f0bbe17745785051871e0e2c827c1a103a9) (ReplayFast.packedGroup 6 0x19dc2588b0c8b370c942a686e30e72225c248c8b1115d11be3b8876d0c2a185c178876b0ede2c7c58d8b210ec216b41c88385092228cc16a823308de02bc2cd87d50dc6225c44c877f0f0222bc43c86530b26112c39c8901064a017c57d47d58ed61dbc58f84d709962c3a2cdc46f015e1db43b5876f163e2c841c583850cea19e45648779054511be3b5876f163e124451982d508c21db41788b210ec243dc89d846f0ed61dc458d82330ede2c7c16a82f10ec206dc3ea87d70f021e0c43c87a50ca6166c223844b01e22c044808025125111be3b0876d0ed62c843b78b1f05e211842488a3305aa43dc58684d7161e11bc2e050f78cee136c2a286e3091e43dc44b513b89221dc43b686150802185c0f482f10ed61dbc58f8b21161a44ec61a849f093a33ec6658679227b27841ce513b8ede1dc42fa50c78b7a431c42c50f9872e278640a8a4d0301204e3e387c99092204a3bec7c90efa0e72248c7710eda185c3b5876f163e2c841c5883f0b8219c48728ac90cf21dc43b6861703fa2782178c2f109222eee2e5883f8cc61702248c4910ed61dbc58f876d16421dc458d85db14660e2c41f861721ca2b2433c8cbd0bb22c0401080290ef21dac3b78b1f0eda2c845648679191209ac61d80cd000601644f0483f89221dac3b88b1b0ede2c7c2ec8b010bb628cc3b68b210b5a0e441c583850b9e0a6c013802100522b2448089290cf20b440b782350896138c65e8c8904d630ec07887a3019a1e048958791028a0124051449185e21dac3b88b1b0ede2c7c2ec8b010bb628cc2eb838f071619c413284910b9e07540108841034d12463b8876d0c2e00840ed800285e31dac3b88b1b0ede2c7c2ec8b010eda0bc424886170c2a20fc20d839f0eda1dac590876f163e2c3433b89e0907f1dac3b88b1b0ede2c7c2ec8b010bb628cc2d985ad07160e14256883f004200a40c182a3019e44b487c449189221dac3b88b1b0ede2c7c2ec8b010bb628cc2eb838f071616fc2e781d50042069c132884183ba000a248c2f10ed61dc458d876f163e176458085db14661db459087610b6616b41c58385092217342e784ad05362c340148ac90cee136c2a28929063e0b445dd8739016a22e407887a98f0e1ea2248c2f10ed61dc458d876f163e176458085db14661db459087610b5a0e441c583850c2e18548728ac90cf20c7c41f839508360e7c58684db0a8a1ce445987811082124405780b715f7051c4c3483f8ed61dbc58f876d16422b2433c8cf10ee22c6c2ec8b010bb628cc2d985ad095a33445868489101b008401480d318750bc63b8876d0b96185c30a840122761704332876b0ede2c7c3b88b1b0bb22c042ed8a330b6600a449484e305ae009c480844b046a05bc33a876d16421d842d68391070a203434484af159202bc18f80f10f421e8c3bf87810fe222bc3c8880304ee1ce439980a306e615342a0804905e2261c58a8afb022a0512406c76b0ede2c7c27182d70ee22c6c225816f0cea176c51985d90eda2c843b0838b070a1a8c58681830a8a0a6405780f10f421e8c3d3877f0f021e1441f884f113e1244247859d0dbe0e6425d86b5101a228c446513b8ee21dac58d876f163e17641e78b00a2730084001513799fe33842848cea987f30fc36b8c34a26b040c3818c6ca2671e840785127873231962de880d17cf228c42c4a91800e000a536c0f301bd27865f3876b0b6e16b41c8838f070a44cc6328145130e449c001803f182a444405689e1120203fc025807315f629b40eb8a90a24f44cc6328be70ed616b41c28391028a261c0949126a2671dac1c58385225a30ec0218003001232241518ac904d632f4898c30904bd44be3db8785116e1ce2896c0072257010c0015129870a0df41fb8310a24f001c61d51218cda4482186c66f061a0992892c03d0249448e0ad811ea107101c84151218eda1dac391852d07ed447e26583baa23b00f4001511b84ea060288cc7710eda185288bc76b0b0a16ea089c5550226051208bc353022e059288ac5ed0de9259688a8319062a259288ac95f0646265a889c76709ae158c2ce50fda1fa04d2888c37d0b4a0592088c1110005443e0b9832b069e0e4a881d1030a65442e01b8002a20b15e48859104a21b0e7c2ab841ca217153c2a883b0a213307c60e8392a20f20041b95105889e0f2c2dd510388e611d43368536a2031e1c42b50ff8f02226287ec59d0f6622c442650fb91621f6a87cc1730abe018c0a250f7916220fa429c78510a6167287ac3230a9207bc20687df1063215441850f38fba21f445a48bb917a22ea878cf7b0a163dc2877c8b10fe143b608590eb906e1eae44887aa98eb31dc63a8392a1d3171c1d74bcd8be21bd25e5cbcd17960e4a646cc8d191e0e4a873c6670b8143960c190e3865e0a6a870c5c30b81437e197823f0725308e6108c23072543763ab8642a1b719bc2e050d98eea20da455c8491155434e19290d2a1af1d4c36947f5917a1fd286ac30b03cd434e3b2854d06e604d440090cd91621eca864c37310f621f440250a1906e426e44888a6a0db174c2e04845917a21125d5c2970329216e42d85bc96a31dc43b6876b171618a45c24a398b6e0e441c7805f01591c2e3b6876b16a21c04383870b175528d63b8876f147628d42ec8a3898d319a48344b518eda1dac6348b450dfe)) (q (ReplayFast.packedGroup 6 0xe2c1c28119011200248bc82a30cea1b8a044c099005e000c3b5876f0ee22ebc26b876d176215340b58b870ec20224509856f0b3a11140c583cf07e902263b8876b0b4a0e4406b806306760d0c5a58ac10112045a08cc3910ed61dbc3b88baf09ae21343c7876d176215340b58761005200745b184490b3a444c050856f174a01b45098119222103663b5877110021db45d8832502d61dbc5d7876101b2036c5098063059a0d141b980f30ed61dc43dd816b170e1dbc5d785b707220e3c40c91771222008c05686df0bf601b461a8be1025205428bbc7710ed608c4117822914ba29dc560801d178f076400148198ee21dac0128029122208c452e409b8f761e843b5877102d62e1c3b78baf0b6e0e441c791771262026c2c684d7173a036406d8a1300c60d140ac806d015a24443b587710ede2ebc04d84df16c6135c5ce87a122ee24c416888010eda2ec4192816b0ec2036406d8a1300c60d141b982310052297204dc76b0ee21dbc5d787a122ee24c4168876d176219e444b878f02d61d843718819016e2e548bc800301361b7c488917b178e028a8bdcb870ee21dac222844903162d8c1cf83f4978f1dc43b5822f045229dc0ec8ac08dbf008c0128a4281370e443b587710ede2ebc3d0917712622064168876d176219e43b088970dbe20043dd832502d62e1c2db838f0252054c5ce80d901b6284c031834502a20dcc036809b178d054e42687bb0eda1dac3b88bb10a9a05ac5c3876f175e1d842db8391071e1aac03180d7142615bc2ce815300da02745e3c0ad122120663b5876f0ee22ebc168876d176219e43b088970dc61e848bb893104ce2f1c0798c3b103245e600f801d148520663b6876f0d3a20643b58771175e45e41ca85d122f60e7c5b18a430046244422483c2a2f71dac3b8818b075a01340128910a2f3172c5bc4bc7970e03cc5e3517785a205ac27180b101d945d60b6854d0162457261fcc3f187545ce3b7876b057a19ac366514f82da453a8b8c76f0eda126c331869890070dcc07788030f47226c3d1516f991230ec1358cbca2db200c1b9516b8e062e928b4c5c70be5459e3b8876b0c8545960b680f10146458e3d1889b0f2103265ca80c915e52e1e00287d887eb1dc43b585b70b5a0e441c78385083a0fd4020804507e62e94056814522222e1c48889b7142601d40808bf2a2c321543d3515f8082000a8aec32502690c7e33c831ea27f0b443714a438ee21dac52185d9227d290e3b8876b14862d8a564c7710ede2b228abd1571095456e2ce87938f46226c42747838f061e4a8acc00701a9455e45e87b8823304640015155808e000a8a9c0f31265454600a83b0a29f03c458d8134911f2294447514d87220eec070808b021a44428a5cc730ee71dcc3e0817ca293119c8588250a28f16dc1c8838f076e00b402a80810159450e3b7876b228545163b7876b07160df4163865f2287134c365514181e6038a409c813073544fe2ef8a5ca277174c0c94a438bb6290a060c76f0eda030c060869ca26733942848d08a11f0f7c1d65069873a1e5e409817e8f0f1e1c3cb4b798ede1db42d985ad0d361a7433184ae96ef17243b8876f037e17d25b8c2a900c52c7e632839c90b321642de4add89ae1b8a522c5bd211e0faa0c5c7710eda2c7c56e82670eda1dc430d81e90ed61dbc5bc8b7b16ee16cc2d6818b0cee2dc452291190b7e170c2e684ad22661b5c2ec906919a643e46455133990644f46654a458eda1dc40fc861a83172b743b687710c361dac3b78b7916ee44cc0c1818b148a176c2fa8cfa95bb1db43b8861b0ed61dbc5bc8b7b16ee2b74598867903f244ce3b687710c3607a464491190b86173467d8cd10bb2176c87bc39916eb204c0be4b318ee21db458fc5cb0c292c6e3d988b10f412c563c1887a961b2cc43818b7496031dc43b785f5005217ca44ec76f0ed61b32351c6e3078e227443e881c8d3b1a8c2df869c9593170c2f94a33800a000a4c3c38f07160754494c00900051f6601c80028fab02bc25b47858f0e1f623c0c3b301cd1b6e006800289b700ec001446f808a000a178c0a30f221e043d180ee80c71dac3b78b1f0eda2c843b885b70b6616b41c5838505e2018c2df85cd0b9e170c2e586cd177233f467d86db0cee19e436c8b0d159212dc06580c9053602bc063898704ca24a42a6832501e21e843bf87b3026a012400181db008e107430d40638ed61dbc58f87710eda16cc2d6861508de018c26d84df09c62c345808929073e03cc257406388de1dc43b686150ed61dbc58f8b210ec216cc2d685a500c602bc3c286750cee19e45868ac9095a031c06484151252261c0b6854d064a1f543bf87b3115e04cc39b80fd0a662c5428687d78a1e336a3eac76b0ede2c7c16b816d22651e16178876b0ede2c7c3b88b1b0eda2c843b087850fae261a3c2c063015e0bc43b5876f163e1d843ea86e3112e227c3bf8785115e1e9c5198929161f05b40784afb846a112c3294a338eda1dac5908761018603045868ac90a8a0c7e18f87388fab0b5c168892901822b22031c46f0ee21db430a86170ed616b41c883850faa28cc4c38063028d28ce178876b0ede2c7c3b88b1b0eda2c843b087d78a9a0c9439c859b115e0db416a82d70efe28cc49488770ca600a42238b008fab1dac3b78b1f0eda2c842d985ad0cea) (q (ReplayFast.packedGroup 6 0x3c411987a710aa21fc32944df8a8e1db43b5876f176602245b484470bb2137c1e2881d10fa1e942ca8bb90d4602bc36e893305ae03c236ec76b0eda151c044876f17662da42ec859501e61a8e0118cfb19061db43b5838b070a1a8a2cac0890eda1dac5b484470ede2ecc26f85d9078a207c42a889f0a8e008c3b8876107160e142f985c70b2a0a8c323913f15ed16563b787710be6171c1dc80230b6616b426584ad000e03cc06791470005151e2e787788977132c1dc444380461db43b5876f17660e2c1c28c3f18760a8c60f917315ee09b461342d58ee21dbc2e185f480bf02cc2a3914e80bb008c3b6876b0ede2ecc04483910b6e16cc2d6838f0b2a164c225844312262dec0568027004a017c02e804914c624cc53c89b905aa0c848a780b309751a8e61a82a304ea2bda119c0890eda1dac119823514c6009c489464780461db43b5876f176616cc2d6838b070a0a8c25b8af70cf62e6a25dc0af096e2e6a1e3c76d0ed62e2c0448ac70c561db43b58b8b0ee22b1c323807718210bc642a8794859b08d4225809e8047008c2eb85cb0cea1db43b5876f17661dc43b082cd078e24cc16b84e30dc6226444d887905e2175c044876d0ed61d8457d8912878f008c2e58b0085e3009c2fa418b8ede062a166c76f0046172c0c5c7710be5008e1c289310b5a0e4401181470286035e01b8a3280471dac3b689b902d61dbc5d9808900460b5c27180d70bb2176c5b48a63004e06244898049046a112c17840d78eda1dac3b78bb30046138c16b8a3f1371008e011876d0ed626e40b589310cea1dbc5d980890ec224cc0c58025005206244898a63009208d422585db05aa028c06b8795099621545cf889f15b9062e498876b0eda26e433a876f176602243b08b69088e176426f818b14c608cc16a86e31132226c43c865283171dac3b68933003a000c02180390f65035e3b6876b0b6616b42578a131735008e3b5876d137205ac49886750ede2ecc0448761072a062c1e78b69088e176426f8c3519d61a8c1e3836506da0b3416a82d7102e207c40d8b2114c624cc45e88551136008c3dc889f0f22244c06d80d70dba028c5cf8a15025212ec0aa4a3f82d619d43b086e3113e21543d380ee8d47111c2ec84df0d45284e61a8ccb091233aa4dbcad30a6126ce0238a909333197c4c3c5c50b8124c60c48039126125c62e98baa92a705ac192891092631b6c0c449118a9a44bc8ae41898312135a457c4cb01c11f6e00587da831717448b8418983162a440c447b790aa1eda400c65f0b8106262e5818b100206240014897879e00c20c4c189002e2de2400c3850b961dbc3b6838b1662170433282990d3a20045bc48198cca1702400c3a500051fc62e885c083d707ac4d98999020a254a0f5c1eb13ea04045a247db879e0eb23ddc5cb0b811ece5f08c5d025230d23bfc01b00051b7e331905a831700fc0c545fb8eda1dac393456f8eda1dac2d685a50a6e14cc33687248317062c26bc7710eda0fd62e586168687432432942d1879e00ba13cc0890ede1dac5a785db147d07ae08180ff141d062e02385a50b6e07648b3843d076e0f3c2db85ad083a2cc20a9c76b12e21db43b58ac7157a44d454c4151820631b208cc43d076d032664e8cfd055232da060c3cf075d02263b8876b0b6e16b41c8838f070a2e1c04489b7028e051400380c901822cc4001803d07ea02b4089c3cf005903261c28b870b5a0e443b58771011226dc0a38007019205143b68bb1000604440898b4b174a1c0c3938d0881930e145c385ad07221dac3b88089136e051c3b68bb10ede2ebc33b86790191032e12b8310813311b425740898eda1dac3b88bb1064a15340b5876f175e1d841c5838501121dfc3d988af01320c7c39c873715e619d433b82a3172a02bc065813301fa054453b80030dee1db43b58771176216b42d2804703b604620a8c76d0ed61dc45d8854d02d602243bf87b3071602643b0876f175e22bc18f8af3070a0c9439c8675054602bc8ae8677172a032c5c385b707220e3c025891101b202b204cc76d0ee2173c04c861482332d2c29b916a81331dc43b5876d17621dbc5d7832501121dfc457854d0ec21ce433b8b95013200245c3839f07ea000a06cc03f00050266044877f115e1db43b5877117620c942a6876f175e1d8404c8b950cee1ce204dc5d5075d0266044877f115e1db43b58771176215343b78baf0ec2026406c809b063e2bca06cc009170e1dc43b5876f175e16dc1c8838f148617ec5f08129005e317488e80ac813705e4044877f0fb61dac3b88183037a073c53b81190eda1dac3b88bb1064a2e1c2db8391071e02b4488804b045e07aa04cc00902f202243bf87f10f661db43b5877117620c942a6816b170e1dbc5d785b707220e3c8ae80d915e6026448880ad013606f40e78119807e261a04dc7710ede00c452185fb018e30d204cc7710ed60264025809b14ed036633c82d104f1026e0048183005d02263b5877102d61dbc5d787a1011224c427182d701dd022644b8b870ed61dbc3b88baf0ec203645ce84d70112244436f80f30046009452e85fb05aa2f8461a86e10252054a044c76b0ede1dc45d780d9173a45dc04482d502322972044c76b0ee2026c57980d9173a03cc400816b0eda1dac3b88bb1064a1d8444b876f175e135c8bb8373109a) (ReplayFast.packedGroup 6 0x5660b4815892271dac489493182ee24c222ec17708b9026e00b809a92e3004c4b842cd82de0b32099c54302652bee3b48afa822f05c408b445588aa4432608c2e121c92d463158b50828705cc0a140ad82ee02b20a0c173028104fe0b9813e828b05cc0a2465d8ee2197237ac76f0de91d7e3b5875e8de71dbc37946f18ede1bc2377c76f0ddd05960b881648ebb1dac3ae475b8ed61d6a3acc76b0eb11d1e3b68746974300e45d04be7808e0ffa53cc72d0e5120261b9859d220220223ffc7ff06e5229e1b9880b1011224601a80a500cd217621d83ba907716f4845886110ba2124448883b114e29e42354a95807a2a525dcc50917630fbc5d7d0d908d521be2de905710dd2c062d985ad0b4a0e2c1c284b7054611dc5808262975b17fc1f548bd8bfa22f25d5c2c715692e9601f9138974712e4517487b88961674428887d10f62bea569c3091709188e316862301111b7601f86dc91572b4c1ff47eb858a2e720bdccb519e209543f588730f8a151c0bd8c8090531c4c4558828974307f40f24b9f85762e7610c81a6945b28b41fb4b9b8bba28d2558c5fd0c02338a385c7710eda2ac43854b9581be1b1c0704a5d87ee1a8e187876d0ed61a8a51fca3f14c61db43b58a5c971732ec1548d02970b056c8924a2d8eda1dac1878a2d0e4d2d6e27d82ed216505ee136817a9407280c039890e960f1dbc3b68b650df62d6a4efcb0713be01d447f4b838dae1aca5bac52b07fd2da633b8aae96c71db43b585290e45224e4398892915321cc45440c5800603140704aa58ee21dbc50c8aa50bb62a8a5b0c76f0ed632746518ca50e96022456285db14452d6600c8c9c948f1dbc3b5862b041632746518ca50e9602245c485db148d2a6e64e8ca31936325c65285090e96295a516c52f07ed28861548a2c943f0e2c1c282990ee21dbc3b68b83170a2b8433c916e942f1dbc54d8a21143e176450b47c18b7a2f9c3e04b4b800e12da3ebcb4b0fae31625a5c50d0a12315252bc76f0ed602245d485db14ad2d1e65d8c37199a3404642848d04de43e2560cac11831296e3b8876d01122e8c37e8b3e936b290c31489b514a528465218a2d0c52296c5298c9b0a1a31224dac7710eda18a437d8a61142226d40808c5c968b22444374b378bfa1d2c2868af6966b17f43a58af6964b1d2c3894b2198c230dc85e8be2963331b462190bd17d92c06184853695ff31746708afd8c02143c1f74af78e26417c4534af38a1a28ba529c7710ede2d645d085df14a52a6e3b8876f15352b760d7817c95a7046c04b4ac797122a943148b82953b0aec0734a7794861dc43b78a610dfa28d45a385df164929863b8876f0eda29da52dc7710eda06643148a5b0df6294a521c76f0ed602245218a610bba2d9a510c5db0bba2a7250dc76d0ed6288c51086fb14352a6e55f8a1d0bbe2a6a560c37d07160b1c6088bf9182e2ff43a58b70956b056c0734ab187e21852544c15b02491c1e3808707004528be42f846a945b1dc43b78a2d16322bf42ed8afe945b1dc43b78a2f146217645164a618ede1dac5218a60917b1d2c31b46a98ede1dac45e8ab10d521a9c5444ab18ed61dbc45e80630d562ad254ac15b012d21b6452886c81930e2c1be82c70192018a431c8630b7929e6356871294ef2eb452d85df16c1298e38487030045297651f8b810dfa2dfa51fc76d0ed62ccc59b86fb166925be3b58023157a1c0c54c49078c4e2ada478c401148905460a8862b8c6218ac04441518ee2054c3138a9512de1c240a848e391e2241c03d88e2942b06f464f48f39426239403d88f2942701d403b89ce939b1dc43b58a03140218a44e649b98a1e180483c49338b5a16cc25b838b070a0a8c3b78c2d19c2339c6628c7919ca09d424686d715d503c60b580b305a603c2349c6850d261702498c2410159244e2bd875e917b2a348428ab08c6718cc2ed86b0913303e4069481d857209941a980de902f11542a885ba8ca31da4328445d88ba02b23dcc76d05c61a34378414782e6051a3d9c66b08f11e9e19287368f2b002c2e3908e8f2717341d646478b9a0ec226fc59d22ae0562099c16b062e040c099439182de01342a58134831705ac190804b026903b6331849f08ed017616b84e30b3a1e4c0764023870a0e2c2d685b307221dac3b6802300ba062c01f84df096e1e543238b9b028e26e405b8af712520a8a26fc76b0eda454c02e803f09be2a44323c05d007e062c0118c3b0006002432344df8316008c3b6876b072216cc2d68385015e12dc3ca814709bd1e56002906100b91a8e333872483171a8c1ef86a30b8e062a351c76d0ed61dbc5d980890f2a1a8c2ec85db16d244e453146a38f2a1e9c351801700051e9e85a8795807e01723bcc5cd075d1b7610c81e68b2b15bc2fd44df973602cc4dc44438ee21dbc1e69168878f2dd41cd405d89be0f6402e4233801a1f6202ec4df0a8e008c3b6876b0ede2ecc04485b30b5a0e3c1c5838500ba0a8c3518af70bb6298c0ea83cf0052110c25b8933016a2e6a02ec4df0eda1dac3b78bb3011201742ed8a630a8e0e3c1c580210ed61db401389130052075401183910b4a0e141be80030466414415d83c705360ecc8a680cc8467037c021816480bb02bc26f876d0ed6454c3b6876b0ede2ecc27183cf00ba1db43b5876f17660b5c5dc80890ec2)))) (q (q (ReplayFast.packedGroup 6 0x185430b89a919c6432c6668b8b242a28540cb8cbb03d210041c5837d243a340c1638a2719da198c68087710eda16fc30b81e920e2151c6424a27999a1dbc3b68a2708f6121c2448d01186e1a7414b82672435289e2308ccd073a48644088d05107219845134a15993e28540d1521d98d2199c32f8ced1a0a34042439218942b32ec0f484010ede1db450a8d010cc2198c6828ced243211ec34e82670306486e8368c84a4330e7440a88110fde20e412a8a6308d128560f48a14a42f09b48344a15a0e228546425215a2ce48548338c9ea42b459c4d48ce3219633343328d010b7e1db43b88615080219c46768487073a2054526861703d207e4642817d035206bc85cc2d519f12e2e8b385bf0eda1dc430a89a919c6432c666861703d2100415281a7171619943388d0119da121c1ce8815149a07e40238c850006446c0038c369717327c152876f0ed62e2c5c4c4d30da12ae63b7876d0ed62af455c8abb0dfa42e24d4cb8922ce16dc1f285a5087a26a41db4b8987ca1dc43b685bf0c2a16dc2d68b89083a484e00580d897131dc43b685bf03fa185a4d4c3e50b7e1db43b886150c2e16dc2d683cf125f07f420e490f90b621842f348c181ba02523b0cb15118105be3b7876b0ec216b41c280891712243c497816f0896028416b84e30f220bc43d18373161e0c94057814713512afe31587710ede1dac55f8627158948460d781a90346327a907c03b08320fea906c179035241dc65081a3034a0a940bc87710eda100430d81e907160e1430a85bf03ae0764001800718760a8c13190c91979482e3b8876d0c3607641fd52098c7e1d7a903c2df0de505060a081450662034a881c5a90b4213c42759102a40b156c1958144a407153c29b520186ba0592600cbff180216ea2f1c6d70bc547fe36a86b2a3fb00240ca51fb877a0ee28fcc491220d469e15291a6a3ef11ec27d8476a3eb0a940d251f3837e0692296c52d235546fe29691bea3e3161c0b251ef82ca037a8f6c32f046e0e4a8f5cd31091a36925efcbdf17ba0e4a62ccc5918ae0e4a86ec22321b947a636b85e6a3cf073c2e491e5801206428f1c2a9033d47862438682a3bf0a9445851dd8552094233fc6d70cfd476e2438e86a3b303cc06951d788a20eda8eac1bf0345474e1448260a3a3142c82e85bd0eea42ac88651cf9892228a8e6c4fb08d1472e25c8466a39317240e783d90bed471e23391c5877a12e41dc50e987be43a2847d08f07dd46b6265911f0772113c8d651c388020fb28e0c4cb08e946b61dc91ab07aa46b28dfc4cb235501ae035800100d146f6336847708ea12fc8d651bb885646428dcca4d02f9244e394872506b6244a8dbc2df0de146d621583d1076d46ce1e784baa363107c88f4c2d877a30b28d7c1d30de146b628a85210b7546ae3368478a353119c41b88330eea41bc1f59099072d469e1338250a34b1e2c02951a387de468686c8468a33f422412a519d8392068a0e1c2150386068a8cdc48b08cd46663308986a203142c8805197a1b20fba8cac47b0183002c060519385ae20228c8c3c9076d43a600590e8a31f10043ca518d87b20eda8c5c7bf06e546263df87f8a30f0f641dc5185879a0ee28c1c5f70be60b9c8c0c4e90de145fe2e385c0a2fb03cc8bdc007006145e61368250a2ef0f3c1db5171854a06a40d2516f84ce45ae36b8680a2d3307c2de515d837a06928abc7ed04a1454e0de8190a29b142c83c5147883e291289fc26f04a1305e2ea8c16a26b0a4c0ca512f8e2a17023aac7550c8106e60dc81a2a22b06f40c65113837a068a616cc2d076d444642c9097034606a40be510d91460fbc624c4b91891442e28583b70772107c25c910187de436445150fd8352068a87cd0ab0f8d439611281a2a1bf0ef41cc50d388760eda864c26b20d9429e245826f229142661de908f883e0eda842c489179941c6136906da1320942833c2bb034d417e84083ea806f00dc85347f18cc21fc282bc6d7196f216c44786b298db121c2334c5581e6033a624c41f077530b620f83ea983f42ac2334c17802e06525e6d0c108cd2dd6330906c936f0fac83883969223003c88548b18cde0992455c66f04c5229628583ee9147142c235489b8c9e2c5442748998aa226da0a8c4fb02a105ae0b590fc912f17fc8334887808a22aa02ec16d00b9220e0b589108b371d942cd405f89ba017a43ec16b21a521ce0228b7481e313740784867800e226242ac00b112d0b4600582d08f4f1d943d3431f8ece0c7a424c76f2229207e17090de90171dbc5e646e38ece1b8a370c7670dc104d60b581348e9f1d8c3a747518ec61d42399c7650e65028e0b780a2813f05bc04f46538ed2194a075c16d01d503be0b680ee8e6b1d9439a47398eca1ce2398c7650e611cde3b287368c9f1da432747fb90161fea3f0c80b0fc11ff642a881e8f7f21543df47ef8ffa1fba3d8c7fd0f611e7e3fe879e8f5f21243d7479d90921e723c5c8490f1520be43e882e8fc721f43f147dd90fa1f7240dc89b1035211e4588846905b22c441647f791621fda432c873110d1eb643987ac8f3721cc3cd4861914a219a42bc8a31105214645188648b7b21842de459d90ae1672427c8510b392136427859c909721342ce4807909616721b9c80706e52016402837282ab05a40aa415782d2055a050c16f0141) (ReplayFast.packedGroup 6 0x339a0ccc6d70b7a427442d907f1126218435784b907720ef42f3819907d6325a3ebc7d70ee21db42df896f0c2d241e06c843c8faf16fc3b687710c2a054c668841519ca26a4363862b08024862363c5bf0eda1dc430a86c70ef310548b383cf0b6e16941db8779087a0e9406c477980161de2363c7d7034e0a940d1815313521dc43b685bf0c2e07a430a876f0b6616b44838a1119a21b1c669874b1436335c561866d0cde12b46088aab0cfa29fa363ccd10eda16cc2d68c690cce19ac3638cc9095a335c65483bb15060fc455c86fb1566118c5564a1b942233443a586d719ae332c3378b77195241c463b4a118cc2197c66b874b19a5241e3eb81a3034e054c3b8876d0b7e185c3b7876b00462b144838cd112df07f40c449078cea19e4540825918211f5e0a985bf0eda1dc430a876f0ed616cc2d687d700462b14483896f18d2197c50d876b0b5a169420a84430a622af489b876f0ed62b1451c808892df1dbc3b587d7158a02240a9896f19a6110c51c8cfc92df241c3b7876b0fae2b1404481530b7e1db43b8861514221054221896f019228e62ec83cf153d25be3b585ad0b4a19943388531157a25bc8998cf092df1dbc3b58ac5004619e436b8a8119fe096c4b74a118ede1dac56280230b6616b450886650ce2286e66884ad16d1284664a838b06fa0b1c5b88ca8920f1f5c0a9838b06fa199c3378a11058e32546548b7119a51f5e0a989a90ee21dbc3b685b30b5a0e2c1be87d70cc219b4333866f058e284464a8ca919a612b466882a9120e2a3433b8a8e942316fc3b687710c2a110c20a86670cc226a42008a1114363282508ca1b194632745088c9694370fdc44bc043061e079a3ebc153135216fc3b687710c2a10043eb866b0cca225c66b8d0d1a1210542218ce919fe28462ff86d7157e291244bc9a90fae19ac3388aaf02a616fc3b687710c2a16b42d285fd0e96334c20a8ce70a6214242de907f112d1f5e0a985b70b6616b42d2838b06fa286c8a28a11058e31a41dd83b914721f5c64a8ca919a22a0c219801918012a0e66485ad0b4a3314298850915711f5e2df876d0ee218548b385b70b5a16941c2837d082a0e8c21e8531223a0c443eb8a930dfa2aea51cc3cf19ad286e0a989a90ee21dbc3b68ab70972134c2658a87151a2a2c547862714722a1466b83b30886286c5414ab782a61dbc3b586a90da20ee41e78cd2950f054c4d485bf0eda1dc430a85ad0b4a12e426984cb155e292c3a58a3919a6105467385310a122aea525cca51a1a0aa46614a3993522abc0a985bf0eda1dc430a85ad0b4a1d2c37d8cd3082a14c42358ab7143f42ac50a4a1b8bb233fa4e6c7710ede290c3148b911496177c5aa4907961218a454341538a8e054a16ac22b19e2122461d422b890e1234618417b89a60eea0b7c4d30771054e0b781530b7e486c90a83950ede1dac1c2837d008e079c0bd8a1b05aa08ac1888b890ce614ac4398003097616cc2d683b3169611ca115c1a7008e079c3338a2d0e42328c64e8be70d520ecc50b417b82a60e2c1be822b0cce05ec0d182c684570a9490d85bf0eda1dc430b804702a648540f48a11077610cc50f81a3120e0064115416f82a616fc3b687712436485430b816f139a07e40238a1b143f284489c83b894231b1c2658672939b05bc0a98667139a069c0bdc153054a16b41ca85b3242a19b425685bf0eda1dc430a86172436106460881a903d210041c281f9008e079c176830f028a05ec1de83b90972036c0688a11191232f48648c3a94230e3c1c5838506fa284424390852212485c6134a11996a32048648c3082f7287c508817a943f43dc6444a11890e0e5c40a8a4d0fde05f412a8c72939b1dc43b685bf0c2e0e2c1be82c703f2286a013c027076d05be4d4862b02a6486c90a87710eda16fc30b82d5034605bc3368667139a28b42d683950b6612b43b78c9d1946328464d8bf90dae121c2198b7c939b16b41ca85b3095a1dbc1c58385041607e46498c6f193a328c6508c9b05361e0613686d7090e2baa0b7c1a305aa054c2df876d0ee2185490d8419242a26a430b81e9070a0df43c08547008e079c188816f08661dbc3b589cd14070a945c449cd8456082c483cbfd17ee41c460a422b992631bc8388ca082df011c0f3862b0ed60edc5a88be7110e046c51c89cd00060d2400f8007143e18a41158a0302dd1e064d491670ce6151c3b7876b07160e141be829b008e079c188887308662b041058c9318de32746528ca3194209b436b874b15e9054e2df876d0ee2185490d8419242a26a430b85ad070a19ac337867102a60fc41f9843303f2079c90e825d04b605140d38a1b05aa241c3c0837d0b4a0594508820b193a26d46524a1198322844607478186fa16940b287809437069c3b8876f071e0e2c0ea83d90be5241e2d683950b6612b43b7876d05aa2d844838a1b155e121c83bcaab155a19e453d4aaf99e61d2c67b4a1b9a1241dc50d49078ed6008c5408a23155e19f483b4153a436011c91041518ee218ac0a8890702a5488633885a50cde16b41ff921f8a6a487618481e6a4370e543b8876d0b7e185c30a85b70b5a24ba90cc5ff148948561ca87710eda16fc30b86150b6e16b449785bf17171db43b88615083206225bcca91144f0e2c1c2829916f1285631085bc9353459c2df876d0ee2)) (q (ReplayFast.packedGroup 6 0x32d48b98c9a82a7450c6694151890e45a2031c1512196018c3b7876b0b5a16941c7838b070a0df42a380470b82079c0f187bb05da18441fe84fb02a6189463a8c890efe322c634889d0d96320415284b921661aa490f8c728eff13ec02381e705da1aa459a8c8e8d5313ec02381e705da4354516852918e631bc64081a70ade0a943f682548c4b054c0a8804700c617040f1861107fa13ec1fd843303d2079c17685c30f76151c865876f0ed616cc2d6838b070a0df43128c150efe1b2c68386a9054a2cd468490d50a520a6c1638cbd095a068c864880d07711aa60d386a9041632823bfccfb08663054023838f071612e41d984cb0efe0a940d381d51942082c50b477f89f6079c17685ad0b4a33c48598cbd0616487a312c5b702a2011c03185c103c618441fd843307fa13ec0f481e705da170c2a390cb0b6616b42d2862519963004483817d0f86218444780190efe32541dc81a709720a945c18cd318d20af466490b31951241e0d4907b034632523bfc76f0ed60ef41d985e70d961b5c669462582a60e3c3bc85b702a2011c03185c103c618441fd8433015a0ff427d81e903ce0bb43dd854721960e141be86250a5214ac18885b30b5a0e2c1c28003000e0a8c25b826108ea036c1d98033035205f43e38a4d0f5e241c58c462582a6054402380630b82078c30883fd0b861eec86585b30b5a12b427d81e303d21dfc243856f0f8e060413389a90b7a18bc312808893531dbc3b690768eff33ac0f181e90efe05f40d481af0346326a2b7d0ab0f9215ba3bfc7c5211229343bf8cf7120f17f4431477f83ce0bb486a862ba12232d2232c48708c9054e0a8804700c617040f1861107fa13ec0f481e70ef21eec2a390cb22ce33346428d01120e05f43e387af0f9242ac0a98ced0adf121c1cd91c508c9054e27d82ed0a562a44590415180c6459c3b8876d0b6e16b42d285470b8217342e58779083a186c0f4815117c6338c6668c851a02101c483817d0f8e1f241cc839d077a123461b800702a505463b8876d00c617042e685b70b5a1de420e861b03d2151c8b3876b0b4a0e14315877f0086076c01f81450e4a15bc21e8151033228fc5f68cd7142233a23bfc1a30352069c15281e705da1dfc44b921d0332422c8a588588eff079c0d185b70b4a0e141be877f087a26a45cf831093531db43b585ad0b4a1c8c29984cb174a0ee23bfd139076d1de60fe803903c518ae4d4862b0a8e018c2e085c3071e0e2c0ea85cb0b9a459c3b8876d0b6e16cc2d685a5083a186c0f4877f087a1de45a889b5139a082c1fb8c19181230045f98bc30a6e143c2038b6a939b325c6378ca10bfe19e486349b5912e010c90e9143148e2b023bfc62b0ede1dac1c5837d007e1dfc36589b5243a2eaa4daca1b07720ef44da83f7192a325c64e85ff143a21624dac76b0ede1b2c2d685a5033214dc23c85ad0b4a14dc50d838f0716075454d88590b7a425c83f817d035e2bfc67f477f807e079c3bf84b9071e0e2c0ea89b5112e12ec54889cd19c2332c5f08ceb186a288e2039084939b16cc2d684b71486273431485ad0b4a14c416a8a53198a33242848cd6936b0edc01f838f071607542d685a5070a051400180070546288c89483f704c206645808537145e036c4da8085006528be6708c5d221633aa4dac5b30b5a12dc4e689b505aa335a511c5b30b5a12dc1c7838b070a0df464a8c9d1942308c24689cc8eff00fc1d9877f012526a603185c10b9617342e1854722ce26a401f81e303d207f4511841f01261dfc1db4a23871e0e2c0ea8a2319c2332c50c8be094471dbc3b58a17154a0ef41d986cb1436288c6738c9719ca1b5c0d78a589447288c84b8a1d15ba3252511c5ff10b1287684b906f02fa0e640d7840717a9286e1c7838b070a0df463a8c79179628662ff8a11880e29124d4c38f071607542db85a5087a0edc1de89a918f22fdc6418425154926a64d487790ee21db43b58a11154a2aa45538aa3199633ec3108677110d284650881af192e10945fc4a1199c2109460749a98ee21dac5118a1d0c4e28624b7c5cf0b81241e8b381a9242242e2478c4911095221e632839a8faf47142f34779957e1dc43b7876b158d1dce284846a8d8f142451744438d62224c84e406380c616fc3b687710ef218520a9c907076d0326849825080c71dc43b685bf0c2e18542db85ad125e018c0d181a9034e0a943eb81530ee21db42df861703d207e40238c7703ce05f4176825d0f8a32a4844826d049d018e363815313521dc43b685bf0c2e18542db85b30b5a16941c2837d00c632540fe820b083a300451680470866079c91088870621018e3eb89a90b7e1db43b8861522ce1dbc3b585ad0b4a105422180630cd619bc3388531033203246518c9d192e329464d86d70e9614245d440638b7e1db43b88615082a26a4363862b0802459c0318667033203245228c96833317fc5588ce88193110c2df876d0ee2185420a80c90ee21db42df861703d207e442c907d0ee631e2031c5bf0eda1dc430a8443082a1f5c4d486c70c5610043b7838b06fa0b1c03186290c5e25bc0cc8cb1192e338415486d7162d06664d485bf0eda1dc430a84010d8e1f5c20a844300c618ac3178a44819316fc3b687710c2a26a4363862b11e1018e1c5837d058e18ac04480c900c618940cc896f948a) (q (ReplayFast.packedGroup 6 0x2dc52843a180461dc43b685b70b5a186c30b83a108391c1e01180630ee21db42db85ad03ba075c30d8617074228cc20e46f98ee21dbc3b686f914c61bec5a48b4d0bb628f237cc76d14b61be42ed8a550dfa28da37cc76f0eda2e9c37e8b408d5321bc45e467b8ede1dac5d48a63169d15be3008a44872f18ac2b7802300c61dc43b7876d0ed60e5c6628ce70dae2d945b386fd0df22c9c2de81d70f92203430d43978c5615bc2eb876f0ed618041cb8cd30a8e1b5c5b3885b0e96218466685e720aa41ec64a43978c0215bc33a86f70046018c3b8876f0eda1dac2d685a507160e142a3867b0dae2d945b385bd0dfa2c1c3e48b270a6e075c184861b0536100456b867d072d19ee3b8876d0b7a1f241cc8401080e186c0fe8be88c57173403187710eda19ec30b81d70c5519ee2e686f70046018c3b8876d0b5a16942e0861703ae1aa42988471077115be2eb80230d5e3394300867b10c6417442c8a4d0eea41bc2b7870719a217348e191188e0f1dc43b68399080248344e6861a8adf008c67280630ee21db427d862b0a12075c678861b0c2e10042df85cd08ee15bc668462b94c61db43b5862a8d5f172c37b802300c61db43b585ad0b4a135c2e081d70cc614c43548a630c551aa63b6876b16462d7c37e8b5c8cf7151c644462b96561bec594456f88f60e5a0a9c7610c9d008e2a390cb00461fa4666856f19ae17f43548c770ee21db44318a4d02a616fc30b81e92236011c5488c2a82a7432c3f48023199a15bc66b85fd0d52018c10485c10b8618ac3a581528c57332c42d888f10da1fa46668637083e0eec25c81530c4b1b5c357462384da431a2b7c0230ade1aa48658c770eda1dac84e88592112425c31185bf0e4a0bb484887d31951188e35490cb18ee1dc43b6861703d21f4c3bb8ca88adf1aa4865802318ee1fa466686750ee21dac1c583850c461dfc2fd87d309f60fc4294829b19520eec664826d097211ac5708a1f15c9008e3f486a90cf6173c023889d00460edc1dd83fb17ce0ef425c84010c2213ec1cc81e5102a20443e482ed0fde20e42328c810b7a28743e9862a804716b486585b30d5219d444e84ad0cf6173c02385c300c61fa4104838f06fa107c2198227032e1e040f4861103ae1dfc1fe84fb0046189450e84870ade1f1c3838c850bfa323a312c5bd10b215bc84b8c810eee1892011c76f0ed6203c2de856f19da32046758cf3155e1b5c86380230cfa2e62407ca1d090e15bc3e38875142e1c1e88d818116761c1c50d4781871e0df43f480630866089c2d690cb0b661aa433a889d095a19ec2e785bf008e170c3b8876f0eda186c0f2840107e217ec3c09173061227846328a1d090e203c67c8d031a0a318436b850d171d203e2fe880e93c319d41ce8a9105a9203e3b8876f0ed633dc67f8d0d090e1b5c1ce8b9917221f2450a4781883e08248a1880f168a0e2c33a838505361dbc50b8a2713c233e46768d030f0232ea513c76f19ee33fc68687811985278645e85fd13c233ca407c80f20ba0e742438a1d99da17f467b489d8cf616fc35490cb113a011c25d86750766241c0014a17990a322c45e8c8e920f16cc2d68007096e11d244ec67b0b7e2d8c02387e9241e0edc1fd8be710e60ef4200861109f60e6400181e5101e1f2400382ed0f562c64590870b8bfa16f233dc5470d52227438587710eda185c0f486150802170433d890707320e741de8487076e33dc1f885fa920f241c354876d0ee21854200861703d21c2c44e85c10cf6011c40a8811149a20e488d818104da286c3e98cb5090e285a50dca911885285e8e685fa920f1aa43b687710c2a100430b81e90e1622741c2838f0b8219ec1c5837d1902323424385fb073a0fc440883bb1072472a33dc6f70bfa241c335867b190227862438b1e8cf71dbc3b6876b0b7a21643e49097073a0604243867b0cfa2abc5d949078b7a21643e49097073a121c64087771969227638587710eda185c0f4861508021aa42a385c10cda19c426583b9077a22742fe9126913b323c661826d13c20e62385c7710eda185c0f4861508021aa403187e9113a151c64281d70b8219b43388d05197609b40c087c7212e1f2442c83990e16289244ec7e90eda1dc430a861708021aa433a90cb00c616cc2d684ad19da121c1ce881510221f245268839113a17043378d050a8e07a464281d7030216f43838b3a913b1aa43f48ced0eda1dc430a861703d2100433a90cb08ce12e41dd83b907e60ef45488547168d2266219920e8fd31dc43b589068d531aa444c80630fd210c468085fd083e082482e8b45117a341c44e89b5877a05ba44ed0cb0d52226466887e90862151c6448d010bfa216484b85bd0f921dc43b6889d0732186c30a81e90b8648340be47e98d5222643f48d010bfa432c6688063136a482a4e6c1e902f926d620083b7077a449a44cc9b50dee1eec33286630eda1dc42e58615219616942a38be71132289a4dac76d0ee2172c30a87bb0cca432c1f9854716f11aa635485cb171522660038898935319843dd46a98d523422483c4310c8122768658cd1101b10041cc46a98bf61dfc1f883b7077a1aa23bfc0630ee21db43b5861b0c2a075c2df87248bf7018c3b8876d0ed61c8c2fd85bf21a11aa603190cb19a2482c5f383bb080213ec29484b9073233c485688108c4b) (ReplayFast.packedGroup 6 0x172c20e86db126509e6011822b0bf6066467387d31962151c63c82d519c206243b7838b070a19843368ce505361e0436b826d0232414c514422b89ae08ac32685cd0ee21db430b81e90bba10042a382d5071e0e2c82a81d504f2107c0c483bd06fa0fdc5228601072e16543e987f1212e324c3bb8ca087ef06241de84d7083e09e42a3822b20aa0b541c7838b03aa1774200864d00c617341be87710eda185c0eb862b1486187c0d78a45146a180418c8341072e0fdc07e82f90fea1fdc45688bf0e6e162c3a8437d87160df46378a450c02323c3e98a5d058e31cc5108c8a8c9b177401185b70b5a2e1c20e45dd831209e42a382d5071e0e2c115905503aa18ac1de8a4300c61dc43b7876d0c361dfc0eb839714ee1bf42ee85d91475165626b822b0876107c410859507d2306427d85fa8b2b08ac82a84d7083e20841f484fb0bf60064652427989ae08ac21d82d5181e41545ac422b89ae08ac2e691190802451c11585cd00c616dc26b80230b4a10f43b8876d0bfe180430b8d0503ae07f42ca8761223908ae2db84d70046169421e8063043208ac2ff86011a0a327c8908780845716dc26b80230b4a10f40318219083e08ac13c905d18a232543ba83f707de143c66b422b83120ef42a382d5071e0e2c2db84d70046169421e8063043207541158a4301fa021c046806d083e08243b7827920ba218c6668c95168a1dec83d8635033e111c2ec864d068e2704474857502ae02843c187bc84f3018c2db84d70046169421e821905aa08ac0c48547071e0e2c0ea862b077a290c20f87710eda41743ba83eb07de100420386fb0c361dfc0fe8bec8457135c20f82d5199608ac13c8a448c570ef43b7876d14c217742ec8a5e89af28940c442d583120ef456441898ee21dbc16a85cd15a206221d0c27502fd06260c482d507421fc467f83cf0d5d0e8616a85cd0312018c3b8876d19f60e840ec861687430b5433d81890a8e320c16a85cd22321dc43b6861703d2100420f83a11042425c88d90b518690e860118ce107d60fa430084fb0bf633fa16ac0230ee21db42db85ad05aa170c30b892f0c290b560c48ccb04f20e64837822b10b109e60118ce10ee21db420084070c3607f45f0422b804633842ff860119f233fc82a8781224232720c4c02300c61dc43b7876d0ed616dc2d685d70312151c63481990bf608ac5d082d50742107430a85bf0d961b3425c905104f233a467b8cd717da121c2038399217e119a1d0c2d50456008c0c481990bf6151c2eb87710ede1db43b585cd0c2e17040f4866b023209e46618c8f04da280c83641198a8e008c03185b70b4a0e3c1c581d520aa046216ac22b1742008c0c481990bf6151c2db85ad05aa10742e685c10cbe34241e7862a85ab175c03187710ede1db43b58615166216fc68486cd20a209e2115c023031231a42a385d700c61dc43b7876d0ed616dc2d985ad03ae077430d84d70c2e16fc2e686cd083a12b4828870707421b6c16a8cd1045633242458c2a87431dc43b78b571482176c5aa419998d216b42d285310d4614ca0c4c1890742118401185ad0b4a1dfc2fd8781083614cc18781990fd104661e7821902311fa62d684610046169429980430fd2000c3b0c04300c616b41c28761002a0edc0a3808d02391fa601185b70b4a10f433dc3b70ec2000a0ccc189074211843c0838b0a8e1dfc20d85d700c616dc1c790550442075405682d0831306640c4839780c641541108ca5003230620ccc1891a1a0e5c68486d7004634140cc85471082323c42d88610bce06a40d78ca5057606921cbc023031234140cc867b0b6e16b42e5854709ae446464781e903fa100420e8a45218e107c1338397076d0e860c487e919ee0e845dd8d08874306243f48d0d0dae19d467b867b0046151c42086710b82173458083a10466335c3b785b70b5a2fb420e8b528743018c3838ba1000e2f1c1d048418a8e323c68686d70cea175c3b7838f07160e141be8cc3053609b44208ca51496075416381af146121063b7877115e21dac57a802300c616dc2d290550432341421e862715c51fa63b7838b070a1fa4679884119e21b5c2a387d30f02320414d8cb504da0f3c56b484180c61db43b5866109ae075c39247e98cf61db43b5866d22421eec39184fb0fd232843bf905508023404406c5ff20f11fa633691210ed61db439184fb0e4a0bb44b7877f0fa6170420085cd0ee21dac83c85ff0fd2190482a841f192a42041f447e9990a333465d8399102a1fbc848467b804619ec0c48ce90bae1db43b587e919b619b4392896f0b82172c4068932901f0a941338260901b018c00388408fd311843c0c0230b6e16b42d2877f0bf6107429986f9861e2e8233dc189004633a467380630ee21dbc3b6876b07160e142e686170c2a26a467286d70cf61c943378cb10a8e076414d8c7904da2b5c1d180028cf71dc43b685cd0c2e075c03143978ede1db4598839f0d3909e637c827883130e5c37b802300c61dc43b685b70b5a16942a3870717420e840ec80030ec2107400380210c2a16fc0c48b310df214c4265890683131bdc01185b30b5a169433d8531031212dc8e047618b9a0e8c88c467b8112175c33d85db079e1d8213cc27914c6295a3b0c0230ed616dc2d985ad07160e1420e8b310006001c01082a3096e051c61f895b1456))))) (q (q (q (ReplayFast.packedGroup 6 0x2f72492d06f212e0e6c05a817e924305dc0ba891b835200ca462c17702e205cc0ba88c5123624840c28ad50fa2249c49281a100652dde20f809096e300040b8817305da03fc08e8bc895ab05c40ba8186948702cc0588780830b05dc0ba818500651f46000817702e21f4204cc5b50b5e02620c2cbd102e205d40038bc5030a061e15280de830b06a4000817702e205d40c288c51242061c3e8c20900e6023c5e0418780162f641c48383071a0dec0048bcb033e1f443e587c9212e0e6c05b817e830b06a40058bd90b6a0e240b883830b5e0e341bd8175016602c43c08bcb030a061c56a88af14852da633782fd0e492d9e0e28b0900652bc62298af096cb071407d803296c70b8416c81a4840f16fc19783330c39003e007820703291c1e2a785770e0d2d86286846a96bf00f40ad8b5d970a051e08e8555028d194611a844b0ca12d6616b84e301de458c0504b578a1a11a25aac1a7034a0984132835104720b8414282a096a713b427283b8840b14e429b8579098e0eea101c59f0b5610f2100c20504020a820ffc1ff04060a825a8c487169f119c85f839a969b1f244344b4b808210cc1fd4b49955a475c32e4b47847a28d455683b6967710d41fd4b3189d21bba595c2c1034d2ca63cf8814964f06f400485c923aa064c08c81a506ae0b640114b21801206f40174b1b8baa064a0c4c0091612062258cc03903ee07920c4c02b08ba062258bc3610b120592584c2dd03492abe0fb8aae960f28d40fc81e2960307e42e7861895ff174c4004aaf83c607944e08aae95e308ec04380ac95d70d5c1a782d495c70d7c5474ae18b0a2b761ad875a95af15dc1c984e709ca026a564ca9f17ce0edc1dd88178aee205a563c40707312af60fc85cf0c39160e2c19200955f003c0fb822b155e2af40ca4ac58a12468a561c04303c92b062848468957b0c9c55e4abf861e048a55ec23905412aee2af81469573002455bc1cd03212ace23487bd22d52ac600481cd03252abe0fb800f04560b840ca4aad88b61972552c009037a2a92555c4f30de92aa611281a6954f155c1c94aa583220cbc0c94aa389a6038a518c5cf03ea0e041ba81e103ca000401f81950322089c19981bf14612a7e02383fa9537113421e4a998012445254bc5850eb92a3e2c2920895072a0c36e432983ce0ca40f14a8d841e091c0d14a8b88be09243bc80ac902f139c40b4a87884a0fba540c2df240e1bd435d87ba822b07ec18081e480d3068c54081e680cf07f45d0806900ce0cac08a800d02852a1602382d51507068c540c1e3069e29fe16d8a6294ef161c21e844f01ba0ee208bc21b14fe29dc1a9811703c6069c0d182b114c529de10d8a7f145e079c1ac8a7694ff161c2c4864894ef010c0b24a63847e0ca41504a6185b60a8252ec50f0e25296e246839a94b306fc2fc4a5788d21e7c41e4a5182ee05d45284a55988e04a46104a51801229422eec17102ea1772529c17102e60c2408e4a51837a00aa525c17702e2291e10c808e948712b44b884ae948342fc2344a3f8b6a05dc2d781750056002c00384ae947b19c423a4a3b8c2e18641998a398aba1d1a51ac4510c7a08f432e4a318c3a185c22bc4570cb928be10d81a6945b13942bf839294571d4c3654a298a520ff2513c66f04c1289602083fc94430b7c8db86f50d76438250fc6c1236d287627486f294371334334847490170b9c4054a17a1f607b2501c58106b61b243ad4961882a0fea476c961009a0144476496192c2013c46949f589ce13d407147bf800e00140a3413b82760034066415796362c3a04ec7bf10a602740ab49e18b06045a4e6c4f70de9271e3368476938b086c3bc49c18072078c1a881e4932f1954322495b8aa2155c23b49338caa1862011c02323d9241e01191ac91d3008c8de48178046205a45fc0232209207e011881e8b77008c8874393804616ea150c02307250a7e150837f053d227632e823d112307cc0f1487588f62c72315c62b141921be080899690832a5c54c86fb15251fa61ce87d38f9222223e0c68308d21ef685588888f2f43e423447818f2e0e6a052c0a500c91dfe2458b1c8eef0d343a84771890e2f323b7c26f01911db615284b9214d1dae4d189fd01fe2cba3b0c937138e040c4e2470788da14ca36dc30f03c91abe0d485e68d47218444785e722e21aca1c7d05d0eea0e3a33dc4b9181a0eea326c4d3058d18ae5a180ff136117ee02181248bbb0aec06f45b78342037a033c03900cd16ce00288908b5b425c0bf45a58cf216563e0817e8a8f00fc0f144d78a1611a21fbc3bd07350e5e243839a871f46c41f7438ba11209421c2c6fb13e90df602381e485ab011c0f3422b83ee003c0c841998d4a1d3a0c4c009037a00c208cc00922a5022606d802c80c7215c42c40238ee21db42db85ad00c6008c0c483bd05aa08ac670819919d2022430a861703fa075c20e8119148618ac53b86fd173502261158023033233a416a8ce103121dbc3b6876b0b6616b42e685cb198a33941be8cdb095a121c1c280890bb22e5c37d8b9881131dc43b680890df62e4a1c2c22b0046173466285cb19ca0df466d84870b5a16cc25681990b4a14c416a8ce103121dc43b78b8f0bb22e321bec18904f30ef425d41998a8e08ac16a802300c61db43b585b70b5a1dfc2fd819904f21c942e081dd0b9a) (ReplayFast.packedGroup 6 0x107c2128be718a51aa60b88173024205dc00c8bf1007e2ddc0b88173024200fc635862318ce2f8462f81e7041218d62fe86a88c4705c40b981210c4618d4110821b17e20064623463582e205cc09085a706f6317c3ae87cf121a30340f281f90c6a314c1fe8be30c2205c40b98121189e31142da8389070616bc1c6837b17aa170463186690cd631642568c4b0536121c1368ae68c6b05c40b9812118be169c1bd875d0f9e243420f8c6b0bfa188c10483ef104641fc4368637142a18d2486c17102e604845d08bc918d605dc5f38c53121a02462128090921b05dc0b9890d17022ccc4d386fd009601345bf8a750c262daa3e7c37b02e205cc0908c6b07120e0c1c687cf17e2323c47bc43317cd1f3e0b88173024231ac2d3837b0eba317c311838907060e340368227190a2f546258c6314a2311414d826d11ee314c023837d07fa2f8c0f484010c22313c0c085c10f8e19a43e487cf18b123de03685a70b720f94212843d15ca1c24565462382e205cc0908c6b07120e0c1c6837b05aa079c629803f17e2188c62f8c0d084a32543d9c17702e227fc48680731541188e0b881e102ea188c3218605172a1702311c17102e6048463581e717aa318c0f081f9188a00fc5f882d518a618040f4838907060e341bd88f70a12316433487b30c46312a47bc17102e604846318c45071205dc1c18a4918960a6c13689d511ee01cc53e4a4982e205cc0908c630b6a0e241c185af071a0dec3358c850f6625bc87085c1188e31646228c5b03aa17340d78c4f095a121c5244c978caa190a64ac50918b2324e33484c908f1323e6298509115e3162646c43507fd32163358c84991719ac2e04c89846a193a642c2bd04c9226e11a844b1135320e271919296f71d2c35a4b73807610641fe409197e200fc0484b0d961a2dcc3848b7a961b2c3437d86fd165d320610d81a2975f2ebc1f64a0f8552032204ec33f01391b6619f83170db2027604e87f905f11c0e284907882671edc0994385870a1c0c37e8a0e870b0e144f64c438f521e1c6214c798992336244fc89f0dc531de2ce878701411dde2ba877698eb052c5ac49b19362112c11a880906e604b48b08b0e936308d44d84c73846a138c16b832518e626c60a7814d06e60bc48b089b098e70c942a6844b046a138c16b88090b3a052c3c382cd025201721a2c17113da05cc1a6834503d61afc57c4c51a2c20bc42708c5098bb16d40b882d3059e26fc4ea869110152fb62da838902e2230c45c874f0d4a1bc433a868b18b91af62da85a707120dec35e86f317da1bc261fc17102e60cec1a089dd0fa31afc0f5473585a608c41b987d105e230fa328c17102e603fc35f81eb02ee239422583170b6a0e240b387b90de646dc6108a0d0e4e175c33a8d0b0e6a22d445b8b1510a61d3432846bf8b6a169c1c4837b0d7e1bcc5f691b698df169c1c4837b0eb60b1c337872898d3169c1bd8c658ebe1d74630c6670e51317639a8a0c98a31124621cb0f187f04a405147d184621f423d9c2650d921eca61dc691135530de2f58032986b05c40b9810502061c0c4a84c3182ee05c446f823513dd30ae0b8817313e204044ca486f82e205cc4374c2782ee05c446f844b087e27bc31c89e6923305c40b981751232040448f49b1859a04a458749af82ee059c0b98175132226c44d788d9123a26b417782f30eca0b5c11a844b114e22043274a0b935e03fc5054c2181fe1534506492382e205cc0ba892301fe247260cc0a10f06201260ac2cb02b3462c0ac4c1189a60b140724c0f82e205cc38486fd0c5527ce0b881730df621be43789f2981b169c2dc803f008e10f2414c5ff05ea143c57e874b105130265a9839298032ff473a84891ec12ff6243848b1cd52fe617d826297ef08640d14bf38aaa05125f6d1990eb52fa617186910de9129625084a507252f8e20a83fc97c308840f34bd98772113c1dd4bd58cbe1eea5e2c6670e552f0e5b0850d21d92ece1fe844d07fd2eae330873b0e512ea643087c2974f114432e4a618612010c009828704be098c2df921d03ca064c11b835703ea29825d2c00122452e6e184837c973316243ad4b97890e45aa5c9c6650d412e4600480d8971f087410882a0971b098c16c8264971709ac5c4c18114ff094c0f482ed03c928b61a7819514fe44ea4adc44d0cda256c33691ab145a11da260c48908d1125624a84c108e52df63cd87c496f311a4850871096e325842bc83fc95ab0f342e385f693b3082445e464d871205c41bd817501be193407049cb806600b400481d4937b0014016499f897203824cec4892185249e0d485f8924b16d42d783a9075a005425848e182ee05c404848d382ee05c42198090915f05c40ba88ae918b16d42d385b90b5e30042448c0a80e3001403847d1961e1e8c8b647cb86c60d948a7418583d2060204cc66504c101c60bb8171013223840b98941030a2b544ec8921137a06844e58001011e01c45e040998132001c5e24099918a05cc0bb87cb11a606142ee8bd702ea05c406f82a5013209543f687c900162f64059839a8f9705d40b888c501be0a940058bd900020e240bb8383071a0dec3e8892100de2f0404780090066001c5e581a1178a24945e887cb033d02660ba817101c2002c5ec800102e60bb45b8811d17920414003899f178a02644ce84890996)) (q (ReplayFast.packedGroup 6 0x8d42d385b90f0620bc58a82cd0816193c036842507ca187c21e8b32825702441b4836b064204bc18e812b064a29bc5678b430c122cfc0bb8903089605d449585b50146459417884dd09c621fc59c83a30ca6175c5f448dd8e7211144784343846a112c1a1484382e605dc46c8991012208bc11a89630c122232416c5a706f620043ad47f98c0e27ca398c445009a212c416840a891f05c40b980911756233c05a81010a86246433a81750d161a3406889e913a2137405982cf091d02d604888cf12322eac33a817102e605d43ca81eb0e621a2c34680d1131e25cc29e84dd059e02d4247cc410a1a123c42187a9161d1cc60b88173127e0d342b4817711a216d41c4817510de27cc2a08731115a22d445d8b150e9e1a9437985d715f61fe44c948cf975619d404885b5071205dc0b8817302ea040c08288c90f2a07ac38485670682233c4a883190e6622b445a88bb162a1d3c35286f30bae2bec3fc894c919f05c40ba8173122a1a2c34680d1128e24ec05a8c4084ef05c40b9809117561e540f5894b067e248c33a816705de303c17a868b0d1a26ac4bb82cf016a441c8778276911b05c40b989ad01fe2822442c8010ff5210616980a3025e229a3fdc5b507121bcc0bb81750ff317b461b47958b4e0dec5ea875a874702441d18b408c5702440b881730c551aa62da8389070616bc05780b301620a742588acc8c470e341bd81e503c200fc11343df83f207821d2c0ff12ed0e8e0b8817314150276048817102e62be44eb810112f102460b88173024202445d08bc8812305c40b981210c462eac6318389070616e42d7838d06f605d402480910ff2027420e85cd0ff619bc33686671896316463386a907460e941d7801501be306c15290a6874b16d40b881730b5e05d423d83a50962119c41e80df019a1fbc8d343a38b7216bc20e83a308aa0f7c0b98175106a119c24580cf18350f7e1de86a307be316a354c17102ea267a04ec17102e6048404886231756318c1c48383071a0dec0ba88410b7e19b43338c5918ce027449286a9133e0ef423388350d461e5462d46a38dae1a8a354c47b0916454460d409d871216d43118bab02e205cc09087f918a6210433386f106f60e0c1c6866d18b2318c37b8bb702ee059c2d78175189e12b420386a9165a2db448489a113f624b45b783170ad213f4271809c9083188c394817102e604843fc8c531756318c2da838902ee210463386f121c2170462d85cd0c1e1b5c627840714e6242c02589a49083188c395817102e604843fc8c531756318c3a98c5f0b8217fc2e68c4f080e1aa458f47f98ff2203602383fc8ff305c40b981210c462eac6318401082a313c354839d102220e43fc87fb8e52183439547f9871205c41c1838d06f605d43368c59133e119a306c60d225d1f3e39487270cce2a3a048c62301222f9c02382d506fa0ff430987270db318fc63446a987120e0c1c6837b08f6121c4e38c588267170c32a90e1192e1c5430a409182e205cc0908c53188e188c5d58c630b6a0e240bb837b012210042038c4f0b9a04cc62d86f50d5207940f08619007e28d45f890e70b82319c33786d718960b1c15489de8d5305c40b98121188e04cc62d838902ee0e340f481f9188a07540d7817d212e21641f38959009a239a099c407231e313a048c17102e60484629862302662f143a98c5f0bfe29140bb8171083e0242099c17102e604843118bab18c60e241c1838d06f605d463381330cde1ca4395872d0e92099415288ab04ce1aa462c86d9110a223c4cf86b48db319fc8f08c5b22fe313a354c6230e561d240b8817302422eac63191ab08ee438425c847b18b61ad48b58857111904ce1c485b50c462eac378817102e6048463386a918a6311c0248c63176e169c0b3837b02ea312c16382a902661d7c30f87cf0db2245c4c1893d09c61b5c2b48c5b0caa43844c08715113615044c246d986f61bdc1c4817107060e3402585430db215a427f89c313b6316430888248db3312c1c485b50de2319c36c8c628f9f05dc2dc85af11f623fc20e86d70b9a316c32a8ad082670e242da862317561bc40b881730242319c63186f702ee0e0c1c6837b0e561c9c3368c5909fa13fc3e788f911ba233c47f8901062e0cfc35382f9214e04cc3fc47cf976e05c40b3817302ea1b6448b898312f624f44bc84e30c26027418a895c8db32edc02586d903f241c462246d9809605c40b38a6b13861b6453346a982e205cc0908c470c460e240bb837b0d521cac3938bc50cde319c62582c7055223f4581897f0c26012c53446a982e205cc0908c530c461d2435487cf0e521cb43fd91df0ff605c40b9812118ce188c5d58c6302ea22ac13380e109721ad444688570cfe438462d47fb871216d43118bab0de205c40b9812118ce311c631837b18960b1c1548b1121c21b5c62d47cf82e205cc0908c67188e188c37b87150cde31bc62582a916262be44ee897f064a153419f82f90f4e1fec45c46a98ea6203462f462382e205cc09086230d52311a311c17102e60484635862304120b540f08c5303d207e430091111889188e0b8817302421b742d3837b0c461d6c5d08bc918d605dc0ba87cf04360b540f081e70c86314c00086090c16210458684070226313a3e7c17102e604845f88c5f0f9e05c40b981210c46319c31a8c6a8f9f) (q (ReplayFast.packedGroup 6 0x16e40c5888d089607bc3b086130c1e27f4026854b02ae21fc178883110a6027c205842300da0f944ff863f0879055e0bb817111ca112c2d3837b1912187c0ab41ef8896012c0f687df05e2028a0c5c5a706f6180c31d81578eba439c3af414f82ee05c404880b301fe23940b987690eca223450686070c1227f4035804d176904d60bb8171012202cc07f88e50b4e05cc1bd822f045208d43b089cf111a182409a863b18c904d60bb8171012202cc07f88e5046a22340b9822f0ec2182c4fe804d0c1218ac393838517422faa095c171012202cc07f83171246059c0b983830b5e04ac2c6859109b2137427184e1140e28141d189f70d7a31740f588a717da1bdc607868b0e8d04ae0b88091016603fc491817302560b2c16b82cf13ba0e8c4ea86bf03d604bc3158c21181e1e9c45b88ad117604d42b68a070d821fec328888c826b05dc0b88091016603fc472816710a6112c3a7888d0d4a1fea097c5b5070616bc3dc868d178a1d1a095c17702e2024405980ff11ca0c5c4918167100a229c88383730fba20bc58a88b9219a4584628812b0e6a04bc09a8809025a2c3a09ac091016603fc0b889bf13ee05dc47283170b720e342c581350c9e22342f7865d029e18ac39b83850c7218ec50989fe829f05dc0b88091016603fc4728317124605cc30486070ec227f402581ef0316290c20641358b1601b40b88091016603fc0bb88e50b4e05cc2dc837b0c3e109c4ff843d07ca0ecc503856d03d61d743af86670e5218344fe804d081504be0b380b3062e441c09588a71172201458a878302ee05c404880ff11ca169c0b9837b068a027c2c5804b009a1d843b586130c1618ac446873719121bdc1c2861f0eb904ae0bb8171012202cc07f88e5062e05cc222844b0ed6223430587610096285a059c091071205dc0b8816702e616e41c6837b02ea27b44958903025604d4059814f07461d9c271812f0b962eac41681eb069a15d44d88b3f02ae175c32e861f06d22ccc51a8a9317aa170411480730cca201460a87e3013a08340cb82c686d3059c048817113da05dc48181751256053c1d1876709c602cc0958173025e172c5d5882d03d60d344d88b3f0aea04d421f8075068a08bc53786090c56153442988b70e710d1640288090f0604c404f412f82ea24ac0a783a309c61d9c059812b02ee240c0b889ed0122059c0978b3f046a112c63a89b0825f05c44f680910b4e05cc2dc838d06f604bc1a6834903d62a4c31d865d059b1d743af816b8cce4382097c1751256053c1d184e30ece02cc09a812b02ee240c0b381730b720e340ab85d70cba04bc45382cd117229bc0258be500d6181c315854d0e7104be0ba892b029e0e8c2718767026a04ac0bb890302e227b4048816702e608bc1148a6f152604bc305863b0c562cbc0f5854d0e7211142ba88f082af1d9c2cd86e31686228430488a7045e29ba0a7c0b3026a04ac0bb890302ea02442da838902ce0d140a78bbd0dea175c1a18b3f109230da0a7c091068a02cc09a812b02ee240c0ba892b02e227b40b381730b962eac41681eb0ec6053c59f82351362229c2c884dd11722ce439c868b1685053e2e58884816704d40958177120605d4495817113da02440b3817306de0b2c16b82cf013a0e8c56786bf03d615d40a7868d0d2218ac59c854d09ba02cc39c8883116e012c026885314de1dac225860b167d053e0ba892b05ae0e8c165809d0b6a288209ac175125616d433a813505960b5c04e8a21074504d61c185af0cea04d45a1874702ea24ac2da814f015e02cc59c84b709621734412414f82ee240c1b48a6f045e04ac0ba892b0122059c0a785970b22138c0c583a30f6e0d141b9414f82ee240c1b48a6f009608bc0ba892b029e164c8b2414f82ee240c0ba892b06d229bc0ab818a826b05dc481836914de012c11781751256153409a83a309c60b5c0a780af0f9621f20a7c135074619dc59c8679159e05d449582d7029e05dc481836914de012c1178675025602442da8389070616bc15184b702f20e7c0f78b2318a21f7a09ac67502ee240c1b48a6f045e04d459f8765025605d449580910b6a0e240b386f5068a21242f58a3716460b4c6288372829f19d40bb890306d229bc1178135167e16d41c48b2f029e0e8c37a88490bd6248451b414f82ee240c222836914de012c1178675025605d4495817113da02442da8389070616bc33c867709c60b5c5678b39029e02bc15184b702f20e5487a414f8a9a1d9443e814f02d50da633a812b02ee240c0ba892b0b6a0e241c1812f0c561534166836d046208d451b8b3f1092182c1d18b2f0cf2138c0268acf03060a8c057914e859b04bc315854d02ee240c0b889ed0b4e16e409a8b3f0c162cbc222804d059a1e0c417809f081601b4039807507ca2a4c599831d8c7a10f2166c177120604bc3158135167e182c597804d0c0a04ac0ba892b0b6a0e241c185af0f6a0e448ba80af01662b3c14e8b39096219c42e041358a9a1d940958177120605d4495817113da02442da838902ce05cc639844b07461bd41a285d715f621fc4408b1505e2229c42082cb146e027440586bf164607ac2708575109d04be0958177120605d449583830b5e182430987470c1e2cfc597804d0a9604bc3da8135015e0b340588ace859b0e241c190db053904be0bb89030896) (ReplayFast.packedGroup 6 0x5c42b189eb0b1e169c1bd85d7016a194c4f786550ebe1b0c87040b58bae05c42b289e70a0e05cc49f854312320b5c27185a7070616bc1bd887710f2124487f87a70dc221bc35287470c1a2a3c099875e813b027c04885b5071205dc0b8816702e605d405a81010a86040c46f891f13e203c4095880b0dea21244f185d701d627bc61884e10ed22bec43f8c5110a60b2c2b387d1013904ae078809f012202d40808171020627c42a181730b720e3433a85cb175620b424781eb10de159c4f983250e7222b445d812b06ce30c43a885ed0c3e1972095c675016a024404f8103020205c44f8848f10de0c942a18739116a2c5445688bb02e6172c5d5882d03d627cc2b380f102ee237c2da838902560d943a786a50de6175c2f680eb0ca627ba095c675016a024404f8103020205c44f8848f10de0c942a18739117222dc0b985cb175620b40f5876301e2059c453812b068e0272095c17102ea247c0bb88df0b6a31444f185f1150103c604f8091016a04040b8810313e205d448f854302e626ec09586750b962eac416848f03d621bc4f983250e7222cc3d180f113d21a444e880b1188203b451f412b8122027c05a810302ea05c408089f10b6a0e2437886f521c21aec35c80e481d7112c22489ef0bd6278a05ac09f012216d41c4817702e6056405a812f0dea04ac0c5891911a203ac0a5844b0892264c2f58988829705dc0b988d112aa08c40cc80a081d705dc0b988d112aa08c41698171127e0e242da86f50bae059c1c1814b036a264c3b48afb068621fc44091610f0a03ac0db80af02f209cc1518972836b17ac0b7419982ee05cc468895504620e242da86f50bae05d4178887f0ca630dc4c9418b871216d404f80b50dea175c048817702e205cc0ba8105126a062c61b894c831705c40ba81730122027c082891502ee232411882d308962bec43f888105e21e140508019036904ae048809f02b20e242da80b50dea175c095880b031605dc0b8817311a224fc4c9823508962bec43f82f100de02820c5c3890b6a027c05a86f50bae02440bb817102e605d408288c9122a25344a0844b15f6138443f87fd078905660b88173185604144a7412f813e16d41c480b50de104ae04f85b5071205cc0958995016a2122095c09f012216d41c4817102e604144a788cf1091027e04885b5071205dc0b9809f13222364097822f046208d44b18959111a181409583a3109217b440086f28257027c097817306da05d448e84e301de027c09788430c5605cc0bb88d9045e258c0488991046a223430589a30a9211141b5837102e2252c0b387a10f46124442687370ae604ac4d34153829a456c077414f89c60b5c40141358b4e16e41bd863f0eba10f43068c0d07f904be0b98177013e23640b8894b00de053c0b9809f132202440b8894b067e05d448e8167070616bc09786f705de1d1c2e5882d03d61d8c2ba827702b104be0a7813502e6027c4c8817112960cfc0bb88d90b6a0e240b380a105e204bc0c583a30de2054c3dc8bab12ee2efc1898372831705cc0bb809f11b204d40ba8b59123904be0b98177013e236409a80a105e205d448e812f16b20e8a097c14f02e6027c4c8817112960cfc0b3815303160dcc18a831312c625dc307812f0d6e17020c5c173013e264404881710ed21d8c5df888d03d61c5430185c082a705d40b9809f123a0b2c167897f12ee1afc097414f826a05cc04f8991012205c44a5833f02ee23640a7858b031607bc0f5815301421e3410688bb033108360a7818b02e6027c4c8862b06321d940b8894b067e05d448e85b50712059c3c782f109220dcc39982d70cea1bc41d1415382e205cc048814f013e18ac2a289ab0a921dac4a5817711b216d42d385b90b5e01b4039807512da269c0a9843d115e0df40ec8415152212ba0a9c09f02e605c44a5817711b201d44d3807312da02440f781eb029e062c09a89910c3e18f43bb8153111907be0b98171013e252c0bb88d903de269c10680730db225b2106c09f02e618ac0a781710b16264418c876512960cfc0ba891d02ce30544bf86bf02b30e8c16b815883df05cc04f862b029e05c42c5899106321d9409a894b067e05d448e817711b2059c03a8c1512fe1afc1d182d71831062e315817102e6027c4a5817711b2264404885a706f61bdc37e872f025607ac4d3875d0eb601d45ea8c13044202520a7c173013e264431583190eca04d40b8894b067e05d448e817711b202440b3814f0dfa07ac09589a700ea15cc60a8c8312fe1afc1d1412b8dee169c1bd817102e60244315809f13221bf40f5875b0eba187c2da838902562f544d786f50d6e43820a7c173013e264418c8765026a05c44a5833f02ea247404885b50712059c39b88ad116e22e445d88a705960b5c167897f074625dc35f81eb0aea1d3c42986a509ba30ec378413582e6027c4c8817112960cfc0ba891d02ee236404885b502ce16642c98445089610fc3b5888d134e182c303862b12ca04ac39b88b9114e0b4c16582d712b225fc1d185ed150104ae04885a702e205cc1bd86f70dfa02ce0f586390eb9027e04881710166248c07f8135029e04ac1b282f3187e0e8c271809f0c5630843d3815791661e8c077409f812202cc49180ff026a053c0958c3f0746138c0b88173068207ac19e89cf02ee239418b85a702ce)))) (q (q (ReplayFast.packedGroup 6 0x28604e87670122027c02f8103020a05c40ba8173122a138c0588363014607ac19d893d067a24e407880eb0fc20d9c0bb88c90b4e059c1bd80a1109e2c540598943025602d43b0412b809e07b2059c0a102e205cc303861301662532078c17102e60e0c2d785410a7e14f44a88943128e18343498746816705cc0bb8171119203c432789350c3e068431140b182e205cc04880a303d6027404f805f020605d4082891509c605dc46487670b4e0dec058888101661d8418a822f01d6164c2a0853f12a2250c303894d0c9e187c306875c81d722e40b8816702e6167439b80a112a102ce0b9817702e223240b380b30b3a111422589430c162532059c17102e603aa058c09d0122027c02f810302e205d40b98105122a0b5c0bb88c90ece059c0598761016203ae2a0853f12a2184c4a140b1812205cc0b8809f00be04140b3809d0ece040c0bb88c902ea245416b80b30ec2028c0f584e30b4e0dec0588951016b1824307894d1136187c897875c81670c5411788a681630274048809f00be040c0b8817502e6041448a82d709c605dc464876702ce0c6439b88a7116e08d41178853129a1d84222860b1285028e04e8091013e017c081817102ea05cc082891505ae138c0bb88c90ece059c38485670682028c4a8854106321cdc45b88b910a6229c222844b045e250c4a6860b0ec1028e02f8341013e159c384809d0122040c0b8817502e6041448a82d702ee23243b38167014614fc4a186070c2625343b08235062a0d0c45385d9118625043a8874f0c4e1a9c4a283b31291028e048809f00be040c08280a10ace02740b8817502e6245416b84e30ece059c2ce87a902e205d40b980ef122902860b9817702e22324222844b1286181c4a6405f813e05c40b980910142172c5d580a3020220b40f5856702ee237c2a1809d1232138c3b3816700be1cc4287850b107e33d202fc09f0122028c080817102e602842e58bab105a07ac2b3817711be150c04e891905ae138c3b389e50166182c3b083210096453c05889d100be170434489e8816705c40bb88df02ce27bc618812a814705c40b980910142172c5d5882d03d6027c49f856902ee234433a809d12320b5c271876702ce028c0598993016a0dac117895f0c1618244c588dd10dd02d60b98167123205dc4688171127e15a40598993069a04cc222812f0ff2262a059c235089604ca051c17102e624fc04880a10b962eac41681eb069a027c0bb88d1123202743b381670a8214fc29e815310de262c4c789930c261a5c11a895f12e60c6c0a740a18122027c05980b5020205cc29f898b0a7a263c0bb88d10146264c04e891900de05dc0b988d1089608d416b84e30b6a16bc050879105e21e8c43f8b0f15f602bc2ec84b7073e2622059c17702e6027c04880b5020223440518993089608d42b4809d12320b5c271876702ce04ca051c17702e6027c04880b5020223442b4809d12320b5c27187670b4e05c40b3837b02a602cc4aa80eb0b3a214c3c387a9116e052c4af822f0146262c303813510de259437b86fb101207ac1a4875d0c76259a0a5c15302e6246416b84e307120e0c304886f063e25cc0c182a3015e2c3a051c17702e62344117804f014504d60a981730c16181c4b2873710dd03ae04f8091016a04040b980b312aa05dc468809d12320b5c3b38171088a10fc224898b131a262430585ef12be03ac11781eb069a04d409740b38122027c080815302ee05cc4688569013a246416b84e30ece169c0b8816706f6052c222843f13162634303886f02ae1bdc37d80b282af04040b9817711a2059c48c856902a6052c222898b0c0e21bc305896502ae1cda0a9c1730a8214fc43786071315052e118813382a631da097c17702e623440b38593088a262c305860712ca21bc45388b90e6d02d604e8091013e246416b84e30b6a05dc0b881730b5e237c49f8543016a07ac0a58135088a112c4f289ef0c16181c3b087270642012c5f5805f229e106c3ea89e8816b05c405a89bb02ee237c04e809f0122169c1bd812f088a112c61389e513de1d7c3ae860718c104be48c817102ee237c1188173127e150c16b84e30ece059c1c185af188622e4440859d0a0e15943d389e710de1d1c38a80f113de438407540f18bb62bea05ac17102ee237c04881730b720e3405a8c31045e08a43b089c90c162794222814b026618ec32e40b5813e05c40b9893f0a8605dc46f809d0122246416b84e30ece059c05a81eb0ace03c44f1812f026a052c222844b087e27944f789e70c16181c51a876110de27241908737069647e20a5c091013e05c40b981eb026a159c49f8543013a2464271876702ce0e0c2d78853116e1e9c43787470e5619bc33686a900b904d61c185af0dee1d1c4f9412f82e205dc46f81670bae17bc09a40f1889203c205ac09f02e205cc49f854302ee237c04e809112320b5c271876702ce02d409785d7026604d643d89ee8267169c1bd8655059904be0b88173127e05dc46f81670b720e3409789ef0cba309c078412f82ce04ae22580f19886167205ac1710122027c48c809d0b4e0e241c6837b0b1e141428185650ac6279c4f580b501d627bc078875f0eba31e436186c90e5225bc30681d5144a04d40d340f182e205cc49f817711be0b5c271861f1912310c44040eb8b720e3431c865c816b) (ReplayFast.packedGroup 6 0x170c7204439887210b41c9487b8c1a16f23c7c26b0f1d2126285884890f3101c1ce4877905a3b62437c5530a6521262ff88488db71b6c12a46b98fbe1ae2427c5ff084a41d2426c39921322912424c82d2156473c83a48438a160fbc86c84c09083133c418c437077520b62ff85bc902f14bc1fe45738b7e1d4c2b98723086e10ac39f8392844b083c112480b8b963ea2404c175070605cc1c4829b01a120162e58fd886c32b8c2978360856709b42834225842e0aca013c85d0876089455490e5004e2302401d1a909720ee41dd83bd083e26da400c3d922151ff685588948987130c2cb47fba1da11a23fcc26701911f8e21981ef15911f8641e88150c0d1f7e244860885e70e7417984688fbb170c7ea47d5891611a237ac2df0de91f462e685cf1eb11e3e43180c9149a1e3a3e5c6d910c51ef62e58f9c8d77173435d47b98b9e172c7b647b78b9e172c2e18f7e8f6b172c2e18fba8f4f172c2e1903a8f47172c2e18ec08f43170c78947958b963aba3c8c5c30b96409a26bc48709ad18fe31f90a28f1f45c436147158b9e1c523c6c5cb0b9a3d823c3c48d0a0d1e162e18da08f07172c6d247778b96170c7f4476b8b9a36223b4c5cb0b8636b23b0c5cb0b9a40023a8c5c30b963ca23a7c7530e551ce63cc87e48e6b04a44ba4733827e0cac398c33503c91cbe122814a8e3f00ac22e80308e2b17346aa46fd8912121c69b468b8b9e1a2a37dc5cb1d0d1b8e1358d368dc3170c6b646db82161ebc3f646d9949a1b0a364c52f07fd1b0e135817e8d8313ec53c8682896b293425a4097812e15f429a46bfa14e0aa47b146bd886a083411083ff0e3e192235dc5cb0b86402235cc26b0a051ade0d382db03451aa6162915c8d4f0734146818c8d2f13ec58e469384ce05fa348c0e901791a3610c8a8317391a2e2e685c31eb914ee243853a8d130b140d2467996fa02f233bc26f0179194e87c83a08ca329341d0464f8616079231fcb29073918f611d82a08c7314342fe8b1c8c5707f42d946278b7e2fe2311c579240518363e4907f185a0e62304c7c92156181e8e3839a8c07132c8c345fb8fa61a022fac4d123dd17c62df830304ca0d5c0f345ed85f60cbc0f245eb85360cc406745db801a13ac27380cf00aa00b2032c17302ee01922d4cb630541166e09381088b230bb42c881808b330fec2bc85348b2b142c1b1459183d20df22c5c1af0b290c7e1ab802286370c6c18f43a5869e162a082c5bf0b21040e2cc81051276040c4ea4105820a0e922ccc973159e04044e8459787ae0ee20a1c32b0285164e526820921fa05fa2c7c71b0b1d164625f8b5308e9163e19687468b1b222c8b5458b86a2069a159c2b3054112de2cf85a1096d0ace1598575838a06922b9c5bf0c82180c391456788ea159c23c456d839206922b4c17502e603322a2c5451b9a09ac70b45678a9e12da2b2c17f07170e2c3e2454d83d20bb41be454b949a1fbc26e454584da09d46e0454384da13722a0c4b9230d14ee520839a8a730bb45d04507a12e41bc42b817f0736177c34045058a160fb2281c7c70fda13760bf81a923ea094226cc833107a425c25ac7ef171512ce2f486ce89230f4c1db448f86162e821eac3d5098a0ee2225c7c702fd112611b8226888b17fc1b6443f8a9e155c1fe442781f200c2211c1af1c59106e13691dc86e308243bc436d8b7a1f241b8836c881b107c8c643c58a5228a44ad83fe8747153c1c94391801a47621c2c16f06e70ef44434371897245a21b7c41f02f50db68fd839a86d70c24131436987b205ba1b3c4b50b5212ca1b2c4c908e90d8e8d083ec86c30c3c395434d8a12180458e434ba12e42245c4434989720a9436a86ce868b0bd428690b2868714d402f43418f7a1a0219fc2f50a1a42da192c43106430edc1dd83fb102e0ffa18fcdc7091a38ea18dc4870912373218bcb1d163e0bce27d840107f902d605a81e0829f173c0a74189837a0622178c5d31459019e01c806680d301a40d3405d8ece0172078c44d01e10bbe20a8b7085a72a140d341b9841e06e209ac5cd02690b3e01f8a4a822f05c408b42cd807e291a165c5c914b109de33390d684e7199c515423584361922118c3090bf508be021921c845715343d342298b9e08aa106c03f17c107be02088d283d7173c00741b786c22e620daca51164d06660218a52831713cc405418385d227320b3c4e9143d056602186da82af19c413241538ce2098a0a7c1f923f9052e22980ac826b10543ed41338caa17d2097cb6304c104ae19382a281e316ac2d8844f075a0eac2e884b081d70bec5c740b583c600fc05840b38a76167c29c40b181e645044f080de81470b140d340a18cd60afc130409f8cca1a7a04ec37f0702413a048c5530e8d01ae19687190e8d017e2d3817102e60dec048809f00be040c08280a303d602c404e858b0b1e15944a2806b12a20c6439b88b5162a31940b9817702e2232430f863919122532035c17102e6024405181eb013e017c08281030162027428281771192028438a860d0b82250c307876100d6013c1be8bda81430e0c2d780a081630e0c2d786f7186a02863ca8746813b05c40b98091014607ac04e809f00be040c0ba8105122a138c0bb88c90ece169c0b3837b01620d8c19e893901e202844a88737116e214c225843f129a251431d87cf0eb9)) (q (ReplayFast.packedGroup 6 0x2a4e27991b6951f069411c81a689d713ac2788474951b13942ac8392950b0d5c1a8837706ea0a8c14c866504c92a0e1ac80e290970ccc3a34847889a10742ae861685fb0bf445545119096211c2884a818b9e064253ec10d02c929e609f800714d118f61ab863c94ef051419a83390c3529d61ab834f03cd117e11d81e28493117c1244a7383e2072c0c842f18cca0a241784a6f86b2262a535c335054208fc535424184820642535c2410055295e07980cc8e7319945aa4323891609bc39c913e863f122c52b90a2845b0b64327831f21a908ae24583a12236428c05f8683045a0c8c0f690f3045524ee245893a8e2722f43a587128c4f00e42f686268447088c5954a69819a034c2ad814494cf19941314a598a9e15ec1c949f7843e27da525ca4b14a7294c285850d1ff5294e802850f1fe1292e7878f050a123c0a524ca8d0c85291e5238edf1daa14247694a47a1e2143c2868f66948729dc2c39201034d290600b8b1a927f24fc7db8ee70a1e3e8a49fc93f0a1a1424772493f927e3bc2516c00103c521c602381e28ecb173c30b47138e2622a443840b7816e1d92059ca2d0165208e411886d11791cc60218731023928fe51b8f971f3a122c73e4a37946e476c7404a37891a12247d94a2d8a6a154454f4a2b8ce20982514c66b04c928962b081448eb319ac33787588493092405642f185e2098a510c4f30ddd1d5621b87548be7170c2f94a1f8b86195450bc6190c2a0cdc50ac5590e8d03c60789190836306c40bf4a138a9e13942bb83928ddb13a437386ec941b15dc2bc83ba87db101c1f646ed8dda13dc07180e106b20b1a505c2d905be1a6a504c57d01c1281e2bc8392940b06a42b249ff875e0eb42728aa693fb082411749ad846e27f22e2c5c510310d861b086c8926b172c49a494d808a25322edc4e50bb5071e01f81c692a70f944d646bd808e1af20c4c38703111d963b2895283eb004c0fa46a780261a9a099c5c30265044e0058112902f011440b46c9808a1b224d2c043134927f609289fb86ba089a4fbc213054121be437872493e712246e249f18e761c8a4f7c5cb1e8d25c60fc897093bb2774851468d87b217e2167c2cf0d191536243854c93db00e455749eb800e03624f4c54b0fc1279e01f81e48d1b00fc3464349890e09b43408467069209424c1c25120da1fb40f487c913051536023826d0a9a0bce41e881505e5279600c8e34934746341ec81c9000e268a4f1cf4b13c300646fd49df883e25b22f9c6550be524d6330893493bb1e6c3ce87c50dbb1fb45c541c7859e086436e8bf703c60c1c0e38a6293b31cb44ec49db890e0bca4ecc1e90c39275e17681e693ab1fd417c49d18daa17e24e7c4890699273672485ff1c6927262fe899e938f101c83c49c3839e08a24dfcf930bfa3e324ddc0191bd50d861b08896936f2b8c39549b18e7618524d7cf710bfa3daa386c74b0e1926b64a886011e6526ae26083e70739269e2ff86011fdd26960fd82ff03c9268e0d18af1005d20ae285883d105644324d0c5090981267e42f84c0932b19542fb4993891a1cd24c8c60110c524d639d8934931f12348b5498d91a644fa4c5c2db058d2626300867a930b18048e84983a19e18724c0c6610b8124d6350869b087e24d24bfc031005a09140ea497b8bfa2c924bccb470c2d165e2628596922f17f448b4883890e220c3f04977a1d642f24b6c48912da0fea4b9c48908662d2c4b6c3ff080213ec86084c092cf1fbc4a749658e3218724b1c2f516ae42c484f495f8a66017a4aec26b04a21fbc45b495b8f3e22da39cc739017920262da85af095a20224acc7ef0fc125566f385fd1bc125462ff85fd1e35253e24387e0929b10a42178393082e146c1fe4607890e181a4a5c26d1241252613588b7149a1fbc36186c7833a094233dc5090cf61b1a4a3c0191ba1250e00c8de6928318042848a4e8a77143429d434386f616bc1c18311068524fe2858fac927b3a2c3008e7e927709bc19f493981fa028a49ac4ef095d19e633c817e925b006470a492b8032383a3aec5810eb924962448469117722ec1ce4923896a22da2a6ca4d0fde06042a6825287170e2c36149218a96218a48fc4330775247600c8e3e9233107c4ec48dd8a1a237245dc4fb1175245e84e889316f507d60fa91348233294408c4915843601a2486c20905da0b52485c0191bb52426817843b1c65240e2438c1e920300646f745a9803238aa08ccaa5222606f408c81a5032608dc1ab85a891ff10ec8c648fd89722dea47dc3550ebd23e65288c7c91e3006460548e79f12006470846998d421a641718a1c91cb3d04072c0191be1028e07280a30fd605ec2c3920091bf0bd485448dd85ea2cd246bc1e903bd234e3f2885722d5234600c8f86919f0e84461ca4d116d23064a3806f11ad22ee200880c913716fc26986ce84ef134c13b47a5835e1b0a2bac0191bed0ac6158857489c325bc44d412d891a09bc12987ed0fca1e743e48857214602f405f839b073a1a0409684e108820b5c077840b105e1e9241dc2f51075039616284d302de069401480e49173006471848b789121f82453c0191ba5228600c8de29137172c7c0418b8772062c367488d84ea123431f48858b963eca31fc4070c7d220e52687ef0a85220624690a290ff17fc43145d98d021764574487d8b96) (q (ReplayFast.packedGroup 6 0x22bc07084b90096000403880651522044c004806f00be14d4455807393520a8a037c04f0bba06642d385af05da0c2c29a806f00323262037c04f033201bc60d8073189d01be02781990bba05dc0b980770a1a2f0c037801911b229545e8407798823354039c489169d01c6000817102ea013c06f80e1115e05dc2dc85af11c2023c1d9807103de01ec12e81d7094e17041d3841c80cb00040ba817101c212e4457817718162a440898bef17fe23145a7404b82ea05c402780e10972037c45781990b4e05dc2dc85af22aa000c299803f0166017c185825703ba15a456781130766107402580731781012e1c48383071a0dec02581db17be2f6c2848bea80bb00e40fe806480a711ec51e404f80ba011c027817702e205d45488c2500ee329c0708053006622bc1d9896d1965014e0ba817101be0174023805303c606843264077826a0172029c04f00ba014c638807580124552029c05d009e014c09a8ca680a70174023804f00a60fec5488c2503d205dc0b8817501c20ecc4578033196606a424491b905e5014e0298415194d0176027805d170e2f5a02ec04f00ba312c02188af0259017602e85a70b5e03f4457853280bb013c656817702e205d402f829905da312c03a8c9101be0b1416680e1054a32fc5fd84b9115e32cc28588a3106a20dc44787ab0eea42f4084810b0262053403b8cb90436076c20f83e9080a0134359805d118d01de21285ff114901d60cb864c80e730145f78bff1446302a025c17702e205cc03a88e300e62994025896880e701cc03b89f88a53173430e404f915e013a258c26b2145129e0bb817311da266c482804b14e10e2e0ee821b12250d0e135838a853305c40b98043023d06fe000802c830f10543c940ff871205dc1c681751395013e07f804f049605c40ba80df01c212e414c82a50496061c4d48342830f05c40b9811d16b6047a080c007019d03fe027824b02e605d407f8641002a033c2b4847b04ce05c40ba80df01c20a9425c914881ff013c12585b50b5e12c408081bf1836061c61c824b07060e2414e817702ea307413680ff090e044c61441bf9872092c1c18389053a05c40ba864d01be038429482a50972059c61e81bf183a09b4441825118521f9c4478b83186615941e685c7124d06fe61e81bf08ce11ac24384fb1852017c00b85d5214906fe0b88173106a20f444787ef1706095461982ed037e172408e800103250406125810104d609bc643818794a21932080c04f02ee05c40ba810101be038415284b904a21fb485584670912044c667410182e205d406f876d01c103fe0b8817312ea274c08080ff216d013e0b88175030e092c3058721009e30bc0038003053326a40218342809f182c6638721094e1df43c487ed0fca425c3e480af04960e241c1800918fa0a6413590c90d8606a41c4817702e60e0c1c6837b02ea00cc00283bd17be0e64027805111991e26000824b02e205cc128825504d60bb463e811d16ea0d0a3bec77d04a209ac47c477d82ee05d43f29097005629440d486c318f91c86663824b0b6a0e240bb8173070616bc0ba8cef095a1904617829d227e09bc24687ed12ea23d43e4839d073601341de89bd17b919062da85af095a05cc0ba80cf00262022305c17502ee044a1a1c5a70685129e125864c80f700042d3817102e616bc02f811d0a6501d60bb8171094e01d4305805111b601ec475460b82ee05c40b988cb00f6232203ac17102e6013c03a804d126d129e305804d094d182e0bb817311de014446a45b78cce25ba294c17102ea3042253c17102e625ac039894487ff19b44b743f18cde25ba0edc17702e223cc3d9412d8b4e05c40b985af023e047418785308167169c2d781db0086257a029c17102ea014c059805f01be1844326825d0b81041e88d848d0ef902ce4978047000624bc1f8805307120e0c1c6837b000e18443058acd008e23842e080470b4e0e0c1c6837b016621cc29486710cd20c443ad81e70c82089a059c04712da23c2029c5dd03f224bc0238003000e02cc60e817702e20b345fa800506f60e0c1c683891796184425381e9080204b427d83f100a63114439896d18f9014e0bb81730252014c3c487ad020e01bc03c88d4825b3074638838907060a64023839502e205cc1bd805f023e0bb41888c45104a24d40968c86816707e4497804700060014308800702e207a4200817301660fc402f811f05da075c2e081a3034e06a4152825d02fa1f1c3e2878b211209545eb8c2520ca312a059c04707fe16dc0cc80b30b8116de02383830006001c0b881e9071205d414c85b70e4221cc60d8c4b030e4322390c0470006001c0b881730e4204740eb81a300420eda390cc1b12da315a2dbc04707fe13ec0018007072a169c2d780fd15ca14d449a85c10e42079c0bb81750b6e00cc0d283bd07760a941cc84b9102220e42358cb320e233ba2dbc17102ea16da572c04707fe17040b8817508e20382059c5a721b619c4059492f872a16e42d7892e959f05dc0ba802c959b308c00c81ef17dd23c64788c98894f16bc2dc839507ca24ba251c4a3094e0e4a565c81510221f243f788650b7a094c38086828fa71f4c8b54aaf8cd60982554c66523a52a9e42b91e08fef155c25841bb837606923f9c7f70fe509062ea8017039609040194aa5880e41ca550caf10065) (ReplayFast.packedGroup 6 0x145c24c8472929b001c88e428584fe0a140bb47138bfa1c4a4a2c24b0d9a09bc1368d268f831f2485586068f2f14344bb8b568da31f044ec879722350fee3ae8be305de0fec0b841ff82ee07fc27bc1cb03190e9e2e783a687eb19ac184832a80df05ec269806f152e1b421edc3cd07b50cd639d83f485d303cc0df419189ee0ba4379418f8322063c00983348dc73a4474b84871d191b366af86e31b0113a633882bb0d99139e27384e90be5194613a916b035e19444454937a1461a0c3cf888a881f103c0cc48f38cc227c20abc15714551d7621491908d9b09840abc2fd02ad0e9636786cd06aa1d7217ec327074a2a3c479428385060bf2031c06322d51f0624582750f8123ce5b181768d1f0e6484c83e88b8f16fc367868f04c10f6e2e383b9076e0f6c2e388f292630ee401481a4925f11ec2394927875e16fc23a45b58c0216d221bc4b9228110ae21b842a82272c2c08983b6922b156c256490f851602620ddc2ad0375241e2ff8a8691c719bc4714905855e09f412f43f3829212e407343ab80020eac1f983b691f31324422c47908ea201e1dd8bd90af20fee2a783fa897b201c42284bc89e713cc37848f38afe129a272c5c70016461c87487db231a13942ab857f07b60662478c48716a209b41cd87e110221fbc43282510d561a021b1c34f032a064c16d836291df175408c48d389a210bc1da485584de234c8ee40bd84ea119c4198799212e02f41d080e903522152476c8370eea423a471c30b0657098c4718264822715fc089411f824a047c1958aba91d71b5c487443188620b4a474c4250bfe101c1f548e385b20b541be8aeb0045238616c82c706ea0a6a12cc25704b2244a46dc2b90606097a11fc01303ea064c0ca823f02ed116602181f900ca07940f18195156e08e4404444d8a6a225a1cfc40720bd044e00a83ad075e113425140a7873e03cc089824108b2015c05684a309a2005407985dd005a058c05384a286632cac160835d01bd033e07980d3019e2d8c19848d9808e0e3246ac0f30bd717ac069433186620a6a2fdc5fb073923362df8897061e26da09bc381070e0a6a086c00701e6033c0698137021a0a6c16c80de909b101c42648cb89a60b1407181830d9d23265488eb8918f018c34041418282033a082c5bf020a11e23dfc3bb17b2076a395c25f034207922b0c263171a008a186c66f00860c34116836a82230cb42b081450f7e0442065c327069e032a182c3050e560d6c13248c5847602b245fc57908790b9e2e38ad115aa0b9c8c091848d5f1d0c35748af89a2129a452c34f02ed012e0258aa890e7198c24f84748bdf091c2f78aac90a715f40b248238b96187240fcba52239138e27b82e90de105b60b684e310a5204e2638a090dbd1c5e870871701212026193835102ed1b2602183c486231b2444b852f061e1f3a0b0c03f02c2056c04681e706520c423d9cbb3099610bc239843f07f51e4e2e189948f1713a4071478981ea037a215c42b03311df640981808edb2a0c0b2474f98023d6c7bb848d1cdd1ce600c8e0c8e6309d469547219cc209ac77e47079d5e09ac7ec46af8caa1852326c55f0c3919060ad811c805f0ef4017433587020e1c14e4059800203cc0668059066a29e231ec15b01c1189688f905b09960a841ea85790b5e2f6428b81988c430b1426986208c470c2413242ff85fe1cc2310c3b922720692305c5fd084a208c1f745dd81e603822edc1c1038a05da2e4c6670e9d0f6e22683db075916e62bf83ad089a129a2d7c4750c4611e2254cd4f006a379a252c3d9005d02161bf82e114d100ee2c3808508a62c5c0b2920106ee0de41ac8353015a450400380f31522015401d85db019e1c1c21e8199094a12a426584d30766069c39380310b5e325c0ea45b58a1241d22d7c007019a0a1c339896e8b4f099413083a5064e05da178c5bf20b6132c082404b80960bc22b9c04b0e7115a6025863c8a6b012c4fb44a7809627fa251c04b094512960258a8c845b012c116445f8096296221cc04b14250fee0258c088793012c53543c5809624521d4c04b12990e9e02589ec8643012c1904225809608921d1c04b08710e4e0258572871b012c1e2438980961292075c04b01d50e0e0258a6083ff012c0ff4201809608021bdc04b171d0d8e0258a62864b012c56b42d380962b22166c04b05a501a602580688047012c01142a18096241a14cc04b11d107be02588be83b7012c88b41a18096207a0ccc04b072505de02582a082eb121c1b1410580960eec2bc8bd908ea04141d14173912a21a436b81730c42178c2f081a9077a06941dc82a509722e0a0b9c6d7112a21a431286b109720a941dc81a5077a1aba0b8c04b082a173432383a900020f341e583c905de0c945f183930aa6185430e8243155905363008509175d04c615f8a28825b010464640ff8096153c25784c917b2281c1dd40b3815a24c422f40958bfe4532047c357012901ee2e6841512c200041d640778b962062039c041167501c63008bb880df199c367406583f22a0202fc26d0ac9013e337830b04c9012e032804f0332169c2d788af0a6a017c02785dd00960ef407f817502e2037c12e90e080cb013c18588ab00960ef41c48383159e0024003807280bb425c1d0404b8096001402e404b809e06642d3838902ee05c41c185af02ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172c125818b090e1a8c0f6418b8b8601bc2ec818b077e09b42b2817f0f8a4224848833b05da21943e390ab0f9229341ce916b0d021a0c18c85a50e02152439b88ad116a1fd4417840b07ca21fc1f382f908d203f46d38da90d36368a351c48d090e34c4067c007019d062e136817f0f8e1f243e188610aca0a942e585c30b7e1e041cb847b03da1a8c25c8475034a062c8f48da68d4709b40bf87c70f920e5c17885c30b9609b42b2817f0f8607b42df86a31196369a0f6c2a505e235ac1548a591b4d06ce69881a310fa2a420d8c5d904da170c03788150f9229343f7817f030206c48489179035e06cc18a833b03da43ec2818bd3179e441a2ecc5bf12de170c03787150b96357c2ec8105077235643e089451aa22a040018a6b004247d24a2c5bf12de04146ac85cb1abe1f044a28a91007e29c600c8d128bb316fc4b785c300de1c542e584b90bb2354453e8a710972357c44a8b8309a6358253ec2a5055229646b0494591121fb46af8d27128a123489f868122d60a9436a889b1ac117662df896f0e2a172c6af8a7d05e23564636883320de0e5c38a85cb0b7e25bc6af85c300de0bc46ac8487111217341258a8111f60f145488b49053e0d9c4a285d8950316fc4b780471aae29ac41682a5145e357253ec5bf12de172c538c7c9215629c2018c0f305d200c4122807d03aa0ddc1708a7d019929ae2e5871514d609443f687c92156173c538cd5f0c0e0bc46ac4a6b8e2a0e542e585bf04ce25bc4a280f3000e0bc4532c0d314c703345a9891494b32a8c0c1889a9407068c43ec0f300fd1ede003828b23b11ed60bf90690f8e425c855885907ce13023c8c1910d391e1600391d888bb099c2b2423b8b9617346c7407f800200c4015807f047611723bbd05b1b4d1da65018ae107751a3e3478d970fc6347403787691af91a3e2ff87850b7901be12686750d761e44136917904a60a9417687771a3a1a3c106803f0552079c6d7821d00dd1e8e3e085bc8f231fb42e68d8b0f0b09343e082f11b411dde35d85cd1b16093413680191ada0bc43c287c10a051da600c8a611ad91d4626481048c0b00fc11081e30c0a19122f8ca610be11aee2df85c312de356a347c5c31ada0b3c68e45f18b8635f226ec5c31dd109361268b870ed1093652c887d049a00643da424d8d7613743c885f1080e1edc53887c702fa07a43f6824d034e078415282ed04aa298a126c7b714e21f1c0bf8a65025e1ddc36187510f4609343478a6a8f4f18042ff90468d1f13743c886bb05e21e9c285868f104e1eb4085814914d9299610782170f6e29c43e3817f04ce16fc15287510eee0ab45fc81768ea31edc53887c702fe099c0be81e90d861e8c5328a710fda13743c886bb04aa0bb40f2800100861d4428590c314e711ec8ec45f189ba1e4435d840714e21f1c53284dd0f221aec20381a914e21fb453987510be21e8c347882120de29e61cc83bd22f91a3e28583e90d1e107c40883bb107242ea539c7b70ad6010c3bb80031716001c3d14a7189ba1e4435d85bf0f9241fc1ce847b0d1e13ec23b87a70912142c3d18a6ba25a1d4252cc4dd0f221aec8318769080e0bc43d387b7007e2a443d184890be20e743a888150ad629343f78a589187230c36144dd808e2a443d184dd0d760bc445b87a694cb0bc43d344db800a136a26ec4dd0fc621f2531ca610eed13763f78a4d0f6e00643da8a610eee137413589b30f45298615d812e94b32e2c3bb45f18912142c861456b8b7e010c2f8856089c316fc27042fd85fa098225ec56b09aa12f2350c5cb0d42187423d90ce9267170c49945a78bb6068a0d0c1e10342098a221c6d7088504be54785bf025e169a433c11310cd099633782650e52098c19982d902ed289e141817704fa0abc513406f9546060c0374a5597660ff420b81988d830bb436040bd961612e405e4a518032375a524c0191f2528a64958f869447006470b40bd891602f2509c3a121f2466a504c0191bbd281e00c8f88940b0b9458449ff93fe3f942878fd293ff142c2868fdc93f30aa41a146c18b7e1b0423449f7854a28124f8c57f01e210f24f6c4d31615017e154805e93b314741c949d58a16213a4e9c5cf1ebd194e32987d49397172c80749bda32e1f524dbc50b0fa91a6e2df869a90df0ac40bb4595880216523a9c0191c411a6e420875310de1722289c513033113be34d86a109de481a3ebc6d70fae2e0a4cdc4d302f6177407985870ed90bf617e8264915f022c8f8486780162c2c1e780f1115d0a4614888668fff19d43ff499589162152381c6010e0525de3008ac48e1b17f43864113879e044a04dc00b01350c1633783048d5f170c35748ef801623ba22cc5cf08b125ae2e68b3c92d3083c5244961801229ca08cc0090231257e33488f88b1f154c2c74117804e045a47dc20f11211fce5a381a2862709ac6fa42f78476270411342ab86760c4c12682ab0fe60bda155c24d05550d761ae835701bd0d4e39d83528fff1b8c245848d1f911b364a286cd0e62354a2bec0191f4d05560aa918905f1149e4ea87fe86bf149c0cc435386be0d44392411b8afa0d4c08d81648b03160447d45a38e5215ec392457984b2244c1a782c68487090c32e45198aa214cc2d1841c87bb15e428c84290331026e1ee809b09e200b22b0c043061208bc2b081e48933) (ReplayFast.packedGroup 6 0x16923bbc6031e21164e2fe86350b26218a37fc5530a6d0d8e515836302a511960bf87c70f8a425c3d090ab10ca216423291e10dfe17043378f1a8ed745ec27185f88ea311ec27d84728e6f134c0bd899b01161772398d1410bba1c8e1ac88af07751c5617884cb023245042ee8359058e1c061468ab08deb06a44754491833210ac24843ab879e0eac5484679861604c20a2c26b0cf1016e2af805b0289070605481c1005511ce265847286270c4c6e544bf897e0e8a378c4471f291bbe3b680e08c8b161432246e190ce292a365c487118d1b1636586f50da50ce619c8a248c3b134c073445b8c3a1b1430d407b88a2116c03d46c58b8628d235dc2f504a502462e6896b17c6024430c444f8b9a285a0edc44f03b51a8e30c861501230cdc048469b974e01ea32dc6711089178e3e188610bc5127600a849d124d166e2a8855708e5160624e8472896f11e42398663096d050e2af814288271ca42c0872281ab166c06a440f8826103a21cc1af13f10f7654f83dd10190fe62e1865b2305061e0b884150eba10e45f183f900020ecc0c3468f88021c0a341c5cd0b81031e00a83cf0182031c4bf467f84be001c0798a9114da02c403e802c8cfb00647d046458d8a2b72303ce3f00323eda28fc0191e81144e0d2802901bd105e28f85128823105c20881988c0b29c46a845f1803235422eccf9709e7006470f4435803223fc71f416782ce0b7c27983b8875f0a2c53343ad8de2138c3c5412d875e1fdc1d64097860605da039c04100e604b421a8551152a025a2d2c2f10b8113de2f48aaa890b07ec30d44479f4214247cb42118dde0a7c175402384220874011880913cd102e00c8d1a86830bec1a043658c8619142c2875a86830cbc0f041f1801207c427b433b803234620d0c5bf05f6068211dc20f05f605da0f6c487068231b2037c365022216fc4b785c30b9601bc6a986bb0e2a0cec8fd83491ac208ec1788d59090e20cc855906f03da296c693436582221c5411d85bf12de0bc46ac848700de354c2b58d3d09ae2d5c6ab88e31ac50cee25c81110e2a08ec2df896f05e235640378d530b96170c1a48d610676240c444433b82221aec11d87150b7e25bc1788d5900de354c5cb826704c20a940c5423b8222172c2df896f1abd0446037833b0b96044411d8d810b96175c1a4423b8222172c19d85d700de0d242e685cb0bae16fc6bb823b0ea2232c0b78d65077a06bc3c084850e6108ee2df847b090e0d946bd41118b9a172c19d806f0222360c11d82f11af508ee6bb8d810f8236046bb8487111245ac13382751a5611840d941118b960cec11d81af08160cec11d81af02220bc42e685a50bb2121c3e0844703db222400385cd0b9607b48b545a5888e16942ecca611acd169624387c10dae2224340827514c234a2223ca611ae508ee08882f10b9a172c19d823b088e36442d288cf1a7116966c88487090b001c0798a6504ce1e041de846c888f111c242446d88da45f2242ca610b9a359c2428d2d0a93122c328448594c22a4401f85cd1ace11fe00c8d16888f1f042df87c710d222540bf880f0fad08ee08885cb0476102e5308d70847708ec2e585bf003234843f18d9b007e2a4437e8d37069a1ed46dc82670616098a1f3c2a50fad044617885cd0b960cec3b587831b4e102c088844714c235ac1f3846d876e2a4417480810e5d111e6d38a6122fa35ac1f3cd310787123432841119b4e1b5c2eb85bf077a28842f3886910d61f24526839b07ce05fc23d802904ce19f41e18a5f0222098a205c1af14c235aa1f3c17f0742099c698800714c90f0e2f3886910d61f245268a5b02fe34c41339158820303cc0804349857e296219dc5c306921a3c6d5833b0dc2006468e838d887618121a4c5c30b9a362a029c4b900a50cee03785f086330bec01f81b1912205da0c5cc6d0ffa2e0a037c5cd0316170c037823b0bb209b40d88565035e359c8bc87ef0fda41c40f481a903461f9442b90970f3a422410d8d8d10fe42746c385fd008e364c548838d02b234b46c4822b1a8506c60c585c30b9a172c15281b11ace0aa452c8d9083630a940d281a9031608ec2ec826d02fe1f14844909110ca1f0c43090970b8601bc2e685cb0b7e232c1788d911b121b5c2f1916b0cfe21642f38447090a11fc18c87010e6e0f0c40d88b28317062c2e585c303620cec6b882a5069224c407143498316172c2e181b1067635c425c83490b7e25bc2e5824b05e236945a7847b019e1bf21a4c2a50b960ef417883b7077236942bf81a5034e172c1678a2f042e36c42ed89a51a96480442480df1b3600748aa433b854a0aa452c8db68363170c03785d90316172c0d88d71035e17341788da512ba159469b82670367001c0d941b185e2062c2e585d90b9a36944ae8d37000e06c40f6c26703671e145a984ad0ab6295a0d8c56512ba34dc54881a91405062e2ec85c300de09b40c581a9035e06c48bc87e70fca223c283878708f6121c0f682f1036507b62df8d6b08ea1d4425c8b831ae506c62e1806f0bb2062c0d4826d0b960a940d281b10a0e121c0f641b1854a20cc0d842f98f8222241a441b18b8601bc2ec818b035e06a40d282f11ad606c4303418b8bb209b42e1806f0b7e05fc3e2886505f211ec8b5818b020a118423684cd0eed0be617885c30bb209b42b285bf12de)) (q (ReplayFast.packedGroup 6 0x427484483971dc23bb413686ab22f10e5e2ff909d211219bc1cb8487163e100420383a3083635021d1c1fd12ca2e821cbc5ff213a422477e91dd067b0064191c72113d6378a165c7a31db5041608282c185423c8a082d199007603c41508f1f07b217cc3c981d3075903c62ff82a121c23b9c790866f213a3bdc84482a9003244fc6ee89eb1cb500ee01d82cb058a03c401d88ef020906d6245826f1319041678c82cb054a03c401d81051e0606d4789833d1e2e062c25c82bb05820eec77a800900061cc44578e5901c203a4191433d874603c20dac0f1036a00ea165c0f122ba00ea10cc21b028903c608280f108c21734433412f825e436a0a2cc970c8a265a078ced31e060cf47818ed3028a086478b8f19007604140b380f11e261f044448b9704da0e5a078c03b020a3c6407881a906920e5a078c6e70bae03c408289510f4217e486d83bd11e23bd210cc145054a3b4c78181050076086478a83c5043632040d482cb1dea25742b28e5904ce112e000803901e6016406680d3240a0782165c03b04323c54640821b10320adc37f42198d4e03c20a2cf031da60b2c0d481451e2e03c401d810506923bd409785c10cde112a0a2ced31e060b2c0d4803b034e08642508ef5020a119407480f31cb212240a244a18ae600ea232c0df0b06038a10cc2190075112e4a88a2f1e290b2e0d2803a81e300ec07888ef1e0600ec16586a901e10e5e15d8ef48597041478c844b1e2e2164837909d10ca121c078803b05963c4c8b582670012444c5e38a98859747cc0b38397077a0b2a225c0f10747174c08c803a81e303c42e6810508c2219a078ced31e0603c4781833d867a06a45ea8f17007604141a48ef505fb19ac15e82fc867b1a2401d40f19da603c419e8f17020a121c01d8863110e29341de817f0742099c1368e591dea0aec33f4349890e09b4304844a867b03c47698863149a05fc13385cb0b82199419e412d839204b219ecef50f9639640038a730ab909a63328a6704c213bc176872d0e1d09160d181a504120a9431a8c49122d09063c98a93026503c60828f1901e21e8c78b40f1835200ec4d48f1b01e2320478a4155850a299a096c3d90f2503c601d874b213a41744498b4501e23c4c0d481a3034a0824152863281e300ec2b682a501bb150448b40a784ce29a2025c00b079e029a01dc04b13da00ea053c3b901e2133c253409b8692322a025c03b048a17540828ee51e32012c77a80c10fb6155c2728f13079e022c72c89951e2e128404d84b9076a0e8c485409b807609142ea81051dca3c640258ef501821394789808b1cb2265478b84a10fb6155c23d83cf05524524233826704d220d441e8a410f9a223c3f781a90396478c35a909f067a00646ed90d307463c5422b83b50c621d343a58629160a03740aa8a00811717543ed80c1014e2a42025c03b048a002c08284610006012c23280578baa002c1e780c10fb604b4262809b09e20ed402b824101c2022c0a544658016000c1438059182d091678c8ee50a923bd41548ed30076119478981af068639641228a908a9300ec00580031da611947898f191dca04141228e590d96152478b46cb80761a462e88818848b0f3c122446589ca00ea11fc28711b608fa18cc0eb06060c6201dcee5007611947698f03020a1ddc78b86cb1dea1c5472c826b0912257445b82a50f3e1a445514777820a121c38a8e590f821f1c44483a104ea42bc34081a91e261b541ec87a10bf11c5639b8a908d973c0c15f866b020a2abc48782671cb212244c38f13035e26d43c0403b9dca119401d41cf8012073c8c689c323921294040824880773c0c7698f191dca00ec3658ef483db0ba40f6917c8d970aa4082895d1cb2001c06c890a80773b9401d846580322e446ed403b8d963c5c78c8ed3007604147818ed31e263b940d781d1077a121c3288e5905732a44122c2e922fa00c40f6c24505b60752018ca91000e450453684d1006107461cb8b4d23d100ee36585d71e063c5c0829187231a0f6425c81ed1cb22a448be80f300760ba40d481d303a20ae4040846502ee052c133813a83db175c0828275142607b40d487a113a100ee5488a6d00760ba2365c6cb029e3b4a365c7151e063b942e286cb1e251c560828f0308f612243db8e588d97199400c8ddb0d96099c130826305720abc07583188d9706bc00c8ddb215e1e0484b83bd10b2434c3538f148abb0db4082441d8eca157420e46ab82a21aac36546a7935225421acd1410bba0d64163828d00b21a9a0a7c289029d0d8e009828706c501f60fd81e080ab001c2ee80f3152245041ac802b11c20b1c03e80cd070e015438f46ff8342169a373c1331e29179e8f48ba902fd11de331869908ee26a437f445f88f645ba082cf11020a46cc78141059e22117c2f386e7020a04622f3c45f0eee3c4477286e71e26179c78b865b0e2a3c6450d880719251c5677a86a50e2a396424688548dcf132c788445f8f163bd43bb8f111e263b4c26585e71e2e09b422f83bb083e0ee44af88451e3219b478d85931e2a009c111883102ca1b3e07080291901179e082883e88bf3b9426581af08be3c5c136817f0f860bc41dc8861077a179c2e086d70cd23c6222fc1af0cc621cc72c834313f20a9478c86cf0da6286c5ec905b0dce117a25fc4bf076d1e2e78887838ce2) (q (ReplayFast.packedGroup 6 0x427441c84c110b22144837909706460ef41cc840103a239741198d4683a306bc857817d0bca099c0f4864b03a2172c30c432386460ee20e8c1d1110e352c730847b072115262a48f371e5a06bc03b8f0113f23994548803f1285152679681af090e074432883bd05723992267c4070c19077e01d81df09531804250d09d10720902191c4b90ee509062a0877283bf00ec0ef895311fe250a0efc03b10c61fbc0ef8f0123ba09ac732918d1522107c50880190951077e01d90e10cca3cdc2438b1f080e2e1c6a741678062014c230803b1d9a291c76f8601213a16f441c907f09820fb47288d3d001a418445341458c02293a029c03100a63b74791803b1e72180477786031e5605140d78863149a42bc361826d1cc6132c4398f3482c313ec36f41458f063bfa029c0310076014c7788ee7028a3ba43008991149a3b3442c81611dc216943318eed04da1e1c0bf8e5303521a9a0b0c67105822e1c69f414580a63b9c01881611d9a3bc401d86011322216c52687ef10da0a94778814521c23bac33186711dda3b84136911f123215220b0c0531dce00c48708671223e33040b085872402133a029c0310076014c15281671daa3c9430089910b7a1dec3228f1d035e067c104860d080e1de46a24167806200ec0b386030076077c3008f2d035e1e0c78085a50996198c1dc8f37077a18ca0efc2a50f06169488f8663083e0c8c00c8a110d55059e76f81671dae180442d888f10c2169415286630ce23b6c76787d70ede132c0d480551ca1059e1208ede80a700c401d871900a63b5478e8f25035e18044c88a4d0ef642bc0be81e901e23bdc15491e32116006410482ed1bba00fc0ef40f184ce0264790827511d6396c1de867e80a7014c01d878301e218047968f01035e27e40b38e6481e31e0c2d2911f19820584331841f0b0e48042508a110ef20c8c6a3405380763b5c76f860100a63b3c15485a50996198c8a08edb0ede3942029cedf0c0228ac33882670b82172c76d80f120ae014c0314719806200ec30186451e491b2e2038b1e8c8b180432283ac8d53107c5084645a31a418c20f8a111a89152612781810a8f0bb40f481e0899f447c66084cb036e161c5ec8c9708791286154911f1982107c2c38a1124021de46a04161a23e0584660424181e218042e185c10cc619c476d8ecf0ede39444f588a6828b43840a286630ce20d5c4c58240867b221c23d847282cf132c8a040f185521e0c7674031807600c415280f102ce3c347838ed11dc606bc19e85ff1e1226a4785805f1de60c2c1068396867b216c43187cd149a00640cf817d1bb208240f4854682cf03c40188167067a3b747778f2b13523cd42c186e71dfd0cf60b380f1006200ec25089a90a923bb477484cf067a3b82267c4870cde0c2c1318ba104ce133c69f4549894226a42a481af054a160c00c86291dfa378c4ae80d9000e3982314c2a503a247140c5438d9e5e0e346f14323835e216c4318861111e293400c87d7064642ba2c1c66f061608b4131803f04ce42bc3e380190f82378a2a4c71909bb19bc116803f141112867668ed713523b6c24384a11d9e19bc185822d04c600e41338d3d099f2e5c20387e889430a944ca818b1ca212e42ee87231521059e36586a901e218a44d4816709420bc43228f20894300c407886291352059c2df822d007e0bc41d6c0191bb90b06203907923ee2c7a0b3c8251e42436c32240f1806203c40b382c11da10e5e00c8dd885833b8c786803b0b8626a478582c10bfe3c2412081a900be1282160c8630fde106c86d8ef282cf059c777803b13520eb20b3c03b058226a42eb816709ba3bb41cb90db099d059e01d82c11352170c1cb90e121b6152424381670e3a160c77d471d87b217ca267ceeb1dc21c741a442c1807626a42e185c1072e133a078c2c101e200c2116c30b045a098a38ec1a9048103c601d82a12332059c1ec85f301e23c7a25fc4bf077118ce13685e6820b09b45074031820a18cc0188edd1dde3c34795804f1dfe1b9c4d48f348dcf06bc1a4403180623ba47668ee3009e3b8419e89a91dd90cf6243826d172e1824444403180623c1c76881af009e3bcc02f89a91e1500c6373804f0e3a06bc4d4803105521594136833c806306bc77e848703a219441de80311ca91c764d487199e52259c77c841b1e511b9e76b804f1d9e1b9c387c9a91db51b9e1548995031610dc72842cb93520b2a319c6330d97129c7914633820a18ca355cddf20c6351a319c6330d53129c7734633935218a4319804f0c891a9e26580548c8b1914154826d0aca06bc2538f1c8c8b129c77b4633894e3c82314ced5094f19b42d241058076466408284a71dde3c341d6cf35075a3cc487084f1041a157600c8de4894f04148cc803b094e15747858ed11dc63c242e190db1de60aa420d87e7111e461c1ec84b923fe17ca2aec03b23320414253855c8b07256420d455da1c2133c870803b0aba3bac77684f1090e2e8469f84070ae715045e6455da1c2170c2a484870aba0aa4136841b13061f943968aa68abb19bc77d84f1041a29422a4cf2f0a9213c632a85c309e1152610688a0899f3b3476c86550b86133c278c71d0e32434464b44cf841a229a253c5ff072e3c2c7688ee3213a422420d84a19de6111633790e0875b121c2224397a1c219bc2e185ff0596) (ReplayFast.packedGroup 6 0x34c066855b085508b62de89210c1a1824133826b080e08b20e1c1c3025e00c410c8077059e298415d9067151e119410b8b47140a08ec0bb82bd84be07ec51d42198436419a0e1c09b025e00c401d81c3059e438410c82bd1e72379479884250a8201c215ed0e104320b3c15e90e104320b3c17c833d06e21ae472f43718466268a19ec509166a1c0c2da82ed080e10945d08d1085f3254c1b8870b1df50af64a98f331bce3c0421285bd12422844304826704d608b623d8d4f072239920e1c385006104be018809b135204bc17c809b006226a40e1812f00760cf44418ef9057a17fc1168efa867b026c01889a9025e118401d8efd057a17fc79783c5022e086c5178c8100021adc15281a90686159473082670596298c2f542cb81b617720e1d199088a070c01d85ff0595070e87081c3088a466419e88831df50cf60968f2e85f33cd44418efe859700ec15ec5bd0f8216f430684071dfa352c304892108f6099c1c88720840b026c76882051dae00c4230803b057a3b7c52386010b7a41fc85583ed098234f41198e50857b3b7435389a91db60db42ff8ed9045b28bc64081a90c5108160188edd00760b3c8708dd3040a0be476f4205a1c20b2c2ff81c31db1071e1ec876a8137026c0d1c0a3006103c615e804e813700c401d81c701363c8c76a81a31e4a18042de8f0501e23bdc490826b1cb608cc2678d4481e33c744c88a4d0c020aec0d281a901e205fa0d1c9a91e4204bc77b826d124217fc24b8f1e825f19bc09790db055a0adc116838b0dfe068a076c2bb025d026e0e384a7013600c401d8f390c023b7424d8eff124209b41358f351cc6198c2e5849f01da21cc10286988137129c0e380310076026c19e8f0f1e0e18041f38ef30b4a132c88f8663083e3c2c83a86d704da13ec49788c687cf196c0ab84b9054a415c5dd8f0a867b126c01d8031038e129c04d83e7067a18044a98f0104362eec6408a2f1e6e06a43b4826d0c8605fc32585e2867b00c4167833c86e341fc16783711df6271433f860c867b132c25d833d022e1b3a1f3c03b1df23cb41f38601223e12ec20f83bd0b260e7c79389c51a8d0f9e136826b1e52093472e8873093e131c23b409b9da23b5c76f860110b6223c43082cf1ba6026c76c8bbb190228bc76d81a907cd126e2748030892f32044fb8a2e8717083c1c5874102ed071e0e380310076180c7828f250c023c8c16790e11bba086478f84250c6a28442f9447988021aba1c6cd490466397a19ec4cb223e12ec5ec88bf077a0cf21b8cf011bae1094474863506e23502102c55304090e1615d856c838f00c401d82a11e0a170c87081c71bba0e1478f81c38caa070c10d84f121ba1adc0f081fb02ed0e162ff8425142229146a2840107450be604d8ed904330864517409b8e16109483f863511d208243bc8d3c806300ec04d82f908f200c42ae8ef11dda1424300877f0e06394c200801510ea191a018c47901360be40188ee7092e0e14018838d08f1125e334917e88f300ec04d82f91de218040188ee3092e14245ea8478892f257c7734479949e3bb221bc4b510c50be601886670d0611e404d843700622f547768ee3090e3b3433386791dc209b428387e510660be2249c22d009d11e604d86451dcd10de04d86331dd10e163348a1b099a125c2498479070a14da1c6c49b1435026e04d89ed00610e162bd86c4828b199c341409b806200ec1c284dd0b16026c1c681451da23c3c7838ef31e1618040d787cb04da10da0a2c03b028a171c7808f2d0dce3cda1c6cbd50061026e018858b071a026a0a2c46100763b7c52381451db50e361c680308d1f107c2da44378b7a032472b90ab054a10dc3b9467f880e35022e3c36f0b69162e1b48030896709b424390b6874b19ac1d242bf8cd60afc269816f0966322a26ec385006200ec1b484dd1daa3c943008f1d17aa13dc2c58f2089ef2f5404d44dd92be00c21d2c131057e0e921c2c0310d1e0e14355816b0cf23bcc78381af0cce2f542e0867f1e150e3626982bf0b8e322a1c2c63300621a3c355803b0cce17045ea84dd071a0e142ff871904e7134c0b78a5904e60ad427b47199e4e1b9c77d4385890e0e121c6cefd0e3200641c647199e5206bc2ff887f0f962934730817d003207a46f1817b09a600fc2ee8583811a078a26ec04f0b061372387c00d20c11aae768803b0d4e00646e9860909a6217443b46a7890e1c3a347c0310c66191476a8f1d035e199c5ea85c11e42026c77b867f84da15941528a588b173bdc136858a8c8b00c433385a48c6705ac01845f386e235122f2c4d302de17a413943b1a10e0ec2255c5d109561a3c8a845b98c02427441c83cf0645041630081048abb17440b340318062077e2e6816780162c2c1e785b9076d014e3c991af0be500c601d803100a63c347878ed11dc6059c0ef8f070c02142442c909713221fbc2ae8ef3035e427441c8323077a23ac03b8f0a8abb06bc58e86c323ba11ec72b854984ce1e120efc4a91e1d059e0298f0d1dc600c47688f0500763c3c30086031e0e06bc2d284cb0772198c1de88eb1e15014e018803b00a6059c79c85090c023bbc84e85bd107241fc26083ed1cc6353400690610ab9059e01880530076059c4c48ef083a316d420f90590ee5059e0b3803100a600ec0ef85490c0214242de907f07da)))) (q (q (ReplayFast.packedGroup 6 0x23b42ff83a31afd14461ee805f0bae14440d587dc8a230f7402f802d09aa111401f8511189a3f1a288c4890c1246643e388891fb209d41d0868103521b5434644d5888206ac47f88010bfe3a52220ce8f035700fc09e405f83560f7402f833d805a0a9e0218c4c84ef218c15380c8835b09ac3e5819d019106ae00c859507ba017c01681ab035a0cf471081af112e056410481e902fa1f0c52687cd10fe478c0cf8e231c4e0a9413b433d8b2a0f7402f802d0882035c0218159237e07a471b8d1b035e101c87b8003077a001c0b7833c88830f7402f802d01ae16541ee805f005a010c548815903d2225c104844104d6122486485270efa0aa420383bd02de348a220cd0f1b92101c0d7817d21ee1f0c1de87cd02de478c6e741ad835600642ca83dd00be00b40d6815903d246647129071054a0aa4713816f21ce17a444d41ad87ba017c01681ad01ae44b40ac91bf03d2346c6e38407020e466471d41ad8b2a0f7402f802d01ae118412589490bc606b2153ca4d033a05fa0d6cd0f02b2101c8cc81e90a8a0c6c89e41ab803216541ee805f005a1bdc6018c071c3a010c8df8e2b025e2a446e2412f84d6122415387c70fda1b0c0c081ad035604ba153c7c921560e741cd8467088211a2097c25104a60a9c09744418ac614fc26a84410a21178e548918d07b2051e174872f22f904960a381248b2b16541ee805f005a17cc2f180190c5246fc70846299c2606bc02181590df207a468a817d0f8e1f245488c4d1b823834305c48910f117ce1ee892b0bc70f7402f830d005916561ee805f005a165422285e30caa170c3aa83d5236a066428e873f0c2a157c0218abe8bc7006470a85ff2332385c4318a4d008605640f4911b152237022d1c043061e225c4d6815886a71cec330830f112e168c392875f0cc20d4a2cac3dd003211147074593884a2eb2258c4e51d39017e253805e894b3afc2588daa81ff46cc07f449383aa1c7a07fcc930992130c07f847488ff19b482d84cb01e6106c290876c8837132c2ee440b970e35da1f9cb871b190cee5c38d86838f17fc4004111854a0fca055c005231a461c252857f015610f2060c7db0222030202fcb8700bd068e2e687da827b19bc249405f83be017a089c3cd2215044623d85948097044c025405f822213cc088847f02220f7407e80191c3a142c09e8e21035e26a471286531b86068c706805f1336389a0d1c66f035e3874079881d0346289c2ff85371c4504f622285c3233238348738e2504da389c18f805f1b8606a40e341118b2604f420583dd0676044407e850b0032436c68a85e308d220f43f7899b1a4626a420d8d208bc7121c4d48d20827b164c2f1840701fa04f42f980191c222a4439b8e3d13520aa471d917904da1fb42b287c9035229e22f9c407032e19bc22280191c6e0c2c1318267215e1f1c3e490df057104f607e81970a1643142f98019218611ec4d48e171522001c39b80f318aa392c0698141027a2fcc02d82a911c22c0a2f9c50b218a19bc00c89a901e6207451380950a6e391a2f1c3dd0b52164c07e83dd00322a444cd85e3135238cc70782a9032e38c4243826d00be45240d484b900a9178e079866f103a0c2c51381f303c208e403f459387ba00642c98dc71a3638ac44689a91c75164e00c83dd0b26178c68a8d191a1e09ac28584c1106620f484b87ef0be5178e00c85e30032383c6e2826b0912428c3cd879d0f8a1fb42f9c6c702fd164e2c9811121b5164e2c985e38a16101c4ce850b218a26a46e6459387ba37142c984fb135238c42e3c275063d164e1ee84890cde26a47188275126e1cb418587288b1712242438eae8af73abc38390a28a6f0c2c0f9821303c1148e18588aa89f3365c8cc8d9a893700643f18df087bb1f8c188849b07ba006446c8ddc89e30e641ce83bd08f613e21eec4db0fc60c4424d88a70fc6126c29184f10a5e006402383dd216a0f541e58dbb1bbe05bc0d789f91bc913c629184f10a5f011462644f1893613c2291c49b0a460e5c188c0450621148e02385228a4f1224135913c8a47148c188849b152200642638dba862314bc40b830f02b20494309815d0621148e24d8523008a13c2291ca91093613c440b852f023e05740ac8613062113c64718a5089d304540bb837b11210f7618a83dc89bb10c46fa44cd93521d3a231c48921450f7620783dc81ab11ec23180d4898f122425a82f2893f0ba4548449b8fc60c54165831501fa11de26280f70ddd0f9e27d887487631cec350439196e610649078ba10ef207f438d845a871b1f1c36e438b8e760a8a1b8c5a10ddd0cf671e89f91b8d0c56217852317cd0be6169842f0b2e0b2e20883dc845b11ec1d842058416182a0e1c4890d95068e42c909706161a4c455412f862a149a08bc2170bb5026e33786828063195430b402d83be068c102809b006200ec016811713123c3a08bc0ed1de626a4785826d022e17fc24b8f08822f252c785402d813604bc018803b03860b3c0168eff1e7237943008509109e3cc41e28117138a28bc64080011a9a0a940d484070686159440182cb1cc500b6016822d145e1da434782348597099c23d82cb01a508b6167833d0e060d342038489071900b61678f01045a254c1e28117138a28bc6408001054a1da40d483430aca08d44b48e6504ce052c165802d07ae) (ReplayFast.packedGroup 6 0x48207fc6a92319017e01580e5005603fc7a881c71ef20aa402f8f750bfe31ec63f803f20c635646268f5b080e20b443f885b148a2c7c83c87c90ef6223c210853d073212f465b86b50bbe18c40cf41c780560394015805f1eea17fc01f8b871ab231340bd816f1eb604be20f83bd073d03fe01581ab01c9017e015801b01c900ae20582c30056017c1ee824f025e406c336803f237e00b45488eab01fe08740e39028825f017c209812e8533056c17f8b5e825f017c01f8003000e017c01582c30816093c1ee802d025e19b4160826b05320aa412887ed0f3a2e1c265801b08ea11ec2a284a4853300fc62688f90876402c265829908e9071e15481c6858319b421391b300363a841608ebe825f00fc00d8a91207204bc75a424f894e093c0d7840b0586017c26482a90aca09b401f89a91191132612782c300be13244f58eba8993017c0d7840b007e134c0bd816f0006007c55180e1054a02340f381e305da07a40be919f0f890d7e269835f02dd093e25384c9081606bc36187c5211210e413582c300be0f7412790208993129c20582c300be06bc36187c52112293421c826b0036093c43f9040849f00fc001817b02de134c00f80e301c20a9404689d7049d006e00d80d88883418c6d1440b80be0f74205802d082700f4001830f02b2056c4f582ff023a01845af440b894e102c161805f088200fc4f59063189a3f244d48412888306ac02f443ba0c636ba205c2c307ba017c0d584a71fa508b61168b1c8587017c9098094825f17fc0d64095812a04bc02f803f01260b0c548803f0006006c20581af1d4627e41a183b12021102e01f85ff086e09dc13689a91d490b0e02f803f1522017c04a812f012600ac750803f0006006c0419006812b017c01f8a91012604bc205805f007e000c0d783c720c6025400d8d350bfe21fc4168277149a1f24133826d02fa07a41614095812604bc02f803f00060f742039063007e006c04a8115030a00b41878b5e830b00fc0c289a90a7d102e02f803f1522024c02f803f025e0f1c01580030816109e8318d328817017c01f83c7080e00ac02f83dd0036025475f43c7891206b41c687c9215626aa097c02b07ba04bc02f803f0126000c1e38a911d390f1e7f981af13f20d0c7fc83b1854a0e82097c12f00be00fc04989231522017c1ee803f000606bc12583b10aca09b44d4870687630a941548eb1074305bc00f8aa2825f00ac02f83dd043a0f7402f802b19ba337c01f80930dee04bc5488eaa825f09ac24489dd025d0b0e69b866107610ad60d7826b091227e43c089b51b3908768318d968127017c01f8c4d0126017c01f8003043a05bc00f8aa3056a0b0c274421d80be08740d5803f170e2a442058d831a56122432889a91b010876015805f03560872049c05f007e000c0d5802b07ba006c04981af078e0e84269816f02f6007c31e80e1005a0524046850b03c6079c0f482ed02fa042c3d787c687430f7402f802b007e000c00d81ab01260f1c54881af00be06ac2138fcd1d1a21fc52689a907423f3a213c05f035611841ee8407012a3fb474a84d50ca226a47f543c7835e00fc00181ab1f8e2a442208489084e134c0b7817b077a007c1e380e103d2160a213c46103563f6c7e3803f152226a422085150ca23f62049cfd51f96101c04a8fe6803700fc110843b21a6006c04940958bfe025483c802d07c713ec1878b8487c3122c4d48ff686bf447400f863c843b418c6be40838bfe10da040c5ff10f500ae02f80810992225c10e830f007a13a4003803d03a603e4213802b07c60f84041811d224a04e41af4427800e074c21345158dc61ffc2448fe289ab13547f044c98102017c1878897097f00f48c69063011a0bfc5ae43f3a0c634c2040c4e501010a6623d863e82271004203862b1af50206089808100be0a6447f918d07b2461c1f98fff0bfe06ac8cc8fc9200210b6136827685330f7401681130102017c01f81ab11fe46341ec918720c64664548841f085a0a6420984b30bfe284436682768967368c81f888d1d6d104e7f18d7b111a3a42160c5ff0581044e040805f07ba044c7f888ff231a0f648c383f3885a0a62089c05f007e044c125808107ba00b447f918d07b2461c8319199152210b414f87330532365480f83671d5209b44c942998cda12fc26482990a2a156420941c784d6432412881e90fda279c3ce87af05da428c8fb90bc82270f74040844505423f4a040c4e50102044c1ee802d00be23fc8cc803f0966142c0e3826d07e615162ff827687e70fcc54885c71d45071e0e3900e8967061401f81c70a7d0616285826d09ae12cc41982ed212e06144f3453f952228cc7638db104d6122431f45118bf20ef43be44f993d63ac2258c26d06921f040ce91568103044c125846107ba00b402f80810676418c01f919915223fdc258829f06ce1ccc136848b0e69020602f811307ba418c04085d709f2121c01f8a910c120e34697408182260f74016805f233246341ec82e901022a42174c24b0b1618243f087ed0f3e15ec1a4819d22f1020604082e889ab122474a411380be27ac08943a3880e4312089c05f07ba00b426a8511088a0e8c37b9199022626dc13a88330f32425c42b822a82273f3c1e6811321a617fc7f543a38a16170c24490c3080e10042e084c1106641bc1cd83bd21a6)) (q (ReplayFast.packedGroup 6 0x31406184a70242048c1b18fa71f5a1d2c2fe909d11520bc4276828904d1048e06281bb02ae0adc0a94121894e030c06282f102323e547d38fa51f5a1d2c38585fd0f3a2eec7d48443054a132c07180e901863e1c8a08e7f091a19da062d1b30189043e20b915481a313ec59a40c58f06030c062843101a2383c09088d081a3030c062843101a237bc30f81210836380488f8bbb12be242471882a904da159419b842281a3031421880c302463d6426583b9094e2eec1de8f711eda043c36480d109de39b2087c0c308620a8421880c3094e3dc401682f5099620c43778bbb1eda0ee41de911f1eb2059466082a504aa1fb43e48a5b01e639b2068c4cb12be2eec1dc911f093210ac4fa8b5309ea12542ee88e1021e0342091c0c5094a030c25d804309960ee41de8bbb223e10c42cb842b0a2e11cc2ad812305da12da25dc0c50d9212960628431018600b425282f50242132c1dc8bbb077a12de4af852100323ea484887ed0f92296c02a8e7e824303142188120894b031406184a50862129c27544a5818628bc64082a50352159413684a708622eec81a41058f8e1fb40be854704a9031608284170002132c0624471859a11c416944178002132c5ec84bb223e10bc252852b0a52105a238c209083e18d2062c5a517b2447c238843d08e6161c06284b688e311c41dd8bd9117d156600c8f3c8a7b00647a5452d85ea4232082d155020913be1378a5b091a2b2a0b0c26b1cfd041609080c309de04840618a290242129c06181611c0238d471785fd12be000c7198043020905860618121094e13ac2be895f0032030c2fe8fab0006010c01682f5212a2cd40b08fa88a4300647ca44ef854237ba275c0191f5911fe00c8e1c883738042098dee8543006479f415f84de3d1a08dce6704da3a1a02ac4cb083645044398a6f00a9041646f802c8187257c061810506c646cc0a784ec8187057c1508105032e046c5dd91b30a7a0a8413c815f032e0f942758e231c52389c7068e250e960aa42218e210186447c23f8dd889d714f41508279082911fe20f8828854346cc08285cf104a170433183e50996447c1dc8337049f20c42a2411b8b9e19b4265905b0a5a148437784eb08fe046c8d9856682370a84336873b049e046a23fc4cb0a5a11fa127c24f09dd046e336811a89db19c42658a3d0ace13b425d436385e20d8a2a2c5cf0ac215643778a35005215122b0c043160e15660fc83a7108e2c022a2c1f9145a0192173c65505cd041625387830209113e2ff8601209904165dd810484f30f942a241ef8bfe18047c1410592be15640af81050a7a38647098e1b1bd6385c0d7860104f223aa082c55902be065c26591b3003204146fc8df31bee37ec15486010ede113c6de410582be12ec1de8105035e07bc136817f0f86425c430885923d2180472741ef9c4a07bc726410582be390c72281051c8115660af819707ca132c88f9185083e0cdc061802d0ab2269c83a84150a1e3f422acc15f223e0f942658bd9087a161c66082a500321514845841505ea38a219bd11f07aa132c2e186550856166c4998a1f0c2a0cdc38b84728a8b18044e6453d8032057a0a9c1b902ee0a0417d8152842b05dc10a85a682bf1e0c0af41659486161c11181648a5313d43774515880e21ea274c26d00c513262ff894a893b2e1c692415f82be0f94090d11f09962f64210843d117e161c8d981208453173c08c41eb85e204620afc95f094e057c30181eb17761324274849d0dae08a488f841f09760ef4178885b20ea291443084fb08021784239864b142d13a67cf84df8baa059a264c41504530b0c004845900ca132c25d802910621bba0f5cfbd0c0200240018bbb23663e6426585a50976447c1de841f20be10042038d6d122207ac114873105c2081c14e411b8996416c660852d162e046c39244bd970e35c20afc4a702bd11de30086831f41057e4af815f1f8a07bc8d98f9e83df180420a415f88ee057c30091b31f41057e0af88630fde11dc3018bbb097a06dc0f7849d053e1b5c0c144bda3663cf20dbd1b31f09060e265826d22f20a9466080e3036e060c57a86ad15dd12768d98f9c83df0bc426584bd002a12742c081ef077512f62278f9c88ef057c3018415099618041618f4b1f260ee44188bbb077a28847e1826d0dae179c0d48b870b2e124402a8d750b360a7c2038ada889f0ae402a83bd0de910562de907f0f92132c1dc911f077a107c1cd875107dd073e00481cf00050fe61ca851487a3168423b42738bca09ca182c3d107f10b9620a844e812310540484265860a0992164c2750f0d0aae16482aa810b0b9404244a58f66447a0d0c375034108ee10b823a88772ab434d431d88a20c720b6c76702d9109e20a8528838300140e0441382f200aa205c48b0da1093e16c857882d305a426f415fa366104c1f284cb049e0eec5ec815f117e10f45218120849f104c3018e051f7a3e647dc824f080e102a209c60309960eec1dc841f077a104c210c83107721b2464080290ddd104e7de8f990c020e7c205cb871ad908d6517876904690d3e13a848d017d0b0e30085ff1f810b06311856106ae08ba127c593043b41fc38541c78bde1fca0afc4cb17b222fc21e815f0243106c25b40c38c4a19a42658bd9223e461445f843d08e6057c25b8cc101c20b7406182c7069e) (q (ReplayFast.packedGroup 6 0x5945c382070b9635d420390c308f61224745800701e60426080829102820ce42af84930cb2185205bc02511ca0adc09686010a1e0bd40bd816f083e0ef41f790831042209c83787ad211222a41cd81090d76424405b8710856f0094096860105ea0adc70190a91c790ade17a850f0c0201e2096c0250c0d01f607e80a300aa08d403e812d0a160adc30082f5221620ac3d887ef021609540a482a50a250ade6fd8089109e3e0a096c0fd01462614441850b01fa47442ff82b1170e02248258db5080e430c23d84891d96001c07981010662050419c855f0792208a03ec02500fa38fc30080250a2a2e1c68d407d81fa04b405180251ef63de403e80891ee904b615b812d0c020bd403cd09d20ea1eb403c810a856f143c096c02501fa0adc2ff9043078a086c24b826704d6112c75e40aba30e0f648c6812d0ada07248ce80db01562a8215bc0250a2a2e1c6d4423580aa08d415b43058ab237b215bc2b3056e0b264c28e28856f4744300867c856700942ec423581fa028c02a802514a60acc15b8089945e0f1410d82350ed200043218a8b0112108211ac2350766108215bc08f23a10ace07e80251c3e3f240518025200a1804801807d1ffe41d420f823480fb1094414405580aa0acc02a84c30cce438403e42b3a1ce2f54139407d8cce134c0bd82030f7e26a4362405580aa0f641ea807d2332014a03ec055231a461c268843d13520c1202ac07d056e0acc1a580551352142c5c3836307461812159c07d0592104c02a850b01fa26a41038f8f170e0e8c6b24207804a2e1c1038469218620cc20384bd056635b2103c47b146e03cc003820685930d2c15bc07d00aa0adc16443638aea3d1a164c50b135247442ff8f8107462e1c6ae42b7856e142c8e885ff13522e1c7f583a31afd0ade209850b056e26a4164848709ae09b452788330bfe141c7dc42c99c0e213c7df42b9880e430a15bc8830562142c8e885ff135214fc00080391b62101c861847b0912235476340558a1601547a68e0d109e104c7e6834b1f09015602a82b71bda0d2c2ac42b780aa142c07e802508260d2c7cc8f9f13523e741368ab308f628fc07980070466081e06985eb026e0706042871e82c711ec09d4055804a015420981631f3627546ff41638a160ac44d491d10bfe403c808900704da2acc23d848b1d4604ee07980070bd501f6012816300fa3d447ef84131f1204ec2ff834b1fc104ee0128f5108263e244d48fe30b2e0ac442c8515059235ec74880f302760cc40e0817680fb058c01282071be23dcc02f8f4105620adc7ba8223042a009402f807d1e810ade01285ff084a29142038b871ab1081e0b189a908260adc01282b9208a081c7da42b98826009407e834b1f5e3ecc1368b871ad6223474080f315220ae400383bd0bce06a438f807f026e112a103c26d092d04ee002874101e617ac09d84ad0a9e155c19382070e510d2e1588223042a01f610d830100f90ade012834b056e41142649040869700947d88e030bfe109450882f1970e35aa15bc025056e40e4264903a856f0adc158802504da252c2ff8b871b4612cc20380f3000e17ac23d87d307390ade012903f0bfe2e1c28a8da4854341fc1f44163804a030c7ad8fc91352400413684c9092e3ffa091c1a90fad030e7cb84131eb501567af8f5b13aa37b2012c78302c6030c4af84cb054206dc15b803b01862e44061895f094e00941508163099621748c382b7236601540c182f102463f6c7a78fd91faa0f0c747412382463dbc8179033206e09b42fe82768247048c0dd83370bfa409421c8eac866f3acc21c902a82470aa409190a8804b0adc06184cb12be0a840db802485e33eb47c3816505ea058484642b78996247c06141839ff23e547f98fc71eb210e474e41638f06030c25384cb10ba058c4d38415056d058e0618b910186257c25384cb10ba060c8c382b7032e0f9402a8415089e18042ff81bb0f4e10e4765408f8c0217fc8094025894e198c36f84750b5e480c1da81631026330407a8025011e0b1a15bc0c32366132c4af8183032e06dc42e84a7056e3bcc4d38fd10a1e0e3a15bc0c30996257c0c18197036e2e4406184cb12be060c8c384a72366065c02a82dd0c02427484483e5005a036415b82f521523d8c848901485bb3a9c80c900d08723d9215bc4cb094e198c36f84750b5e480c1da801f1025060e06184cb10ba060c15083e5094e059420a41b7807e18f455a82dd14ea0b1a0c1c4cb0cb6030c5c884cb230e46cc061895f10ba00fc5488bbb053e0a847cd8f9f1e7a3e747cc81b7094e257c43f86d70fde060a150c2cf01850a2621b8e7c84d306bc80640878392467406d8086849f21641a5909c83d729fc86341cb8ef629340d791e302fa082446b41bb83de26ba0b2c2c302c905860b08f3e82cb3e9c2fe8fac82bf3e842fe8f9a82470bd4091411b823609ac0af41579f4e1d2c7d641538e962972090c1cb23c9043e20389b8810f021c01940c3821e030a062c0191f09030e3c180c3024203144af8e32818b46cc06281cf018604842538e35099603140a985fd02ae38ba0a9c0c30242383c25381531c0238d406280090006010c46f803a824346cc06281cf0032048406280c302a63eac334896e8243048406284cb02af447c12783b882a707ac0624123a06a1dbc75941218d4a) (ReplayFast.packedGroup 6 0x9400d85a8819f173c01580251fa601ac07e80c59ece086c1e2849704ce09ac2258ea880d700940158ff11fa64074062806b077a0f4c1ec901b019e3e8c081902308263d9c004806503f20e9c2f7841d0c31040e2fe812c819f00ac012901b1fa604647b381030bfa1704811866713022e1c810901f1b2a05cc136879d0f9222041cd8ea908f6033a081c119004a3d9c443878f124211ec2a48ea880d703140158025203a044c2fe9023170e01ac7d184131ece2e442d4406b804a00ac7e980fd02320ee41db85c113520b3c7b3857f203e080c521843d153609b4299845108a6186430a8a7716ce438c0358102822700ac0128fd302263e8c09b8f67039e04b480d4137804a104c09688632046406c3f782f5212242a480f89992041044e1dc83b70afe0b3c21e8a9b08a2114c30c8b6703f607cc0bb8217165503160158025203a3f4c7f880fd0b7e03142fe90230b86173c3dd8b8720363d9c80f8d95082609b47d18503059e1e74051902111023aa4003846d036603cc1de81370e3e06a42f340c5804a03141ec901b02263e8c096c02510b2425c00c8e2b007e2e445488f670f4a3aa2089c5bf004a173c3dd8f671296407a062c025018a3e8c0128b87003238ac5c8846d1ece06b475440c587720edc2bf8025059e2e1c21e845308da3aa43c78b211ecd00ae0ef802a80ab017c2098f728057015400d8055172203140158055025a044a0b4c5ff134e3d4c0498f8c825b00fc54890630a1600944248d7f09aa0ae2089c02500563f842ff80c51ea201541678f89082627fc0899078818b00ac7e685ff004a47447e4402b80562e4402a405b89a61b4a015c0550036016c2858055004a00ac83182cf007e2a448e886010bfe031404a81bb1aba133415c4095812a0f1c76540c58bfe0b0c0c28f448057016c02a82cf23a217fc0478f9b00563d7a02dc0551722015400d805500b60b3c83180c5231a107c01f8a91025a00942ff80b71eea26a4259412d807e2a448318a11010d031601280c50bfe02dc7d8805f20710316012803f1522418c04384070b7a26e43e4839d018a13347bd40c590c61fbc058841304ee09ac75e40b19d0209ac0f54087804a35646b581ad07e501f68c383d9231a021c2b6405b80aa00947ad8fff0bfe0b3c0618a53200a0bd484a9001004a2cd45ea900280ab0154004805b00fa173c08c80b1040e03142db8168818b099c2e78119039e474430080c5025a288c285848709ae0e8c4198857046a45ac1d38d7c846b0e9c6c1412d96ea04b2062c2670a163e2c7c8829105663e3a058c05b00aa38342e78119018901f602d8055004a38442e78119140d016e02a81cf0162142c11a805b0b6e474457f807d108205ec0b784d30a8901f62ff860120960e9c1d18db480b701540048235040e099c058850b00fa474402d8253074e006414787ed23ba392c1d18d22851f0024012800301fa42ac304846b063612e41ac42538b9e002410382b70b82099c285828f052a1a1c4b08535157a05dc1ef840106aa0bb43248253083e0a843f642b78bfe099c28582b7074e0b248ee87ed003242ac26b8e46859341241d18db2856f26a400c827880b7099c28581cf01fa0a441d3805b090e0e8c6b98ab31ad9016e1d380090006173c01284bd080e430c23d8a3f020207d419c805b15790ace2438ab2852318041338b75052e3a2c1d384890c7e35d211ac0b100fa015411a85b70592015403e80b1046a00642db850b1f42180417a882b0f621fbc085825502920a9430e4235839e002411a82911c4e388415482b30c0238a403289a9040e06a4712826723ba1f9c430888f0fad0ace11a82911c4e0aa400487f9040d0a4600c82358b9e142c0e78009004a37fc7cc8f9f13aa3e6c8e886011f4201945ba8961040e07347ce8267156628fc091c1f502ee14d418383de81630154004802500fa02c42db820704ce048c71f86010a59048e004820704ce16dc00c80251f6e1aec3f6907f06de2bf205bc6010bfe410a058c0550012009403e81cf040e099c0588e031c7a38dc15480c904a218043f38e3f10c2223c0328b7503521f5c71d40b181fa015400480b700fa081c13381cf0522180409182a50032099c0048003004a3edc4d48b8700ca35ac0e68407046a02c4180829c846b00947db89a9046a0f7c44484650f9203cc51f839c8247081c13382510fce21844478019004a3ebc7da8fb7135201940918fb2852303f484e80c92112219415282530d760bb400c8235839e00947d78fb51f6e26a41ef8fb308ca263c0798e80840f173c0fc8194816f0acc03ec22900a901e60128b871b45015602a807900fa02dc0b4c985025b292470d40b7804a239a03ec93900aa08d403c807d130a00944ff8e1b109e02247f7407d804a3f943008e1113fe213c7f08515138a35ea03cc23500aa01f405b8079130a142c096801917aa2e1c72683a31a4904b65ea8b871f860e8c6ba407980aa08d403e80b7025a0bd4300850b00f216d41a68703213a2bdc845848308fa100c3d687630ae20d1c0b4810a80f30bd4300850b00f104b611a805500fa278c05b850b025a382c72782a9170e25746928dd1080e001c2f180f32186391423d81af08ba034a096c0b723a2142c07e812d230e0f648c684b9083e228c41b80190eea05941f484e7085611e4029412d8032))))) (q (q (q (ReplayFast.packedGroup 6 0x27405580cf00b6240400c8e2d020637144ca89a91c61040e0048003170e00ac07e806b01e607d43988a6909720a5c0c58e30819f2e1c20980cf230e12e40818105055240dc6ce81851d6104161a2895d1d65040e5c3800701b2178a067c413019e40dc2fe902f003604da067c413019e006c06c8007066e258c2fe84891d59033e15480cf05ea14344b1834500321b6c24484b9029217746e240cf88262792055c0cf00b20274015806b015600940818b91026e42a417a89e4820703f45238f7110763dba067c02b00d6016404e80ab019e073c8cc80c4819f00ac0358059013a02ac02d80cf01ab3dbc5c88136819f033c036c06d1722040c7b4899513523db2067c5bd130200643e08e30818b06e47b640ab970e104c0559187097203145799036818b104c1548019068a257471a89eb1d6502ae209909d10c600643d680ab206e367471982f50a1a42f427c40ab882642a417682f51c6a40ac01f81ca813b016c035802b01fa02748738ffb0b82197c7fb893b0e2a3a7204ec05900563fe406780250826294c7fd82f5166a027202cc05b00d600ac02c807f01563cfc06290e702de2bfc7d683bd0a763ea2062c02b00b6016403f806b01563cfc7d58009170e35a407e80c51f5225c40ab895b1cfd03160e78fa50012000c24387c1111204b48b540ab8056016c02c806b00fe031407e8119059e028c08280ab1ede121c3e08f69111205cc8b58f6b04ce09bc10d83c5089639b202cc0c500b601ac01581c500b2042487380d502de3eb41de853a821300ac7d58025170e01ac0bc80fd0b82058c0b28fad127e19cc00d816108f6122473f800701e6178c084416185ea05e4304833f0ff61fb40b0814904aa0a9453641638dee26047d4848704da0d2447887c10fc206a41de87c711121e7c8be822b1cfd016607e80a3170e0b3c035805b005603f40b18981011201642a588b70fc211ec11182358562001c0798101066205041e483390c9901664c082cf011200ac135805904473ab42fe8eb280b3099c4c082cf011202ac2e080fd1522152422580590d0a25e20b1c06b110600940bc802b0562165c111854b116e1f840b18eae8447099c383800701e6152448a80cc838b00ac07e8f95014600ac7ca82cf00b601ac7fc80ab1fe607144c0813a842b122c0e3c4b50b1904ee7fb82b104da05e42a5888b0275071607e80250dc23fec17a81c4818b016c035802b01fa071c5c380c50e2a028c8738e7f1ad23eb40c2c48905ea1e5a062c05b00d6071c06287a3005601ac5c381051ad23ea479f8009213a1e6c0abc971040e39fc1338462820b009407e81191ede3db44c08a471ee20bd459a81051ed601b404440c5838e01ac3d1802b01fa031405180d597aa3ea2062c0c500d600ac06a801b02ae02247d54157804a03f40c2893f10763eb206ac0c5005601ac06a8157206a237481640d59f5640dc17a850d0b7a1e3c4908b1d0f5e42ac758826708d6001c06a4157838e00ac07e8025042a055c49f8fad05ea2bda10ac07d0562165c035802b0de616f482e878f1242182484d826708f61a742a4872d1d5a3acc286870c818b071c02d806b005626047d485bd0f1e248430480c51d5d071e02d802b1f2a01fc0e3802b12963fda0e3c0fd004a26043708ffb05ea2f540e2cffb1f2a3fe459a8ff5030b009c0444137803238ca096c26704de065402c8e7e80fb01f4055407f9f2a04647ac405b805601ac03f805b025a04dc0c285cf0373121c5c38d570fc21e7c00c810304de22020c2c02b0f7104de015806b00fe016c09680cf819e3d62096c12d09622e1c2e58d9b05d2001c06c88b8825b104c7fd85fd013b3fd400d847e80b701fc035802b00b61e8c04e41059ed6006c6f7409d813a00ac035807f00b616f430480190912040c2e98b911c61040e73689eb1bdd027603f842d00fe00ac02d806b005609340d785bd0f96182404e827680b7016c3e840cf972211fa02dc5bf004a104c5298ffb05ea42a47fc908b15ee0a943a4805a80ff00ac035807f019e040c2e78f3e82073e540818fa51016121c13687c10a0e0cfc3f6888910663eb43609090819f03f4067802701460612067c0cf0b8601ac01580fd0fa204dc7b48f6b01461ee47b787c102e5033e2e1806b005603f40968027019e220c5178c8104360f1424b82a50352071413381050c1211ec05185970446112c3798089042a1c1c39e869c819f04b401580fd145e320410d83c5054a06a424b834304ce033a09dd16b08f6122c09d8e9c825b05e4035802b0372220c5c385cb025a1c1c2c589e8837305e4035802b1fea0cec2fe8b871ff6172c7fb826d0a061e740968e9d07c2428a096c2b10b96170c0128007036603cc23690e305360ccc2f581c708aa186a03fc07f025906263d18fa8830b0d2c0444137859e2e1c49485d3222606f40dc818903b2085c0d2817715320a94133829304a2162c4ac412d80d600ac3e885bd0f821ee2089c7f91531040e2df90e0819f112c74e407f80d600ac03f8f950b7a1f0440540c588f6152203fc02b00fe01ac441802b124216f43c78609013b11ec2a4879480ff0b3c2e18179170e03f4490878f04ce3a740038a9101e6112c03f8465013a29a2035c06b02ce1734035c02500563f4c03580cf004a040c01280fd02320312067c06b004a00ac06781039f46) (ReplayFast.packedGroup 6 0x16fc0218159061e2a4473585970f1a19d44ca89a50c1e3d8c5af872502de05ec139820303b5027601280931eb5022602d802b005a2e441cb406d95223a2a02dc0cf00da016c044809d01ae02c402190e71522041a058c02501ae35ac02190e7080e2a440018fb71d0200243008f410c1a0e3204ec02500563b9c8738b871de2020c69f4089819e01b402d809d01ae02c4081912d0086000c00481090226461c8c684b9083e02242038071210a3a2a089ce831f7a35b4244810d8a120ae2084c0430006002406b8159112e0c3c0f48109230e0f648c69199097e15fc18e918282133a0c6b68f43080e149a082c4890ae5040e01280d71ad63ebc0218407039e4634548841f1d02040c2b78fb6820700947a08d6b080e040a058c0d7016244b40828043020f000c004808901063a2c4918f4a811302246a841058162010c0ac800303d200240128981146e046c3f08609149a22240c08f49172e3d1a058c02501ae35ac02184071522000c74080091e82040c7db860113221fbc0584103804a05640f489a9020e3eca04ec06d019e016c0158eef170e34fc20381011dd200b4004809c8203073c016409d804a3b9c3818ef1005a00947738981040e3bb413387c10139033e036805b00563b8c0678043152239f48738fa10c0200942238f9717aa1dfc7ce40cf80da00ac771805b0086033c4948f3c819f010c5488e7d1f3e00947cb80cf1f32461c8c684b9083e04040388fa0820326047ce84d92335033e73e80cf1f42180421b40cf9cfa09ac01289811f3a28fc0e340c5891239e2055c42512ed022e28a8d27139e358a041c60100f314242039083238a0532036c05b00560464016806b808601a41078217134a21ba02dc02b00b601ac014808b20c601e401e894d00060024041806d0bfe04140674083815639f404180c48117130c03c80d700de040c08086010bfe041404583a3008613ec00180091e960e4c7a241058bfe180426181051082124402189231522276474541058086248c5488e848203035c0378407098601b4401847b090e183441681051082124409c8100820b2f547df4103804a2f540818043152205ec1398a3f083e25dc7d041039bfe3e6c42784fb0b46111a06ac0430c41033e00d8f44818b006c7cd40ab9dc63cf401e89288113248c694406d80de101c401848709121bea035c05b005601ac300806d011202ac045807901ae01bc20383a30ee213ec25c83bb0086233400180091e9502ae3008179005a035c037840700862a4449186fb1d16121c136815903d244f204ec889172d02262ff85bf1dc611dc3de8f9b21c2056444b830f1352173c4d2804303d2183c3928f3d089a2a448388ae301ea0a941db859722720842036c5ff0056009403e807901ae01bc0448407013a010c3648a91125207bc73984e117fa0d4c0ac826f06ce0a7c036409d80fa00ac03c80890bfe220c02186c91522248c2e58ec6811317fc04486c913a502262ff80430d922a4480389cb1d464044136821480d700ac035808900f1024e004912a8113035c03785150111022e2e789ee811300947cf87bd0b9e172c2e18f3d1f3213a423d8a3f021a2a42035c5cf00d6035c0218a91011216fc03785150f1e252c3dd8ea48113035c0378515004a1a2c7b1878d213a172c4328089152206cc22f810c81131d3c735826f00c501ae015802d1252444c0de81a5054a0764089405b8056016c03584c3004a18042ff807901123edc7d88393108214742484089804a1b240218069044a045405b406b8b9e00b401280d700523e5c6b5816f025e05ea014c16f0d120b140148aa280b700ac02d806b0bfe01e42e780251e821b247ba406b80b601ac01580798b9e00b2035c0d70b9e00947ad85151ab1016e0158179005a035c02d806b00de180401285bf0d92010c7cb8fb7110a2a4420387bb02b209b41b3829f146e01b63088ad880d7035c036841f00d60eda036c0d7004a01bc4318a11149a1fbc7cb85430ec1016e0158179005a009402d85ff016e3ffc03c804306a605642038a91207e07a40838eb680b700ac0bc802d01ae016c035c3bd004a16f43e4806f158e3e5c4a5876080b700ac0bc802d01ae0edc20f846d004a291403784071f2e1e3c74f4059832e006420d40578116015a015c1df005601ac01280591f8e016c7c380191c1e2e4400d80d91e9e024c7eb80071fba27fc4e48e8e80b724e4015805900da3d3c5c88e0f11a20164015805b00db0164015806b1f8e00940368f8708263f744ff80890bfa3f5c00d892a8113006458e8e0f091203640038e8e80db00ac02c82cf00da02747ec89a91fba17f40448fd6813b01b4015805901fa01ac7e3807d1faa3f6c3e0888902e62e5c7eb826704ea086c1e2844b1d1d01b6015805901fa01ac7e38b870b7a1f04402860908f6122411a8e8e80b708a47a74059805601ac02d8059013a01b405590e702de0ef42e0865f018a2e4400c8e350a7638c2055c369170e03f42e0865f0e2a0ba46cb82b51a5d01b604e805900b600ac03580ab019e0354154806d230e073c06284b913020d147b8406d80b20274055802b00d6033c06a806d02062e4400d81ba8207016c02c809d015600ac03580cf01aa01b41548901003238b471a810313e6258a06ac02b01a901b6015806b00b2027405580cf00da0164154802b00d6)) (q (ReplayFast.packedGroup 6 0x1dcc7068bd50111027604a80d71aee354c20980431b0a2a443008509133e34aa04ac0251f92035c0128f5108263f9430085151af502060ef80810012000c034802b0452010c770409380863bca040c069005600b406b80431522000c04080930d923e146b28e7b080e122484286cb218612e430084fb07720eec7c98597003e10ac44b830f06ba1cfc3e74093805600b406b804315220204034806b1f0a05a46b281c31cf5020603480251f123f240128069010235ec01580d71ded02060128069080e024c708802701023f82049c02500d200ac77b86c91fc21094034802514323f82034c0690056016c049803a80ff051c1db406983be01a203ec3cf08d901a6034802b00b600ec03e807f1eb2010c5488e6d012a3dbc24488b70f3e1fbc5ea8f6d227e19dc15280e91545025602d802b0076010c54880d71cda22dc3f7909f05da006414c8dee80ff016c015803b00d201f403f912d012a02c404e804312460da475540b1835e02741a488c317aa3aba04eceb10086248a04ad12d08260aa404a809d230e257425c8eb3122e3ab447f80191b890276154895d1d55025620985d708720cdc02180191b8a006c75685fd2152218c17681ca80ff016c015803b00d201f40218a9100fe3fe404a83691fe502565488e9d035e0d0c152816f20d62a8a03fc05b1d3a09ac03484131ff6065c35282a923ba060c3f387ed230e223c85584b90d6a11ac3848705215101f60128f6700862a440018ea900fa408403f8369203501fe0d783b1068501f613580250826408c15489f9087203240d4901b0bfa0f643c9901c80d30254015805b007602c40218a9100d202740218a910d9201f403f8f6f1cda439c24481bb06d901f60218a9100fa1ae406a8eb080fb03547fc40698076010c548809d00862a44364807d00d201fc7368f691ed6122430485bd02e606ec4c08f6c80d301f43648043152202e435c88831d5a3abc4c08eb3134a091408b806881733fcc74e8ff504d61e3c2fe854b1ff6222c4c083e122d63fda058c0950056016c01d80b100862a4404e80d51ff23dbc35c8eb0816300ac02d803b0b7e02540218a91013a170c03482170f7626942ed81a5054a02c47368f69036a1ee2058c5c30056016c01d8043152202c435c88830f2902c609d8ff2813b3e5479f89231cfd0256015805b007600940358fa2811f0754168408780160f3c041c02500e32c2c4f883b680b7077c041809300b5017e3ba83ec80b7021c038808300be016c0218a91011e18042ff80950c0207bc00d89e0812b0f1c04a801b128d023e0218a9101ae16f43e490ab011e02742038703018a0e7204ecd271342358a047c5bd003242ac0cb81ad099e343c69d877306be022625c81b6810f020c049802500e2020c06b805f00b602240218a91010e180405b84352079021e00c8025010e3dcc07f8d58810f00942de808f032e133c043408f835a371a044c02500e2020c06b805f00b6010c54880890c0202dc00d891c811300942de88630f9229344268d590f4a34c2041c05f00e2016c0158089005a2e1c5c880191bce020c6884089804a00ac00c8ddd172200b202fc05b0056017c047809300b601c402f802b011e02742098019011217fc0218897061e2a442cb80b1003612fc7be40b19be637d41ec919902d6014a044c413032e225c18780d700862a442de87c9011212fc6ad860b1ce102263e48088813b024c012841300aa010c44b830f152212fc072408f820200b45c88a0880bf017c0048003008601c402f80090006016c015808f170e02742ff803f017200640588dbb1022173c1038b7510ca439c1338de3131e379205cc0191bc2173c4b0870102450276015805b00e2017c0478b870012000c2de87c9013a006401f80b19a22182c6dd409d8056016c038805f011e42748448009000603cc38a8731097205448b4847b01a6099c14b91dd1e69023e0128b910759017e02d8071005600b4012805f01ae104c0cb808f0bfe44b4266809d06be06dc25c8bcd080e006c6ae409d804a017c00c8413032e18146fa8dbd080e26a418790c31bee13ec4ca85c91bf1023e012805f01ae104c0cb909d0b7a20e43e4912d003202241af81b709720f8c23540898c0a182c6de40718112024c044805b016201c41b4835f0ea501c604e808900b601c4300808f020e23fc0614071811202c4896809d00b6033c08180711eca12847ae4071a25a040c0849187231a12e420f8071176240646c98ea709f613f427f82a904d6429c00c91dd229238a43f387ed0902207c447879d20fe049c35983eb01720b5c202816d113d04260cb900d20163a84154826b0032477471087e7003606dc44788fd200d040e0128f5b1ffa40148018e9f230e0aa413584b904a200643f38e1f111e006c5bd8ffe819f035c04440b1813a022402d8103019e0064058410380b6022404e85d70206041e300912d05b9040e84e8839019e175c0cb804315220b743b980190972040c0db8dec8207065c0d681b71b85033e0128f5b200a06bc02186011522218c36c8e9e8187006471440b182f60d7c20f85b51c510276044805b013a02c40498413032e00940618f5d0086461c8cc8a9121ce12e47b086bf1cd502c604985d70826009402a8043152239ac87384131ec626544c08f60813b016c20980890d16024c209809d01ae) (q (ReplayFast.packedGroup 6 0x8cc69041239072033e17a850d16c2033c12a4119a30e170c0e4856d07b2036c01985f709b6092208ac2d3085e10a4166820f042e10c405185970562066420881770e8a1212072c431005502de00e8e728157142c2e34093808e131a048c9b30055022e094834e810f00747b54071884e090c4b5405f93520fe202cc01d1ee9015600e8f5e808b00747c14029816e408c2fe901c803b009430f8029008a00747a080590122015202cc045003a3d0407280451ef601647b3805f148e484c7ad85fd20c6271c6ac405f808a00747a0809301c90166022801d09363d0200ec61f00520074185866f009e170417e82ad122622ac34a80f1054500760228029173e37c47bd801d1ece109409b8ed5043a2bf200ec029173e04dc00e4045811600a4022830d00be00b404381ab00e2016428580191b7a37b42448b87154a344a048c66f06164664027826301e20b64151408b8bfe0166014804500be021c0d58058810f00a4022805f01da021c2ff8f3e810f0114014805f061a00b403881ab01da3cf46f48e67010e1094421408780be02440224071810e187c02f8070810f00a40d5804480bf00a447180458c3e017c0438045025a011430f8118808b187c022808700be2402022c0870c3e017c04580870c3e017c02288a70c3e04d4043805f13c214340cb8019163a0454182408b8bfa2782043c61f00be011401480870bfe048c055812f170e022a097c3e5005a17fc30f8ded084a440425c83bb14862a72091c61f010e04661f2805f00e103564c48f4a812300a40768f3e80e30f3c0058070810f017c0228029010e02440dd8a470245024600e8f4b1d9a046431c401da2aa0b3415d8465003a0692043c05f026a021a02fc0450fc606ec0168a47242647440914045805201140cb805f01260354480812b13c21424097809081df18d484c888681ab0c245cd80d505a9024e014804306121f8c04940919b7a081473b405f805215ac0b34045808600a4184804502763d2c7338f3d0bfa017c79f83f505aa3d24104809080bf3cf408c850915822e8441b805f1aa10116014856b02763d2c73385fd01de37a40228f3f084a46544bb40ef9e9603bc79f85090efe04047a3413b805204de02183090576419c0d282170e5504b6096812f93c200644e78dec81573d2c08c80ab1bd102464ef8634808b1d74022818702e20bbc8c2809082570afc27b4127950a097a089c3330715035611b822715d62a14898402980520be401540a38fe6091c5a44029804a00ac0148f511cd2028c79d804701aa3d344b989ba81ab00ac023813a814700a47ab80d51d9e3d442868e690056011c16682d30412107c6268f4d098220d443680a3022500a60158029025604dc09380470276239409781470ab206145c385f0828f37b40c28b871a25049e01481370056035402382cd05a6082420f8c4d024e028c2388f78824f0bd42868713028e2e1c0a68185024d05360518d60828f028c7b14137825637ec29e8029025637ec73c8f7b0056035402382d3059a10bc2149201189a3d942448a330e6602cc6b183d10252066421f88c0805300ac06a8edf1ca204ac6e98047005204da09dc3fb005500a676a82cd0642082420f8c4d1da204ec27d84c1106a21b445e80291db904ee190842f0b2e295209bc0191d99049e0518e76824739b44cf8f5881ab049c095802b024637c428f8043059a0c8406a8209083e18d47bc4123824e04ac01585fd024614bc84e85bd10721f240978925060904be733812d803236f2091c0431466048a095c7e30055049e01580431ef639e42978f65146625cc6fd853d0247269402182cd064223ec10b8af1075205dc1eb8b6481df10cc47b80ef09f60f2c5d183b4823b0f9404441199cce122479e40918712024208ac4891b7903c60d5837507020d04199822701e20962084c3770211044e45e8f548223011c85a401180221f62084c387055e0262083c5bd090e293c3e488ba80cf2dcc0fe84190ef20bdc0334061808e000c1848b9b02b608bc08e82ff00c22d7c482837a82070bb4332832a82031994160405587ba01547b340ff808e0dd41c08227065103be54f8be70a4a103a067c111021502661428098802b00548af4091808a2f8c048851b00f610ec12183810e8e109a062c3a5014204c437486e50255030e1848ba0813b02745d040b98a6a06c2058d20f0ef210640fe845a813b483c20c877916e607f404ac58f08b501a65c2803d00d1024e5c2806982b62834034406b80020f6a034c5310aaa047202dc043216901461f2824b00b500ae0288069011201ac7c3802b00760024001803d125501460348089005600ec06b8f4f004a3f4c0218a9100063a3c0058fc7091201ac7c384131fba01447ea918709720064707801b1fae17f48b44051804a01a40448fd31e9e104c7ee84891af232ac65781af0032383c00d8fd70bfa221c58f909d10b22c741df83c108121e6c84b85010b3a42bc0be87a904e2014407780ba80d70224015806b0075022604484df011200ac19e4089811200240018043010201a40158b9114a102260348081005600b404e80950112101c381840700862a440498413061e39a424490c3003213ec5448dea8127065c74d84890032386c00d81690d95022604a81971e9a024c2098a911fa23a3430085090b7a1dfc85580191f9e) (ReplayFast.packedGroup 6 0xa0c0bb853502d20784392860f21b5045e185853704ca0c34881866f022e123c458826305b20a8c06d81fb06821d045b4863b0d06186c2b38518804f009c03d415f882601320aec13d005503a624380e8828b077c7ca413f888a00aa09dc3bd00fd03b6079800708ce11a425c84fb0bba1bbc2c4859f11e603b209bc0f914d1048e0188a391265046e0a2875b192d014e00d811b00a6048a08dc01903be38a2029c019086200ac09580251c7e165c71a80a50112046c09d8e450cca0f6402941238032006c24e411b803206bc08d80770036393208dc40702f210c42438771074641a425c850b04ea2174016912d1ba101b601280c708623edc7d68fa1170e35d4203812b1f8a01dc7e1848707461b5c2fd893f04ea010c03641199ba20544714411585f60c0c05c407384421af4039405f8b320ff2026c05f009a1fac08a404d80be02cc01587e301fe00ac0bc8119012239ec5ea8f8f053e09d402640b3816600aa03ccfa91f8601e46b840b382f2017c5ea87e300ce03fc4d9811b053e01365ea8025026a28fc1b387e3008e130c1698429085e0ea40598a55082204fc47a84fb15b225d40268d291ad601bc2058d70822300940288fa281ef0574113405f80be00aa074c9a91f51017e09a80c70162017c7c289b31cf600947c481370b7902c602f80c701620094023824f04d6024474040bb84da164484a40b180be011c0588be307ce05c2058c9b3018e017c02380b11d0a131c7cd40b1818e011c05d80b101d102ee2308047086e218c0b987ef126a099c0f540b1808e0a2402384370b7a42740b98e8b0f92048c72980b109f62f9c40683a908021bb407b80ba81d310dc74440b190b2425c3a58af70162164205dc4c509e102c6133909d1152224c3a58af7163a1c34155847b0e5a0444358405f808e031c05889bf062a0e440c98d650622024409a8ee11cf604a40128f891f0a25cc02f82f30f3e02ec26280e90ddd02c601280c701623ec42fe82f91f6d02c6063815f00cf027444c80670e8602c20afc047189a060c0af8361004a011c063818f1ace3b8c87081930b6222744d9817b1cfa172c4d88335071a04a420081e92349064e18a82ca831f031c0af8093012226a40b9415f808e031c0c7815f00e31d7403882ef071205c20c7c0c7031d060e06381350306057c0c7c0930122061a0c6cef10bfa3baa0c5cd750bfa35ba0c3ce850bfa3a2a0c1c0c7004a04d42df8981062226cc0bdc179008e046c51f8173071a12d43ce82f31ace428c77141739d0e153473e416f88c23a74525877f1fed05b65d0877905f614d209cc6fd23d502960b680a50ba605ba052c197027202940b6416f83f22584004887106fa2ae44048194814b10c42e781f90fc621c41be8351044e08e40c74035806a02920b6c02b02730fc409c416b8baa436a0b4c35b009d05861408bf88273053c2e781f9001225840b091e7032a0a0451d815902720c0c10f83de82c70c24561416184f62ac20acc5cf02ee080409041418032373a020c04112e502164a9803a801f004c1438085001e07dc31385bf031a270413082db03fd02161c1823f00260a3404281928273197422b85ab10962af2076c4ad028100f65c2803d02b6190409c80ed0a6102d607984650169055e125802a806717e4271803282a32e1c03e4145932e161464b41118daa1a72083c001040d02061f280808097009402540d59e82031e167807a8137139406340898112026c0128df0813701ec0448de901360f740158089013603540838ded00f637a41ee841b027a0c2c0ab803914ce36f468982670912040431f8dd2820f026c3f880d481db15dc2ee40d581aa03b40448df71bda121c03d8de901360f7420d8df50bfe16f485584d71ba61a5c2d140ed811237dc06a8ded090e01ec6f4809b07ba03b46fc802b00f602246f4809b07ba106c33782c1061611146e988ab1be6142c1338ab281db026c13990e681ab02246fb809b00f637a406a801d1b7a37d424581450b9a37e417390db1be621546f540d58136022403d8de907ba054403e409b81360224076801d09ba0352076c08901da26cc6f740ed811203b46fd86010a1202246f685bd20fe0fb41198d1281db026c0448dfb022212ac6f7409b8112026c6f78df71bf613742fe8135020e37b204dc0891bf61804284809b011216e46fd409b811237b45278df6811301ec012851f00f60064044801d1cce3d1404d89a908623d1c01584311e7e0c34185813d005a00e428588ab1aa2099c18f409b80f60064044801d1e8a10c404d80d580ee00aa04dc01d1e8a10c479f8f4b0a1203b47338f4709161f544de8833083e41bc8bb83b707ee3cf2044c07b0032056406a808902ae0472044c07b0032056400c807b1e8e03541f2809b1e7a02241f2830d027a00b401c850b0746354204dc3e501aa026c04440d5803201ec06a815993663cfa06ac07b003203520abc30b075d0546247802a80e310c40b8818705ca461421d8071070228520a6c66b0581045e39d87250eae0552076cf4b0c023cfa051c0771c9901ee08a8219022a0e1408a80a301da01dc15d8a610562419c08b823b057901c64b5807b00e1051e13c89cd0bfa38ba08bc1a5022e069a09dd0e11c8904de3e490ab1249048e3d69089024504be021844a8233136c01541158056046408a802a825b)))) (q (q (ReplayFast.packedGroup 6 0x1fc49480090092180402980090c02031c03280051f42002c03f8002800b01fc49480050112019406380090c020124049839502ae3e4c014806d1f7900a606380650012180404980a3127a055c7c980291aea101c04d81051f6d028e03f8a90813719c4870402980ca031c03f8929000a00243008049013600a47c9409b8126055a014cba10ef205b418480a2801301fc4948005012600ac01480c70126019403f80251522313451980031f4601dc49e8f951ad200247d4808904ea253c3cf8a4d11020604016803183d2058a014c07f012602940028089005200c404d802b003238b46268905026204240128e1d1b8a38cc718831b0ca1028e07a82af08c9026e0188377014a0014059830901ea0abc2fa80e280630294024807f0126028c08a802a80530294024807f00ca170c04d80a3005207ec1968030805314d401440a383ca079c0fd85348137170c052804900fe01941bf81d3005204cc37582e305be048c0eb825f016500a601481e680ff024c01580250156180404d8093007e16a405180770156180404d8093008600b401f80890072077c05f88b90a1a14ec00c83bd1a3201fc2e38dc4817f180423f40b58b162d5a055c09b012600fc03289e50126010c051802d005602ac01f8065016a009471f40b58032026a055c09b007e028c044803900ca01dc00c850b1a4a393405583a30231026e0218039018e024c032809b1f5a35d405980251f6e24fc03b8fc30746077c7d0409b812600ac05a803f0146022404980c7007218046b48043007601940128fa3127e01dc7d485c7127a03e4097809b1f2a04ec29d40b58126031c01c86011ad2010c01d803f01460224024800100ca0774109821f016605547d480251f4624fc2e3893d01f2178c07984928167024c01540a38002031c0498065014a07e42e7810702ca2adc05183df0a6a0a0401540a383f2024c08385cf00022adc1938159060600aa049c0750862012600280b30146012400c80251c71012605a80a30126012402380050112031c28680bf00ce04d468f8e230006001c6e585c7030a12247238e1502061e5a05fc019016502d605180b3000a046a051c0b30032009405985fd0126012402380050112031c0328e3f00ce04d45488d251c523744094848902420bcc3cf80bf04ea028a059c0930092011c0028089018e0194033818b022e26fc05985fd026a3e8405a80251f6d02d62fe80fd15223a2c094848912da0bcc3cf83d1085e10a405f8a550332099c13a843f0aa63f0c2e58b928167031c0248065026a3e6c0028fc10112024c08b89bf00ce062c0238a91030e00947d8850d0912171c3cb81031f7d024e0028089018e04fc12580b3004a00140448049008e02d42fe813f003238e409a8a911c46024c6e5413f828602d42fe8005125a00140638065017204fa0a1c0b50bfa00140638065028e3baa05ac005018e019405a818d0286051e05c89be8287031c0028089022f092c05940b5809204d40128117000a031c0328121016a04fe00c895482430124002808900ca048400c8dd11c52024c70d4121800a019448e411b80ca006472441179366012205cc043152202d6021822f0612058c4d28ba1010b07cc4fd81248093031c0328165000a00640a340058fc600140154029992e0d5405c81d302661ba408d40058fc6045c002801b005100d61bf80b48053019401f80290c022a447654029807e2a447564005822e00fc03280af02421804626801b03763fd40148d99000a2e840fe85b3006a0c240a140298c0200fc0328049027e02140128029091214343cb85c705da40b44f381e714ce0cbc13f837a827f02bc09bc9a506122d7a090c01b007e313408b80652062404c01280290912418c6da8407218613ec2858ad312a5045e032861f022e1f8c0128028822f1f8c23085fd0bfe187c01f80c700ca05940dd8c4d1ff603640038eb30912045c3358665206e40d41b3865104ea40ac09081370632279c0f381fb06f504de30f83770eb22bb4316862f15be29ec04682af0f11048633285bf007e17b412d82a313ce074c17181e90a21045e03285ff0bfa00fc6268ffb01b2001c7598489000a367c30f84610582008c042873306ee0e1c09482af013209841b382e112fa06744ab40b584fa04da011c03f0632079c011826280cb031c03280b501d302941ee40b580ca02d447180e881e300747a240e991b203a404480ed88620132074c04700e601347a28a91003902d603a8065816a03a400481cd00c902d607880ed01d2045c05a8009163207e42e783df08b20654873821f0a6a0a043a082c7157a1d9432b863b07fe1c9c42985190aa20c9407340b581d2045c07880ed125207e42e783df146200240218121032a089c4c08357009e02d414e411781d20c04183815881e301ec076c03f125203a609f811702ba057c07480c70356013479f40e9811201340af807b1f4a0c3403d80251f460c2c4d48fa9091e19bc04488b104c603c413382d90546026c7ca80e90a0e20cc1e880ec82bf17fc0b4807b0112057c185830d0cde123c0168d6f1162098c07882d9004a3ec44d4850b1f7e0a8c1d18f9b0137173404d41698bfe00fc0638f45027a057a0aec413011200fc0ae40f9800e0e1c07c81c0822f04fc0158027861604f4458866f04c60b64000820d004e123c29b8493022e) (ReplayFast.packedGroup 6 0x101c1784001804a005401d800d02be003c5c38d6b000224fc080400f802a009406b400d802e009400a8179001a0134740801301b224a401580390086003c14380f90b7e09840f8826302c2229200bc025002a005c0018057029e00aa026c0af009a137c012801502be055c015814f147e041a026c17909be0032018c1172235005600a80c7004a01347c48077008e00540638025009a3e2403181351f2e00c4773809d1ad601d406a80bf0f3e022c5488e80809b0054063802500ea035412581108063005406380750622009406a804700ca3ed42188071009a043c0398f8902c600c411781f300da089c1338aeb226101ce00a8075004a019421880b101a9019600a8025029a01d407680d480971a8c406402f901a2a7c02381e3012a079200ac0c7002a00bc1848047009604f401b80ab017e1ec407e88a9022a41bc855892500ca2a447294065a1560bb42868b6116ae048c06084b908f6042c031872d029219944c3812b01ce038412b8790805f01d4017401580ea0054076804b065619940598062809704d4026402f81da0056230808900e603c400a800c800301ec032802f007600043e387c920fe0e6484c80cc805f0194044843102dd000603d8065009602240ae813d009e148c185830d00020b641338ee7030205fc0f481a903c226a4031888d1d020a0c29a85691f621094017812e806f009407b803b020600dc0408f4a806f00dc08180bd00fa3a2a01bc037020502f60818fb7017a157403141039f423edc0908fa1020600ac07bc0251f6e03dc7d081751e9600947db811d024304fc745411d82063e4c0a280ed020700947db811d00c60a2c533810306123bc208ec0251f6e121c08e4103827e3a2c0818d75015641fc4d9803b080e048209fc1031aea122409f803b008e025a0bac39502f20032081c0251f6e040c0128fb7091208cc74540b1849602c20b9c07b0925051e06381b6823b040c7db40f7801603dc2378ef0810300944948081029e015a01bc0f7006e3bc207bc0251f6e04a409a803a80df06443798a1d06e10036026806f1722013403780f70076036400d80f1001a04cc6a840f78fc601be04480f700de01d401d406f823a053c0318147128235d403790da81ef0e9c044404d804a3e5c0af843102e613ec47b80f7009a01d479e40f789f6238c7d0850d1dc6058c1178231046e03da0b9c07508623cf40b98f9f025601320b9c4311e7a05bc7d08f9b02e30b4c20f816c82df011c09e804c82db18d44868b3482bf00ac012815f00763e5c28586f1061a3b8a0afc03b02da00947cb8a910086057a0b6c0251f2e39f408c807980ee01e202ec05d022905ae2d68114810f022400d808680ab022400d8054813b01dc04e4169825200b20b2c01900fd057e0948ee282bb00940288f888167011c05980aa82b302940a882a282af00ec20383a71ad504ee087812b1f69043e01f8fb1009a055c77381591d021f8c05f8a4d021e3edc32781e9223626a403c410f81a6426c01d810f027614e46b541599dce00fc09e870f1f6e1f8c6b5810f0075055e18487e3007604cc5d08d6a82233e2402684310221035e7cb803b01ae04cc6b541559ad6359c4a08d7482a7099c0364147890e04fa0a2c05100750016002816e8177001405d40ef800a03ba0a1c005099d04fe00286ca827700140a94133800a1452098c00507d904be002839e825b00140ba4129800a4742091c005149d04860028504823700145bc4119800a1dfa083c005163d032600280c88203001483c40fd800a4272069c00520b9033600283ea8183001438840a9800a18da031c07900c6047401d407981523bb41868063008615ac0b38f9d000a00947d98a3300f102a60548f9d00c600ec0128fb30a1603046b88039046604f474389cf1f85030600289c681530014031803b0b9a00940608fb280c700940318fb28147001421b4063826a26cc7ce8461008e28fc04b403b81460514015803b1f5200140ef8062807702a4080803a817f001443140a9819a03f408180bf0056042405440cd800a0622054c0050056001c079828b075e243c06680d30b7611ec90280a906e6127a05fc4891cfd026e04d919a814700947d140638f463e5202dc00510b5012e0258dfd01460144700404b809637fc0518e01004a380c03b807f00b62504705405b809602fc6ff404b804a380c0518e0100b6382c284804b0ba2041a02dc9a90097016c03f80251c0636fc031804b017a17540444063800a028c03f8dbf00560094701848b09ca38147008e0900c60d3413a8e0b02d60222051c047014604d46ff4117a12e04560028858820f00140058025045a380a02dc3cf00b638043ae83ab11a6128a02dc005004a380c8e8805b1ba902fe4d480be820b1224081c609015502fe03f8005004a1e8c70140b3a1561f244ed40a39522028a055c0050b79028e0028dbf0b7a00943ef8e028137001442f4097800a0c5a049c1771416026203fc0050126009471d807f018e022470384130cf6393203fc07f014a23bc70340939c6204d403fc0051c4a009471d85bd0f9242ac03f8e31124a011c5488dcc80ff0014012807b1c0e01942de907f1c9a389471d8509139e0fb40968dcc80db00148634065814a104c044404180820152024cb3105d500a602382d51122025a004c0a5082606ac044400580ca)) (q (ReplayFast.packedGroup 6 0xc0008009000e029402a8013001e004413a811902d614241344011800e000c00080090022262480b4011801e004c00380030002029402a86651312004200bc001014a05a2008c025000600040048007014a404c80681af10fe05ac3d88267170e098c1b58d9305da00b452590bc801f004c00380030002002403b91870972026c254901680170004001800708fe0004052800b02d22a44007400b8002029402181688007000c005400f800202940cb802702c608bc11b80208017054400a800b079e036404140038002002400d869102ce2c2c00583cf002246ec00183b7001e005c16880ad04920de40958364802f00442df800103421cbc0df80f501b60564130400f8016000c8dd801102ce16fc272801b000202940cb821303ba23145c6808e800f008c0958025000e00045c38009014a003c01f801b1522004c00b8059003a0114244810d1ab9005e003800f003600fc5488013020a00940008007170e002400b81331b51005e0038133004a0004003800f003600fc5488013170e369c00b80771b4a04e402e819b01dd003e0128001170e0064055800f0286346a007d0ab00022e1c00c800903a2050c6924007804a00045c3801900520294017800f1c56041408a8dc5212e2a4400385e301e6010c01a8e2d02e6007c857400f804a000400d803f1522004c014802f170e00240528105203a408c6ca870b0f3a003c012808b00ee407a017c001014a02244f580868053011c548801588620052013c0430002065c8988a7502c61124117402381ca00ac0488014803f0e040534017804a1102006c5cb001900560098001014a03a4023801501120094038804100b100563f180130002011c074801f004a01c400a802301561f248558925002e3842011c7390001007e013801f005e0b4c21785970821007e00081970046011c0748071004e0df44388303044e0e1c5ea85cb047a185c3a180290c32455423283d1003e234c20840298cca261c012800101d2032c037809f07a212ba013c047000203a40128023032e03fc00981e903e6009c01482d506ee00dc12e80390b96024c3a1861300bd00e608a90972236059201bc1e902a600040cb80ff004e00a41bb81f3013207a41308aaf0b7e011c00080e9032e019c1698429085e052c01b889d009602fc2088a4d07ae03ec48d817c806f0f640e98032804f07cc00080a5032e075c1138aeb024d008e000819701fe019c0238b9b061202141174021950a089a00bc0190001005602380a3002700540158001002e00547568021014a02dc2098eb300263aac01180c51d61008e00084e51d3a03f441c80a5231a171420f80b50c6a27f40164015804200940098023002a009c74981351332011c74686e3012d009e00080150026029405b802700321f8c6e440279332045484b8001017600643f1807e802b008c0108001014a02dc01380151d923a5415480c900321f8c18940158002104c06980fd0f56422441c8015007200dc73180cf1d3100de00a80010fc60b4c20f816d0c6a14341058dba802b000400a803b006d00560008019002900ee000803b01ba0aa46e0820b081a18d201dd06302b6011c17f812505da2cd427d811f07f9009e00080a5016e104c01180131d7e3b147618e9301fa0aa484482550032245c17a8dc90972051c72e40238042004c00080a5016e104c09580231d7e3b1476180271cba0c24030803a804f14340b840238002029405b80210256008c0698b452136009c01c87e300760bb40248e631b761d2c8c6820b083e02a2024c50d12f6050201dc001014a065c1be82d5046e089c54288da80730004209803780321f8c6e840278002065c01340238002029405b84130042065c76580fd1072008c72f802780c202e2011c54116c1008600b80251d52000400c87e31b8d005e01280130042004c00080a5016e009c01b80fd107201440118e8d002e3a4a011c0230002029405b8013004a00dc28480d30eea241c01380391b8613946e440398002104c1f280a50252003e007802c806f009c00084131d8a139475340278002104c0138b87026634ea013c0d30eea142409880fd10722e1c1208d328047000405280b70826004c75f84a91d95008675a84e5170e3a7c0998d30802f0f3419140138002029405b81af0826045484b817f04ce005c00c817d03d20094050801317360df43f182ed1b9637446e78dbb166e371a009c001014a02dc0d78115212e05fc1338017003205f40f480250bae058c0098dbb1b8e04a46e24013814200fc06c89e703c603ac08482af01ea004c06f8021011a0eda00bc001014a02dc20981af022a425c0be81e900b61f3400c802b10e20df48aa820905da067c15283a1002e3a6c6e08e951d32034447b401780b61f3400c81af23c600563f18dce802701240714001818e0002006c66500460ddc1c3837f171a09fc04c809305da0b7c396869f08f6046a000c00d002a00ec0008169002a00ac012801500760c3401b82a702be004c20380c300ee05540314013802a00ec0008509025a01e2000c001002610040d140138002005401d800d02ba004c09e866f0a460c2c027806b171a0f3c09581ed004e044c4894013806e009400080150076002c89589b91dcd003e18480688003005401d800d02ba009406a815f0002006c09d4001804a005401d815f0002) (q (ReplayFast.packedGroup 2 0x1dc012800d007e000c0028001014a001c7ad900115222e1c009803100ba07a40d481af1ffa078c1ec918d0b8604ac5788032801b009400180050002002e00384f2800b00a4005803f001e2a445c38137004a00fc0038003000200247fd8a9114960034002400f8016003c01280010012005c184803c801f) (ReplayFast.packedGroup 1 0x300020242001c001002a00aa000c0ab2156002c00284310036000c0008009000e006402981d11c39002e0128001000a006c001800a800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36973 : (runProg 6 (evenMask 217) (s36973,get4 s36973 0) p36973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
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
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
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
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h73 h75 h85 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u118 (R u113 (R u85 Z2714 85) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s36973 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7751,(R u65 Z20 65)⟩,⟨(R u118 Z1134 118),Z5288,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1924,Z6132,Z1924,Z1924⟩,⟨(R u49 Z2698 49),Z7099,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z330,Z3832,Z330,Z330⟩,⟨Z1338,Z5520,Z1338,Z1338⟩,⟨Z2140,Z6376,Z2140,Z2140⟩,⟨(R (R Z2970 u50 50) u57 57),Z7220,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z622,Z4848,Z622,Z622⟩,⟨(R u85 Z1501 85),Z5671,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2307,Z6692,Z2307,Z2307⟩,⟨Z3114,Z7443,Z3114,Z3114⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5134,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5831,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2433 112),Z6989,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,Z7561,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3661,Z7801,(R u68 Z183 68)⟩,⟨(R u85 Z1190 85),Z5338,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1980,Z6182,Z1980,Z1980⟩,⟨Z2789,Z7131,Z2789,Z2789⟩⟩,⟨⟨(R Z378 u4 4),Z3864,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1358,Z5561,Z1358,Z1358⟩,⟨Z2176,Z6440,Z2176,Z2176⟩,⟨Z2997,Z7251,Z2997,Z2997⟩⟩,⟨⟨(R Z667 u73 73),Z4927,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1533 32),Z5707,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,Z6898,Z2333,Z2333⟩,⟨Z3150,Z7471,Z3150,Z3150⟩⟩,⟨⟨Z967,Z5158,Z967,Z967⟩,⟨Z1750,Z5863,Z1750,Z1750⟩,⟨(R u112 Z2473 112),Z7016,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3433,Z7596,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3710,Z7828,(R u65 Z233 65)⟩,⟨(R u96 Z1241 96),Z5375,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6230,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2834 u115 115) u117 117),Z7160,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z497,Z3884,Z497,Z497⟩,⟨(R u75 Z1403 75),Z5583,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2219 75),Z6528,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3035,Z7280,Z3035,Z3035⟩⟩,⟨⟨Z719,Z5063,Z719,Z719⟩,⟨(R u32 Z1576 32),Z5744,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),Z6935,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u118 Z3193 118),Z7494,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u68 Z1021 68),Z5205,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨Z1832,Z6030,Z1832,Z1832⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z7042,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩,⟨Z3488,Z7629,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z290,Z3773,Z290,Z290⟩,⟨(R (R Z1304 u73 73) u81 81),Z5416,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2083,Z6336,Z2083,Z2083⟩,⟨(R u113 Z2924 113),Z7199,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4774,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1450 96),Z5628,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),Z6608,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3077,Z7412,Z3077,Z3077⟩⟩,⟨⟨(R u75 Z767 75),Z5092,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1608 96),Z5784,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2390 112),Z6957,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3264,Z7528,Z3264,Z3264⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5257,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u68 Z1863 68),Z6080,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7078,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3534,Z7714,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3619,Z7756,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1148,Z5303,Z1148,Z1148⟩,⟨Z1942,Z6140,Z1942,Z1942⟩,⟨(R u118 Z2775 118),Z7105,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z340,Z3848,Z340,Z340⟩,⟨Z1342,Z5526,Z1342,Z1342⟩,⟨Z2145,Z6392,Z2145,Z2145⟩,⟨Z2982,Z7225,Z2982,Z2982⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4869,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1509 85),Z5689,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2312,Z6708,Z2312,Z2312⟩,⟨Z3121,Z7449,Z3121,Z3121⟩⟩,⟨⟨Z926,Z5138,Z926,Z926⟩,⟨(R u96 Z1653 96),Z5836,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2437 112),Z6994,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3376,Z7581,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3668,Z7806,(R u68 Z187 68)⟩,⟨(R u32 Z1209 32),Z5349,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u99 Z2004 99),Z6194,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨Z2796,Z7136,Z2796,Z2796⟩⟩,⟨⟨(R u68 Z391 68),Z3870,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨Z1375,Z5565,Z1375,Z1375⟩,⟨Z2181,Z6496,Z2181,Z2181⟩,⟨Z3006,Z7265,Z3006,Z3006⟩⟩,⟨⟨Z676,Z5001,Z676,Z676⟩,⟨(R u96 Z1547 96),Z5715,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2338,Z6904,Z2338,Z2338⟩,⟨(R Z3156 u117 117),Z7476,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z989,Z5171,Z989,Z989⟩,⟨(R Z1759 u97 97),Z5867,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2477 112),Z7021,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3439,Z7609,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z247,Z3756,Z7849,Z247⟩,⟨(R u96 Z1247 96),Z5398,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6300,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2839 u115 115) u117 117),Z7169,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z504,Z4751,Z504,Z504⟩,⟨(R u32 Z1414 32),Z5597,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u99 Z2229 99),Z6544,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3044,Z7288,Z3044,Z3044⟩⟩,⟨⟨Z724,Z5067,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5748,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6942,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,Z7499,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z1025 68),Z5224,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u99 Z1845 99),Z6042,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u113 Z2552 113),Z7047,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,Z7690,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z297,Z3799,Z297,Z297⟩,⟨Z1313,Z5449,Z1313,Z1313⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6344,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),Z7204,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z565,Z4796,Z565,Z565⟩,⟨(R u96 Z1458 96),Z5634,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2274 112),Z6628,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3087,Z7417,Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5106,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1632 32),Z5788,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),Z6963,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7540,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1095,Z5261,Z1095,Z1095⟩,⟨(R (R Z1893 u5 5) u33 33),Z6096,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2668,Z7082,Z2668,Z2668⟩,⟨Z3557,Z7720,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3637,Z7764,(R u65 Z68 65)⟩,⟨(R u85 Z1177 85),Z5308,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u118 Z1953 118),Z6156,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2779 118),Z7121,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3854,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1349,Z5531,Z1349,Z1349⟩,⟨Z2162,Z6406,Z2162,Z2162⟩,⟨Z2988,Z7241,Z2988,Z2988⟩⟩,⟨⟨Z652,Z4900,Z652,Z652⟩,⟨Z1515,Z5699,Z1515,Z1515⟩,⟨Z2319,Z6886,Z2319,Z2319⟩,⟨(R Z3130 u57 57),Z7461,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z932 u81 81),Z5143,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),Z5847,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2461 48),Z6999,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,Z7586,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z3677,Z7814,(R u68 (R Z191 u67 67) 68)⟩,⟨(R u32 Z1218 32),Z5360,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2015 99),Z6208,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨Z2807,Z7149,Z2807,Z2807⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨(R u75 Z1394 75),Z5574,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2185,Z6504,Z2185,Z2185⟩,⟨(R (R Z3021 u51 51) u57 57),Z7270,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z5053,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5724,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,Z6910,Z2342,Z2342⟩,⟨(R Z3179 u54 54),Z7484,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z1002,Z5185,Z1002,Z1002⟩,⟨(R Z1763 u97 97),Z5871,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2481 112),Z7031,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3449,Z7614,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z267,Z3761,Z267,Z267⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5402,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),Z6312,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2865,Z7188,Z2865,Z2865⟩⟩,⟨⟨(R Z508 u73 73),Z4757,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1426 32),Z5605,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u99 (R u75 Z2233 75) 99),Z6560,(R u99 (R u75 Z2233 75) 99),(R u99 (R u75 Z2233 75) 99)⟩,⟨(R Z3050 u115 115),Z7401,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z745 u11 11),Z5071,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1600 96),Z5752,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6946,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3235,Z7515,Z3235,Z3235⟩⟩,⟨⟨(R u68 Z1034 68),Z5236,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u99 Z1850 99),Z6050,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2556 113),Z7052,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,Z7696,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3822,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨Z2121,Z6358,Z2121,Z2121⟩,⟨(R u113 Z2939 113),Z7209,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z591 u4 4),Z4817,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1479,Z5647,Z1479,Z1479⟩,⟨(R u112 Z2281 112),Z6644,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3101,Z7422,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5114,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1640 32),Z5801,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2409 48),Z6968,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7545,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 Z1122 85),Z5265,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨Z2674,Z7088,Z2674,Z2674⟩,⟨Z3564,Z7741,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3653,Z7768,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u85 Z1186 85),Z5332,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u118 Z1960 118),Z6168,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7126,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z353,Z3860,Z353,Z353⟩,⟨Z1354,Z5541,Z1354,Z1354⟩,⟨Z2169,Z6422,Z2169,Z2169⟩,⟨Z2993,Z7246,Z2993,Z2993⟩⟩,⟨⟨Z659,Z4910,Z659,Z659⟩,⟨(R u32 Z1523 32),Z5703,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2329,Z6893,Z2329,Z2329⟩,⟨Z3138,Z7466,Z3138,Z3138⟩⟩,⟨⟨Z941,Z5147,Z941,Z941⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5851,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2468 48),Z7012,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3412,Z7591,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3703,Z7819,(R u85 (R u65 Z226 65) 85)⟩,⟨(R u96 Z1232 96),Z5369,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u99 Z2021 99),Z6222,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2821,Z7154,Z2821,Z2821⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3879,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u75 Z1398 75),Z5578,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨Z3028,Z7275,Z3028,Z3028⟩⟩,⟨⟨Z704,Z5059,Z704,Z704⟩,⟨(R u96 Z1561 96),Z5733,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2346,Z6915,Z2346,Z2346⟩,⟨(R Z3184 u54 54),Z7488,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1016,Z5192,Z1016,Z1016⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5930,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2485 112),Z7035,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3460,Z7619,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z281,Z3765,Z281,Z281⟩,⟨Z1284,Z5412,Z1284,Z1284⟩,⟨(R u112 Z2071 112),Z6324,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u118 Z2870 118),Z7194,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u75 Z545 75),Z4763,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1440 96),Z5618,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2249 48),Z6602,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3055,Z7407,Z3055,Z3055⟩⟩,⟨⟨(R Z749 u11 11),Z5083,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1604 96),Z5779,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6952,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3259,Z7523,Z3259,Z3259⟩⟩,⟨⟨(R u85 Z1071 85),Z5248,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨(R u99 (R u68 Z1854 68) 99),Z6062,(R u99 (R u68 Z1854 68) 99),(R u99 (R u68 Z1854 68) 99)⟩,⟨Z2645,Z7072,Z2645,Z2645⟩,⟨Z3515,Z7709,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3828,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨Z1333,Z5508,Z1333,Z1333⟩,⟨(R (R Z2135 u73 73) u97 97),Z6372,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2959,Z7214,Z2959,Z2959⟩⟩,⟨⟨(R u68 Z605 68),Z4838,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R Z1490 u21 21),Z5658,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2292,Z6660,Z2292,Z2292⟩,⟨Z3107,Z7438,Z3107,Z3107⟩⟩,⟨⟨Z883,Z5127,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5815,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2429 112),Z6984,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3324,Z7550,Z3324,Z3324⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5277,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R (R Z1918 u97 97) u117 117),Z6120,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2678 u115 115),Z7093,(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3595,Z7746,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3616,Z7752,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1138,Z5291,Z1138,Z1138⟩,⟨Z1925,Z6137,Z1925,Z1925⟩,⟨(R u118 Z2771 118),Z7100,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z334,Z3842,Z334,Z334⟩,⟨Z1339,Z5522,Z1339,Z1339⟩,⟨Z2141,Z6380,Z2141,Z2141⟩,⟨(R (R Z2971 u50 50) u57 57),Z7221,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z628,Z4854,Z628,Z628⟩,⟨(R u85 Z1503 85),Z5675,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2308,Z6696,Z2308,Z2308⟩,⟨Z3115,Z7445,Z3115,Z3115⟩⟩,⟨⟨Z920,Z5135,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5832,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2434 112),Z6990,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,Z7563,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3663,Z7802,(R u68 Z184 68)⟩,⟨Z1192,Z5339,Z1192,Z1192⟩,⟨Z1992,Z6184,Z1992,Z1992⟩,⟨Z2790,Z7133,Z2790,Z2790⟩⟩,⟨⟨(R Z379 u4 4),Z3866,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1359,Z5562,Z1359,Z1359⟩,⟨Z2177,Z6444,Z2177,Z2177⟩,⟨Z2998,Z7253,Z2998,Z2998⟩⟩,⟨⟨(R Z669 u73 73),Z4932,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1534 32),Z5712,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,Z6899,Z2335,Z2335⟩,⟨(R Z3152 u117 117),Z7472,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5160,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1751,Z5864,Z1751,Z1751⟩,⟨(R u112 Z2474 112),Z7018,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3434,Z7605,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3715,Z7829,(R u85 (R u65 Z237 65) 85)⟩,⟨(R u96 Z1242 96),Z5381,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6232,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2835 u115 115) u117 117),Z7161,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z498,Z3886,Z498,Z498⟩,⟨(R u75 Z1405 75),Z5584,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u99 Z2223 99),Z6532,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3037,Z7281,Z3037,Z3037⟩⟩,⟨⟨Z720,Z5064,Z720,Z720⟩,⟨(R u32 Z1577 32),Z5745,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2352 48),Z6936,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u118 Z3201 118),Z7495,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z1022,Z5210,Z1022,Z1022⟩,⟨(R (R Z1840 u4 4) u35 35),Z6032,(R (R Z1840 u4 4) u35 35),(R (R Z1840 u4 4) u35 35)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7043,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3489,Z7631,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z293,Z3774,Z293,Z293⟩,⟨(R (R Z1305 u73 73) u81 81),Z5417,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2084,Z6338,Z2084,Z2084⟩,⟨(R u113 Z2927 113),Z7200,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4775,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1452 96),Z5629,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2261 48),Z6616,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3078,Z7413,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z768 75),Z5097,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1627 32),Z5785,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2402 48),Z6958,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7529,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5258,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨(R u68 Z1864 68),Z6088,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7079,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3540,Z7715,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,Z7757,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1167,Z5304,Z1167,Z1167⟩,⟨(R Z1948 u54 54),Z6142,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2776 118),Z7106,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z341,Z3849,Z341,Z341⟩,⟨Z1343,Z5528,Z1343,Z1343⟩,⟨Z2146,Z6396,Z2146,Z2146⟩,⟨Z2984,Z7226,Z2984,Z2984⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4873,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u85 Z1510 85),Z5690,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2313,Z6710,Z2313,Z2313⟩,⟨Z3125,Z7450,Z3125,Z3125⟩⟩,⟨⟨Z927,Z5139,Z927,Z927⟩,⟨(R u96 Z1654 96),Z5837,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2456 48),Z6995,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3378,Z7582,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z3670,Z7807,(R u68 (R Z188 u67 67) 68)⟩,⟨(R u32 Z1210 32),Z5351,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2009 99),Z6196,(R u99 Z2009 99),(R u99 Z2009 99)⟩,⟨Z2797,Z7145,Z2797,Z2797⟩⟩,⟨⟨(R u68 Z392 68),Z3871,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R Z1381 u11 11),Z5569,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2182,Z6501,Z2182,Z2182⟩,⟨Z3009,Z7266,Z3009,Z3009⟩⟩,⟨⟨Z677,Z5007,Z677,Z677⟩,⟨(R u96 Z1548 96),Z5716,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2339,Z6906,Z2339,Z2339⟩,⟨(R Z3157 u117 117),Z7477,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z990,Z5173,Z990,Z990⟩,⟨(R Z1760 u97 97),Z5868,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2478 112),Z7023,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3445,Z7610,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z261,Z3758,Z7850,Z261⟩,⟨Z1254,Z5399,Z1254,Z1254⟩,⟨(R u48 Z2050 48),Z6306,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z7170,Z2840,Z2840⟩⟩,⟨⟨Z505,Z4754,Z505,Z505⟩,⟨(R u32 Z1419 32),Z5600,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 (R u75 Z2230 75) 99),Z6548,(R u99 (R u75 Z2230 75) 99),(R u99 (R u75 Z2230 75) 99)⟩,⟨(R Z3046 u115 115),Z7289,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z738,Z5068,Z738,Z738⟩,⟨(R u32 Z1581 32),Z5749,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),Z6943,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3222,Z7500,Z3222,Z3222⟩⟩,⟨⟨(R u68 Z1027 68),Z5225,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u99 Z1846 99),Z6046,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7049,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z299,Z3800,Z299,Z299⟩,⟨Z1315,Z5451,Z1315,Z1315⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6346,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2934 113),Z7205,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z586 u4 4) u11 11),Z4799,(R (R Z586 u4 4) u11 11),(R (R Z586 u4 4) u11 11)⟩,⟨Z1463,Z5635,Z1463,Z1463⟩,⟨(R u112 Z2275 112),Z6632,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3093,Z7419,Z3093,Z3093⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5107,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1633 32),Z5791,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),Z6964,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7542,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1116 u21 21),Z5262,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6098,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2671,Z7084,Z2671,Z2671⟩,⟨Z3559,Z7727,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3639,Z7765,(R u65 Z69 65)⟩,⟨(R u85 Z1178 85),Z5309,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1955,Z6158,Z1955,Z1955⟩,⟨(R u118 Z2780 118),Z7122,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3855,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1350,Z5537,Z1350,Z1350⟩,⟨Z2164,Z6408,Z2164,Z2164⟩,⟨Z2989,Z7242,Z2989,Z2989⟩⟩,⟨⟨Z653,Z4903,Z653,Z653⟩,⟨(R u32 Z1520 32),Z5700,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z6887,Z2326,Z2326⟩,⟨(R Z3131 u57 57),Z7462,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z933 u81 81),Z5144,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),Z5848,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z7000,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,Z7587,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z3697,Z7815,(R u68 (R Z192 u67 67) 68)⟩,⟨(R u32 Z1219 32),Z5362,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u99 Z2016 99),Z6210,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2809 u51 51),Z7150,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨Z1395,Z5575,Z1395,Z1395⟩,⟨Z2186,Z6506,Z2186,Z2186⟩,⟨(R (R Z3023 u51 51) u57 57),Z7271,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z694,Z5056,Z694,Z694⟩,⟨(R u96 Z1558 96),Z5727,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2343,Z6911,Z2343,Z2343⟩,⟨(R Z3180 u54 54),Z7485,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z1004,Z5186,Z1004,Z1004⟩,⟨(R u99 Z1796 99),Z5872,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2482 112),Z7032,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3452,Z7615,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3762,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5408,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6318,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2866 u54 54),Z7189,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z509 u73 73),Z4758,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1430 32),Z5606,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u99 (R u75 Z2235 75) 99),Z6564,(R u99 (R u75 Z2235 75) 99),(R u99 (R u75 Z2235 75) 99)⟩,⟨(R Z3051 u115 115),Z7403,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z746 u11 11),Z5072,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1601 96),Z5758,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z6948,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3248,Z7518,Z3248,Z3248⟩⟩,⟨⟨(R u68 Z1035 68),Z5240,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u99 (R u68 Z1851 68) 99),Z6051,(R u99 (R u68 Z1851 68) 99),(R u99 (R u68 Z1851 68) 99)⟩,⟨(R u113 Z2557 113),Z7068,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,Z7705,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z308,Z3823,Z308,Z308⟩,⟨Z1324,Z5478,Z1324,Z1324⟩,⟨(R (R Z2131 u73 73) u97 97),Z6360,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2942,Z7211,Z2942,Z2942⟩⟩,⟨⟨(R u75 (R u68 Z593 68) 75),Z4821,(R u75 (R u68 Z593 68) 75),(R u75 (R u68 Z593 68) 75)⟩,⟨Z1482,Z5649,Z1482,Z1482⟩,⟨(R u112 Z2285 112),Z6648,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3103,Z7434,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5116,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5809,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2410 48),Z6969,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3318,Z7546,Z3318,Z3318⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5266,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1901,Z6112,Z1901,Z1901⟩,⟨(R Z2675 u115 115),Z7089,(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3574,Z7742,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z3654,Z7797,(R u68 Z180 68)⟩,⟨(R u85 Z1187 85),Z5335,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u118 Z1969 118),Z6174,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7127,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z356,Z3861,Z356,Z356⟩,⟨Z1355,Z5547,Z1355,Z1355⟩,⟨Z2170,Z6424,Z2170,Z2170⟩,⟨Z2994,Z7247,Z2994,Z2994⟩⟩,⟨⟨Z660,Z4911,Z660,Z660⟩,⟨(R u32 Z1530 32),Z5704,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2330,Z6894,Z2330,Z2330⟩,⟨Z3141,Z7467,Z3141,Z3141⟩⟩,⟨⟨(R u3 Z942 3),Z5148,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5852,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2469 48),Z7013,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3417,Z7593,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3704,Z7820,(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z5370,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u99 Z2022 99),Z6224,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨Z2822,Z7155,Z2822,Z2822⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3880,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u75 Z1400 75),Z5579,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2201,Z6520,Z2201,Z2201⟩,⟨Z3029,Z7276,Z3029,Z3029⟩⟩,⟨⟨Z714,Z5060,Z714,Z714⟩,⟨(R u32 Z1573 32),Z5735,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2347,Z6916,Z2347,Z2347⟩,⟨(R u118 Z3189 118),Z7490,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z1017,Z5197,Z1017,Z1017⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5942,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2487 112),Z7038,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3462,Z7620,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z282,Z3767,Z282,Z282⟩,⟨Z1287,Z5413,Z1287,Z1287⟩,⟨(R u112 Z2073 112),Z6326,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u118 Z2878 118),Z7195,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u75 Z548 75),Z4769,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1444 96),Z5622,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z6604,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3056,Z7408,Z3056,Z3056⟩⟩,⟨⟨(R u75 Z761 75),Z5087,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1605 96),Z5780,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6953,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3260,Z7524,Z3260,Z3260⟩⟩,⟨⟨(R u85 Z1076 85),Z5249,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1856,Z6070,Z1856,Z1856⟩,⟨Z2646,Z7074,Z2646,Z2646⟩,⟨Z3528,Z7710,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z320,Z3829,Z320,Z320⟩,⟨Z1335,Z5514,Z1335,Z1335⟩,⟨Z2136,Z6373,Z2136,Z2136⟩,⟨Z2962,Z7216,Z2962,Z2962⟩⟩,⟨⟨(R u68 Z611 68),Z4840,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u85 Z1497 85),Z5662,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2295,Z6664,Z2295,Z2295⟩,⟨Z3108,Z7440,Z3108,Z3108⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5129,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5816,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2430 112),Z6985,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3326,Z7551,Z3326,Z3326⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5278,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R (R Z1920 u97 97) u117 117),Z6126,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2679 u115 115),Z7094,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3596,Z7747,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3617,Z7753,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u118 Z1139 118),Z5293,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1928,Z6138,Z1928,Z1928⟩,⟨(R u118 Z2773 118),Z7101,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z335,Z3843,Z335,Z335⟩,⟨Z1340,Z5524,Z1340,Z1340⟩,⟨Z2142,Z6388,Z2142,Z2142⟩,⟨Z2978,Z7223,Z2978,Z2978⟩⟩,⟨⟨Z634,Z4859,Z634,Z634⟩,⟨Z1505,Z5683,Z1505,Z1505⟩,⟨Z2310,Z6700,Z2310,Z2310⟩,⟨Z3119,Z7446,Z3119,Z3119⟩⟩,⟨⟨Z921,Z5136,Z921,Z921⟩,⟨(R u96 Z1651 96),Z5833,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2435 112),Z6991,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,Z7578,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3665,Z7804,(R u68 Z185 68)⟩,⟨Z1193,Z5340,Z1193,Z1193⟩,⟨Z1993,Z6190,Z1993,Z1993⟩,⟨Z2791,Z7134,Z2791,Z2791⟩⟩,⟨⟨(R u68 Z380 68),Z3868,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1360,Z5563,Z1360,Z1360⟩,⟨Z2179,Z6448,Z2179,Z2179⟩,⟨Z2999,Z7254,Z2999,Z2999⟩⟩,⟨⟨(R Z670 u73 73),Z4969,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1535 32),Z5713,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,Z6900,Z2336,Z2336⟩,⟨(R Z3153 u117 117),Z7473,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5162,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1756,Z5865,Z1756,Z1756⟩,⟨(R u112 Z2475 112),Z7019,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3436,Z7606,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3716,Z7830,(R u65 Z238 65)⟩,⟨(R u96 Z1244 96),Z5389,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6294,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2836 u115 115) u117 117),Z7162,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨(R u75 Z1406 75),Z5585,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u99 (R u75 Z2224 75) 99),Z6540,(R u99 (R u75 Z2224 75) 99),(R u99 (R u75 Z2224 75) 99)⟩,⟨Z3038,Z7282,Z3038,Z3038⟩⟩,⟨⟨Z721,Z5065,Z721,Z721⟩,⟨(R u32 Z1578 32),Z5746,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2360 48),Z6939,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u118 Z3204 118),Z7497,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u68 Z1023 68),Z5211,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1843 u4 4) u35 35),Z6034,(R (R Z1843 u4 4) u35 35),(R (R Z1843 u4 4) u35 35)⟩,⟨(R u113 Z2550 113),Z7045,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,Z7632,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z294,Z3793,Z294,Z294⟩,⟨(R (R Z1306 u73 73) u81 81),Z5422,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6340,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2928 113),Z7201,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z4779,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u96 Z1456 96),Z5631,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2269 112),Z6620,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3080,Z7415,Z3080,Z3080⟩⟩,⟨⟨Z774,Z5100,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5786,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2403 48),Z6960,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7530,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5259,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨Z1871,Z6090,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z7080,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3553,Z7717,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3632,Z7758,(R u65 Z66 65)⟩,⟨Z1173,Z5305,Z1173,Z1173⟩,⟨(R Z1950 u54 54),Z6144,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2777 118),Z7118,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z346,Z3850,Z346,Z346⟩,⟨Z1347,Z5529,Z1347,Z1347⟩,⟨Z2156,Z6398,Z2156,Z2156⟩,⟨Z2985,Z7238,Z2985,Z2985⟩⟩,⟨⟨Z646,Z4878,Z646,Z646⟩,⟨Z1511,Z5692,Z1511,Z1511⟩,⟨Z2314,Z6712,Z2314,Z2314⟩,⟨(R Z3126 u57 57),Z7451,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z930 u81 81),Z5140,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1655 96),Z5843,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2457 48),Z6997,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3392,Z7584,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z3672,Z7812,(R u68 (R Z189 u67 67) 68)⟩,⟨(R u32 Z1212 32),Z5353,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u99 Z2010 99),Z6204,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2801,Z7146,Z2801,Z2801⟩⟩,⟨⟨Z403,Z3873,Z403,Z403⟩,⟨Z1388,Z5570,Z1388,Z1388⟩,⟨Z2183,Z6502,Z2183,Z2183⟩,⟨Z3018,Z7268,Z3018,Z3018⟩⟩,⟨⟨Z678,Z5022,Z678,Z678⟩,⟨(R u96 Z1549 96),Z5718,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2340,Z6907,Z2340,Z2340⟩,⟨Z3158,Z7478,Z3158,Z3158⟩⟩,⟨⟨Z991,Z5183,Z991,Z991⟩,⟨(R Z1761 u97 97),Z5869,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2479 112),Z7024,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3446,Z7611,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z262,Z3759,Z7851,Z262⟩,⟨Z1255,Z5400,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z6308,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2847,Z7171,Z2847,Z2847⟩⟩,⟨⟨(R Z506 u73 73),Z4755,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1420 32),Z5601,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2231 75),Z6556,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R Z3047 u115 115),Z7398,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z739,Z5069,Z739,Z739⟩,⟨(R u32 Z1582 32),Z5750,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6944,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3228,Z7512,Z3228,Z3228⟩⟩,⟨⟨(R u68 Z1029 68),Z5227,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u99 Z1847 99),Z6048,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7050,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3500,Z7693,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z300,Z3820,Z300,Z300⟩,⟨Z1316,Z5453,Z1316,Z1316⟩,⟨Z2110,Z6348,Z2110,Z2110⟩,⟨(R u113 Z2936 113),Z7207,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z588 u11 11),Z4803,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1466,Z5637,Z1466,Z1466⟩,⟨(R u112 Z2279 112),Z6640,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3094,Z7420,Z3094,Z3094⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5110,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1636 32),Z5797,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),Z6965,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7543,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5263,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6100,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2672,Z7085,Z2672,Z2672⟩,⟨Z3560,Z7728,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3641,Z7766,(R u65 Z70 65)⟩,⟨Z1181,Z5312,Z1181,Z1181⟩,⟨(R u118 Z1956 118),Z6160,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7124,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3856,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1351,Z5538,Z1351,Z1351⟩,⟨Z2166,Z6412,Z2166,Z2166⟩,⟨Z2990,Z7244,Z2990,Z2990⟩⟩,⟨⟨Z654,Z4904,Z654,Z654⟩,⟨(R u32 Z1521 32),Z5701,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,Z6890,Z2327,Z2327⟩,⟨Z3132,Z7464,Z3132,Z3132⟩⟩,⟨⟨(R Z934 u81 81),Z5145,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1712,Z5849,Z1712,Z1712⟩,⟨(R u48 Z2465 48),Z7009,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,Z7589,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3699,Z7816,(R u65 Z221 65)⟩,⟨(R u32 Z1221 32),Z5363,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2019,Z6212,Z2019,Z2019⟩,⟨(R Z2810 u51 51),Z7151,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z475,Z3877,Z475,Z475⟩,⟨(R u75 Z1396 75),Z5576,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2187,Z6508,Z2187,Z2187⟩,⟨(R (R Z3025 u51 51) u57 57),Z7272,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z697,Z5057,Z697,Z697⟩,⟨(R u96 Z1559 96),Z5730,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2344,Z6913,Z2344,Z2344⟩,⟨Z3181,Z7486,Z3181,Z3181⟩⟩,⟨⟨(R Z1014 u4 4),Z5188,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5879,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2483 112),Z7033,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3455,Z7616,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z275,Z3763,Z275,Z275⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5410,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),Z6320,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2867 118),Z7191,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z510 u73 73),Z4760,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1431 32),Z5610,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z6566,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,Z7404,Z3052,Z3052⟩⟩,⟨⟨(R Z747 u11 11),Z5077,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1602 96),Z5770,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z6949,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3251,Z7520,Z3251,Z3251⟩⟩,⟨⟨Z1037,Z5242,Z1037,Z1037⟩,⟨(R u99 Z1852 99),Z6052,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2558 113),Z7069,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3510,Z7706,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z309,Z3824,Z309,Z309⟩,⟨Z1327,Z5483,Z1327,Z1327⟩,⟨(R (R Z2133 u73 73) u97 97),Z6362,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2946,Z7212,Z2946,Z2946⟩⟩,⟨⟨(R u75 (R u68 Z599 68) 75),Z4831,(R u75 (R u68 Z599 68) 75),(R u75 (R u68 Z599 68) 75)⟩,⟨Z1485,Z5651,Z1485,Z1485⟩,⟨(R u112 Z2286 112),Z6650,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3104,Z7436,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5120,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5810,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2411 48),Z6970,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3320,Z7548,Z3320,Z3320⟩⟩,⟨⟨(R u85 Z1126 85),Z5267,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1906,Z6114,Z1906,Z1906⟩,⟨(R Z2676 u115 115),Z7091,(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3589,Z7744,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z181 68),Z3656,Z7799,(R u68 Z181 68)⟩,⟨(R u85 Z1188 85),Z5336,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1972,Z6178,Z1972,Z1972⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7129,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z357,Z3862,Z357,Z357⟩,⟨Z1356,Z5548,Z1356,Z1356⟩,⟨Z2171,Z6428,Z2171,Z2171⟩,⟨Z2995,Z7249,Z2995,Z2995⟩⟩,⟨⟨(R Z665 u73 73),Z4916,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1531 32),Z5705,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2331,Z6895,Z2331,Z2331⟩,⟨Z3144,Z7468,Z3144,Z3144⟩⟩,⟨⟨(R u3 Z944 3),Z5150,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5859,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7014,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3418,Z7594,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3706,Z7822,(R u65 Z231 65)⟩,⟨(R u96 Z1236 96),Z5371,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z6226,Z2027,Z2027⟩,⟨Z2823,Z7156,Z2823,Z2823⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3881,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1401,Z5580,Z1401,Z1401⟩,⟨(R (R Z2211 u11 11) u35 35),Z6524,(R (R Z2211 u11 11) u35 35),(R (R Z2211 u11 11) u35 35)⟩,⟨Z3031,Z7277,Z3031,Z3031⟩⟩,⟨⟨Z716,Z5061,Z716,Z716⟩,⟨(R u32 Z1574 32),Z5736,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2349 48),Z6932,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3191,Z7491,Z3191,Z3191⟩⟩,⟨⟨(R u68 Z1018 68),Z5198,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨Z1818,Z5943,Z1818,Z1818⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7039,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3464,Z7622,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z288,Z3769,Z288,Z288⟩,⟨Z1293,Z5414,Z1293,Z1293⟩,⟨(R u112 Z2074 112),Z6328,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2891,Z7196,Z2891,Z2891⟩⟩,⟨⟨(R u75 Z557 75),Z4772,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1445 96),Z5624,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z6605,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3073,Z7409,Z3073,Z3073⟩⟩,⟨⟨(R u75 Z762 75),Z5090,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1606 96),Z5781,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6955,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3261,Z7525,Z3261,Z3261⟩⟩,⟨⟨(R u85 Z1082 85),Z5253,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨(R u68 Z1859 68),Z6074,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z7075,Z2647,Z2647⟩,⟨Z3531,Z7711,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z328,Z3830,Z328,Z328⟩,⟨Z1336,Z5516,Z1336,Z1336⟩,⟨Z2138,Z6374,Z2138,Z2138⟩,⟨Z2965,Z7217,Z2965,Z2965⟩⟩,⟨⟨Z618,Z4844,Z618,Z618⟩,⟨Z1499,Z5668,Z1499,Z1499⟩,⟨Z2300,Z6668,Z2300,Z2300⟩,⟨Z3109,Z7441,Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5131,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5820,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),Z6986,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,Z7553,Z3328,Z3328⟩⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5280,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R Z1922 u97 97) u117 117),Z6128,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u49 Z2692 49),Z7096,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3613,Z7748,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3618,Z7755,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u118 Z1140 118),Z5298,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1931,Z6139,Z1931,Z1931⟩,⟨(R u118 Z2774 118),Z7104,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z336,Z3847,Z336,Z336⟩,⟨Z1341,Z5525,Z1341,Z1341⟩,⟨Z2144,Z6390,Z2144,Z2144⟩,⟨Z2979,Z7224,Z2979,Z2979⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4868,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u85 Z1507 85),Z5684,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2311,Z6704,Z2311,Z2311⟩,⟨Z3120,Z7447,Z3120,Z3120⟩⟩,⟨⟨Z923,Z5137,Z923,Z923⟩,⟨(R u96 Z1652 96),Z5834,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2436 112),Z6993,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,Z7580,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3666,Z7805,(R u68 Z186 68)⟩,⟨Z1199,Z5345,Z1199,Z1199⟩,⟨Z1997,Z6192,Z1997,Z1997⟩,⟨Z2795,Z7135,Z2795,Z2795⟩⟩,⟨⟨(R u68 Z386 68),Z3869,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1371,Z5564,Z1371,Z1371⟩,⟨Z2180,Z6494,Z2180,Z2180⟩,⟨Z3005,Z7256,Z3005,Z3005⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨(R u96 Z1546 96),Z5714,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2337,Z6903,Z2337,Z2337⟩,⟨(R Z3155 u117 117),Z7475,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5167,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1757,Z5866,Z1757,Z1757⟩,⟨(R u112 Z2476 112),Z7020,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3437,Z7608,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3735,Z7839,(R u85 (R u65 Z239 65) 85)⟩,⟨(R u96 Z1245 96),Z5396,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),Z6298,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2838 u115 115),Z7167,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z501,Z4746,Z501,Z501⟩,⟨Z1408,Z5586,Z1408,Z1408⟩,⟨(R u99 Z2226 99),Z6542,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3041,Z7287,Z3041,Z3041⟩⟩,⟨⟨Z723,Z5066,Z723,Z723⟩,⟨(R u32 Z1579 32),Z5747,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2361 48),Z6940,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3207,Z7498,Z3207,Z3207⟩⟩,⟨⟨Z1024,Z5217,Z1024,Z1024⟩,⟨(R Z1844 u4 4),Z6036,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u113 Z2551 113),Z7046,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,Z7689,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z296,Z3794,Z296,Z296⟩,⟨Z1307,Z5443,Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6342,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),Z7202,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4794,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1457 96),Z5633,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2273 112),Z6624,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3081,Z7416,Z3081,Z3081⟩⟩,⟨⟨Z777,Z5104,Z777,Z777⟩,⟨(R u32 Z1629 32),Z5787,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2404 48),Z6961,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7539,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5260,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨Z1879,Z6092,Z1879,Z1879⟩,⟨(R (R Z2652 u50 50) u51 51),Z7081,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3555,Z7719,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3635,Z7763,(R u65 Z67 65)⟩,⟨(R u85 Z1175 85),Z5306,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨(R u118 Z2778 118),Z7120,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z347 u67 67),Z3852,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1348,Z5530,Z1348,Z1348⟩,⟨Z2159,Z6400,Z2159,Z2159⟩,⟨Z2987,Z7240,Z2987,Z2987⟩⟩,⟨⟨Z648,Z4882,Z648,Z648⟩,⟨(R u85 Z1512 85),Z5697,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2315,Z6884,Z2315,Z2315⟩,⟨(R Z3127 u57 57),Z7452,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z931 u81 81),Z5141,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),Z5844,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2458 48),Z6998,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3393,Z7585,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z3675,Z7813,(R u68 (R Z190 u67 67) 68)⟩,⟨(R u32 Z1215 32),Z5359,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2014 99),Z6206,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2802,Z7148,Z2802,Z2802⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R u75 Z1389 75),Z5571,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2184,Z6503,Z2184,Z2184⟩,⟨(R (R Z3020 u51 51) u57 57),Z7269,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z5035,Z679,Z679⟩,⟨(R u96 Z1556 96),Z5720,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2341,Z6909,Z2341,Z2341⟩,⟨Z3164,Z7483,Z3164,Z3164⟩⟩,⟨⟨Z993,Z5184,Z993,Z993⟩,⟨(R Z1762 u97 97),Z5870,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2480 112),Z7025,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3447,Z7612,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z263,Z3760,Z263,Z263⟩,⟨(R (R Z1275 u9 9) u17 17),Z5401,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2061 112),Z6310,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u54 54),Z7172,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z507 u73 73),Z4756,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1425 32),Z5603,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2232 99),Z6558,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3049 u115 115),Z7400,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z740,Z5070,Z740,Z740⟩,⟨(R u96 Z1599 96),Z5751,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z6945,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3234,Z7514,Z3234,Z3234⟩⟩,⟨⟨(R u68 Z1031 68),Z5230,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u99 (R u68 Z1848 68) 99),Z6049,(R u99 (R u68 Z1848 68) 99),(R u99 (R u68 Z1848 68) 99)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7051,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3503,Z7694,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3821,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1317,Z5459,Z1317,Z1317⟩,⟨Z2112,Z6352,Z2112,Z2112⟩,⟨(R u113 Z2937 113),Z7208,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z4805,(R (R Z590 u4 4) u11 11),(R (R Z590 u4 4) u11 11)⟩,⟨Z1476,Z5640,Z1476,Z1476⟩,⟨(R u112 Z2280 112),Z6642,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3099,Z7421,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5111,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1638 32),Z5799,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),Z6967,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7544,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1121 u54 54),Z5264,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6102,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2673,Z7087,Z2673,Z2673⟩,⟨Z3561,Z7729,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3652,Z7767,(R u65 Z71 65)⟩,⟨(R u85 Z1185 85),Z5330,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u118 Z1958 118),Z6164,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7125,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R Z352 u67 67),Z3859,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1353,Z5540,Z1353,Z1353⟩,⟨Z2167,Z6420,Z2167,Z2167⟩,⟨Z2991,Z7245,Z2991,Z2991⟩⟩,⟨⟨Z658,Z4909,Z658,Z658⟩,⟨(R u32 Z1522 32),Z5702,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2328,Z6891,Z2328,Z2328⟩,⟨Z3137,Z7465,Z3137,Z3137⟩⟩,⟨⟨Z936,Z5146,Z936,Z936⟩,⟨(R (R Z1733 u33 33) u50 50),Z5850,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),Z7010,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3399,Z7590,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3701,Z7817,(R u65 Z225 65)⟩,⟨(R u96 Z1229 96),Z5368,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u99 Z2020 99),Z6220,(R u99 Z2020 99),(R u99 Z2020 99)⟩,⟨(R Z2813 u51 51),Z7152,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z478,Z3878,Z478,Z478⟩,⟨Z1397,Z5577,Z1397,Z1397⟩,⟨Z2188,Z6512,Z2188,Z2188⟩,⟨Z3026,Z7274,Z3026,Z3026⟩⟩,⟨⟨Z703,Z5058,Z703,Z703⟩,⟨(R u96 Z1560 96),Z5731,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2345,Z6914,Z2345,Z2345⟩,⟨(R Z3182 u54 54),Z7487,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z1015 u4 4),Z5189,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5895,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2484 112),Z7034,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3456,Z7617,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z277,Z3764,Z277,Z277⟩,⟨Z1281,Z5411,Z1281,Z1281⟩,⟨(R u112 Z2070 112),Z6322,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2869 118),Z7192,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u75 Z544 75),Z4761,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1432 32),Z5614,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),Z6568,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,Z7405,Z3054,Z3054⟩⟩,⟨⟨Z748,Z5081,Z748,Z748⟩,⟨(R u96 Z1603 96),Z5771,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6951,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3252,Z7521,Z3252,Z3252⟩⟩,⟨⟨(R u85 Z1070 85),Z5247,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u99 (R u68 Z1853 68) 99),Z6058,(R u99 (R u68 Z1853 68) 99),(R u99 (R u68 Z1853 68) 99)⟩,⟨Z2628,Z7071,Z2628,Z2628⟩,⟨Z3512,Z7708,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z310,Z3827,Z310,Z310⟩,⟨Z1330,Z5505,Z1330,Z1330⟩,⟨(R (R Z2134 u73 73) u97 97),Z6364,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2958,Z7213,Z2958,Z2958⟩⟩,⟨⟨(R u75 (R u68 Z600 68) 75),Z4833,(R u75 (R u68 Z600 68) 75),(R u75 (R u68 Z600 68) 75)⟩,⟨(R Z1487 u21 21),Z5652,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2287 112),Z6652,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3105,Z7437,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5122,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5813,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2428 112),Z6982,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3322,Z7549,Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1127 85),Z5272,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1912,Z6116,Z1912,Z1912⟩,⟨(R Z2677 u115 115),Z7092,(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3591,Z7745,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 Z182 68),Z3658,Z7800,(R u68 Z182 68)⟩,⟨(R u85 Z1189 85),Z5337,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1977,Z6180,Z1977,Z1977⟩,⟨Z2787,Z7130,Z2787,Z2787⟩⟩,⟨⟨Z377,Z3863,Z377,Z377⟩,⟨Z1357,Z5550,Z1357,Z1357⟩,⟨Z2172,Z6436,Z2172,Z2172⟩,⟨Z2996,Z7250,Z2996,Z2996⟩⟩,⟨⟨(R Z666 u73 73),Z4926,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1532 32),Z5706,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2332,Z6897,Z2332,Z2332⟩,⟨Z3147,Z7470,Z3147,Z3147⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5152,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1749,Z5862,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z7015,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3420,Z7595,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3708,Z7827,(R u85 (R u65 Z232 65) 85)⟩,⟨(R u96 Z1238 96),Z5372,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6228,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,Z7157,Z2833,Z2833⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3882,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u75 Z1402 75),Z5581,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u99 Z2217 99),Z6526,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3032,Z7279,Z3032,Z3032⟩⟩,⟨⟨Z718,Z5062,Z718,Z718⟩,⟨(R u32 Z1575 32),Z5743,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2350 48),Z6933,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u118 Z3192 118),Z7493,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z1019,Z5203,Z1019,Z1019⟩,⟨Z1830,Z5951,Z1830,Z1830⟩,⟨(R u113 Z2508 113),Z7040,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3465,Z7627,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z3771,Z289,Z289⟩,⟨(R (R Z1301 u73 73) u81 81),Z5415,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2076 112),Z6334,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),Z7198,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4773,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1446 96),Z5625,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z6607,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3075,Z7410,Z3075,Z3075⟩⟩,⟨⟨(R u75 Z763 75),Z5091,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1607 96),Z5782,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),Z6956,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3262,Z7527,Z3262,Z3262⟩⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),Z5255,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨(R u68 Z1860 68),Z6076,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,Z7076,Z2648,Z2648⟩,⟨Z3533,Z7712,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z329,Z3831,Z329,Z329⟩,⟨Z1337,Z5518,Z1337,Z1337⟩,⟨Z2139,Z6375,Z2139,Z2139⟩,⟨(R (R Z2968 u50 50) u57 57),Z7219,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z621,Z4846,Z621,Z621⟩,⟨(R u85 Z1500 85),Z5669,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2306,Z6672,Z2306,Z2306⟩,⟨Z3113,Z7442,Z3113,Z3113⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5133,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5830,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),Z6988,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,Z7554,Z3331,Z3331⟩⟩,⟨⟨Z1133,Z5287,Z1133,Z1133⟩,⟨(R (R Z1923 u97 97) u117 117),Z6130,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u49 Z2693 49),Z7097,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3614,Z7750,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36973 ok36973)
