import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s38662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 6272631656766815633428) (lf 57349)) (node (lf 8486322024707362447522) (lf 6198817656675055681552) (lf 137447141605426) (lf 8486322024707362447522)) (node (lf 1736908) (lf 8043699252721969889338) (lf 1736908) (lf 1736908)) (node (lf 1925351) (lf 9076437670186895654920) (lf 1925351) (lf 1925351))) (node (node (lf 5033517067) (lf 3375485) (lf 130852890460196) (lf 5033517067)) (node (lf 846773498580123788) (lf 7600842270470639566876) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 61028197556295) (lf 1080981566769725526) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991998988336) (lf 1071931485487693832) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 82209907429036952849072140) (lf 774708756708950046) (lf 137455463252086) (lf 82209907429036952849072140)) (node (lf 33538661834773) (lf 6863008542915004121128) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 141297177133076) (lf 51132995624981) (lf 51132995624981)) (node (lf 69827377979483) (lf 945832893065084940) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10404369013426366857226) (lf 1135006073083625524) (lf 1071947978162143270) (lf 10404369013426366857226)) (node (lf 104466222637226) (lf 8855274920576303972398) (lf 104466222637226) (lf 104466222637226)) (node (lf 8255135827) (lf 141303753916466) (lf 8255135827) (lf 8255135827)) (node (lf 3326221) (lf 7748380186566983991310) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 765693307493105684) (lf 2483200005)) (node (lf 92919941079177) (lf 783705508455759888) (lf 8781596043866528170054) (lf 92919941079177)) (node (lf 963883583378350214) (lf 981886981804605498) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16577781959) (lf 9127215112) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 756694357259911184) (lf 115460130095146) (lf 81000833945388945089052676)) (node (lf 97318524477583) (lf 918820094346887196) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439694991) (lf 1157503178686709768) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121131093) (lf 639588119879991308) (lf 8121131093) (lf 8121131093))) (node (node (lf 172051) (lf 819747502097350696) (lf 90167201644580) (lf 172051)) (node (lf 1098981675319459988) (lf 7896134297435675148328) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14832803989) (lf 2105448) (lf 14832803989) (lf 14832803989)) (node (lf 2072701) (lf 945832894541742092) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 954865386523361338) (lf 891806191956049962) (lf 122608365592719)) (node (lf 12685107357) (lf 8855401021365870575662) (lf 12685107357) (lf 12685107357)) (node (lf 1810525) (lf 1157559258209747018) (lf 1810525) (lf 1810525)) (node (lf 3490073) (lf 945833992576712718) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 8781541973183208931348) (lf 13745036271621)) (node (lf 102816082665643) (lf 8043708236831480463376) (lf 9076743951245441122378) (lf 102816082665643)) (node (lf 972891882211819656) (lf 1135017065716875336) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453732493) (lf 734173610880778264) (lf 111063962566726) (lf 918828892453732493)) (node (lf 8781505959783715618958) (lf 6862972508620426952734) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 1157516373094875148) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 8781316788803793485836) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840614172431630340) (lf 900814494413422636) (lf 1107975676206317604) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 6862999537914772619308) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 1157533967026012198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186097745982) (lf 6051198666989325418510) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1400995) (lf 112161125810252) (lf 1107978974741200938) (lf 1400995)) (node (lf 8523341871) (lf 1080962875072053300) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 141303619682412) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 9224281842053018107918) (lf 3211559) (lf 3211559)))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 1125981278891212820) (lf 110512261243017)) (node (lf 59926403964965) (lf 6863008534118911098904) (lf 1071972167417954386) (lf 59926403964965)) (node (lf 1053955576194228362) (lf 963883578411368526) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69826572574799) (lf 74774038855688) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124972175) (lf 89620399243288) (lf 130855977467986) (lf 113810124972175)) (node (lf 16174686383) (lf 8043699237328807100446) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 141296774037518) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519273109) (lf 963865988708352046) (lf 891803992932794406) (lf 954862087519273109)) (node (lf 12416622745) (lf 8855401020266358947884) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 93467146256426) (lf 8120901657) (lf 8120901657)) (node (lf 3260675) (lf 130851414065166) (lf 3260675) (lf 3260675))) (node (node (lf 30239724199943) (lf 136350381621368) (lf 945866977925742642) (lf 30239724199943)) (node (lf 2105535) (lf 9150512902146787754038) (lf 2105535) (lf 2105535)) (node (lf 14967070879) (lf 630578721601978376) (lf 14967070879) (lf 14967070879)) (node (lf 3227955) (lf 9076870019049658892302) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 738671709728833556) (lf 1138823)) (node (lf 1384489) (lf 8043492064049366286352) (lf 137447141638194) (lf 1384489)) (node (lf 1468220762757857351) (lf 8043708259921224646714) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1925283) (lf 666607514997129224) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 3506557) (lf 11140481062) (lf 11476787339)) (node (lf 26941189349415) (lf 810733703289798684) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 9298239996915272777818) (lf 61028197523471) (lf 61028197523471)) (node (lf 140753663541424) (lf 1107960283043561480) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 97316511015053) (lf 837759151492251678) (lf 8781397866791225835556) (lf 97316511015053)) (node (lf 64324987412501) (lf 8855256902879259574312) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368595) (lf 1157560354097512468) (lf 14564368595) (lf 14564368595)) (node (lf 1702429936701104186) (lf 1107962482066341900) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 85837127663781805736230924) (lf 918834390481076278) (lf 9076870032243798425638) (lf 85837127663781805736230924)) (node (lf 137451571470506) (lf 7600959373956556062766) (lf 137451571470506) (lf 137451571470506)) (node (lf 138003542139091) (lf 1157540566243360838) (lf 138003542139091) (lf 138003542139091)) (node (lf 3408145) (lf 9002758783581515202574) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3195219) (lf 891794094777843732) (lf 4764803079)) (node (lf 6789194545579406164104) (lf 9150404794865009737744) (lf 1071965570348154950) (lf 6789194545579406164104)) (node (lf 1646665) (lf 9298276008120105762874) (lf 1646665) (lf 1646665)) (node (lf 8121098345) (lf 9127657480) (lf 8121098345) (lf 8121098345))) (node (node (lf 112709673787531) (lf 819744752043212816) (lf 134151828045866) (lf 112709673787531)) (node (lf 131403384971431) (lf 8855392004271011168284) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532684431) (lf 141296371826696) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 9076437672385918910476) (lf 8389566517) (lf 8389566517))) (node (node (lf 679955) (lf 927833893154439208) (lf 891802893421166628) (lf 679955)) (node (lf 34638307680295) (lf 963862687690440744) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 17248977012) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419772) (lf 76973062553612) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 999903581619609742) (lf 1116994973108994106) (lf 909820590197129258) (lf 999903581619609742)) (node (lf 16980091061) (lf 981880384734838830) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 141301337915474) (lf 6241820749) (lf 6241820749)) (node (lf 3277083) (lf 1107963581577969678) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852274697) (lf 3539297) (lf 909808495569223700) (lf 40133852274697)) (node (lf 129205167038635) (lf 981863892060422160) (lf 1126010965705162826) (lf 129205167038635)) (node (lf 1486230763086635018) (lf 954875279644983372) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1126030764498567338) (lf 7748380183268449107976) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 43432789811215) (lf 810737553325326360) (lf 130855172161606) (lf 43432789811215)) (node (lf 3288719401) (lf 8043564129339985739806) (lf 3288719401) (lf 3288719401)) (node (lf 7583965201) (lf 141296640262156) (lf 7583965201) (lf 7583965201)) (node (lf 69826975031351) (lf 9395650572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117108257235091) (lf 963864889196724268) (lf 9076870031144286797860) (lf 117108257235091)) (node (lf 8120639543) (lf 7527109346167288709164) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101254) (lf 141298385125414) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1056893) (lf 8781316789903305113614) (lf 1056893) (lf 1056893))) (node (node (lf 2751766533) (lf 113260637438030) (lf 1107978974741233706) (lf 2751766533)) (node (lf 12819325087) (lf 7896044233139708969014) (lf 12819325087) (lf 12819325087)) (node (lf 9298154428528259072156) (lf 1157560360137310318) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326247) (lf 9076743918260092289038) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812294652502150) (lf 3408249) (lf 1125981278891245588) (lf 900812294652502150)) (node (lf 59926403915789) (lf 9298059816646293913624) (lf 130849266565224) (lf 59926403915789)) (node (lf 59928551710733) (lf 981897976920883278) (lf 59928551710733) (lf 59928551710733)) (node (lf 1648386740367253550) (lf 891787499989942280) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113811198697611) (lf 783715955829489692) (lf 884840) (lf 113811198697611)) (node (lf 11879653521) (lf 8855364983772758523934) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846519826) (lf 141296774512654) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 113643749955258445145505848) (lf 747674511205515276) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 84628054252200188107194376) (lf 1135002774548742190) (lf 909818391442309158) (lf 84628054252200188107194376)) (node (lf 16711622809) (lf 1080958477025542188) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 1157555957527330858) (lf 14564384921) (lf 14564384921)) (node (lf 3326211) (lf 6125057700878335901710) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348203014) (lf 6715299469142098378768) (lf 1098989367538040882) (lf 1324087980348203014)) (node (lf 2105533) (lf 9150548930943806783542) (lf 2105533) (lf 2105533)) (node (lf 106390194915959185433296928) (lf 5460875831733246869512) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3391797) (lf 93468420816916) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335435) (lf 3539273) (lf 9224110708565712601108) (lf 1335435)) (node (lf 57727112241189) (lf 774698309201002512) (lf 7748542346939895201862) (lf 57727112241189)) (node (lf 118211393167559) (lf 927843786276061242) (lf 118211393167559) (lf 118211393167559)) (node (lf 958569) (lf 666607518889443336) (lf 958569) (lf 958569))) (node (node (lf 1155085) (lf 3408255) (lf 11140956198) (lf 1155085)) (node (lf 25841409253391) (lf 9150404801462079504412) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 9298276037806919712880) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846332147) (lf 5460875833932270125068) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316510998665) (lf 981874339568369694) (lf 7453250307880231714852) (lf 97316510998665)) (node (lf 134702591025317) (lf 7600896320263237877800) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206611) (lf 17248337958) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067163835) (lf 891789699013197836) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 990879889489035404) (lf 981884785264377910) (lf 945849385739501610) (lf 990879889489035404)) (node (lf 4094074925) (lf 7600977388355065577518) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 1157559257941311558) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 7748398200965493506062) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 81371108622356) (lf 9597689991)) (node (lf 828759099802173576) (lf 8043618164838932889616) (lf 1071965570348187718) (lf 828759099802173576)) (node (lf 99135754527527676485877768) (lf 8855365006862502707272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032745) (lf 135249057988616) (lf 8121032745) (lf 8121032745))) (node (node (lf 95118293082253) (lf 927831143100301328) (lf 13556596786) (lf 95118293082253)) (node (lf 105015105872015) (lf 1116978477951549468) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781587041621250719886) (lf 1157560353292206088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139104933028021) (lf 6124985642184786214924) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 1080956280485314600) (lf 909817291930681380) (lf 1220629)) (node (lf 135802102669479) (lf 1116985075021316136) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822150) (lf 90167201529889) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 139105067245789) (lf 1125976880844701708) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270361) (lf 1080973872671359048) (lf 9076707904856236048426) (lf 270361)) (node (lf 1564735) (lf 9298276001523035996206) (lf 1564735) (lf 1564735)) (node (lf 6241755165) (lf 1157562557281550418) (lf 6241755165) (lf 6241755165)) (node (lf 3440925) (lf 891790798524825614) (lf 3440925) (lf 3440925)))) (node (node (node (lf 92918464454791) (lf 3285391) (lf 945837292588253204) (lf 92918464454791)) (node (lf 8633913991695816810658) (lf 7379400274593406222360) (lf 9003083075740035301450) (lf 8633913991695816810658)) (node (lf 113813212455051) (lf 1080976069211586636) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 9076545756577952743432) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863667727) (lf 918823944382414872) (lf 13556842570) (lf 43433863667727)) (node (lf 3288702993) (lf 9150404802561591132190) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 1157559254048997388) (lf 14027448465) (lf 14027448465)) (node (lf 136905775440087) (lf 9396092940) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99516339658901) (lf 1135001675037114412) (lf 765703203097755686) (lf 99516339658901)) (node (lf 3825541145) (lf 837764097147093036) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 1157560355305472038) (lf 5973401673) (lf 5973401673)) (node (lf 2105593) (lf 91268994875406) (lf 2105593) (lf 2105593))) (node (node (lf 10773132750418941878276) (lf 1080981569252753494) (lf 9224480015829785559082) (lf 10773132750418941878276)) (node (lf 860289795624386718) (lf 9297996782744185028662) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6376087583) (lf 1157562559697469558) (lf 6376087583) (lf 6376087583)) (node (lf 3244331) (lf 1098956382189453326) (lf 3244331) (lf 3244331)))) (node (node (node (lf 106507) (lf 3506553) (lf 91270471270436) (lf 106507)) (node (lf 97318390292645) (lf 711654511487467548) (lf 1126035154961088616) (lf 97318390292645)) (node (lf 114912724082829) (lf 9298276019115222040654) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143362735) (lf 909801898499457032) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842263877932630150) (lf 918823944650850332) (lf 16778215528) (lf 7600842263877932630150)) (node (lf 11289668611578937106450) (lf 1080950780444147742) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 120410953375891) (lf 1157560353694859278) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775325369) (lf 7305676342096147333132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7969822190145161560200) (lf 900818892459933748) (lf 945847188461338662) (lf 7969822190145161560200)) (node (lf 4228341811) (lf 6863008546213539004462) (lf 4228341811) (lf 4228341811)) (node (lf 16711885001) (lf 1157562554597195818) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 7453223274187839537166) (lf 3482023) (lf 3482023))) (node (node (lf 100616656707719) (lf 8043465042451602014224) (lf 115455969345586) (lf 100616656707719)) (node (lf 1450145) (lf 981884782781349942) (lf 1450145) (lf 1450145)) (node (lf 2105567) (lf 639585917232857096) (lf 2105567) (lf 2105567)) (node (lf 3375425) (lf 115458653700116) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1409359877) (lf 3260747) (lf 747678909252026388) (lf 1409359877)) (node (lf 57727649128457) (lf 7600842263873569800208) (lf 9076707920249398837318) (lf 57727649128457)) (node (lf 118210990497927) (lf 963872583295090746) (lf 118210990497927) (lf 118210990497927)) (node (lf 958501) (lf 9224038644374604775432) (lf 958501) (lf 958501))) (node (node (lf 42334217707533) (lf 3539327) (lf 137450094542886) (lf 42334217707533)) (node (lf 61026049777679) (lf 837755301054070812) (lf 61026049777679) (lf 61026049777679)) (node (lf 122609439695047) (lf 17247862817) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846315731) (lf 6272532573176966791180) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252850316) (lf 89620801896478) (lf 9224137738959569895460) (lf 7674638256168252850316)) (node (lf 846777897163456660) (lf 7600959370658021179432) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 134704470319253) (lf 17248632906) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135045111048782010) (lf 9224263826554996965388) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1302559) (lf 100066497904694) (lf 1098971775351799850) (lf 1302559)) (node (lf 8389107757) (lf 8855364992568851546158) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 1157540566511796298) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3375385) (lf 9002776797980024717326) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 1125981278890770452) (lf 13355835527)) (node (lf 1342104577880981547) (lf 7600977371862391160848) (lf 9076870049835984470086) (lf 1342104577880981547)) (node (lf 13490512009) (lf 981894678385999944) (lf 13490512009) (lf 13490512009)) (node (lf 62129453998121) (lf 7305649318299359805448) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774704907479523466) (lf 1116982327450206224) (lf 15972810802) (lf 774704907479523466)) (node (lf 7010555477762724118670) (lf 6420241643651337650206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 17248124940) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863540) (lf 7453151215494289850380) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 46731190509573) (lf 783720904101576748) (lf 9224281854147646013476) (lf 46731190509573)) (node (lf 135252682408119) (lf 8043564137036567134252) (lf 135252682408119) (lf 135252682408119)) (node (lf 122609976631495) (lf 1157560355171254308) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153060609204125884) (lf 1125976880844734476) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1319065) (lf 927853684363739212) (lf 8781596028473365381162) (lf 1319065)) (node (lf 4228309039) (lf 8043618184630142189620) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 141303619682408) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 909805197034340366) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261111943) (lf 3441009) (lf 81371109064724) (lf 110512261111943)) (node (lf 1417261) (lf 7822176175558769311768) (lf 1071972167417921618) (lf 1417261)) (node (lf 129207314800843) (lf 8043744299713359953998) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389500973) (lf 9224137723566407106568) (lf 8389500973) (lf 8389500973))) (node (node (lf 96216999387275) (lf 981874339165716504) (lf 135253487173706) (lf 96216999387275)) (node (lf 7583703057) (lf 837756400565698590) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 738668412871671822) (lf 16174948553) (lf 16174948553)) (node (lf 1117028513516011702) (lf 137448349712396) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 810733705035423890) (lf 900815593925050414) (lf 91266713272358) (lf 810733705035423890)) (node (lf 12416639145) (lf 918828890439909420) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 1157533967294447658) (lf 8120901717) (lf 8120901717)) (node (lf 3195139) (lf 111060204470286) (lf 3195139) (lf 3195139))) (node (node (lf 98967590576290) (lf 1135026963804553306) (lf 108858899480626) (lf 98967590576290)) (node (lf 1564861) (lf 7896125297933001785398) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 630578717978099720) (lf 6375989279) (lf 6375989279)) (node (lf 3391789) (lf 1098956382189486094) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2885804043) (lf 3244411) (lf 111061680865316) (lf 2885804043)) (node (lf 103915460010125) (lf 7527046286976412385308) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432077) (lf 1135023662786642004) (lf 14027432077) (lf 14027432077)) (node (lf 1080995317913600174) (lf 945830695786921992) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1187857) (lf 981874339434151964) (lf 16778215532) (lf 1187857)) (node (lf 1378133375436873746) (lf 7600842277067709333544) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1089990970819895442) (lf 141297176690708) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9445854497302812229816) (lf 8781415867995595816972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6107389983) (lf 963869287243235380) (lf 1071947978162110502) (lf 6107389983)) (node (lf 8254873651) (lf 7379535394676855488558) (lf 8254873651) (lf 8254873651)) (node (lf 67626341195859) (lf 17247830066) (lf 67626341195859) (lf 67626341195859)) (node (lf 3178765) (lf 9002749776382260445198) (lf 3178765) (lf 3178765))) (node (node (lf 127005875364007) (lf 684626316653428752) (lf 7248609330) (lf 127005875364007)) (node (lf 14295867593) (lf 1116992771602710582) (lf 14295867593) (lf 14295867593)) (node (lf 1777873) (lf 639585920856735752) (lf 1777873) (lf 1777873)) (node (lf 3506497) (lf 134150351650836) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 7305649324896429572116) (lf 90117)) (node (lf 8486285992611741450374) (lf 7379409277394614468624) (lf 130849266565170) (lf 8486285992611741450374)) (node (lf 1630279) (lf 8855355991966666555450) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 81372987424776) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3391869) (lf 134151425392676) (lf 9597722763)) (node (lf 846771849111306380) (lf 8855220867485170778140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 43435743043599) (lf 9298276023513268551766) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 1098953083654569992) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 82209907429036952849072136) (lf 783715955963707422) (lf 6272640672762163413028) (lf 82209907429036952849072136)) (node (lf 64325524299827) (lf 7379517376979811090472) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158293) (lf 141297177165844) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979451) (lf 76972793675788) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10404369013426501074954) (lf 98966986276916) (lf 1098969576329019430) (lf 10404369013426501074954)) (node (lf 1126004373065261226) (lf 9150422825756193669166) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8255135819) (lf 137447141163041) (lf 8255135819) (lf 8255135819)) (node (lf 3211535) (lf 747675610448707598) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3490125) (lf 765693307761541140) (lf 1105927)) (node (lf 97318121824393) (lf 7600869285471334072336) (lf 9076743949046417866822) (lf 97318121824393)) (node (lf 1035941177416278150) (lf 9150666026733141884986) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781927) (lf 108860778528776) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 774708755769425936) (lf 11409358890) (lf 81000834017446539126980612)) (node (lf 131403519221927) (lf 8043708243428550230044) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717199) (lf 1157506477221642248) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131061) (lf 639588120148426764) (lf 8121131061) (lf 8121131061))) (node (node (lf 3422724115) (lf 837761900606865448) (lf 1098968476816916516) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 8855364989270316662824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206549) (lf 1319020) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727732084845) (lf 945832894810177548) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 104464343359630) (lf 963872585778118714) (lf 8781541985277836836906) (lf 104464343359630)) (node (lf 16980091067) (lf 9150548926545760272430) (lf 16980091067) (lf 16980091067)) (node (lf 6241869909) (lf 1157560357721391178) (lf 6241869909) (lf 6241869909)) (node (lf 3522841) (lf 78072305303566) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338245) (lf 3440993) (lf 9002902902068126203924) (lf 40133315338245)) (node (lf 96218878664843) (lf 8855364976076177129488) (lf 111057923014730) (lf 96218878664843)) (node (lf 1663051) (lf 8043708269816829296716) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 9076536749378697986056) (lf 16846250187) (lf 16846250187))) (node (node (lf 1171471) (lf 756694357796782104) (lf 115462009143366) (lf 1171471)) (node (lf 8781505959233624260750) (lf 7379481342685233922078) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436448785) (lf 141296639819788) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 9002677717688710758412) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 83418980840616371454885892) (lf 918828892922937388) (lf 1125990074984235044) (lf 83418980840616371454885892)) (node (lf 3825655861) (lf 7896026213243641315372) (lf 3825655861) (lf 3825655861)) (node (lf 999917878962176198) (lf 1157536166049300518) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 115457138711701987074490430) (lf 7305577264003856629774) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1351717) (lf 963883580894396494) (lf 1125993373519118378) (lf 1351717)) (node (lf 8523341855) (lf 1135006070600597556) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 141303753916524) (lf 16980353229) (lf 16980353229)) (node (lf 3227943) (lf 945833994053369870) (lf 3227943) (lf 3227943)))) (node (node (node (lf 756688309946753158) (lf 3211639) (lf 1071938082557493268) (lf 756688309946753158)) (node (lf 33538124898317) (lf 7379517368183718068248) (lf 1108000964973789266) (lf 33538124898317)) (node (lf 1053962173263995018) (lf 8855419053356566134862) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826572574767) (lf 1071931485487251464) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198713999) (lf 734173611149213724) (lf 134154512400466) (lf 113811198713999)) (node (lf 11879686313) (lf 918821193858514974) (lf 11879686313) (lf 11879686313)) (node (lf 50033618231379) (lf 1157533965415399438) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440393833) (lf 747674507313201164) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1253401) (lf 981880387217866798) (lf 8781541983078813581350) (lf 1253401)) (node (lf 16711622837) (lf 9150548925446248644652) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 141298653528106) (lf 14564384981) (lf 14564384981)) (node (lf 3285391) (lf 134149948997646) (lf 3285391) (lf 3285391))) (node (node (lf 1324087980348211239) (lf 138549404876924) (lf 111057654333490) (lf 1324087980348211239)) (node (lf 1548473) (lf 927841587252805686) (lf 1548473) (lf 1548473)) (node (lf 14967038159) (lf 630578721870413832) (lf 14967038159) (lf 14967038159)) (node (lf 3277107) (lf 9224443971639603740686) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 738671709997269012) (lf 1204359)) (node (lf 26940786663461) (lf 8855148803294062952464) (lf 1108016358136594482) (lf 26940786663461)) (node (lf 1468216364308684806) (lf 8855364999165921312826) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1990819) (lf 7305577260705321746440) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3539325) (lf 108862791794726) (lf 13624270987)) (node (lf 61026184060971) (lf 6863008536317934354460) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 1080983765792981082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1153054011731607728) (lf 1125974681821478920) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 114908697059469) (lf 927831144039825438) (lf 9002758795676143108132) (lf 114908697059469)) (node (lf 64324987297813) (lf 9150404808059149271080) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771155) (lf 1157562553120800788) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702428837122097210) (lf 1125976880844259340) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 103914386137229) (lf 927841589735833654) (lf 9224443984833743274022) (lf 103914386137229)) (node (lf 137451705688234) (lf 7896107279136445759534) (lf 137451705688234) (lf 137451705688234)) (node (lf 138003542139083) (lf 141300532576326) (lf 138003542139083) (lf 138003542139083)) (node (lf 3440913) (lf 765690005334343694) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 909808493555761172) (lf 2617368583)) (node (lf 828759099802173604) (lf 819734305474789392) (lf 1098987168515031110) (lf 828759099802173604)) (node (lf 57729796874311) (lf 1116994970625966138) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161865) (lf 9127690248) (lf 7584161865) (lf 7584161865))) (node (node (lf 95118293049483) (lf 837759150552727568) (lf 135251339690026) (lf 95118293049483)) (node (lf 105015105904783) (lf 8855401011470265925660) (lf 105015105904783) (lf 105015105904783)) (node (lf 131406606491791) (lf 141296371859464) (lf 131406606491791) (lf 131406606491791)) (node (lf 68727329169461) (lf 9224011624975863758860) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570453523) (lf 954855490918711336) (lf 9002902910864219226148) (lf 5570453523)) (node (lf 65424633258023) (lf 9298239969427482083368) (lf 65424633258023) (lf 65424633258023)) (node (lf 65427317907539) (lf 16509747233) (lf 65427317907539) (lf 65427317907539)) (node (lf 114852675792889672658288700) (lf 1071933684510949388) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581619609742) (lf 1135009371618508858) (lf 909820590465564714) (lf 999903581619609742)) (node (lf 12684992669) (lf 9150666020136072118318) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 1157555960211685458) (lf 8389369941) (lf 8389369941)) (node (lf 3293467) (lf 1125977980355887118) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 909808495837659156) (lf 40134926016521)) (node (lf 129204227498123) (lf 1080943083862753296) (lf 1071967769371443274) (lf 129204227498123)) (node (lf 1486237360156401674) (lf 8855419052257054507084) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8389533805) (lf 747672311913824264) (lf 8389533805) (lf 8389533805))) (node (node (lf 43433863553039) (lf 819744752580083736) (lf 135253218738246) (lf 43433863553039)) (node (lf 3288719377) (lf 8855220868584682405918) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 76973061971980) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537923153974) (lf 108861046964236) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 99516339626131) (lf 981879287706239020) (lf 9224471005331995918372) (lf 99516339626131)) (node (lf 3825639465) (lf 7600896322462261133356) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951430) (lf 1071947978161569825) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056889) (lf 9002677718788222386190) (lf 1056889) (lf 1056889))) (node (node (lf 3557138469) (lf 981901277938794580) (lf 1125993373519151146) (lf 3557138469)) (node (lf 12819292335) (lf 8043618185729653817398) (lf 12819292335) (lf 12819292335)) (node (lf 1826911) (lf 1157562559160598638) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 9224317870850037137422) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900812294652559497) (lf 3424633) (lf 9003083046053221351444) (lf 900812294652559497)) (node (lf 90671650296583557193433100) (lf 918817895323631640) (lf 1099009158747635816) (lf 90671650296583557193433100)) (node (lf 12249052440094493458444) (lf 9150666037728258162766) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648379043718479918) (lf 891787500258377736) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198828687) (lf 810737553593761820) (lf 15972810856) (lf 113811198828687)) (node (lf 16174686377) (lf 927828393113272350) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 1071934784021995534) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955257345633878072) (lf 8781397853597086302220) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 828750302635262088) (lf 95668451393582) (lf 8781559997477323096102) (lf 828750302635262088)) (node (lf 9150418326558640242840) (lf 9298276000423524368428) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564368585) (lf 1157559256062263338) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 6272631653468280750094) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 7379382255796850196496) (lf 1107996566926999602) (lf 100617059377319)) (node (lf 1515697) (lf 9298122883533751631926) (lf 1515697) (lf 1515697)) (node (lf 1827037) (lf 78074452492296) (lf 1827037) (lf 1827037)) (node (lf 3424565) (lf 9932521492) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3162443) (lf 747678905359712276) (lf 1335443)) (node (lf 57727649128487) (lf 6862972500923845558288) (lf 909835983359918150) (lf 57727649128487)) (node (lf 127007486189767) (lf 8043744288718243676218) (lf 127007486189767) (lf 127007486189767)) (node (lf 860197) (lf 8781316786604770230280) (lf 860197) (lf 860197))) (node (node (lf 15944059559941) (lf 3441023) (lf 130853024677926) (lf 15944059559941)) (node (lf 61026049810471) (lf 819740902544556060) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967751) (lf 1117024657439916144) (lf 131405666967751) (lf 131405666967751)) (node (lf 16443662547) (lf 78074720927756) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 1080953531370700830) (lf 7748398213060121411620) (lf 114908697043081)) (node (lf 103915996881045) (lf 8855274917277769089064) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 17248370730) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067032763) (lf 891789699281633292) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 990895282853224596) (lf 1080963977066709046) (lf 93465468092458) (lf 990895282853224596)) (node (lf 4094074909) (lf 9298077843139431333934) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 1107994368642302022) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 765690008958222350) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 1071938082557018132) (lf 11208302727)) (node (lf 828759099802157192) (lf 7600959357463881646096) (lf 1098987168515063878) (lf 828759099802157192)) (node (lf 12101532535098593320968) (lf 9150512912042392404040) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7047028777) (lf 137448081276936) (lf 7047028777) (lf 7047028777))) (node (node (lf 112710479126669) (lf 963859940119330832) (lf 14093533234) (lf 112710479126669)) (node (lf 131404458746023) (lf 1134992876461064220) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092566125297806) (lf 1157503178955145228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136905641074869) (lf 6272559594774731063308) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139004497941) (lf 1116985077504344104) (lf 8781559996377811468324) (lf 29139004497941)) (node (lf 135802505322663) (lf 1134999473530830888) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 141298250907684) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245757) (lf 1071933684510982156) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270353) (lf 1117002669690388552) (lf 9224281857446180896810) (lf 270353)) (node (lf 4228341815) (lf 1116988373556199470) (lf 4228341815) (lf 4228341815)) (node (lf 8389369885) (lf 17247862888) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 891790798793261070) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110510650499207) (lf 3309935) (lf 945837292856688660) (lf 110510650499207)) (node (lf 8633859947400709554314) (lf 6420178589958019465240) (lf 9076870052035007725642) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 9298276018015710412876) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 765686710423339016) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81605370723237347941498886) (lf 927831143637172248) (lf 13556875338) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 819742002056183838) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 1157562552583929868) (lf 14027432137) (lf 14027432137)) (node (lf 136905775440055) (lf 9396125708) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 117108525703317) (lf 810743601377476654) (lf 891803990382493734) (lf 117108525703317)) (node (lf 8120639529) (lf 7600977387255553949740) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 1157562554328760358) (lf 8120901719) (lf 8120901719)) (node (lf 2105585) (lf 93468018163726) (lf 2105585) (lf 2105585))) (node (node (lf 99517413531813) (lf 1117010366271782998) (lf 909835981346619442) (lf 99517413531813)) (node (lf 516145) (lf 8855337975369133785142) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 5239505895649074839560) (lf 8523604055) (lf 8523604055)) (node (lf 3260715) (lf 1107963581578412046) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2885787659) (lf 3187075) (lf 93469494558756) (lf 2885787659)) (node (lf 103915460059301) (lf 7600815248872875294748) (lf 1126034055449444460) (lf 103915460059301)) (node (lf 14832738507) (lf 1117005965742243918) (lf 14832738507) (lf 14832738507)) (node (lf 1080995317913796814) (lf 909801898767892488) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7600842271574581174410) (lf 927831143905607708) (lf 15972810860) (lf 7600842271574581174410)) (node (lf 1378133375436881971) (lf 1134993975972691998) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1089990970954121427) (lf 1157562552718147598) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641107641) (lf 7453250294686092181516) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3959676957) (lf 918833290969448500) (lf 8781596026274342125606) (lf 3959676957)) (node (lf 4228341803) (lf 7896026214343152943150) (lf 4228341803) (lf 4228341803)) (node (lf 14564270233) (lf 141300532297778) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 738668411193950222) (lf 3514795) (lf 3514795))) (node (node (lf 127005875314855) (lf 8855121781696298680336) (lf 1071972167417741362) (lf 127005875314855)) (node (lf 2105521) (lf 9150666024534118629430) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 7305550239107557474312) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 9932963860) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 2483101701) (lf 3293515) (lf 8781397857995132813332) (lf 2483101701)) (node (lf 89464347826477860678565896) (lf 7895990169053459496976) (lf 9224281872839343685702) (lf 89464347826477860678565896)) (node (lf 127008023109831) (lf 8855419042361449857082) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 90169080578056) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 734170311808974864) (lf 11408916522) (lf 42333143932933)) (node (lf 91277957943850287122137102) (lf 900805695837372444) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717255) (lf 141303619682337) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 639588116256112652) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850312) (lf 774711505823563816) (lf 891802890870865956) (lf 7674638256168252850312)) (node (lf 1098981675520925860) (lf 9150485872852442087464) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 17248698450) (lf 16443449557) (lf 16443449557)) (node (lf 1135045110511911098) (lf 909804097522712588) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 4228112399) (lf 900822190994817082) (lf 1107978974740758570) (lf 4228112399)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 141300801011786) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408153) (lf 9224137726864941989902) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 7748524305053594992660) (lf 13356032135)) (node (lf 1342097980676988938) (lf 8043699229632225706000) (lf 945866979402203210) (lf 1342097980676988938)) (node (lf 114912455614601) (lf 9298239987019668127816) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500509225) (lf 7748371176069194350600) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918820095555379338) (lf 1134996725959720976) (lf 16375513138) (lf 918820095555379338)) (node (lf 8781505959783715651750) (lf 6862963501421172195358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465229) (lf 738667307118895116) (lf 5436465229) (lf 5436465229)) (node (lf 1117027414004367540) (lf 7748299120674179547148) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 46732801187861) (lf 810742501865848876) (lf 9224317882944665042980) (lf 46732801187861)) (node (lf 135252279746726) (lf 8855220876281263800364) (lf 135252279746726) (lf 135252279746726)) (node (lf 135804653068499) (lf 765703206922960934) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243729007) (lf 9076870017950147264524) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319057) (lf 963882481382768716) (lf 9224317886243199926314) (lf 1319057)) (node (lf 4228309023) (lf 9297996781644673400884) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 141303753916520) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 909805197302775822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3457393) (lf 1071938082557460500) (lf 92919001391241)) (node (lf 26941055131685) (lf 8855211858086892765208) (lf 1098993765584797778) (lf 26941055131685)) (node (lf 120410416439435) (lf 8855401038958056620110) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315497005) (lf 909801896485994504) (lf 7315497005) (lf 7315497005))) (node (node (lf 113809185431691) (lf 1080953530968047640) (lf 137452510462026) (lf 113809185431691)) (node (lf 11879702701) (lf 7600959365160463040542) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 1157515273717448718) (lf 14027399313) (lf 14027399313)) (node (lf 9150697582724241866934) (lf 7305649320498383061004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 954848893111279762) (lf 918829992434565166) (lf 1071947978161668134) (lf 954848893111279762)) (node (lf 12416639129) (lf 7896134299634698403884) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 1157536166317735978) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 115458251046926) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 119857707204698) (lf 1071965570347876402) (lf 1368103)) (node (lf 1564857) (lf 9150503894947532996662) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 7305541231908302716936) (lf 8523603999) (lf 8523603999)) (node (lf 3506477) (lf 1107963581578444814) (lf 3506477) (lf 3506477)))) (node (node (node (lf 5033287691) (lf 3277179) (lf 115459727441956) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 774704906270769180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738445) (lf 9298140915524447191126) (lf 14832738445) (lf 14832738445)) (node (lf 1080995317645164718) (lf 8781596009781667708936) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9346855575561) (lf 1134996726765027356) (lf 135255903092846) (lf 9346855575561)) (node (lf 1482805) (lf 7895990182247599030312) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113170) (lf 1157533965818052628) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1153058410315055288) (lf 9224137725765430362124) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6107389971) (lf 981883685752750132) (lf 1098969576328986662) (lf 6107389971)) (node (lf 8254873643) (lf 7527109347266800336942) (lf 8254873643) (lf 8254873643)) (node (lf 6376087635) (lf 17247862834) (lf 6376087635) (lf 6376087635)) (node (lf 3244301) (lf 747675606824828942) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427527) (lf 7600761199080276983824) (lf 130849266532402) (lf 127005338427527)) (node (lf 14228750536) (lf 1135007170112225334) (lf 14228750536) (lf 14228750536)) (node (lf 2105561) (lf 639585921125171208) (lf 2105561) (lf 2105561)) (node (lf 3522881) (lf 135249863294996) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 7453223277486374420500) (lf 155653)) (node (lf 8486322021408760414342) (lf 7526983229984559317008) (lf 134148204101682) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 9298077849736501100602) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892515) (lf 6051198663690790535176) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 3416479) (lf 135250937036836) (lf 11476770955)) (node (lf 846773498580074636) (lf 783712105525526556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 1117010363788755030) (lf 61028197556239) (lf 61028197556239)) (node (lf 111225898279994892218925104) (lf 1107960283043528712) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 82209907429036952849055752) (lf 810737553727979550) (lf 747687701452734500) (lf 82209907429036952849055752)) (node (lf 29140480991253) (lf 7896026211044618059816) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 1157555956050935828) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727731871803) (lf 76973062111244) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 837769597188259894) (lf 1125991174495895590) (lf 1286173)) (node (lf 137451705696443) (lf 9297996778346138517550) (lf 137451705696443) (lf 137451705696443)) (node (lf 104576584825608357357961290) (lf 141304022384690) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293455) (lf 747675610717143054) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 9002776801278559600660) (lf 1006706695)) (node (lf 97318121808009) (lf 7379517363785671557136) (lf 9224317901636362715206) (lf 97318121808009)) (node (lf 1035945575462789254) (lf 9298239979323086733370) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15503777959) (lf 111059801817096) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 783715955024183312) (lf 11409391658) (lf 81000834017453136196747268)) (node (lf 105015105904807) (lf 8855364982673246896156) (lf 105015105904807) (lf 105015105904807)) (node (lf 131406606491847) (lf 17248092168) (lf 131406606491847) (lf 131406606491847)) (node (lf 66528305913909) (lf 8781289767206029213708) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570207763) (lf 900812295390167080) (lf 1125990074983792676) (lf 5570207763)) (node (lf 1499191) (lf 9150512894450206359592) (lf 1499191) (lf 1499191)) (node (lf 16443416725) (lf 2105452) (lf 16443416725) (lf 16443416725)) (node (lf 68727329366109) (lf 8781596011980690964492) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122056529404046) (lf 981886984287633466) (lf 9224263843047671382058) (lf 122056529404046)) (node (lf 12685058221) (lf 963865986225324078) (lf 12685058221) (lf 12685058221)) (node (lf 6241869901) (lf 1157562556744679498) (lf 6241869901) (lf 6241869901)) (node (lf 3162395) (lf 78072573739022) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40133852209157) (lf 3473761) (lf 9076689878363098628116) (lf 40133852209157)) (node (lf 129204361732267) (lf 927820696531877904) (lf 1071967769371410506) (lf 129204361732267)) (node (lf 50033081294923) (lf 8855365009061525962828) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 747672308289945608) (lf 16846250155) (lf 16846250155))) (node (node (lf 17043571204103) (lf 774708756306296856) (lf 13288407110) (lf 17043571204103)) (node (lf 1450033) (lf 7600842271570151194654) (lf 1450033) (lf 1450033)) (node (lf 7583965257) (lf 1157533965281181708) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511223) (lf 9076464693983683182604) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86321931657363) (lf 927836092177694764) (lf 1098968476817391652) (lf 86321931657363)) (node (lf 3825655849) (lf 8855256905078282829868) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568621101266) (lf 1157540564095877158) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2105473) (lf 666610817155891214) (lf 2105473) (lf 2105473))) (node (node (lf 29140078370853) (lf 1080977171206242382) (lf 1071950177185398826) (lf 29140078370853)) (node (lf 12819325111) (lf 7379535399074901999670) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 141304022384748) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 945833994321805326) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900803498022609030) (lf 3252619) (lf 1098959680724369428) (lf 900803498022609030)) (node (lf 59926403964941) (lf 819738703521300504) (lf 9076870056433054236754) (lf 59926403964941)) (node (lf 1053962173398212746) (lf 9150566958536455831630) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856700463) (lf 1098953083654127624) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96217938911371) (lf 756694358065217564) (lf 135254024044626) (lf 96217938911371)) (node (lf 11879686289) (lf 7896134291938117009438) (lf 11879686289) (lf 11879686289)) (node (lf 1522263958689046546) (lf 1157536164438687758) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 113643749955258445950943288) (lf 7305658327697637818380) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330573028833030774804) (lf 1080959579020197934) (lf 7748542329347709157414) (lf 10330573028833030774804)) (node (lf 12416524441) (lf 9298140892434703007788) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 93465736462369) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 135249460641806) (lf 3293443) (lf 3293443))) (node (node (lf 1324083581899038726) (lf 5829855753602429288464) (lf 111057922768946) (lf 1324083581899038726)) (node (lf 1548465) (lf 954863185017077814) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 8781280757807751200776) (lf 14967038111) (lf 14967038111)) (node (lf 3309875) (lf 90169885884436) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 9002749779680795328532) (lf 1335431)) (node (lf 31338833174565) (lf 6862963493724590800912) (lf 1126030756914511922) (lf 31338833174565)) (node (lf 1468220762355195910) (lf 9150512904345811009594) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 133056612319394) (lf 7748299118475156291592) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 13624500363) (lf 3359103) (lf 115459861659686) (lf 13624500363)) (node (lf 61026184060967) (lf 7896026204447548293148) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300615) (lf 1117012562812010586) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663295664) (lf 9076870015751124008968) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 97316511015049) (lf 954852741804097566) (lf 765702099962249252) (lf 97316511015049)) (node (lf 93091568025198314593222676) (lf 819747499614322728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311307530389) (lf 17248321572) (lf 119311307530389) (lf 119311307530389)) (node (lf 1702429936633724986) (lf 7453376395475658784780) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 121506572181645) (lf 954863187500105782) (lf 891806189405749290) (lf 121506572181645)) (node (lf 4094124085) (lf 8855337970971087274030) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066955) (lf 141300532609094) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457297) (lf 7305676343195658960910) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3277139) (lf 945837291111596052) (lf 4764852231)) (node (lf 792726454291169416) (lf 7527109330774125920272) (lf 1107994367903989830) (lf 792726454291169416)) (node (lf 57729259986953) (lf 1135009369135480890) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 130851011411976) (lf 7584161833) (lf 7584161833))) (node (node (lf 112710479093899) (lf 900809545336029200) (lf 137450362978346) (lf 112710479093899)) (node (lf 131404458746027) (lf 981870489130188828) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125297862) (lf 1157555955245629448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 134706483601589) (lf 81373255860236) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14161191059) (lf 963862690173468712) (lf 7748542328248197529636) (lf 14161191059)) (node (lf 11437512784544570728498) (lf 1080956278002286632) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 65426781003847) (lf 17248993398) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672121417788) (lf 1098955282677825548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270367) (lf 102265521160250) (lf 8781559999676346351658) (lf 270367)) (node (lf 16980091053) (lf 9298239972726016966702) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1157559258746617938) (lf 6241820701) (lf 6241820701)) (node (lf 3326235) (lf 7453376396575170412558) (lf 3326235) (lf 3326235)))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 8781559987581718446100) (lf 40134926082057)) (node (lf 102816082649227) (lf 9298275985030361579536) (lf 1107996566927278154) (lf 102816082649227)) (node (lf 1486237360290619402) (lf 9298140910026889052236) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7584194637) (lf 747672312182259720) (lf 7584194637) (lf 7584194637))) (node (node (lf 43432789794827) (lf 837759151089598488) (lf 137452242026566) (lf 43432789794827)) (node (lf 7583703087) (lf 783713205037154334) (lf 7583703087) (lf 7583703087)) (node (lf 14027448521) (lf 141296640294924) (lf 14027448521) (lf 14027448521)) (node (lf 1684412239320891446) (lf 111060070252556) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 117108525670547) (lf 1080958479508570156) (lf 7305676356389798494246) (lf 117108525670547)) (node (lf 3825639449) (lf 8043618180232095678508) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 1157555957258895398) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 9076464695083194810382) (lf 1056881) (lf 1056881))) (node (node (lf 3020201989) (lf 1135023665269669972) (lf 9076870034442821681194) (lf 3020201989)) (node (lf 12819292319) (lf 8855274924974350483510) (lf 12819292319) (lf 12819292319)) (node (lf 6376087639) (lf 1157560360539963508) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 78072574181390) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3449251) (lf 9224443974938138624020) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 1080947481909264408) (lf 1108016358136594536) (lf 90673421238057828838834188)) (node (lf 12249124504285802504204) (lf 9298239990318203011150) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1648386740299874350) (lf 8781541966586139164680) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 6420178585566483398790) (lf 819744752848519196) (lf 16375513192) (lf 6420178585566483398790)) (node (lf 16174686353) (lf 9150548917749667250206) (lf 16174686353) (lf 16174686353)) (node (lf 118211795902611) (lf 1157555955648282638) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554777) (lf 9002758782482003574796) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 972878685320454292) (lf 819754099167117364) (lf 9224281855247157641254) (lf 972878685320454292)) (node (lf 1531963) (lf 1135001672554086444) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 1157560355573907498) (lf 16711885013) (lf 16711885013)) (node (lf 3416479) (lf 738668407570071566) (lf 3416479) (lf 3416479))) (node (node (lf 96218610196615) (lf 7600743184681767469072) (lf 1126010965704917042) (lf 96218610196615)) (node (lf 1515681) (lf 9150566945342316298294) (lf 1515681) (lf 1515681)) (node (lf 1827033) (lf 6051171642093026263048) (lf 1827033) (lf 1827033)) (node (lf 3359031) (lf 108861583835156) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 89070240874630) (lf 3195211) (lf 7305658332095684329492) (lf 89070240874630)) (node (lf 57727112241161) (lf 7379481334988652527632) (lf 909835983628353606) (lf 57727112241161)) (node (lf 113812943986823) (lf 9150548933142830039098) (lf 113812943986823) (lf 113812943986823)) (node (lf 958573) (lf 9002677715489687502856) (lf 958573) (lf 958573))) (node (node (lf 24740957921293) (lf 3473791) (lf 134151559610406) (lf 24740957921293)) (node (lf 61026049810447) (lf 7527109337371195686940) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858267791) (lf 1135039055949430896) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 6051171644292049518604) (lf 16846348531) (lf 16846348531))) (node (node (lf 6493974569610265067656) (lf 1116982328389730334) (lf 8781415881189735350308) (lf 6493974569610265067656)) (node (lf 134702859460773) (lf 9150422822457658785832) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416787) (lf 2105394) (lf 16443416787) (lf 16443416787)) (node (lf 1135045111048913114) (lf 8781541968785162420236) (lf 1135045111048913114) (lf 1135045111048913114))) (node (node (lf 990895282853224588) (lf 1116992774085738550) (lf 93465736527914) (lf 990895282853224588)) (node (lf 8389107765) (lf 7896134300734210031662) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 1157560357452955718) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277077) (lf 765690009226657806) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 1098959680723894292) (lf 13355786375)) (node (lf 1400875) (lf 7896107262643771342864) (lf 1107994367904022598) (lf 1400875)) (node (lf 14027399367) (lf 8855401035659521736776) (lf 14027399367) (lf 14027399367)) (node (lf 66528037642313) (lf 6125057697579801018376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 981874338628845584) (lf 852018) (lf 112711552868493)) (node (lf 131403384938639) (lf 6862945487022662680606) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 666609719321985036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104664330421) (lf 666609714020384780) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46731190542357) (lf 1134999476013858856) (lf 9002920925262728740900) (lf 46731190542357)) (node (lf 104465954168998) (lf 6862972516317008347180) (lf 104465954168998) (lf 104465954168998)) (node (lf 135804250415315) (lf 1157555957124677668) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609606975676) (lf 1098955282677858316) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319071) (lf 1135017068199903304) (lf 945849387216158762) (lf 1319071)) (node (lf 4228341791) (lf 1135002772065714222) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 130852689133672) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 9224263827654508593166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325703) (lf 3342703) (lf 8781596016378737475604) (lf 92919001325703)) (node (lf 8633913990596238000266) (lf 6715326495137909162008) (lf 9076897073632771997770) (lf 8633913990596238000266)) (node (lf 120410282221707) (lf 1117004866230616140) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 765686710691774472) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81605370723245044522893318) (lf 954852741401444376) (lf 130855440597066) (lf 81605370723245044522893318)) (node (lf 3288670225) (lf 8043618172535514284062) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 1157506477624295438) (lf 16174948557) (lf 16174948557)) (node (lf 1117028513516142806) (lf 130851279847436) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 117110136316053) (lf 819750800632234030) (lf 945847186716246054) (lf 117110136316053)) (node (lf 8120639513) (lf 8043699245025388494892) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 93469293297706) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 9529868302) (lf 3162371) (lf 3162371))) (node (node (lf 94569275629730) (lf 1135024764781297750) (lf 945864778902454322) (lf 94569275629730)) (node (lf 466993) (lf 9150485880549023481910) (lf 466993) (lf 466993)) (node (lf 6376054815) (lf 76974940848136) (lf 6376054815) (lf 6376054815)) (node (lf 3309867) (lf 1125977980356329486) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033271307) (lf 3195259) (lf 11006263332) (lf 5033271307)) (node (lf 95119232770189) (lf 756690507761254428) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980237) (lf 1135020364251758670) (lf 13758980237) (lf 13758980237)) (node (lf 1080995317913796782) (lf 9224281838754483224584) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7600842271574581174406) (lf 954852741669879836) (lf 16375513196) (lf 7600842271574581174406)) (node (lf 1378131176279400466) (lf 6862972514117985091624) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 981902380739747986) (lf 17248190484) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153058410315284696) (lf 765688909446594572) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 6107160605) (lf 927840490224205876) (lf 9224317884044176670758) (lf 6107160605)) (node (lf 3959840811) (lf 9150404811357684154414) (lf 3959840811) (lf 3959840811)) (node (lf 16711884953) (lf 141300800766002) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 738668411462385678) (lf 3547567) (lf 3547567))) (node (node (lf 127004935774343) (lf 9150269686876188377104) (lf 1108000964973576242) (lf 127004935774343)) (node (lf 2105505) (lf 1080963974583681078) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 7453124191697502322696) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 9932996628) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1409392645) (lf 3342667) (lf 9002758786880050085908) (lf 1409392645)) (node (lf 97318121824421) (lf 8043564121643404345360) (lf 945864780378947654) (lf 97318121824421)) (node (lf 127008023044231) (lf 9150566947541339553850) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 91268592222216) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 734172510832263184) (lf 108863060230186) (lf 42334217805837)) (node (lf 97318524510351) (lf 7600977378459460927516) (lf 97318524510351) (lf 97318524510351)) (node (lf 113813078204559) (lf 630578723279699976) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867093) (lf 7453124193896525578252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252833928) (lf 783718705078321192) (lf 909817289648783396) (lf 7674638256168252833928)) (node (lf 1098981675520925844) (lf 900812292907139112) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 14564368533) (lf 852001) (lf 14564368533) (lf 14564368533)) (node (lf 9298289549712696230074) (lf 909804097791148044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6375596047) (lf 918836589504331834) (lf 1125993373518676010) (lf 6375596047)) (node (lf 12685107381) (lf 9298086850338686091310) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 141300801044554) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3424537) (lf 891790796242960398) (lf 3424537) (lf 3424537)))) (node (node (node (lf 891803995215036551) (lf 3318163) (lf 891794097059708948) (lf 891803995215036551)) (node (lf 1342104577746755594) (lf 918813497277120528) (lf 945866979670638666) (lf 1342104577746755594)) (node (lf 14027399305) (lf 1080973870188331080) (lf 14027399305) (lf 14027399305)) (node (lf 16846282987) (lf 738665112659066888) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 89619862372368) (lf 16509747250) (lf 918828891648401546)) (node (lf 8781442908838841073806) (lf 7527046288075924013086) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965263) (lf 738678858970333196) (lf 7583965263) (lf 7583965263)) (node (lf 1135041812513849524) (lf 666609717644263436) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46732801122309) (lf 819749701120606252) (lf 1071946878650482724) (lf 46732801122309)) (node (lf 1107989974287311014) (lf 9297942734051098345516) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804116164807) (lf 1157518573862993958) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711704186634747998) (lf 9224443970540092112908) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1351843) (lf 981896879892283468) (lf 1071950177185366058) (lf 1351843)) (node (lf 8523341879) (lf 918833288486420532) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 141304022384744) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 8781559984283183562766) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 1098959680724336660) (lf 110511187435657)) (node (lf 33538124898341) (lf 6715398552731947221016) (lf 1108000964973756498) (lf 33538124898341)) (node (lf 1053962173398221003) (lf 9150548944137946316878) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 68726792233005) (lf 945830694041829384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96216999387271) (lf 1116982327987077144) (lf 14093713490) (lf 96216999387271)) (node (lf 11879702697) (lf 9150485867354883948574) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 1157516373229092878) (lf 16174948497) (lf 16174948497)) (node (lf 1117028512710705334) (lf 738667311950757900) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 954862087250813074) (lf 927837191689322542) (lf 7453376409769309945894) (lf 954862087250813074)) (node (lf 16711622839) (lf 8043708252224643252268) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 1157540564364312618) (lf 8120901705) (lf 8120901705)) (node (lf 3227907) (lf 9530310670) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 1117024659922944112) (lf 1098987168514752562) (lf 30239724216359)) (node (lf 1564849) (lf 918834387998048310) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 7453115184498247565320) (lf 14967070935) (lf 14967070935)) (node (lf 3522863) (lf 1125977980356362254) (lf 3522863) (lf 3522863)))) (node (node (node (lf 352267) (lf 3309947) (lf 11006705700) (lf 352267)) (node (lf 846773498580123812) (lf 6641611578635998052380) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 990906280989769868) (lf 981902374967394390) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1076488969238724782) (lf 9224317867551502254088) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 82208726765350394861289480) (lf 89620667678748) (lf 137454926381166) (lf 82208726765350394861289480)) (node (lf 31339638579237) (lf 8855220874082240544808) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 1157536164841340948) (lf 1744981) (lf 1744981)) (node (lf 1153058410180837560) (lf 891789696731332620) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10404224882845128212490) (lf 1080962877555081268) (lf 1107976775717945382) (lf 10404224882845128212490)) (node (lf 138001394393259) (lf 7600896323561772761134) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 141303216980018) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260685) (lf 7305658328797149446158) (lf 3260685) (lf 3260685))) (node (node (lf 127005875298439) (lf 8043483056850111528976) (lf 134148204068914) (lf 127005875298439)) (node (lf 1671368) (lf 8855337977568157040698) (lf 1671368) (lf 1671368)) (node (lf 2105553) (lf 8781289765007005958152) (lf 2105553) (lf 2105553)) (node (lf 3547567) (lf 137448886583316) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3342663) (lf 7748371182666264117268) (lf 1161938600137375748)) (node (lf 8486322024707295297670) (lf 7895918111459421437968) (lf 135247849947186) (lf 8486322024707295297670)) (node (lf 47834057990151) (lf 918836587021303866) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 6124985639985762959368) (lf 1990891) (lf 1990891))) (node (node (lf 13624254603) (lf 3473789) (lf 93469628776486) (lf 13624254603)) (node (lf 1433647) (lf 8855247889082935050268) (lf 1433647) (lf 1433647)) (node (lf 61029271330887) (lf 1135024762298269782) (lf 61029271330887) (lf 61029271330887)) (node (lf 140753663541456) (lf 1071931485487726600) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 79724190736521) (lf 819744752982736926) (lf 747687705076613156) (lf 79724190736521)) (node (lf 64324987412517) (lf 8043600163634562908200) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230484) (lf 1157559254585868308) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827243499579) (lf 1071933684510507020) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1946329101) (lf 900819991971561526) (lf 9003083055948826001446) (lf 1946329101)) (node (lf 1126004373065261226) (lf 837765196658720814) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 121510733439179) (lf 1157536168196784198) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375377) (lf 8781397854696597929998) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3162451) (lf 9076563777573532024852) (lf 2617319431)) (node (lf 101716168319113) (lf 7896026197850478526480) (lf 108858899759174) (lf 101716168319113)) (node (lf 1035945575865442438) (lf 1080966173606936634) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1108016365720617126) (lf 115457848393736) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95117487743115) (lf 810737552788455440) (lf 130853293113386) (lf 95117487743115)) (node (lf 96218744414351) (lf 927827293601644572) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439662223) (lf 141296371384328) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389566549) (lf 9002650696090946486284) (lf 8389566549) (lf 8389566549))) (node (node (lf 417811) (lf 918826693899681832) (lf 891802893152731172) (lf 417811)) (node (lf 31339772796967) (lf 8855401018067335692328) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406036) (lf 17248927854) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672658419804) (lf 9076743917160580661260) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122058542678175) (lf 1080966176089964602) (lf 7748542331546732412970) (lf 122058542678175)) (node (lf 12685058205) (lf 8855419035764380090414) (lf 12685058205) (lf 12685058205)) (node (lf 8389369947) (lf 141301337882706) (lf 8389369947) (lf 8389369947)) (node (lf 3244315) (lf 1071934784022134798) (lf 3244315) (lf 3244315)))) (node (node (node (lf 22541666230281) (lf 3514795) (lf 7748542319452104507412) (lf 22541666230281)) (node (lf 102815948431499) (lf 9150548910053085855760) (lf 1107996566927245386) (lf 102815948431499)) (node (lf 1486237360290627659) (lf 9298086866831360507980) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15772246187) (lf 7305658325498614562824) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603766799) (lf 783715955561054232) (lf 13288439878) (lf 25840603766799)) (node (lf 3288719405) (lf 7895990176750040891422) (lf 3288719405) (lf 3288719405)) (node (lf 5436416017) (lf 1157536164304470028) (lf 5436416017) (lf 5436416017)) (node (lf 66528440148023) (lf 9224038646573628030988) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 99516071190675) (lf 954857689941966892) (lf 1125990074984267812) (lf 99516071190675)) (node (lf 3825655833) (lf 819749698637578284) (lf 3825655833) (lf 3825655833)) (node (lf 1108004270019068102) (lf 141298385092646) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056895) (lf 666610817424326670) (lf 1056895) (lf 1056895))) (node (node (lf 3557105701) (lf 1117005968225271886) (lf 1098971775352274986) (lf 3557105701)) (node (lf 12819325103) (lf 7822257256844736544822) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 1157559260625666158) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 8781596013080202592270) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900812294115631238) (lf 3309943) (lf 1107966880113328148) (lf 900812294115631238)) (node (lf 26941055082509) (lf 8855337958876459368472) (lf 9224480037820018114642) (lf 26941055082509)) (node (lf 1679437) (lf 9298140911126400680014) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 7748524298456525225992) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113810124955787) (lf 774708756574732316) (lf 137453047332946) (lf 113810124955787)) (node (lf 16174686381) (lf 8043708244528061857822) (lf 16174686381) (lf 16174686381)) (node (lf 1522266157712302098) (lf 141296774479886) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 113643749955258445950812216) (lf 7748380185467472363532) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10330573028833030774792) (lf 1116988376039227438) (lf 909818391173873702) (lf 10330573028833030774792)) (node (lf 16711622825) (lf 981879285223211052) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 141298653560874) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 137448483930126) (lf 3318163) (lf 3318163))) (node (node (lf 1324087979945549830) (lf 6420151563962208682000) (lf 1071967769371164722) (lf 1324087979945549830)) (node (lf 1548449) (lf 8855401025763917086774) (lf 1548449) (lf 1548449)) (node (lf 14966972575) (lf 9076428662987640897544) (lf 14966972575) (lf 14966972575)) (node (lf 3326259) (lf 91269397528596) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204363) (lf 3490121) (lf 9076536755975767752724) (lf 1204363)) (node (lf 22542605918217) (lf 8043555114444149587984) (lf 1126034055449444402) (lf 22542605918217)) (node (lf 1468220762757849094) (lf 9298086856935755857978) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 893033) (lf 666607518621007880) (lf 893033) (lf 893033))) (node (node (lf 909820592747806859) (lf 3383707) (lf 11140923430) (lf 909820592747806859)) (node (lf 34637770743847) (lf 8043600157037493141532) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405666967755) (lf 1135026961321525338) (lf 131405666967755) (lf 131405666967755)) (node (lf 16577896691) (lf 9224443968341068857352) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059465) (lf 963859941058854942) (lf 7305676355290286866468) (lf 114908697059465)) (node (lf 101716973625493) (lf 7379535391378320605224) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832804051) (lf 11141128230) (lf 14832804051) (lf 14832804051)) (node (lf 139105067163867) (lf 7748524300655548481548) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 846764701413179532) (lf 963870386754863158) (lf 909820588183666730) (lf 846764701413179532)) (node (lf 4094124061) (lf 9150485876150976970798) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356819) (lf 1157555959406379078) (lf 138003676356819) (lf 138003676356819)) (node (lf 3490065) (lf 7453250295785603809294) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3293523) (lf 81370840186900) (lf 4765048839)) (node (lf 828755251310133384) (lf 7600896307069098344464) (lf 1126008766681907270) (lf 828755251310133384)) (node (lf 12101460473106039095304) (lf 918844283602698312) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8121032777) (lf 134149546344456) (lf 8121032777) (lf 8121032777))) (node (node (lf 112711552835723) (lf 918823943845543952) (lf 13288128562) (lf 112711552835723)) (node (lf 131403384971407) (lf 1080949680932519964) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191291231262545068174) (lf 1157559253780561928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028053) (lf 6051198665889813790732) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14094074003) (lf 981877088682983464) (lf 909817291662245924) (lf 14094074003)) (node (lf 11437512784544570728486) (lf 9298275998224501112872) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12618104422856315822162) (lf 17249026170) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 114852675792886373586534460) (lf 1107962482066784268) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270365) (lf 927851485340483656) (lf 9002920928561263624234) (lf 270365)) (node (lf 16980091037) (lf 1080959576537169966) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1157560358258262098) (lf 8389369933) (lf 8389369933)) (node (lf 3391773) (lf 7748524301755060109326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 9076707892761608142868) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 1134986279391297552) (lf 1126010965705195594) (lf 6862972516324592599178)) (node (lf 120410416455883) (lf 981896877409255500) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194605) (lf 8781397851398063046664) (lf 7584194605) (lf 7584194605))) (node (node (lf 43432789794823) (lf 900809545872900120) (lf 115462277578826) (lf 43432789794823)) (node (lf 3288703017) (lf 7896026205547059920926) (lf 3288703017) (lf 3288703017)) (node (lf 16174948559) (lf 1157555955514064908) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 115458116829196) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 117110136283283) (lf 1116987276527599660) (lf 7748398214159633039398) (lf 117110136283283)) (node (lf 8120639541) (lf 9297996777246626889772) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 1157559255793827878) (lf 5973401685) (lf 5973401685)) (node (lf 2105597) (lf 90169483231246) (lf 2105597) (lf 2105597))) (node (node (lf 3557072901) (lf 981902377450422358) (lf 9224443987032766529578) (lf 3557072901)) (node (lf 12819226783) (lf 9150422830154240180278) (lf 12819226783) (lf 12819226783)) (node (lf 8523604059) (lf 1157562559563251828) (lf 8523604059) (lf 8523604059)) (node (lf 3195179) (lf 1071934784022577166) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006739467) (lf 3473785) (lf 9224480003735157653524) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 1134990677437808664) (lf 1126030756914511976) (lf 90673421238059478307602444)) (node (lf 14027432139) (lf 1080977168723214414) (lf 14027432139) (lf 14027432139)) (node (lf 132507191861423) (lf 7748542312855034740744) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7600770206283894702214) (lf 837759151358033948) (lf 16509747304) (lf 7600770206283894702214)) (node (lf 32439284441139) (lf 981871588641816606) (lf 32439284441139) (lf 32439284441139)) (node (lf 120410819158163) (lf 1157559254183215118) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905775554745) (lf 765688905822715916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 972878685320454280) (lf 837768497676632116) (lf 945847188192903206) (lf 972878685320454280)) (node (lf 34638576115755) (lf 7600869301964008489006) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368537) (lf 1125993373518610465) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 7305649321597894688782) (lf 3449251) (lf 3449251))) (node (node (lf 127005338443943) (lf 7895891089861657165840) (lf 115455700910130) (lf 127005338443943)) (node (lf 2105529) (lf 9298140897932261146678) (lf 2105529) (lf 2105529)) (node (lf 1827025) (lf 6124958618387998687240) (lf 1827025) (lf 1827025)) (node (lf 3350935) (lf 111060607123476) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3244363) (lf 747678908983590932) (lf 872488965)) (node (lf 57727112224777) (lf 7527055287578597376016) (lf 8781560015069509140550) (lf 57727112224777)) (node (lf 127008023060679) (lf 9298122885732774887482) (lf 127008023060679) (lf 127008023060679)) (node (lf 892965) (lf 9076464691784659927048) (lf 892965) (lf 892965))) (node (node (lf 42333143965709) (lf 3506559) (lf 135251071254566) (lf 42333143965709)) (node (lf 61027123585063) (lf 8043618171436002656284) (lf 61027123585063) (lf 61027123585063)) (node (lf 131405666967695) (lf 1135043453995942008) (lf 131405666967695) (lf 131405666967695)) (node (lf 16577880275) (lf 6124958620587021942796) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674566190327676371080) (lf 1134996726899245086) (lf 9002776810074652622884) (lf 7674566190327676371080)) (node (lf 134702322458773) (lf 837761898123837480) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916693) (lf 17248600134) (lf 14295916693) (lf 14295916693)) (node (lf 1135045111048913082) (lf 9076689873965052117004) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 8117414157133615890572) (lf 1135007172595253302) (lf 1071950177184923690) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 8043708253324154880046) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 1157562556476244038) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293461) (lf 8781415869095107444750) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 1107966880112853012) (lf 11208351879)) (node (lf 32438747504683) (lf 9150485859658302554128) (lf 1126008766681940038) (lf 32438747504683)) (node (lf 14564270279) (lf 963880279876485192) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642281) (lf 738665109035188232) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552966797) (lf 1080953530431176720) (lf 884786) (lf 112711552966797)) (node (lf 131404458745999) (lf 7600815249972386922526) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 1157506477490077708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461982863572) (lf 7305577262904345001996) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 46732801155093) (lf 92369916510248) (lf 9076707901557701165092) (lf 46732801155093)) (node (lf 1107989974287311014) (lf 7600842279266732589100) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 135804250415303) (lf 1157559255659610148) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606779068) (lf 1107962482066817036) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319069) (lf 109962102554696) (lf 945849387484594218) (lf 1319069)) (node (lf 8523341883) (lf 819754096684089396) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 141303216980072) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 7748542316153569624078) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187370119) (lf 3408241) (lf 9076743921558627172372) (lf 110511187370119)) (node (lf 8633913991695749628042) (lf 7600770210677578252312) (lf 9224480033421971603530) (lf 8633913991695749628042)) (node (lf 129206375243915) (lf 1135019264740130892) (lf 129206375243915) (lf 129206375243915)) (node (lf 8389501005) (lf 8781415865796572561416) (lf 8389501005) (lf 8389501005))) (node (node (lf 87420906365067) (lf 963859940656201752) (lf 134153975529546) (lf 87420906365067)) (node (lf 7583703081) (lf 9150422816960100646942) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 17248141326) (lf 14027432081) (lf 14027432081)) (node (lf 1117028513516142774) (lf 135249326424076) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 117110136348821) (lf 837765199141748782) (lf 91266444836902) (lf 117110136348821)) (node (lf 12416639157) (lf 8855355984270085161004) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 141298653085738) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 108861181181966) (lf 3187075) (lf 3187075))) (node (node (lf 98967322140834) (lf 117658683949142) (lf 108858631045170) (lf 98967322140834)) (node (lf 96718788214909369626001440) (lf 900819989488533558) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 6124949611188743929864) (lf 8523604047) (lf 8523604047)) (node (lf 3326251) (lf 1071934784022609934) (lf 3326251) (lf 3326251)))) (node (node (node (lf 122891) (lf 3219847) (lf 108862657576996) (lf 122891)) (node (lf 97318390243469) (lf 6862963500321660567580) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 1080980467258097748) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 945830695518486536) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842271574514024582) (lf 963859940924637212) (lf 16509747308) (lf 7600842271574514024582)) (node (lf 1378133375302656018) (lf 7379481348182792060968) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1089988771796639890) (lf 1157515274120101908) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1153058410315284664) (lf 765688909715030028) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107389981) (lf 954862087988478004) (lf 91266713714726) (lf 6107389981)) (node (lf 67623924949035) (lf 819750798149206062) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794139) (lf 141301337702450) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 8781388847497343172622) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 9297843639466133225488) (lf 1126015363751493682) (lf 100617059360903)) (node (lf 9445588753034933305504) (lf 9298276005921082507318) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 7748272096877392019464) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 130851816718356) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 2483134469) (lf 3391821) (lf 765693303869227028) (lf 2483134469)) (node (lf 101716168335525) (lf 8855220860888101011472) (lf 945864780647383110) (lf 101716168335525)) (node (lf 1035945575865450695) (lf 9298140900131284402234) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911015) (lf 93467615510536) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 734173610343907344) (lf 111062083518506) (lf 80999653353768227677749252)) (node (lf 131403519221931) (lf 8043699236229295472668) (lf 131403519221931) (lf 131403519221931)) (node (lf 131406606491851) (lf 1157502079175065608) (lf 131406606491851) (lf 131406606491851)) (node (lf 68727597867061) (lf 7748272099076415275020) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 810740302842593320) (lf 90166933209124) (lf 1204243)) (node (lf 1098979476296204436) (lf 918826691416653864) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16443482325) (lf 1319016) (lf 16443482325) (lf 16443482325)) (node (lf 1130536563082215610) (lf 9224281840953506480140) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10551960982613844549646) (lf 927843788759089210) (lf 891806191687614506) (lf 10551960982613844549646)) (node (lf 12685107373) (lf 927837189206294574) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 1157555959674814538) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3473689) (lf 909805195020877838) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3375457) (lf 891794097328144404) (lf 1122313)) (node (lf 1342104577880973322) (lf 7896134284241535614992) (lf 8781596046065551425610) (lf 1342104577880973322)) (node (lf 14564270217) (lf 1117002667207360584) (lf 14564270217) (lf 14564270217)) (node (lf 16040943819) (lf 8781388844198808289288) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828892453707914) (lf 734172511369134104) (lf 16778215474) (lf 918828892453707914)) (node (lf 8781505959783715651726) (lf 774706005782396958) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465169) (lf 1157515273583230988) (lf 5436465169) (lf 5436465169)) (node (lf 1135043461982617780) (lf 666609717912698892) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 83417800140907063963435012) (lf 837764099630121004) (lf 1098968476817358884) (lf 83417800140907063963435012)) (node (lf 135252682399910) (lf 783720901618548780) (lf 135252682399910) (lf 135252682399910)) (node (lf 135804653068487) (lf 141298384650278) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 81373390077966) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368227) (lf 1080976071694614604) (lf 1098971775352242218) (lf 1368227)) (node (lf 4228243487) (lf 8855364995867386429492) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 141303216980076) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 9076707889463073259534) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 1107966880113295380) (lf 110512261177481)) (node (lf 24741897609229) (lf 7600842268271616311320) (lf 1126015363751673938) (lf 24741897609229)) (node (lf 981897982156300426) (lf 9298122896727891165262) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1957999) (lf 74773770420232) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 1134996726496591896) (lf 14093746258) (lf 96217938927759)) (node (lf 11879702673) (lf 7600977379558972555294) (lf 11879702673) (lf 11879702673)) (node (lf 8855378520966094717072) (lf 1157518572252381198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1112522164304265398) (lf 8781388846397831544844) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954862087519248530) (lf 954858789453594670) (lf 891803992664358950) (lf 954862087519248530)) (node (lf 12416622761) (lf 8855364991469339918380) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 93465468026913) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 9530343438) (lf 3252619) (lf 3252619))) (node (node (lf 30239321546759) (lf 131952335110256) (lf 1126008766681628722) (lf 30239321546759)) (node (lf 1564833) (lf 7896134305132256542774) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 7748263089678137262088) (lf 14967070927) (lf 14967070927)) (node (lf 3195187) (lf 9003083042754686468110) (lf 3195187) (lf 3195187)))) (node (node (node (lf 614411) (lf 3342715) (lf 11006738468) (lf 614411)) (node (lf 792728653582860428) (lf 6862972507520915324956) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 9150666042126304673878) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 74774039298056) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 82209907356971112272592904) (lf 756694358199435294) (lf 135256305746036) (lf 82209907356971112272592904)) (node (lf 33538661834789) (lf 9150368779262130241576) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369429) (lf 1157540562887917588) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056315) (lf 909804095509250060) (lf 2056315) (lf 2056315))) (node (node (lf 10404368998033204068362) (lf 1116991674574110772) (lf 1125991174495862822) (lf 10404368998033204068362)) (node (lf 138001528610987) (lf 8043618181331607306286) (lf 138001528610987) (lf 138001528610987)) (node (lf 6107586635) (lf 141303619682354) (lf 6107586635) (lf 6107586635)) (node (lf 3293453) (lf 7453232281387094294542) (lf 3293453) (lf 3293453))) (node (node (lf 6715398561535624495238) (lf 702640715162943504) (lf 135247849914418) (lf 6715398561535624495238)) (node (lf 1736904) (lf 9150485882748046737466) (lf 1736904) (lf 1736904)) (node (lf 9445732885817342951584) (lf 9002650693891923230728) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211591) (lf 6125057704176870785044) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p38662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec5f94a4d8d42103a439c6390c7631fa413c52d0eaf103c93e86a18ffe21dc414414190ca205a06ec74f2562037438d87150c061a4434a8699251e04a41b68141105e1d9c3f286a10c2a370c0a18d7a8d4335fc6e6814386560be20a0c141028635fc1958dcc8287050c19592ec82830db469383e103b60fbc19b92af02821394979814305f21f7c3ad88630d421b320a0c3e907c20e040ed85f707ea0504046846308ca11d40ca87570ea22fb43618bf08eaf1d4c3a883f307c21d5c3618bf31522198c0ba8b7515a203ac16047578be20fd41f08a9302ea069c569414187d20f841c087530e9e050497a86c317e22fd45f18bfb0cca2ddc1208b470ca615fc6ce41418a5217f42f884ad096600e4212843903b60fbc1f98231028236846dc8caf0afe085458341418ea205045f6857f2521050637186c31b3615fc5f840dd81ba4ac40a087570f4b1d3c1f483e10f270e0438b4141a56203740a081c10c1a1d5e34887568ec711d4200414181ba05043abc1431afd07460388187003a02920a1c6151af505062fb85f103a2165c958874f0c0603742bb87510d6e1494301874f0ea21ae417d86b709fa1c5c1f483e1070202346bb812906da18141f78cf906320504143825304ea330c0388187003a06040a187a510e61e4a0a0c6030e9e1d4435b84fd0e2e0fa41f083810252139c301874f0ea21ae417d86b709fa209c3ab87930ec600040118027005600bc0a08143194e33846b98163030e10e4032810719851d8e41687630ec220a43ad87c10c061d3c3a886b90c0a49e40f2820903a903762fb85f103a2165c2bb92b10e9e049c95586030e2e0db406e8a4d14fa346a5b5c187030129f630181db0ea21d3c1f783e116d613a4273852909fa1adc5d882f90fbe1d6c3e092c119de29f40ed875307de0f8419b8dcd0a5a36446dc849d25ea1b0c3148bf497631d44192832b0db237325b5c6030ea21d3c41787670fca0bdc17d86b91a5129363a8874f1b56371c35b86b909fa0bec35340dd81ba4a4a353c2f725ce139a351c83d105d03762fb85f10b2e049c946857701ba1f943b3882f09ce13f43a987510e9e1a843538c91192e1984638844f080103761f483e107020db409385f70be2165c0ed87530ea21d3c1f982f725ca1aa43518c91192e198c3308bb118e2090416080e3089e2dac5268c530132195466680dd1a654bae428882ca5574bac34892aaa5eb1d4c3a88bf917e619845f052f39b82183c6dc52f1805e079a977c43908454bb630a8dc2a5d74ac43a783e907c21c5c1c081c10c194ba627482f925cf20bc41e87e4a58300ac14c81e883a34ac43a786990e2e4b5c0e081d10c194ab643b87de85e31d441f783e1066a1b5a0e8d2b10e9e1a6438b859325ae07446bd857703b64ab417881df0c2a35fa95fc4ef00294ab66ba807f0ea21d3c66184690896204c3ab87930c2a35fc35b86b925c613f417d8cf9255304840c3801d02852a263e0875b0fbe0be2543c3ef07c20cd20e8d2b10d32164c3a7871725ae4b042bb92bf2552074253ec3350db11efe0f4841da50a1f7a178c1c10ea21d3c1f983ef07d20f84042827503b2075412982c105e24acc18e42f18bfa17ec0968517002a0ffc02c8039088107466ce81c106da076c3a985f707ea0fbc1f4807f03a2119c17880dd032a333420085150a2e3704681831d030e0c240ec8a87151209043318a7c81bb07042fb83f507e60fa41f0808504ea02f40ec8253017e0b0406e819302960052178cd3303be18646e041df8ea21d3c1f783e90d724b8c18c41d18ea21d3c2258813102a205c3ab875b0ebe1efc3ff875d0fc2074409381df1b821ae417d82f683bf1d443a782f70d461aa462941d183a204b40e085fd0bee11f40428517002a13dc1ff80230a521074214840d1b1907460e081db0bfa17dc1fa83f307d20f840c9847d1a06021409381d104a602e416081071956009c95641d184b209d46998021060a074400381df05e14b9618382f68ef321cc3bc52bfa57e36fa971c7510e9e146435b52bf8ea21d3c95f52e190a21f8a96fc44b25bb001c40b92db90ca1d7296cc05302354b5e1f483e107014b56083803125a7020c07852d1a50a07925d9c6c917654ad6040844a98e71b1c6394b3d8ea61d3c95a8b3ca59f1f54966c83d10354b2e03f844ca59300e400a52b7820e1102958c74f0c0e190c9588719256e3492963c44d258b103c961d29b10294b063a8874f25654afe30a92b31b8d4af63a8853d0da94aee041810701e14ae630a8dc6a56f181c3a885f70be2165c3a792b709de4ae295bc5f70be2165c3a8874f256e13ac95cc6b725514ade27b851525514ad63a9874f0caa19745d652b38a2a1ada59ecb3d0ca22cea958c3e10c8a0fa41c052af9b8618546e652ad8032001a955cd290c2a3492954c6151a514a9e30492a5810600c400a52a381060052950d287047d4a7e03e823ea53b1f5411f529b90ee1ffa94cc8650fa14a5e6cf857f1b552dbe3a8874f16de2e6c34f8b9ca52b09942348b54a52718546df52918c2a3672947cdad251b18546d4528b805e345a944c1e9250f1f3c942c8770f814a0e69382931a254a063a982a90ce949fe03e8293047d49f609484e8a4f700bc0f45279862e09d467c8cc3024200740388006a4ef06fc0e082b8a4eb0fcc1f781eb0455) (ReplayFast.packedGroup 6 0x74c35f53cb8e9e2fec3a88bf917ca1a743a98bf507e60fa46668cd10ca61afc5a381d305094f263a98bf509921d445fc8561036202449e3c105278b1e2c3b7879d02cd4ef60c98a928f974f149de87caa78b1d445fc85fb07de0d549e0931514c94f0e05780148f9732a43a88bf917ca15643a78bfb0d3a1d14375886f0ee21f2c435876f0f161d4c5fa8db30ca22f743298b4707e60fa49df93b9050a070c6dc821b0d7e074c58653b9812202d451581b327714f061a98355161a018453253bf85ae0b64586805f14554ef63a98bf50e9e2fec1fc93bb97ba19446d953b9899204129dbc5831b314ed61cd85b30dd61cbc9d9c8692763221444153af8bfa0fd41f980b502394ace34992b2a75b1d3c5fd875117f22f9434e8d288f471dd43d153ab8ea21d3c1f983ef0c1a1ae431281d30455342668486e31a0119ee6b38ccd04be34ca33cc67b0c0219e29d4c5fb07ea0fbc0b653a7811200529d2c5f707ea0fa40ca53a3832a2a4a9d0ccef0bfa0fd41f98caf023603ec515539f87d20f8406e8384a73b01ec224539b84222cb29cccd671b7e0a4c6a453979b2e12046e5539582564ba29c9c4e9105b001c41688510ec14e4630d8672a71f1d4c3a7863d0ce6180c38b538d8c3a109a9c5d29910554e265f1840ca70f15f42735385879206a22e6c74b0aa617342f45383a6aa1fd29a9d35303111b762f886dca7030f842f881a8a6ff158c1ff537d82ae064a9bdc7e906194de61d09377836e064a9bacb890b2d49de1f583db24ed294e06580c914a54dce348860ca6e30b6c140536f8ffe10329b0c4cd0bbe4dac9b085ff089e15ac2004cbf8ea632fa9b6c69506711a363a9868ca6d716d42db8400a6d3113c2574a5f8c8219d252bca57018e297a9b3c7f307ad4d9633f866aa6c313349b085fe94bb031c52e4b8989ea13dc34c859a95b7113c23e4ac395b6032c0648ac295b72b6c0638b88807b1b6401e86d70d2e005420c8542a6c71a3c36b41a5836a06929b0c437095d4d7e20a80148dbb12bc25a863f0ce91b6636c86030db94d7634a86d4a6b70ddc17c53598eea21229abc1eb06694d563b7886aa6a717a43d7888510814d461eb826b0fe622143ec534f8b824d362e28400a69711d42575349836e171405b8194a68f221441a482387321f6e2d7865d04de11b43ed884710452236447888ca277113c2cb5139a27615fc89c5345815a10029a1c8850fd14d06118803b08814cfe2b886fa8f4f20ac43287a6a67b0de48864cbf89b21a3265ec2e3074a074c65f8cbd07ed4cee1ee933987b209f299bc1b9262a17ec1fb47eb83a608ca3d8c189061a1ec443687eaa66b1a5430653338c8a1832998c3f901814cbe0e983a506354cb62b79326a657189430653298a4a0c6a0b5c1b902d5068e0da81a2a64f15cc1ff53258b861ce26aacd571aaa0fda69dcd3b1a7a0fda991c3c507014c8601d8014a63f06f4187821f03ad4ac60ac931902bd1d6e3ad92b0a63b21443e9531b88ce112a98cc56f26294b3e22492cf04794c5e0dc857302dd4c560dc816e8f0711243c18877102900f63118621007a0052989c14110554c463d5930f907a21f2986c6470c194be61cd92f8a617190498253098c8e1192983c64308c91d0e3a385d30e854c1630d860ca6071ffc3ad881508914c0630d86dea5ff14f427d52fd8c3a44f297dc7470e854be63a485b307ae06243f988850f5d4bde28b84f8a5eb20ac43cc86510f14bce042827501714b6e96792b4a5631f3c11d52afa5a21f3a956c31703b14aae3a9874f18ea198c636529385260a6466f52918be20fd41f081a6a51f1604413528d8bfa0fd41f980b502312c3e3a98751162a2c3c31a8b1297e32fc42055279907a20126c8c079052208fa69cc44107fd330e090801d10e6001c96d87a696d70054018823090e704845b547d78ea61d44439476b8ed61f5a658c7d518e3001c3b2c7670ec92ec622692cf253d1f26961840a8ebf1dac3e442f18f92103c3b5880681bb03740ed875f0d2a186c1784b778ffe103a583c8770f052a2654481e88ebf037431e87530e9e34543af86730cf2180c30e82870e2e0db45bb802f102e0cac548cdc30c1e36ea40bc1e9160e1f023afcd1503b60f841f7833701ba18f43a9874f07d211fc548871b0e2a0db41c086030c161a4434c8675024e0a1c12082af176231c46d78d9519e2373424d80771b4615fc22688170ebe1f8417b92e505f6076469c4c718656050c3ef875b0f8207a40158cef0c2a33a25d8c1271a5a0cac0a192ad17612fc6402883d0f8d2a4623f8d1503b60f841f7833701ba15dc54885930936113c0938b77005e2fc46d78c71194f1d6c3ff8bec98e320a42738c5389fa10025f8c02f0c7a1d4c3a7832b17621d6c3ef82f906da1c5c3018675050e07a43e38767100a2fb62058be388520ff25d8c02f0f821ffc0f3840f081614b453e8da696ef36343078d8a952315dc23f8d1503b60f841f7833701ba18f43a785fd0bee17c41f485970d321c5c1b683810382183430e84af01122a446ca8d87024e01fc0a187e10ebe205c2264a918bee17c45488596960f1d6c3ef812705f12a4601785771522368c6dd807f160e102c3ff875b102a1132583c429085a32c401892bf07fd2a46093802f02860cac3ef875b0f821ffc0f3840b1a4229f63a987510c72)) (q (ReplayFast.packedGroup 6 0x1db4441872884df1d4462a875318a209bc4e0cb1f0c6e2daa137c3fd176e02440e1874f18ae1d4c62889c1007e017c51e81b305b2132408287890eda1f645868bbd03a62d64329839904dd2c364e0806114d6017c51e875118aa1d3c62b869f161927065db875118aa1d3c62b85f707ea0fa44e0869f0d3a2ef462481d326fa2b8e2fe83f507e6030405f8083023527065db809103861d4462a874f18ae17f42fd83f507e60fbc5718a3d0236020c4e08aa1017e16cc1cd81d3177a0d3c3d8813102662fd23d8c1af0f6127061fa8bb713821d3c62b875318a217dc1f480b116b2194c6e08c0703b12b8e5db874f18ae1d4c62885f707ea0fa407c8ae303a62d6406086531b82301e18b819295c71d4c62884c905b206cc5db809103861d4462a874f18ae1d142fd83f507de2ef41ca834f161a29ac0b88131061a1fa43b687890fe604041eb80c307ea4e040cd8ae2961b17dc1fa83e9180e04c40998b0c980f1d4462a8561069e1d3c62b83950366070c18687e90eda1e6c0b24bb783861d4462a874f18ae1d4c62885fd0bf617dc1fa83f307de0fa45db86350c6e30bc58f8bf9147a301c0d98c4f0502074c5de839526f6065c5509343088208c40b8862514d64a040998d050cfe340a9a1c34f007e01845358561026605a418693430f354dee3a88c55069e1d3c62b83950ea6314431b8b1f0c6a30bc098830d0fd21db43cd937b007e0184535856102d14dee2fe85fb07e60fbc2208231080218942928dc10cfe371c940c64125014d062fe85fb07e60fbc02c93409b7300ec1184c4f980e1d4462a875318a22edc31a8c2f0c6e2c7c5fc8a3d13821d3c62b85f707ea0fa45ac8653199a370404a8aa1255a065a603c75118aa1d4c6288bb70c6a30bc31b8b1f17f228f43a78c570bee0fd41f4869f0d3a2ef462481d316b206145508157032d2fe62fe83f507e6017c08e4bf582e229aa5eecd49066e2f5e19587ca976f1d4c6288b6b8e9e315c5a3c64b1b652c360c98aa095a71d4462a874f18ae0fbc1f4869b0d3e1a745de8c49064604c40ab8155154229ac0d785b3073606242b0835502d22a4e3d788850f3529963b8885a94571bfc3a78c570bee17c41f483e1070e166c6038705189d21be1f983e9050a021413e4185830a0964329809501823332406c6eb086621bc42e880c90b300dc00a480b87e60fbc5b547cb8ea61d443a7874517f62fd45fc87cb17ae13142ae863515a62d1c16986530d0a21643b7880b08662c340488a9314ca1f2c5eb85fd07ea0fcc01f8049023a28aa586c75317ea1f2c5eb84c50ea22fe431a874f17f62b4c5a386530e8a0b4c34288590ede1e7442b876d0fb24e8c6e0869f176e0e645498a6506aa06c42ae83ef07d209bc0e1832302620592569c75317ea1d445fc87cb17ae18d43a78bfb27761d445fc8a9314ca0d540d887cb17ae15743a98bf515a62c3405a8a2b05b24f149dc4b0d95a61d445fc874f17f62f7434f8bb7152629941aa875317ea1f2c5eb86350aba13141f983e9050a070c0e98433161a204416b821b0f9b1dd43e64bdd8ea22fe45498a6506aa4e8c3a98bf50f962f5c31a855d098a1d3c5fd87451b821bac328886f17ba1dc4406843315a72a4c53287cb17ae00fc02493af14552a4e9d0875317ea1d445fc87cb17ae18d42ae874f17f61d141f983e91b724ed49d4813102aa054c5db8a93072a0d3c3758ad310d20a143b681c326f54ed69d0875117f21d3c5fd869f176e4eb60aa93a89b731d4c5fa875117f21f2c5eb86350e9e36e45fd4ad381221d4c5fa875117f21f2c5eb86350aba1d3c5fd8745276a2b4c3288a2b016a2f729d1c75317ea1d3c5fd875117f21f2c5eb86351b6619445ee8653168e1a6c9d0855d0bf60fd41f785252746024405a80b714562a4c569835502da29929d1c75317ea1d445fc87cb17ae18d468085f707ea0fa46648197030e2a4a9d0c7cb07fd36e65a386531b6532be3328dbe8f971d4c5fa874f17f61f2c5ee8be58ca234923e5c3f90ea62fd43a88bf9195e2c3431b83530f9600fc3a78bfb0e8a17ec1fa83ef17ca1a742ac85ab0dd621a43b688351b72194c5a393af1456011c53281710262141a6dcc75117f21d4c5fa8caf161a18dc6d94caf8f9600fc3a8874f0bf617dc1fa83f307de0fa46578db91b8208cc1fc8be50d7e0c5c681817114ca04d49de4db98ea22fe43a78bfb0d3a0fe45f24ad38e9e2fec2d9875317ea132416c81b30ea22fe43a283f50dd621ac3b7878b108604042f4819d01864e045694caf8e9e2fec1fc8be50b561d445fc85590d3a1d4c5fa87cb007e194c5a393af145613240d989990e8a17f42fd83f507e60fbc1f48441046608c401d81d30c4a081c5db86bf072a36e433f8dc705520ad41408cef274202dc549813b27024d4c0ce8ad28f971d445fc875317ea1d3c5fd83f307de1f2c31b8b0d274632ac11986530ca22d1c5ee81d307f22edc35f869f195d4e8e3a98bf50ea22fe43e58637161a1d3c5fd93bf00c2017c5328a2b036213249d68bdd0b5e19449d18091020a1e243b6881f08d94e8e3a98bf50e9e2fec32885f707ea0fa4666809727454eb63a98bf50ea22fe43e58637161a017c515806114ca4f049df85f707ea0fa49e483f927964eb45a3809527454eb63a98bf50ea22fe431b8b0d0e9e0fcc1f48285275a) (q (ReplayFast.packedGroup 6 0xa1c0428751192602bc53683550ac206c44ef874507de00fc0b380150f361e743b6876f0fb21fd41368d0d0336052c1eb820b04562cb20a5c74f0ea632541f783e907360e545578bc102960c62136c07b046a02443a9874f192a070c13a8b69073209ac13682d1163e1e0c06940fd828e03fc21587510ea6324c0578a6d06aa15840d8809107e60fbc0618213007e041c0b38a4b00c61e743b7822b0f1609d407e82d116d1084e6528d110ea60fcc1f78d210462084a146c14701fe10ac11a8d110ea21d4c64980af14da0d540d880910e9e32543a28baf0dba349c14c8297051a335c3b88487038609d45b4839926a11b763a9861d14bd10ae68887531a26067466b842b175e4a0c254867888573444689819d19ae1d4c1f983ef07c20aec254861d084610e46908231194a084e10a8b2c833b1d4c1f983e101860a4415c8bae81ff34443a983f307c203fc66b819d05721b74689419d8ea21d4c64980af14da0d542b081b10ece00fc0b3879d0ede210c3cd876d0fb217c41f083f501fe06ac5788cd71a2e34441f983ef1a420674115939b1a19067611a87510ea6324c0578a6d0ac206c4048874f192a1d140e1827516d20e64135826d05a2084c58f8a4b165a09bc02f80b3187a2abc21585b3033a17a23b3c0af193503fe6888d17251602bc42282871936030c0a387510ea6324c0578a6d06aa15840d88091007e041c0b38a4b00c601943ce820908521dbc0f2878b0f8e03fc3b384bf100a102a422c753015e2ebc3b88c9a8fdb4e0c1eb477181861d443a98c93015e29b41aa85610362024401f810702ce292c3ce82cb0ede1e2c07e4487994a34443a983f307de08a4686820f1659051e24380af266e1d443a98c930bfa0fd41f9811b00a601440a346dd85222eba243c75314961fb42438059187a131c2f8803107c20fd40d58af1006600fc1f983ef04561b7415c8baf018e335a36ec1c30ea602bc53681b101221d3c64a823504ea2da41cc82d104d604143ec88850f11121e3f68753149617f41f983ef1b721dc461e84c7108a08c40f681f50dba121a422c00b00121d4c4ef803710151dc69a087ec890f1fb43a98a4b0ea2324c0578a6d0ac206c4048874f192a1d14637935f175e19e406582cb19da338c080848709021e34672877108ea211413793bf8b5e17a29afc75307e60f840f682b9058219043394db987e60fbc6dc47ed8ea6292c0578a6d165a1fb45ac80470bfa17ec220800b00121d4c4ef85f107ea0f849af803918de32840d580c915e11fb63a98a4b165a0b540578a6d008e1d4464983550ac206c40488031006a4f1c3a985fd0fd94ef60d88169020a4d2e3ce886d0f154cde01c8031006e326e2fe85fb07e60fbc118844116b130be09887510ea6324c0578a6d06aa15840d880910e9e325469481650d3a1a7c3cd8c7717821db40ab87af189e2aba3f6c5f1097e130c637934b04dd1dce3a78753192a1d44649869d0d3e31dc0aa8bc082930a546a64145911e1fb2057c3f307de0fa41f0933701221d4c4ef8751192602bc0a2801500aa015c0a3cb1d1a4105161fa83ef0bf605b4098874f0ea632543a88c930e8a17dc2f883e1025a05240a38145034e31dc5e086bf155e2bc42d5869d072a326c62787b502ea1dcc64588890b321bfc39540af87ea0fbc2fd816d02621d3c3a98c950ea2324c2f883e1010606ac57880af155e054c61780ad015631dc1378b690d3a0ed632e8dc0815f06b404280910e9e1d4c64a875119261d141f485b30736313c3d7876d0fe602bc5b493bd165a0d4c16783d707760ed43e59323184d4ef63a9806100b630f452582d1277502be3a78753192a16cc0d68091189e1ebc3b687890106021401f83f307d20f8405380af149609bc261810505960b545d78b2d0572088413e53bb8ea6131c0d787890bf60fbc082803f00924c54536485981162162603c639180d4ee60a78014a76b362c6cd84811b6d313e1cd8188963b1d4c58e8635189d2c763a98b1d18791fae1f983ef0fd51ca631b8728a74717a4080937d108920fe3db883ea743020c9c0537d8ee21e323dbc88f0f6d4dee00a803108814d0e0b48a9303114ca63a9874f15e6194457852818fbe218e43b88629a0b08846244c998ea2188436b4c558f8a4b8417a486f87e60fa4142886f01752dae6c68da90a5a370a58fc7530e9e2c7c5b58c9498a3181c35b4bdd9af6370c1f783e117b9313e31d8b2c989306f40eb4b1d8c6e2c72617c7510e9e054c0a886be980f012c6544bf58d8e32025dec7510e9e325c3638c86976f055c35b4b6b8caa2db258fc753163d2d663a98751192629b45968c3d0c7601346544b1f8ca219745b4414d8ea21d3c0a6814b0d7d2c36292840095a71b1c6964aa1870a095a51ec3ef07d24ca418c49c18eea1e42394c047195109be3a88c550ea631444e0875118aa1d4c628872904de0fcc1f78233147a30bc535c6351a4128f61f483f304de0a144378091007e1d4462a875318a217dc1fa805f00c228f405d8a6b03660b6426481050ac20d543c5876f0f3a05a4515c13103251ca6137875118aa1d3c62b875318a217dc1fa83f307de0fa45ac86531b6618d431b8c2f163e08cc01f805f147a061455081950ea6314451e84c90e9e315c5ac865319320e64169826f0e8a024405e8ad3020a021404387891456) (ReplayFast.packedGroup 6 0x14c1fc8c770d3a15642838131026a05b453640d7811a0052029c7530e9e32543a88c9307de0fa406b869b0d3e2f0402981310639014e3a9874f192a1d4464980d70d3e2f040a3806b01fa1db4200826f0f5e16cc0d780af13be17f41fa83f307d2313c67a8097013a053c5258b690232014c9d3828081af1d3c3a98c9504de0e6c07e876d110616cc3a286570e5d01ae1ff875300d6052c06b8bc1026629b41fa83ef026217ec0b6414b815e1d4c3a88c93163a061c66440d780d604c40a381c301fa1db444187d90e9e1d4c64a839b0b6602bc4ef87450bfa17dc1f483e103a608845b4814d033a1a6c395872f0dfe2c7c13780d708fa14540a58647070a09520a5c6ff0e9e1d4c64a85f70be20fa41f08383184e1c140a5419d87de0fa418e414d8e9e1d4c64a839b015e17f41fa83f30232292c04a82d1198209ac65982350339035e05785fd0bee022c23e406b828e070c07e876d0fd21ebc3a78753192a0e6c2d981af015e277c3a88c930bfa0fd41f983e907c2313c0a68bc100d6292c08c80310426088467a814f1016022406b8381058e2bc2109c069163a0554680406b8ea603e404a806b16d1053634f834f061901ae0e993ad00d5051e07e876d0f5e1d3c3a98c950b6606bc0578751192617f41fa83f3023a292c0a38c77076a1a7c5e0814d189e02545b481d3085e30f45ac8155042510be05787530bfa0fcc1fa811d14961d3c64a85b3035e03f43b687af076a1d44649869f17820534627809704de051c1fc8c76829b1d4c0a38c770bfa0fcc1fa80af023a292c40f87af0e9e32542d985fb07de04c40a6817114da0fe41378097098610bc23643b58ea603f43b6814718ee17f41f983f5015e047452588830f5e1d3c64a839b0b661d142fd83ef0e561cbc1da813102e229b40998bc1029a0fe41378097085f2c7c64f81d3008e2cb20a6c75307ea0fbc2fd813102e229b40998bc10bfa0fcc057811d149630f45ac814d03a602545b443b58dfe1d4c2fe83f307ea02bc08e8a4b0e9e32542d981af0bee17c4627809704de0fe461e82130a4a145c2cc8dad0b02322a109c7530bfa0fcc1fa80af023a292c2fd83ef02e2328c0248a6c828f1d4c41a874f192a16cc3a88c930d3a156428387530bf60fd41f78131026a051a0a6c7530bfa0fcc1fa80af023a292c3a78c95073616cc0d785fb07de062464f81310092051e0b88a6c81fb1d3c3a98c95073606bc0578751192617f41fa83f30f3603f45e0814714da15841aa816702ca00fc09a811d18ee292c0238049165a30f40a681c303a62da404a82d107f209bc26187da829b0fcc1f78232828f1d4c07e8bc110d21d44649874f0bf60fd41f783e102da1dcc0aa8d2918ee15640a383490f960ce434786b6828f0fd41f785fb02da1dcc69483e10ea21d4c64987450dce1b0419c87cb090e1a4c97140fd8f361d3c3a98c950ea2324c34f80fd14da051c2ac8c770bf60fd41f7816d0a4a34a20a3c7530ea2324c3cd80fd14da17ec1fa83ef028e04c40b641478ea21d4c649834f0e9e325434f874510d21b9c375879b01fa29b417d8147029a341c3a787510d7e0fd41f785fb02e200fc360884110121d4c64a85b3035e324c3a285f10a2a33fc10983f9187a2c7402d8a4b098e17a4217852b0806150464042138ea609bc1fe809700ba292a0a6c74f0ea632543a88c930d3e0bec69485250d7d051e0578cb881fb0d3c0d7856102660592057c74f0ea632543a88c93012202bc53681b10ac20d5407e8bc1042617dc1fa83e903261d3c3a98c950ea2324c07e8bc10d3e051c4ef83b5002a053469443b58e9e1d4c64a8751192603f45e0869f015602b45b4826f161a0ed2163c173184d0a5e6848d0681fb0fbc1f48725028e03f43a989df052e17f43b385fb058e1104312820525222bc43a88c93015e29b41aa856103621d3c64a874507de0f8434d83390d821a3c36a86e70d6e104443583f918de1dbc13785d90976210c9df42c7852e1d9c0a380af0872018c3b88107058e10ac14b875325222bc407e89df0bfa17dc2f881d504ea029c058928d155e100435687f30c02187c25a84610b2e1e723f9c75325222bc407e814713be17dc2f883f307c2080c30682bf0c7e18f42ca879d82ea322a3c1c1b126851dc61f783e90e4b1c9418e4767828e02bc0348b588e4b1d3c3a98c951a5230bc3928d24852f1d4c1f78767265e03f41f4831b04420a5c3a78c950ee231dc2d58c2e8ee31d3c3a98c9516d20e640988147015e29b40d8809113be053c0ab8015155e2b8c05485b303120fe452587af187a0b4444293ba8ecf0a5c18b82c78ea21d3c1f783e1147a10ac35b868f0672121c3e542978ea60fbc1f48319063a070c0e98b69052e1f2c163842b090e1d449b144878ea21d4c64985fb0be234b42a28bf488571d443a792b2858f1d4c3e580fd0ea2324c3a785fb0be2180c31286230d6e14542a08ad319010a5e3a78753192a0e649488af101fa1d4464980af14da0d540d880910e8a0fa41f081eb175e0efc16383d70fe61db43ec826b046a08dc1c08c26851b21b43ce426d9a6e341c1828d7e84272abc2d98133189e2a4c0b2419b87ea4e820a5c599191503fe1f783e9063503f6109828d07e60f8407e82c101fe051c21586410ea61874339849b1a3211fc6888cd7005617c41fa81ab15e2)))) (q (q (ReplayFast.packedGroup 6 0x32434181030dcb217c423878e88d70fd42fe83f325b100f600580090e9e278c02987510bf617c41f983e10cbe19945da82c103ee00cc01d8bfb007a11aa2bdc5fd0be2105425a446b8a921dd2057c7db07ea17dc1f481930fb61d3c3a88c9700a60fd42fe83f3015e4ea453786e508d615ec620811d2682293c375c72916651b963a78751192e2acc02986e50b2b29ac620457b8e9e1f6c05793a914de002455983f50bfa17ec1f9846b188211042ca8039023602ea235c74f0ea2325c5358052815f1d3c3fa8bc30fb61a6c3a88c9700a61d141fa85fb07de10ac0578c4108d600fc406835502da29ba235c0530e9e1d4464b86351b4e0fd42fe85fb0bee17c41f983ef02e232a4537804d00922ccc52787eb023a2b8c23a8d9b0b2e15fc64740af88561d3c3fa8bc3156606bc3ed869b0ea2325c029874507ea17f42fd85f70be20fbc3728171088229bc05783550ac202442ca8c5715c613042d887eb166618dc6d386eb10d221ac442886d103e210c23585e9088615ec2cb8c8e8b2b10ac3ed87510e9e17dc2f883f908ea31e435b81350d2233fc6858cfd0b2a15f464746e58e9e1d4464b86e506a60d54599806114dd1b9621c803f08561f6c34d874f0ea2325c02987450dca29bc2b088350c6e2ccc02f8a4f05b2132442286e710de315c1fc8c79026a33fc4048cfa90df06bc04b93c690af21743cf8166908b014c26482d90e9e1d4464b8561035e21ac438886d108e1e2c3d0810502d2025c09a8c5707f231e241ac74f0ea2325c3728a6f0ac200fc0d7869b0e8a1bac43888470f42059a372c439007e10ac0d7869b0e9e1d4464b80530e8a01740308a4f16660b6426486371b4e362c4048dbb0dca1a3c43586b710da0fe43c58c57012e0412404c74f0bf617c4360852d0a82321a3fac74f15661f6c34d8751192e014c3a283f50bf60fbc17d834f0fea29bc0b8803f101a2024620480d898a18d42ae880c90131f6c1fa83ef0bf605c43a787510d7e2acc1fc805d00c2315c5278c49012e21bc060819c8feb1d443a787db192e014c09986291a01077e34981de8fe72fec36c87748fb714943a8874f0d6e1a4c34787da8fd32ccc6038c408fb71d3c3a88c970bf617c41f783e10a8a0ce46438ad30f951dbe2d98c4f0ede1cba0cec19d04dd1f66029874f0ca6025455947b588720ff23bacbbd1a591dbe444876d908e1ed2342c68f0c1909ae21c8068815f0fa41f080af070a02bc02983e907c20374348826b058e1dd41c042c78c4a18746a68d470cfe3522135c69101ba1bfc34d805307d20f84586826b07021dbc31086250c3a2f746a6867f1a8d09ae029826f098217dc1f483f5032a1d443a78745163e09ac6668ab1156629ec16385af0e4e0b4c4ff88830eda215c34286370c6a29d45fc8a9a8eeb07042fe85f7261a11f23b7c1c104921832057c5f707d20fd40ca876f0eea02bc94887bd8dba2ab454c817914e11b7636e8ad902ea30823d7c0530e9e2acc5568a990e0a1e763288dc48eeb1d3c34886450e2d02be3b785f70be202bc0e085990d261d443a787748ee333240c38d008edf17dc05787510e9e17c43b787710b32092c34989ad0eeb4afc35b47718ede17dc05787510e9e17c434887170c12190c35b92bf0b2d1dbe3b7874f0d221c623b7c24b0bee0fa41fa81950ee21dba3b9c3f90d6d1dc661085f107ea0f840ba81a715b1092e125837906f6355a3b7c74f15662ab454c8705049735c41ba8d84815f0fcc1f4824b01120a04057452b8eea1ef2057c24b0bee0fa41fa8195015e180422bc089011617f42fb83f507e611f41da811d01b64bba057c08b011202bc2fb83e907ea06542fe847d04de0ed458f826b01b6036454280530a5636fc3328aa6849717dc1f483f5032a17f41f983e10232092c3b7808d076a115422884570a560afc3b885f707d20fd40ca80530e9e1dcc559865314f51dce1fa93810bfa0fcc08c80530e9e1dcc3298a4f176a31d404a80cb19651dce55f817516cd1dc61f983e1057e17f41fa81191ace33346748dbf052a28845428095167d0ed61378b1f07691dbe2fe83f307ea04642fb83e9032a11f41378b0d163e09ac66682c713fd09ae66681871a05092e1fa93810cf60234123824b04d51d9e21c80668e4b014c3a88c2b0c6e2c5a36ec17702e62bba135c5fd0bee2a1c23e826f04d62f743478c9884d717dc1f483f5032a014c3a7865126522acc0b98c2c849719ec04685f10bfa090c36e84b3048e092c2fb83e907ea06540088625040e108c21383250a5210ac21c860d0b2e1a44243826b0e4a372c6be92971b56049c1bc92e88e4b014c33f86651b8a36742c18c688cf70fcc1f48280890f121c542465786f608f2295c753098718743394487975205dc5c3442f86f62e1a1dac3f307d23334140830d858e27fc04e8a10858f025c04c8a7a84d717c42fb85950bfa0fcc1fa81191992366c6548ce71b4e36f407d857d1491084e6a38dbb065635e2057c5fd0bee11f458640538ea617dc1fa83e9015e014c0ca8aae833b2c7c666414f83fe05361f783e1066a188c19c414b873616cc39593b30dcd051e1f483f304f609bc58f867a80a702bc65c8d250ea602bc1f483f300a60a145b482691a1903f604e8ccc80d700c49d3405380d603f43b688350e9e1d4c64a85b30ea2324c2fd83f507de) (q (ReplayFast.packedGroup 6 0x19845a98653188d02a60cd87530e9e2e645748c6d018e290c05480a7188a19745af47f38c0217f42f887e90fd7187425747e98ea60fcc1f086790ce6187c15c47db85ca04623ecc66b08921e8696688528f232dd45d98ba282df4a1c11c405580aa05ba3c6c4cb26d11e0e26985b70bfd1a0e3a686828eeb136c08c4197836e065a3a2c2e505011ca61cd872c8dd70d6c19145cd8bd617bc23e45958aca178c26685fe8a6317a441f819e88af15540b24433835e0e5c04a818888630c1c1859028882b021c22f43238ad205b2057cdb70526351a02bc5fd0bee0fcc1f4828108fa0ed201ec03d01861d3c3a88c9700a60fd42fe85fb0bee0fa402b80af18f2156469086350c6e3104599844100be018401f8415149e29bc0d984c902060d543c6885d0f3e05a4098813503262aca057cd210646015c01e80c3015e1d3c3a88c9713c6014c2fe85fb0bee18d431b8c41166611041fc805900be00fc20a806118ae00545278a6f098206cc1aa856102061e443c687fd10ba21243cf81690262149c27684ef190e323c2d285cc8647015c01e80c30e9e1d4464b805307ea17f42fd85f707d2020c0448195156606bc21986350c6e3104599844100be00fc20a8061149e29bc26483550ac2040c3c6885d0f3e05a409a81330eea31e45e183f903a60ed202bc05700a61d3c3a88c97188218d401e803913c60fbc1f483e1064610c49cf83851a8e191431282a70c1a4db41034431864610cc6bc803d0e9e278c61683791b7a03743228d4706a70a9c12b43239af21d3c1f483e106a5015e01e80390e9e1d4464b89e300a60fd42fb83f307de0fa421c8d210c6e2ccc118862500ae4a8c00a8089032a0a0422b4057801e0fbc1f98231007a00e4201874f07ea17ec2f883e907c20c8c09881a702de2bcc53781ad0862104468a80f7054e0e0402b8d12864702bc3a783f50bf617dc1f783e902e20c8c0c9831d0e5229ba219cd79007a1d3c1f483e101120d4e1c08d6300af0dd4616403d807a015c66d80af0c3233ba07fc0850029015e2ca803d00ae1d3c3a88c9700a60fd42f883f307de0f846908637166608cc02f8a4f03562bcc06380c9176a31d493a84110fe500f61a9874f0bfa0fcc1fa803d0236293c0d980ff0262015c20185fb0be20fbc1f0816f035629bc5798049188210c42088c750192335a218c74f0ea2325c2b08355015e321c2ea8d2902ca1e6444788370a621b8c6904353807a1d3c3a88c9707ea17ec1f7816f14de15841aa80530e9e17f41f983f5007a046c52784c905b203fc0988751192e058c9de83530c6a18dc6208b330f0619fc6554353995200f6219803f00ae100c01e874f0ea2325c029874507e60f8462084c50c6a1574218880f108e217c67386eb149e019c16c82210d06351c32f829906a51bae3a780ff007a278c1fa85fd07e604641ff83fd015202d49dc81d881ff015c057874f13c60fd42fe83f307de0fa407f8a4f0236046421c83fd016a0c740ec40ff80ae03fc21c874f07d217dc1fa80ff0dd6065c55980530ea2325c62086350ee11bae01f805309920b640d9805708061d3c3a88c97012204143c887fd102210cc62086350aba10c2219c43900ad03fe02b87a101fe0c8e0578d070e9e1d4464b85fb0bee0fbc1f482970c420c745e186a518f2149c34b92bc81ff1d3c048843318820fd41f785fb02e229bc07c8751192e014c19180ff0dd510ce3a783f507de17ec0b88a6f0ea2325c21980528f431d3c1fa83ef0bf605c453781c300a617dc1f481970f422acc09a813318f22f0c3ec8095012e2db462b81d307f21fa23ecc74f0ea2325c02983ef07c2327c219804718822ccc1fc8cbd03391e8665b8ca301f63352219c56109920b640d986350092041421987910ffa20423c7c3f52701015e02b859580a61d3c3a88595192d015e02b85fb0bfa1102191c3f50bee0fa451540578e9e1d4464b8053007e348431a863718822ccc20a806100be29bc52781b106aa15842648057278d03fe09880af0e9e0fbc1f48ab3026a04cc63c8bc307f20c8c0e980c080af1d3c0298751192e348431a8c410c6e2ccc02f8a4f00c229bc20a803f07ea17dc1f4809101fe088402b865f0f0604c40cb8ab3012a04cc5b681d317851e0e048805309921d3c3a88c9714de15841aa81b1015e1d140b487a1108e217c34093a515661f6404b8b6d18ae074c1fc8bc30fb631e43528d0681ff0244029874f0ea2325c6908635188218dc599805f149e018453780af0eea1e0c3c780ff0fb74e940b0478f81221d3c1fa85f707d20fe462b8097032a2aca3c1c0af0e9e0fbc1f48d07064633dc5e1830719f11dd6057874f07ea17dc1f783e90262065c1918729956604cc5e1457b826a16b43c1441580a61d3c16b82d91666017c52740578bfa17c41f983e100ad00f63a78751192e014c01e859480af12d4160805686a70b045da40578e9e31d40298bb50cca1ca201ec5fd0bf600f420a8441007a15ec32f80530e9e11ac52784c905b206cc3a88c970e8a00fc02c8057166629bc31b83530ac21a0c42b885a8e531d3c63a8753176a19e40658cec807b1d3c63a803d08d6293c1fa85fb0be20fbc1f0816f035629bc57980c91942011c9a08b32807b00f402984bd0e9e11ac52782d903661d4464b874507ea17c41f0803f00b206ac5998af30c6e) (ReplayFast.packedGroup 6 0x17dc2f8859b0bfa11f44fd89e2903f0dec434430d9b7a18446e740e58bfa17c43f984b281b30364072808b10d5066e6d2837b0bee17c42cd874f03361cec6d186231a860a4c0efcb7f0e022e120cdc053090e199460840e581b2067440486030c021d4c3a783f50bfa17dc1f983e907c21fa415f8ced19ca021c08c8cb3032a0394674826503be0c3438a8455076a066c5ab430d87d20f84679838706f62cd45a886671695077e3a9830d167a199c3318b5e81cb0fa4043819d07e60a0206cc19d101201b430186010ea61d3c2fe85f70886077c422808308fa27f406c80dd0e2e1c541b6857701ca09bc95a881b107a1f5411e823f028e199c3318c44828f333c1328dbe81cb17dc1f483f5032a0674404806d07e60f8440f80e5050e0aec5d88625090233142348d8c81cb1d4c40f8443033a202403680e5028e20fc5d88b3d0cc2333404e8a82907f1d4c333866325562a9432e80fc828f17f42fb847d033a18141fa83f300ae2c7c0a3811d1a9208840ea40e58ea608f43ea883d1036113407286610cce2cea40fcccf08d236fa072c053163e32bc59f40d993fa17dc1f483f5010606542fe844308fa067440485f107c20e1c2cd89ff140a1fac40f87f501b20394441481f8e9e17f422185f708fa09bc40f883e940b09bc3a98c4b1802310c330824c93ff110c2fb85f10b360fa41fa81950ea621a41bd85831812306c54b8c21169a198404e8cce93fb020c30087530e9e067440486030c3e19e414380d901ca220c06e87170e2a33046a4836d0aee11a496d929e9107110c2fb83e907ea065402b85fd08fa1d3c2f883e1070e166c44189e313f627f43808707180927f63a9874f18962a7c6268185147527ee5a4870716a9278e22185f70be2166c2fe847d19a6371494a8265169205e455e4883888617dc2f8859b07d20fd40ca85fd08fa1d4c3a7886911060dec2c1888598362a5c60f81851461220e22185f70be2166c3a788718b0621be5a6870316c921a666984691b892116300874f033a180c1f483e10f26067440484430fe621120efc19d0c0618043a783e907c21e4c33d808303be110c0ce8809108b17dc2f883e907c20e1c2cd8cf3108a0dec2c18c088cf7067433d485ba5b608f241bc01d0145204622185f70be2166c95a84490fd61fd63fa880d8cce199402947f58ea6121c3308b8102ee2a0a3f5c5831b9509361bd8dca83bf067422183f307d21fcc0418280833b17f42f88089011a06743f584b2833b02240468085101a037430186010e9e1c5c12388110ea609342fb83e907ea06541f985fd023219e40ce8cc71b3e350c6ce86251b36361c33f8489154a2d7c04a8a42833b180c300874f101a1c5c12687530cf20224046808501ba091c40885fd0bee11f41fa938107e604643fa883703be3334667819d167a12143318a4283bf02141f983f50bfa022408c93810c0618043a7880d0e2e093404685f70ea6091c23e80dd10221fd441b86790be21c542cb86050bf6077c0ea84691a921894110844107f920de50b8a3901a228120efc3ef07d2077c18d88371b7e34cc6bd8dc1090a0c1c51147f58c0618043a7880d0e2e09343a986790112023404280dd048e20442fe85f708fa0fd49c08869199a333c3fa848510b62cf2434c6030c021d3c4068717049a1d4c33c8089011a021406e8247102217f42fb847d0be21c542cb83f527020fa40ca860501f621a40ea886f090a20d40638b91012e2a02437cd4d044232b2434c7530cf20fbc1f481df063620dc6df8dc1090a2dbc42dc0c7106920de23492b90feb12143fa48118bfa17dc23e85f11966339466e8ce90c3e189423484b319da338c24087f4901b0fd40449381010a0fcc2fe8119011a1d4c2fb85f10b36204430e84af0cf2090c23e880d10b621ac2fb83e907ea065441b88690b06283c51d809d13f9216e044808d010a20443a985fd0be218742578679048620342fb847d0b360fd49c0885b10d7366c3078d9c90b717dc1f483f5032a20dc434858310b62d74551809d188521a66cb8dc5090611a46218a9d02ea2b7a42dc483019236342348ae0906f33343078cc8901b17f42fb847d0be2166c3a9874f196633946798ce90b0611a44064811811a17dc2f8859b07ea02249c083e9010a06541f985fd02320f8425988111b4a33946cf8837049a0b043de862310af1cec6d148378ea620dc42b8d430532287c50c86611441215e31286231b0e368c244873b148920de3a988370192032c56586611599204604685f70be2166c1fa8089270202141f985fd02320f844088845090a120c6e58d8f0b06189416088571412034450e48578192032c564484587e60f846768cf30902160c67186250c420b04678873b00a619945d44811811a17c404485fd096617dc2cd83f527020fa4042819507e604643a78811199e33b46e5858318ce2a8c6348a4115ce1c0c04a80c718122d741208b96902302342fb85f10b360fd4044938107d202140ca83f30bfa04644088cf3107e090c1238835106e28bc0b989fa907f334c2fe85f708fa371423487f4906f20d40638a8102ea2e5a41ac75315d62ba43318ac49023160c408481f8e02311a408c7530e9e318c6338c690cc61c0c5cb824d181120264048d66901f04a4273480d989a312c3298b549013183c6b147f584de1d4c3a78c450337))) (q (ReplayFast.packedGroup 6 0x1f5441e881b0b064ad460d8be5183d06166de80fd8c1e371202bc5f70be2166c1f483e1070e0a1c02b8d711ab6160c07e8d69101a06740c28c08833b35a43a885fd0be212b431084131ada1cec61c8c8d0c5e358a0c2c80d25561c0c63440fd8ea60fcc1f783e907c2187c30d861d0cf2358c69d8d6d1ab211fc01788271aba18442158d6a80af0fa41f0838700ae03f42fb85f10b3636946cf837b052620346a1885b033503f602b85f70be2166c1f483e1070e1d4c2fe818501fa0dec0ce8293101a066c25682c7049b160c60d419d8ea61d3c6df87eb169a306c3298c1e83371d3c6048c110e02303a0c2c08100ae0a1c2fb85f10b360fa41f0838704b203f41bd823d0faa20f440d819b10224d240c2419b8102051c3a9874f088a308460d8c1f0cce19446df40fd80ae0a1c0548cf31b960a4c6a9803710b6036e94880f680af0a1c3a9867908fe187430d861f07d20f841c387510e9e015c6d28d9b1a86368c6c38d9d06f600bc9478d990856368439186e31851015e2fb83e907c20e1c30d861d0fe60a1c3a9867908fe015c06d80fd08ce187c2f8859b0ea21d3c0408449102a21dc3ff819b033a03642c18c1b183a307c32986291b65067630f861b0c3a0a1c3a9867908fe1fcc02b80db01fa02042338449102a21dc3ff837b033736f46e88d971aa61844017840f1b9e14b42158db0830b1d3c1378c050e02300207ec0a90bfa17ec1fe92b70179036e14387530cf211fc12c80fd08ce092c06d40fd84b20a1c3a9867908fe187430f824b01fa21ac040823d0faa20f440d81478b06113207ecd971aa601f4017823d194e1f3a072c87708521ffc2054057850e1d4c33c80570fe5036e06c88451b49036604092ce80af17dc1f483f5032a17c42cd83e1070e1d4c3a785fd07e60a0423e805701b208dc06d80fd0e0203946128c050caa367207ec753152e306c600865501f903963a788690e02301206dccd304ca371206cc5fd0bee11f42f8859b0e9e03645a68b4f169221a43808da481b317f42fb847d07d20fd40ca85f10b36036440f837b1b4903665aa817714f1015e2fe85f708fa0fa41fa81950be2166c1f0838700ae09bc3d780e10db902a630186010ea61d3c1fa85fd0bee17c41f983e907c2067440480d9018619ec15f80db0e2e1c549c280a9010e116c22a8119032a0a041da81850cf636fc3078db68153036c06e86030c021d3c38b836d07e6036406183e1033a19ec15f80a9101201b43a9875101ca367c6a182950c4a08fc6cd8d870f9e00b4244887717322e6c3ff86350815039e01e8ba90e0a2e1a06dc3f301b2030c1f0819d0cf60afc40487530e9e0fd42fe85f70be20fa41c3883f0336021c08c819501b612d4228845b0c4a0ed443880e7052a21bc0ce824a81b717dc1f483f5010e065406183f30bfa04641f0838727020afc3a9874f13c611540a382950fea121c4428a1915022df406d809519a5051e2fb83e907ea0654126814714ee2aec0ba8b4c93c717dc1f483f5032a030c1f985fd02320f841c39381057e1d4c3a783b510e2061614a888513c62e645ce8a19030a2a024f1c661143e032456548859676198459b48718bee0fa41fa8195049a333c0a38b4914ee025c506419b907e0fa40ce83e1070e0fcc06c80c30cf60afc054880901ca367c6d2808f1b3a0a540cd837b167a02b45bd483f81b2030c0ce83f307d221c441f80e490e30fa40ce83f3107e21c2441c74f1b9609340ef47f5890e1d4c3fa8661174d21c61f4819d07c20e1c1f980d9018619ec15f80a91012367c04780ab033520fe04382808cf70364061819d1012180c30087530e9e0fd42fe85f707e60fa41f0861f0fe61fa4338808708a2116c08c81950e2a0a041c383b501ce19ec148883f10df2e0453f8b85030a284a41fc0d9033a030c3f9874f0c021fa422d86030e2a092a33dccc104ca3522073c3f501864e04073829116722ae40bc8b3481cf1d3c33d8d5281b708dc3818b9c81530fcc06c80c307c2067422187f3057e036c404806d0c0618043a7808f01ce037438b871506da15dc41f844d103620f43ea823d047e0a546df864f015120fe24284831a9a18946c740e787e6030c1f082bf088617dc2f883e9070e166c073883f16fa302414a87ea907f110c2fb85f10b360fd40619381090a1fac56a80d116fd039e22185f70be2166c1fa80c32702093414a8485106a05e45cb40d981b2036c41f808b10b6350c06e80e690b717f42f8861f0c4a12b2073c83f0116020c2fe85f7033a0fa406c80db07ea0654073847f0be20f841c3859b1b4a1ef44228d9f095a1cec3108da2908b187c30d861d1b36350c6d18d870c2200bc6d0928f0856366241fc0d901b6067440486030c021d3c1fa85fd0bee0fcc1f483e119ca021c228845b023232cc0ca8715050233a46798387076a099433dc37b10de1c045a740db833a17f42fb85f10886039404180db01ce03a433d84ad082611f41fe467b833a202403686030c021d3c30f867b107e037438b8715198235241b6857708d2099442d483f888617dc1f483f5032a015c2fe847d0ea61d3c2f883e1070e166c41f884510e221a45168a951806061460248698b0621a2438c7530e9e2212422c83f0bfa110c2fb847d0e9e08dc40f8b930e06278a41fc4430bee17c42cd874f107e21c4434483f8886) (q (ReplayFast.packedGroup 6 0x17c41f483e1070a16643b2430d829a186c05486050c021d4c3a885f70be20fa41f083850b32095c143830d064a1b64294818509da351c6a68d3f1a8a16041bc927d1836307461088290c6a198443b87ff081113b601784ed1afa35e46bb81290c6513b601780a90c02049c276880b100a11fc24084651b3218ce2c08632900b00bc2078801100a219441e884d0f8e19ac31681e490171d4c3a88dab06f2160493e8c1b183a20a431b92d089db1d4c6db8da706f21604610927d183620a4330887716ed0c3605486010c0a0fa41f0838504ae0a1c2f885f70b321d4c3a8830d09da351c69f8d450ecb16041bc8c1b0c523072276c6030ea21d3c01781e90f8e20f441789ff1af235dc094858109ce13f430886b71afd0c3605486010c0a0fa41f0838504ae0a1c30187510e9e354c6c2802f024e0c340f443b58ea61d441da426f8c1e34920a6c75104de0532163c0070eca1f1a137c61b1a4e0f841f483850ea61d3c69784ed1af22844506826f184a283c38084f1183509be05486050ea61d3c0ce8703191213c4405826f058d28466bc8053141b19fc6bd44ed8c061d443a783ef07d234841bc8a0d141e13c409684ed19ea1adc18e8d2906122eec3808bb8941f02a43028751101609bc58787eb0c7218dc5ff4a0d9a42014c504c67f1a4927f64fe862685e300bc178430d8f8221dc3ef82f505f61ae4186466d8e762194426866c940b37446a88d81005e27fe0938379151127f61f0884b007a02a4302860107d20abc55048719a2e21c4696484b9096339a319c4e9105221dc3ff87c1081e1034406863303c91c1e3a98707172927ee06e8d1093c71d440298c850c6a30da442cbdf0d8a3172441c7530ea231fc3628be690e314b468d47d78ea61f5a437c0811761212e3078ce8807b1e9401e479180721e42422c6110856353a3d2c6030c021e9241fc83f1a2118be3e8862e807b00f468947eb8fa21d4c3a882c70e062c3c611863b17f90b1e3a987510e9e0b1a3ebcb270fae30d23e8c75100a62c743f58639187d18c638692f509d1036e3a9875101b510be31b8639171d0ed65d58afd0c762e3207ec3e107de0cdc6768cdd19e2338439d8bd680af1d440298c850c6e2ca201ec7d107d20f841c3803d00ae18943118d2f1a4e0dec07e873b0e4a07cc1da40fd8c4634b206dcba315f618dc5d040598ea61d4461186c5179a07cc3188b1280af1f4401e805701fa0fcc1f082bb07d20e1c05486050ea61d443a785f70be20fbc12580db170a2e0c5c08b870e0218dc31a8b7f15ea2de42cc823100b20054278814d829a1b6206dc7d1007a183c9cc40af901a1d4c60586631821015e1f983e10fa20aec1f4838700ae189c0578cf3109633b2057c0a9093a00e406d403d8fa202bc311803d1b790ed63a88c2b0bf617c43e586c70a92306201ecdbb1b6e1cec0298b47007902be1f483e1070e1f443a9875107e60aec21786211b7a36dc0578d471b160dec94f8845005e2e1c5c087cf064a198443b86d90ffe0ed2217c3f307c21f4415d83e9070e36f46db80af1b761cec217486b800e1ffc43b8758849b0f841f783370ea61d3c5c38b8517022dc43808b7f089e2dec328824c90d31d4c3a88b7d170e2e0c5c08b710d8a19846e4484b86f6337467892930e762e1a3e8c0570fa2337c25183e907c20e1c30d8d6d07e60fbc30f8d3b1ac6355419b824b0656212a3e8c0570fa2335a42bc87726dd20463a98751102229f45e9863717a921166de8d8b005e0dec944929e8fa3128c30f83e10c360fbc19b83e907061d4c33c82870c3a180c3a8874f0496205c42588451a7e4a7c09387d110ca1f8417b861105f61ae46a7484b8c3e02a43a9875107e60fbc5e68bcf0c6e18d45808bc504620164948805f01dd211630d883f9a5a0cac68a48179a8e362c1098d79005e205a40fc62b163520463a9875116122c2c31a8b0290132f9c582863717d11fd65918b250c6a2c623f5c751163a2cc23d7c73b0cd91e46054875b8c0a005236ec7510db91c1e630866318b51b763c886dd0d8a1b0c5b946dd8ea21e443e586c7174919ee43b884a8c5f0fbc1f0833704261f2a243cbcd179e18dc58042f185e207a222acdcd085636ba228cc7b0e0631f21dac529081d0b1e6488b2b0c7630ea137c0a90c0a17f42fd937a849b35246e1832b1af5077e3a787cb17961c045e8419d8e0e1c1401e40e7805e102a02bc05701ce20220cdc19b18d21c0c63340e78bee17c42cd83e907c20e1c3a7819d049a36941bd8d9b04de077c073426f9b3e0fcc1f082bb03de188c42b8724849b09bc0ce85f70be2166c1f483e1070e1d4c1f982c70c4a188415d80e711061cec6e18dbb0cfe0dec12642c784de06742fb85f10b360fa41f083870bfa12b41bd819b058e183c9da42c79b7e12046c6426f9b8a06746e5808107d20f841c3875307e609bc11f87d5107a206c16386251b7a0aec33f8b80858f1d4c3a785fd0be212b49cb8c0f18161944224426f833a372c2fb85f10b361d4c1fa83f307c209bc3128dbd057619fc5d38179034e2b2a137cdcb0bfa17c4256939704de19fc6de426f81021d4c3a7866b0fb231b4425865d0eb5067630f861b0c3a06746d28d431b46361c1bd807d005e08fc3e788770f8207a41958d74833b17dc2f8859b030a02041f483e1070e1d4c3a7837b047e) (ReplayFast.packedGroup 6 0xf406183f30152181431283e10c3a0b04300825307de180c9d582570c42104c20d830d066e4e7c6a88d491a8e278c33f8882861b1d443a78dc91a9a36dc6e38dbf0dc6320c39180dd1b9509b601e80c300ae18941f083f30c3a0b0431085fb0be209b42a2830c8ca71cec06e8dbc861b1d4c3a88b2118b6317438386371b6d09b601e80c30c4a0f841f9861d058218841f78413083613b46a38db71b760a64067c3370db9015e067862310e217c42fb86010bfa00f406180cf0c3e12d405485fb0c4615041f983e100ae0afc0a6805308ca180c3a7826d0e2e1662136c05725ad0536311861f0ea61d4462d8c6118ba1c1c6e48db70d8a18dc5ef81f31641015e2fd85f1019e188c2a0803d0186180c300874f07ea17dc0a687170e2a165c9c0887100ad066e1f783e906321d4c3a8874f18d631b45df869f04d9015e05486010be217f401e80c30c3e12d423086230c0a066c0fc81ef0482194c0ef880900ae11d40ea830d091219844418d94861b1d446e48dbf199e34d4362826916c5077e6c584891b6d066e01e80c301521814300825301b64a343fa8ae5018e28fa0a6c0cf0c460c340a687570be217f401e80c30c3e12d4054874f0bee1664984805303be066a186c0cf01521804302875704ae07e42fd85f10c46150430f85f70b3217c42fe803d018612d4054875126120c340298dd1110a3182329c75118c231745ef86530d8a370a40fc0db0feb032c0688a068eaf17ec2f880cf0c4615042fe803d0186187c25a80a90ea617dc2cc930900a61fd43ab82411096207c42d814d16d6077c426481f903e194c6e247578bf617c42a0874f0eae2e7c5ce8b970e0205323fac5f10bee16642fd85410ea61d441438757029a077c6328c6318d21b0c3318dc88eaf1c1c40f8dca819f180c300874f07d20f843ab879307d20f843ab8383007a033c30d814901860fcc16085f10bfa12d405486010bee092c2cc8b7d08ca014a3abc03d01860f841f980cf0c360b0405486050c0618043a8874f04ae0db43ab85290db20c943fa8715273e351469f812b105e0be23abc0a90c0200f406183e107e6033c30d82c10c0a095c301874f0fea1c542bb939f1a823514217802d0ead1fd60548601007a030c1f083f3019e186c3cec2c10c0a1e7412b43b58ea20ed23f4c7530ea21fd2067c62707c20fbc19b85fb0be2150401e80c30c0618043a783f3019e0ae43f987e925ae1c5c506814d104e27f414886dd049a0ddc6c049fd93fa35b2506c6030c021d3c06792d70e2e0f841f783370bf617c42a08a0c90131d4c3a88808941b1d442fb85f10496166460c8c1517920c343628dd093ff2c4431b8c0c829b365c0a68dd0904f27fc6a8479d87d20e12329c7530e9e316c62f865316b5033e41383e107de0cdc2fd85f10a8200f406183f5107e06ac43887cb007a030c05486050c021d4c3a78b7317ce2fac567867117be03240678a27141a09549c78bc9251a1c0c3ce8bd8941b2dcc3a78beb0ea62f9c1b682411686194c6bd8d491b5204ac544482787c202a430286010ea60fa4143867904ae11fc413838490b7362c6dd852d1b4d209e01e86030c021d3c38a8577273e35044138d50885f35042448d4c81b7030c3a9875107ea17f41f98b9517422e945d18ac70cc203246db8a1b01b618d408d805f1715014e42d80531b1d0ed61da842f15fe18d457b481f8bee17c42cc881e8293052414882991ad105260a48d3c93ff35042968d4493fb35742968d5893f7358c1488d46904f3514016882690e74a6c3e7485b890a12246c342858e062cba0a6c52d1b6103f656e8b8f018e28da029c4831b3d00f666b80fd006e00f415380530c0618043a7871501520fd42f883e1029a164c42d81a701ed053607e862307de0f8419c80fd007a0a9c302803703fe189430186010e9e014c38a80a904a617c42fb85970bf60fd42fe83f3029a088413a8441023a03c422783fc829b17c41fa83f307de0f8411981a70152181401e860101fa0a9c129803707e60fa407681070509014e0a680fd0c46187c029414d81fa00f405486050c020fa41f082a71541014e6798ced19ce33c439d89fb00a503f630186010e9e053431080fd0e2e1c5406e8d3f1a8e049c3c88845105f15dc4178d448f2334fc1b6883f05f1061631083e107de0cdc20b883f1022348207ec0fd029a02a43028791030a21ca3c8c14d01fa18840548605259233c20c2c185029a03f439d80530f22339c4fdc67f19d121ce9648cf283bf16049db418581fa053430e80a90c0a4b2467640fd829a188430e803d0152181430083f50bf60fbc1f483e1001603f40c2929103be127423080ef10e604b4278838502da108412a80b5275e2fe413548738bee17c42cc41df8bee17c42cd40fd81fa33ca0c2c62107c20fbc19b83e9070a20fc0c2819d83be06743a787cb03be1c0c5f7414d93f60532417c6030ea21d3c3f2883d105e139c27e86b71a9e18546a447d790162002276c75109da1f5a426c67f18c5212e3a9874f252e36fc6338c630ca62d7240fc74f18be31843808c58861b1d3c186819d18321c0460b480b90ca2132402d2dd08991ffe2bf88268ecb061c54646338e761c32314c07110e513b6314862d103d114603f8146861b1d3c2288c12829b00f442589fd029a0c346c58d891b2e35cc3a987510bee))))) (q (q (q (ReplayFast.packedGroup 6 0x144160825704a617c42fe84b500b2180c3a8874f07ea0fbc11581df04ea074c08c86b9273e030c1f083f305821d4c6a68d471a92353c41a867f16de031c52140518c36066c0ef81d70ea619e414383f300b20fbc115823107c20cdc02b803d0152181430186010ea21d3c1fa85fb0be20fa40c98015107e152402a805109f60374230833d04da095413a81d326921ae40ac814e81bb00f42fb85f1042603742cd41938c36066c0ef81d70ea619e414383e107de0cdc1f980590456015c01e80c30152181430186010ea21d3c2fd85f107d204b441f8549033a1184232833d09de0e1435b825504ea4a340a7c14f050a36520a7c7510f3a1f2c1f483f50bee064c0a786c30ee22a320cec5f10c3617ec02b8549107e04b40cd81df03ae1d4c33c83e107de0cdc1f98059045600f405486050c0217dc10980dd273e166c12a819d03f63742109cd410906350a0fdc7cb00b200f406186030c021d443a783f50bfa17dc2f883f3048209d40e9871702321ae42cd814f033a36f20efc03d01861e3a0ebc3e107de0cdc2fd85f1107e15240678bde833700f406180a90c0a18042fe85f107d20f842578671067a2a820c2c0350029053e1f483f50bee064c3a8814f0f3a1b8c36182970eca33420a7c6c50d922bb40648a46819f34b43a880cf18e61f2a067c6c30d922f8202cc03d018617f42f883f307d20f840cd80cf0c3e189425a82bf0f4a0e0c02c814f08d60ed40ef414f87e6066c1f0803d0186033c30f82bf0c0a002c0a74059819e187c0cd803d030a0fa41f0819b0f4a0e0c06786250be217f401e80c30c3e12d4311875107ea4e0412580af0e4a372402c89ff01a22b5c31b8ab4830b358c14a8db6819f066c01e80c307e60fbc1f082b903ae1e940fd861d0c4206140a480ce83f70fa41f08383007a07ec0a485f10bfa030c25a83f30572077e12581df16f907ee1f983e1007a030c15c875307de186c33c824d1a8e27ec6c58213066e11fc17885290db903363e088770f9e03346cb84891b9503360fd83e907c20e1c1fa80c327020dec06641fb9ab212246b440cd82920fcc1f080c305721d4c5c08b8715821984066823f1ad1075e1f983e1033600f406182b907de0fa40eb824d02920ed40fd84130c4235b46a883371b0203741c1841b1ba107ee1f983e1033600f406182b903ae07ec126c3f307c200f406182b90ea6186c33c87f31ada35446c092d7067a0a446e88377049907ee0a4830c83af1b041f083ef066e066c30186010ea61d443a783e9107e0e0438b824b090d066e0cd8d2083571d74003419b8356188c69681ab0c5e07ec0fc86250be217f401e80c30c3e12d402b80a90c0a18040cd87d10e0e204402986c908ca13b42788014833706ac31781fb0c4a17c42fe803d0186187c25a80570152181430083f50bf60fcc1f783e9088211ac215812d02da0c7403181d70232066c029869f88ea11820cdc19b1412349a317c1ab0c4a18142fe85fb0c5e1104019814e8c5f0fd401e80c30c0202a40d586250be217f430f84b50e0e014c9c084610c0a1d4c12983b5251a032c0688a0b140618e4500446b8c4a02a430285fd0bf6110422ac033002906ae0d58d47108a015a142c83f140906ae01e80c307c20fcc34f82c10c3606ac02b84e108a906ae06e803d01860f841f9869f0582187430d8287035636f46bc8379102d06ae01e80c307c20fcc34f82c10c360fbc19b860101ba187433880a90c0a1d443a783f507d206ac317870710221b141958d851ae6120c6ba8461070a4e0412a87eb251a1d5c31c8285162906ae01e80c307c20fcc34f82c10c360fbc19b861d0ce202a4302875107ea17ec2f88791002a152441f81ab08d620243e586c317c21e7656880c914511e462fd803d01860f841f9869f058218742fe84410c360fbc19b80570152181430087530ea21d3c1fa85f107d2002c0968549107e05b41c288090f96018c12a86c3251a2fcc5fb8d250ca22f6a3abcadd019228da383c7530fd21c1c31d863718611c1e3a9875118d618e4619430d8be217f401e80c3096a1c1c1868d208e0f00f469384891a2d115697684548d3f02a430086050ca7095c9cf8d10867b015c30186010e9e164c38a426d80ae180c1f483e109f6164c1c240db90a221ea02bc03d01860fcc1f080570c3a189431082c101b614a41368149067a1b74548433d80ae188431283ef07c20cf220dc37710d10c363a9875115f22e6c31b8b9884db02a4300803d0186015c31283e107e61874160860504ae1884301874f061a1c549cf8d451a7e04ac136430d80ae0f8431280a90c0200f406183f30c3a1e72136c82f0f21033e0678dba81b700f406180570c4217ec2f8826d0f1e151401e86250c3a052406183e107e60b0406d803d018618941f083f30c3a0b040a48ba50ea22e8c3a98ba10c42104c5c586351a8e36dc3298dba84db00f406180570c4a0f841f9861d0582188405486050c020fd42fe85fb0be20fbc129826d061a08ac13a81190f1e151423f881e861b0c3402b86210be217ec2a2430d84da00f406180570c4a0f841f9861d05821d4c186880d174219845d2430d80ae18941f0861d0c420fbc6e48d4d1b6e0cdc6be832b101109b60548601007a030c02b862507c20fcc30e82c10c0a094c31086030bf617c413693ab08361514383830c8837) (ReplayFast.packedGroup 6 0x284628a83fe941f14e42ff45898b12163c2ff4a0d80261832505c37522ad282628a8400940f1a6427d4a0589aa13b2500c4cf09d927fe22689fda626139a4fdc63d26e51fae2bf87ea80a7014c3ea49e3905a1392442c0811109223e30b8876910b11243ec881d0c9e220e3b5823a90f710e41ff471b886a108a38cc71b0c0e1c6243bc60f20f921c6364866890db0a5411d486989960ff2432c0291c391026240840890bb0cac13643d78e9e0f5a42dd3551125215e148802b03d12146017840c909b049475a484b87fe0ff42b185bd0bfd212618382f4908f10a427e83fe90871b3431d81e68fd300bc3f48842908b007463848438afe1dc495a882908ce4a6c9c44841a5d61dc241fc577089520f6148823a83af1a8c966857f0252075a41dc20903a91fc630787f090731f5411d4835805a120c96284488fe31fc4875482f98e21f9417a48118032194a3f8c7f11022206c31e88278c3e1e02408c7f11022187c41288270a5a1f6a413c6152455209631e861f037e4dca410c6910c7a1c7a40fc311043e3122408c7b11022206e30a91fc9023187c40887da902f0bd409b80dc902304ac3d887fd0c3e02042948425271a32fc23f88110892206440e92e10ed61eea408c61f0d82204419286c70d92081410f841b0c9a324a408c47f0eed203626b811a901315d40ae4313862607623fec61f05461fee10e82028ff311ec20040a381f6028a3f8c7f10c1e185c89e47f18c1e1fc23fbc52d20ed1fd626782eb0d191fc631e861f037e185c3f847f3864a081a3f8c6150c1a1a4489f47ef8a5a43123f5c44d0fd34c4c3b847e78afe1dc498992b48fc70ad410147dd875a121a3edc0810afe1dc41ba882b272a4a64192823f050e081a3e8c02501f6005c0d586dd01451f2e0128e288eef04ac04087768f830dd4178478d8f1a42423ddc3750f511ec631e861d0f011eb630891828f1b183c3c647ab873e0a023c6d15722ee45e43b7910701021e342bf83750ee220ac94c8141047a196c22547a9847a0bdc3d2c2590f3b0bec0ec4797805a120c981840c8f2b11243c8c42908ce0ff23c7c8570c5d1e3631e852d22be18743c087858c2a45ea3c0c1bd26e51dfe21c803500c91dee23484488eef15fc1ba844d05f21dd639c881c8ee315fc93e476f8c2e184c8bb476980ba046a3b2c5b70b311d860d7935282971d240a5475d835e1dba3acc3930f6115ee2ad857a8eaf294c52b4755835e4be222bc1b108ad1ca63a487288ea70d649ab46e98e961ba20c4c1af03111cfe3a3873e8e831d1c3a0473d8e8e1cf2373c74b0dcd04160d98104820306cc0804169836205a20b2c1b102c9059e0d881668e571d24395472f8e921cba393c7490e4d1cb63a4872c8d031d3434047518ffa1f723a7c8470f75194e3f786528e731fbc3f347378fde1eb239ac7ef0f011c9641e87aa8e0f20f43cb46fd907a1dfa37dc85d10491be642e88208def21b441c46f5911e20ea375c8510f511b8e42887948dbb21943bd468b90ee1dda2f4c8490bd11a2642185e88d0f21042f443d78ff20f5a338c7f707ad001e3aa80068ca71da4003462f8eb2001a081c1b30205067e0d6819e8bfb177c3c645fb8ea24cfa2fbc1bb0fb517c60dd8774864706e419144f18e9e4c9208ec1bb0239045e0dd8116822b06ec08a411b8376046a08cc1bb023106460db8190831f06dc0c74195836e06520d3c1b5034d09460e08250849f070412744ed8ea61a2a25bc7530d1112c63a9868682e306e40b8416d837205b20ffc1bf03fd080e0df8202890f1d3c39c446b8ea21bf2102c1bf0409081e0df8206840306fc100442f8ea21bea215c7510df1106e3a886f687eb1d4437a41d5837a07520ecc1bd03b106a60da81a884ab070412a42578382095a129c1c104a50ed63a78736870f1d3c39a435383721baa19ec3ab26910c36046930885e30be4126823c85870f5c2f493590ff5064e0c9912e85830b048fc861322410b0630b860f223d0af63f883d6852f41fc30990e8850b0f5c3fe87fa84db0be411f824da63a1f8a125c61d0952090601c84268427020c08380bc83f70dd40a141df86ea08f20ebd2b509ce06762338c528337041c07741938c26183c898414f896e17bc258414d857a0f74161406b838201aa0a4c6930c19037609584e4819f0224153803701ed03360e0808906a502be34c860c815300b496340598e1a4c3c40d40578ec2001a02ac58109cd014e41e878480a3160493e403d87e60fbc1f483e1007a030c028861d0c4a18841608337107e014c3d281490702092c5b8405380a218941f980a90c0a0f8401e80c30c3a0b04300865280a30fa41f080530f4a0e0c2f885fd007a030c028861f096a01640f981ef0c46092c43480af1a4d014e028805903de02a4302860104ae00f4028861f00b207d405486050c0618043a783e907c20e1438a833d00a600542f885fd007a030c028861f096a01640f981ef0c46015c27880cf0299014602c8209007a030c2fe85f107e60fa41f0805105721e941c18055096a052406e842f005603340f240dd8e9e2df45cf8b9d0e0634ba02ac0510f4a0fa41f083830c36093412583e107de0cdc3a885fb0be220fc2a487cb17921b0c5e74051807a030c05486050c020fcc1f080510582095c02a939f085d015605486010c0a00f406183e107e6)) (q (ReplayFast.packedGroup 6 0x2472550c96b0cc2259254fc0810891028e03780a28fa301bc3e84a9d80e60bc254dc2210066080a54cc07304752a5e039837705e12a560148a76952706440ca83a702b92a462da859a951b022c00a4a8987560a02543c2e109d92a1601d820695070f3c0d44a7f80c20d940b84a7b886e0ffa53bc86b0815196e093865a94eb0d6c19b4a4381ee03bc517c2df023922160138e6690e3009c71147f3850e1fca433c48108912176149848111091fbe1e583388cb70dd442e41d783ae183c30a888f21da196c34886c114fe1b3e292812e8cb70c5c09741e39a42347c1fb41d7807a2a04307888f037a020411a86c1002a075c7e18a4301063c84132846923de28bc1ba8127089208f417884810fa60c94195921d25c245bc31282f7103e081c10282fb05ba29ec0ec41d7911e06f400a803d1502183c30a86c103c6196c0eb821f04420874367857f23fa1fbc7d1826501063c0a3f7c081062e3e8c8178e5f010600647818469030e4ad43f3c0a50e6a2072367d1fd03b208d453d80831f45075e04081d504b2075c3ea886704760a1c10181ff0c4a0c943f787eb0cce1b3a32dc7bb111d078e307888f01021eec53b820922ae0a4c53a823b0c9e196c0eb87e70f8e214c43881e294ef02040ea825922ae0a4c53b4a81890a0a544424a7b8d22074c14087330d7a1ae428d842e94f304ac53c4a4fa7624d9a507cff3003238a23cbccb10479042e0c380a501b31b740d5403d81b2042c44786c10f2e183c6da803d0c021a640408443046a293c30a926b0a2a2a0418b8311062a283c1ff840105f647ec82d92290bf6119c26981230d6e0bdc39887df0fca1f8423e929b259a4a643ca8449089608fc7e7847f0aee0a1c04180f70e3e0f241c04a4f86ea47ea3cbc60f01b236d46db810b0d32223c0de808108861b04306861524d61454540831107fe100450784290bf6119c26992290d6e1c3c39884f909e611f400785290aca16542a48797088217940cd8fce941f1a6428a83ff086e10d42fd85890d6e13cc3988a0e9077096441d40d981b2042a422c2e30501039e1ce838081b3183c07380d9111e06f431e86990c1a18744228a0b8c2a43b2422c88f0d32020436085151502100417d8467108a08ec11f825906da075438f82090aee112c40a9285149e078a422c6990f9e1f543e9929b259a4b8495a85770e3e285c27c836d23ae047c17b40e78c1e036444781bd0c7a1a64306861f0d821e1434c808115020c5c17d9157202e048c0738a0b047d039e8ab87d325c2282c17b40d9911e06f431e86990c1a187404086c1050e18543078a7b1506036412c82370cb607541048a6d05f606f431e86990c1a187433c8a4f08fe112440a8819250a4b840f382f3005e475a06cc081111e06f431e86990c1a187436086150c1e29ec4228081111e06f431e86990c1a187436086150c1e29ec54182fb050e110c28a831107fe10042fd84291476119c26986b70cf21cc423f847d01b211241b688151032293c38f929b25c217f4951811f05ea039c8eb4a838c1e185434c86c115022116538802f108a47f2540c51514ff29fc1ff4a7b850e06f431e86990c1a187c040917b0a2a0ffc2008a3b08ce29fc17d831714f619e48ab9017046e11fc09184490eea0bda53fcc490d760d9c2fd4a7b8a2a100423381bd0c7a1a64306861f0cf211fc50580d88f1b069c07b410b8f1a042c5234a5f874a0b6c1fb48278c3a108a085c8270f1a042c44781bd0102297c104860f14861ec490e802f03ca1f0c3e2929925c208ec12c81d9255a0bec82891ef024629e252fc88f104e1e34085808103aa096411d87cf0c1e290c94287b1243a47bc195927a904f1e34447860f0c7a290c413916e903718f415986748f1b042c40d888f0f1a02043078a5f041229ec8fd4a5f94be47ea53eccb1047529e619582f49037042c40d861d14f2183c3f787e694f704ac19581e30f861f1494c92e104761e9417a4a798102196c53bc23b14eb075c3ea4a718c2a183c9154a6f8c1e475a536ca3b05d60ff4535c4d50d19297e095832b0fe1295e30a860f1e59206e44781bd0c7a4dcc40d47f19892075417d825905ea093411d478d8fe21e32529c56f02d929160918a44947b0bec6244845865607ec09383750fbe0bc494282591076079a420c1211089042e51e810b0fd3183c86e4795805a1e52085c7f10f1a0a44143860f0fd21fbc085884108520ff423387e6908321444208802821702043f387eb08ce11a423f840107fa3c442b592d32576042c2204a4f865642d23f4cfb10a5a1fa2428c52d10a1292e0928a449493133c2114a45804e204251eca3d148a291e3079258948b223c3d88a438c2a183c92d4a4186be08c251eca3d147f183c8754a3d911e1ec440dc60f0f76206a51dccbf05d60b9c0ea4a398622312251bc4d70bed1eee095808103ae1f543f287ba946304ac0929012945f20743b5881925c228b609387ba945700ec01c8f689107220c40e488581022214326865b0cd608ec3b5885494534b8402b4a2789261c6a511c71f0e2a28861d18486943f0ea4243479589061e5250ec23d1437093417b4a138d32004c5094a1988ce100250bc4f30a520ffc214885094270ffc20084f909ee1594509433f931e0cee19f83db06751e563ca840a83f7049c0fd40d582f20352509c58f0f05) (q (ReplayFast.packedGroup 6 0x2ea60438ba8982b0d6c0b64af58bba2bd257fc64315fd2cae1548b2a982700bc0f2481b8c3e206a135c03504d51ca62d987288ea70f2c3a94c098c8e30225e5c56d17952f0e0448bc2836b022c0da4b3f8c4a2cfa557c625155d30462b88af295c70da45714ae789ba2b9a572c36915c92ba62e18ae89573191c55c4a7f8ae629fa607c1bd25592de61028207043e08745bc4c0d86ca05b2605c4d1023130260468462980f0eb42df83b4980b06fc9954c03899a0ff2372c3dd07d60cd22cfc4c902021b945f3459d8b3e17ac2ce4c0185b60ae25ffc6650d050cbe7d88fcf09023ee20a2c3c10aaa1b240ee8167065e05143cc4bfd8c022fee23783fd099a11825fcc3550dd11e6e09a81690a0e4d1c3cd4bf7865626125fac08708c52fce311860c97df186c3424beb8d2e4bfa5f4c4a3174d2f9e16c86808f671ecc0824883890a0a544414ad18bb62b425f2c09102090cb615e814506592f863db819e97bf4df43384bdd857a051419743d7868e0f5c0cf4bdb8dae2ccc9804bd98526196a0a3c4750d3e118c5c283f707f9016603f83790b06051c39d8058881312041ff84010852119c981840897af2e341c54bd58b762be241ec07910792f4e153820297a30a543354bcf8bca069a5e6c06902352cf63238b3c97970d8c359846a97930b9408e4bc58a36147c1c54bc38c820abc12b4bc182564e4a5dfd38d164a209a5dec02f0ca5034e58380d29777109426684269773118c2658464976b16dc23e4aa588722a925d9c025090a20125d8c1c104fe250a5d7c2ab053a0e225d5c6b706c61af25d4c47508bd288e3218a22963b1164227845b16c92c0e1e281d9163a3122503c4cb0d322b7c34c8a07160613e25d3c63f08c92e9627392f50e152e8e2df8ba18b8610025cfc68f0dbd06ee1b682f6836b06ec0da8039093a03ba0dbc1bb036e02e25cec39b0e552e6e1ad8204959b0d7c1ab820481eb16d42ee8acc81e703cc00480f4973316ec0cb428380c601a426d85f684ff09fc1f28282972f0d5c624454b86aa15840b3934b0205151e2a585ed0a8d2e562b2854097270d543734b91805600947234055825201525c7c47507f92e362b5856308492e2e312803b0b3a166c2ef8539084d2e1e13b827907112e16045849d08c110462088b6707fa16f41ff4a49997e292434647e3806e187c3f14b838c464cd25c0c63f094611823fec61f006608841f48a9b0ffa3124159826f0ecf00cc3b3836118911d9e03185f10ecd2dde5bb8b81090a12248e94b81a3ce120c8ed45b98b720ed23fac61f0fe92df61da86bc96f7095412b827304e22de6152838896ef3e9c7ce84811f3d2b8613a8ae096b3133c337825304e21a32570c25304aa2b845ac4b758ae22dce2b683fe96e3191c1e583c515712d6e046864716aa07640ea8255073a2d6a5b7c08d0c8e2d9459e4b6d8ce619f4170868c96d717741c58b698aca4dfa5b3c5950bc60ffc2b1838a96cb100423183fd0ad6177c2da84cd07152c962ee8b2496c70d6c19a4b5984ea2ab45a78b5903b127fe2be89fe96b30e745ac4b5f8c82094a5adc6471576094c1e38b5985ba0e225abc5c5032d2d560ec835f03a92d4e11381d496a3089c6244b4f84ea2ab41af81d88e6f1cdc40e4b0b80762c2a5a6c0fb009d2d2e26c84ec969308845a14b47806e187c15a8206968707541d28c48967f00ec2134b3d811a118259dc4cb09652ce613992f3074e076259bc05b02e12cd636b86df1667159c2354a858c4a2a12598c5df0bc613ea3f5c52d0fd52cbe1d68388965b164c5034b2b8c82187c33e4b2989ba2c9e17684ec964b15942ff4b21890a113258fc473086e0e2a58ec35916292c6e12b8b1504a52c663008206962f179c33e4abb8c8e2aea58ac2e3073e0e22386c5830e192c4e10181ff0c020f1412b41b9837606e4019822100c52c3e03c86528cdf133c3378a86961718942114b0989b212c2582c5e503492c0e2b18b018bc60e2a3fac6750cfa1fd41014aff8b26118a57ec2c703cd2bee0418107042602ec57cc3ab26ed2bde2b3842e95eb158c275854495e70d9c23544578266115a578c2d30d012bbe2f28aed879a069a575c1bd00292ba61d683b495cf0bb408e4ae58aea05b2571c57508d51a5634a930495c3021412983c704a92b7e2db85bd09f1297e05f80bb05ca046a0c6c5f3031a144c509c15f02b60d8498a426f84de297a425c26f14251e0e137884a8b1309bc2c445ff84de1e0a2cac26f0b290fde1379360871709bc2ff438984de0fda190c38907b20e2a18fc32107c60c7a56ec02d08152b6601983e9044202d40334ad78aee11fc2324ad583824c3211cc83b047121660df885895a7127423240ff838203fa568c3c30e810b0e2ed83c305852b3e4468740959b13ac2cb47938c12182c3c947b3a6fa1eca565c40b0f222a7a564c37b047d0f8634186e5020509be13783e0958f145c2004ac5810a02f2560c08904a52afe01d8204957b01e406946318e7618c255dc08d04a92ae604682568d3f021c34f4ab580924ef2559c4291563120c01687c927392abe01d8424955b09d40ea47678066088403443f383824cca1f7c0350ecd0fa611081d487c30fcc1f783e907c2078a353c12b0d4d220e0408882947b082451e488391061122553c29900560792552c03508492a8e49889370cc6) (ReplayFast.packedGroup 6 0x9b26bdc1bd0d092d665ac8674853f0a7c1c44d7985d629226bbc2e3075a0a026bac39f0701033630080cc8eb71d6c6844d738c1e3cda6b8c49b27192b860428ae0836f02140db4d6da62a17cc0ca4d6b811209526b4c5e30dbd31d60e08c749a13022c24e80391a11359e2ee8598848312741204d638656215a3ebd3650fae102a6aec02b1ead356e0178cf299df19146774b5186222d423f5c4810fd53106401880725c21d7c53c8c4102852c4e1ba8d5683732d240dc822107d209c458946cd8d7a1adc17d86e105ea4a043664d598c7219aa11cc52d047213944148831250a1ce46208a789aaf00bc149816e98830bec1778c4904124bc211cc52d1882050a0b7c16f05f60bdc3ef87e1250a4a6411c81e482df31240ec820904b205bc0f24d558ac61b6a6a9cc4903b2087c5c34d5186660ac41034d4f8e8e1d243844b1396260e226a6c2eb09d9352631f8bee8c6314b43184d47a7621cba6a2c0db00ad350e3478ad49a8313f406d4c758d1e4c2a06dd2e101b60bdc63a870a97e71a3c5f9465780fa195a69fc57f236534f62c0921a9a7715fc9654d3785d2046a564c287159134d61ac83369a671a441f94d2f80d20194696c2e9045534a616392c08f4f1e9c3144d2786264c7c1c44d2586564b02690c2931f25347e32187809a370de402a92e7028527f62bf89fd1859346614a823e9a2f188436a4d1581021132689c76b19912ece03d8bb29a2315fc8b647ed8fda1b9a686c7c703cd2b2603e8ac8815f18f40574cdd99ba4382685d0e5025a3fea684c423036a109a3edc0790fb5341e51e8a789a07170452f431384e60c4a67cc7d519f133fe2fa85ef09a6166422f4cf380ae31c46794a9b83722a6a295d2fb033e14ac44c4c1b852631c43e387d519fd06d60da849d18362e1255cc2f9050e0db455c4ce180aa20ae4158ce1106133c613a8c0e836f06dc6784d01852633fe11d883b03c933f613a81d899f7191412b4cf98fca28b2603c58308952b3635d8c070d712a6e5a48a9b04420fa41028c4905b60f2c566838899ef2b341374cf58c8a1e02679d2e10faa28b23cec79d05ed33c63208ae099df2b840dbc275036d33b625482b50cf133a61398ce7862a0762672c6bd0d6e0d8c57b4ce395ee1aea5dfc63f177d338694c8739145931d63908c7499bf0dd41bc911898eb0bec35e47f3861244aa3edc02b18e91dde1ba857f0fb614a4213847f0eee1fcc4374cdd825a3fda66dc3a1031d1cde0408736842709641094cd780fe01f48c74cd580fe01f48d54cd3858e2a9a668c4a7092a0e2a667c53f094e109a666c48524411cde95a8737030533262bf8831103a1dc4294842708fe4b2a663c0711d3933160398efe98eb31c463a4cc189c2075a3ecc4850fb132f614a8a7c99730dd493f4cb787960ae2656c465195a118263bc7c70fca31dc0f44cb386f24692125c00b001e12a45e1824b055e03dc1e48bce984330840f44caf84c2077a656c44f16162c9459f45378a6e1092655c21503c930b603f8c2c9953165c38f44b7896e2c2417682eb00cd329e1ae846a994b0f240d340a9890602a2651c37f04ad084e2338212994304e40c04c9fa1ba04b47f9424d84c2093264dc4870e2d09361ba81df049a4b9264cc377047d077e03e81de992f101c3b84c959fca04b483d4c939fea04b486f47c98f921122648c81d10cd029613280a4847b099411e4c8f8bce069a646c30b2409322e0c783a107560952644c2e70d191e8e3d1888a98f310a463c4c87860e0c148124c8580de31c2641cc5503cd32060148e2e98ff02d40314c7d8052388263dc305204531e607c806698ef308417c4c758faa20f2639c02d00ee31c2637c20706b2080a636c107017131ae11087e2949b29342724c698a5a1032633d11f042a4412632c57f00fe300a606cc0d00cd05ae0b5806298c3003c6304c638052389a630c10718be17840774c5f8016003c08392d501de31761e781a698b70aa4103440f8a5a103a0b5c16b02da15cc0334c598bd617cc2a14c57817202f42e2937698a7177c5484c4f8422083c6fc476588ca11842ee8764901b02e440680be989b0e9413e4c4b86360e9c0ad4c4786c611aa622c56926290a8e1518200987b0e9c1d28c3d07ca0e9c1d2811b0171310e1ce831a858706b41614c41a5ce139261fc3a3070130f605f84d7017130ee1e28388983b11c460e4af995f202f2580c46517722c0261cc3cf0cf930de2f081a4986b3d541ba8f52986712047dd4c31850e0802617c12305ed203e2bf880e985b15fc2254bbf893611945df846098570a4c7c84c298b6a16f42314c278ad2057256bc40f15ae13a2612c59315fe281c2324c238afe01fc96f4c2186da0a1c12b4c1f864a1b7a60ec4770715306e592846498330b8415c4c03905a139a3cac07b0f2928b603e8a2c85871d1c16143d783620f5a3cdc55b0f35196e03e865a828b0d140a24bd980fa2f620a3c087028d1d9e11087668fd701fc3f547fd83721ff258fc435163d2d965b28460906b01ec41a475d87361d725ffc4cb1805167e16c859e97630b345ff4b9786b22e5a34ac1bd1761028e00b80a288af18f434a434d869a115a589c2a516252fe62b08bf897cf13245f34b9d8b662e725e9c03717a508be29283fe845b08bc1f5822c972300b45c84c178c7a4e425c9c5611725)))) (q (q (ReplayFast.packedGroup 6 0x4b6c2db92ef25ca239c4a59301260605dc49f530383820c82980d2e725b616dc97fc60b0c121c5297cd2f9232a0de48e552f986ea0dec90452f586f60dd4785514784ca097c8a352efa5a64d32974d2d3269a4bbc97481bd25a60c7c009815b06c20c6c1ce83d926d626942f581a725e705cc48852efa5d24dac47c52e9802606f4969831f02b60d8418d839d07b217ac9778361037a0c6c1ce801307b217ac97452ef91de05e40d388e2a5db05d448452e9801a00440ba8177034e4592973d2d31741025e04a809712854b9696981bd03824b8e3fc827ea5b74b4c20052d9837a070413f52d7870245b2969c5f50bd606f45e2927d063d4b3e0de83e507d60c62073c3c901cd4b267258e850656397a963c2d902050c761f283eb06394b16096851703c54afe2ef838a905306fc9904817824a1f7c4148816a57b171c1d793769c2b385471b8e410612381270ace151cca0c2c7044e15860e0c1470a4e839d0638f41838e5ea577178c1fe84cb0f05314e27b8c5309f54ae634992b78a2a078a684c6431a11078e0f184f6956710041ff84671565367626684d9182d078e0f18d9c99ef078c67b429f83c60a7a93ec1e324f92cbe0f18b2ea2eb078c8ba4db183c636c26d4c1e31b512c060f18b009b6b078c6da4dcd83c63732548c1e31521369e0f18da69877078c61d4d9f83c6367a5ebc1e317ad48160f192049aa7078c6a94d2783c6349a570c1e315c132b60f18cac99a3078c6684c2583c6309260ec1e318392efe0f18bbe978b078c5e24b7983c62de20a3c1e3028d2e1e0f18b8696f7078c5bd4baf83c62eba58ec1e316392c960f18b249607078c581441183c61042503c1e3140d2c6e0f18b1a962b078c58a4b6b83c62daa5b3c1e316cd2d6e0f18b5a96df078c5b74b1f83c62c7a5b2c1e316c909be0f1826e9097078c425478383c61e0a2c4c1e30b1117fe0f185fe8b2b078c2ca43f783c60fda1c5c1e307150e260f18388a567078c956846108ca0fe46d3841ea55b10d4955c46f07f94a7e0f18039011610846d3846497d3022c5f4529d816a2f2294bc07b090621ae016886b15b94a3e94784228827104c1fe52958d3213ca949c48108a14a462be844aa51f18842a24b8181162e0293fcc71253936ce01d80d69a470a4449c43f185522d7a1f6c02d18e10f9e28a8db287bf121c38a41e387da0f9c1f883df03c6183c69143f38c420fca3bdc0750ef521060388840809f49fc027528d83824e9a945c02f058e304a944c4851a75215e42b8d90a5070a4432d528189021f22514ca2905ed49fe345862e942b20f442bd28710ad280e50a80d1140549f628e8521071549d61b38c4785c608c2608cb751822311c6244a8d80622a3292dc5bd0a4d2cbe62481d9043a2cba915cb75085d20262b68808a40b481410383cf0711486e8ed816ca423022c07b4233840e00cc1195205840a0b741034387870e16e488183b4a3b715a42b784f682ab15bc0aa518b85d204726e7c20103fe18046e74f7d9efe3e1c2408f7ca307074c35e51758ac616fc1c54d3d82a60c8a698cd311a7a4842698c57f0b064892665c087002932ee65d8d3104be332a8b9c1bf066945b64668014997709841328cbaa2cb242400a4dbd816636f28a8c4d70166171423e513f89ae0ff289cc3350672188c1014db989ba36e2898c08504ea093a897c271044b08940ea4d0d80563434642c02b190944b6292815c95130b8c544512b8b82149a882c62515350eae1d580ab031d440e2888db2988b0d6c622507b86b64c5261dc357187540961ba8a1b03bd404e0948c709f230a4c0f247fb806e188c15087fa83970dd43ea87e503be072c17b484390c64a1494d802f0a5a0cac42188509d3b07640ea82fb0412320a733c15902ba17040ca424b8112092c00a415582aa05b2156c6450e3d0a7e156829e9ba344e42c185812259373e004825697af2f5c25a4dcd811a191c5bd4dcba316160c8b54d119a2245d42c191649a2316046884da9985236a2548c44f163a2a44200444f8b6e113c2cd4dc9811a191c1294dc59b8a16726e3d36b0b3137162cc85b71679370e2f985489b6f08746db4c8f81da323c078434b871a0d2a6e0c03703fd36fe2e381949b7b17140ca434b86960af26ddc5e701c206923a8c751113136e617681189b6f09c40ea4db58d26002c6ce84f69b671a4c27c4db187960b841c44daf8ae20fd26d6c6910d7a1adc2b88363085d36ae349851509ed36a62b18b00952b10b454a4da78b6a158c2ee838a9b4b1adc1d483189b3b36741ff4da3879a0cda6d0c1bf037a440c30991508ee31dc49898c2c9b3f2c94239859508c936762008b2509f1366e4b88975080a25e26ccc291052a45ca22ac1bf08a9365e1488299232d35ee3108d7a95730c5c62441e98f8e1f9455c81e89b2b18848a04d8f900e20c456b43d787760f5a0dcc0330371346e0948d1a93fb04a44fe4cff899a33fa054c07b01511e6e2d6879a99df02146774bf3837e2fca54dc033153506d604581b4849b049c1264c258c8630923b3c3eb0ecd0636096818c8ebb1d243ae4d518c463542667c039199d316e30f8c5a976312f45d84d8d820e00c40334d8b80722a326c4c2911eed1d6e01c808b0eb5361e3a687470cd136161b0831a81af070406b4d81806e4e9a6bfc643170706fc5c14d7d8522) (q (ReplayFast.packedGroup 6 0x16d60de90850c2643ba289c1bf037a00fc02385128b43054c9ba4513845a247a288c13b026e22fa1ccc60b037a0c7c1b08da4841b06f40df822c835f24c44998635124905ee00680650c16004c0df81bd0382313413e815907c60eb411488bb136a1ae44c08935009638520a5c20d02f616fc2da81af0c1618240de81c10e3a0e64288814b06e6160c8868cdf1349052e009817b0b6a440c2898609002230a40a581af037a4474802830922691446009817b0b6a0e6488185130c1618242df871d029606bc0de912520220c248a54477935a199c4ab420d8c1205ec2df85b50c1608321ccc609002205ec61485bf0b6a06bc30581bd03821c742e389a50e524cf434a417b974205ea1b7c1bd1ba105ee0a581af02f6182c00981bd03821af49a6815f073240341b792e30a210dbe1cc817b0c161af40d781bd228a06f40bd860b0d7a06bc1cc836f04ca1fe477043998ff20dbc0bd8013269a057c0a583990d5227321cdc30922410e660a581af037a070435588fb027609fc396895086df182c0bd86bd029606bc00981bd0382443488b83090b4240020a5d34f1746052c1cc817b130206bc3058013037a07041b786bd12ee057c88b90010e46140c88c884b22250dbe5d1817b06dd052e23b934d26d611dc1cd93030dfe05ec009815f11d625dc30586bd130206bc0de81c10b9211ec13f893b0e5a04d446481af02f617cc0df81bd182a1cac4b6834106d225fc34e85590296442c19591228e5b402c1328eae8e5717cc0b6439ba6d60e6a394c37b0d2b06f40e08cdf22490e6e0bd839a88ef05ec23b430b802206f40e0827f073e0c2a2e3c60b0c1206f438e8dd08b8309a423486948a23251c09d88e6835f185c0d7430b81760b9413e41af8bea17ac288927d0a2206bc1cc81c10bea17ac1858bc5190d0c2e28881af073217d42f581c1203e0c2c5e291988a2306bc1cc8511038231ec8ca4511835e0e640bd860b002607040af85c70d7a465418391c6873305ec0098511073216869a6815e873305ec288860b0b420e645d086bc8b431444305801303c605ec2888977038246dc28190228a2305ec2df84778b820dbe2da836f073725ec1cd88ea873307048e341afa69e06f40e0839925c605ec23b81af07330e645d1817b08ee16d41b7872a873705dc4b741af92ee182c1cc8ba30d7a26040d785f312760e6c579825f119225fc09a869d0eb90e6e0bd8477035e004c0af8a7f12e217cc1b2817100b6229c263803f12ee182c1cc8ba30d7a26041cd85a112762bcc12f825b12fe041434e8d470f1111de5d1817b0bea17ac3058477174605ec2fa85eb0a2249f4366470586ca08aa291c3e507c608aa288c60b00261af40af86cc873305ec4758ba311f6004c1cc815f0a4616d447c92ff260623bc3829209060e49ca1ccc17b11d62e8c47d860b0c121b3435e85b50e2a16d4304801118524c0c2888398835f2e8c0d74703875a06f40e082e704f91b36366830519191b36818830720c90e66825906906e7160c1bd89a4835f06bc38186cc86df182c304820d8e2a4c0a0d7c6cd0b6a0e640d788e5124605dc49741af841a082c2da817b0b42071c4c088eb12de0e6c0d7836f0c12182c38e837311121d240d788f90e0a1cb46c18a4e835f1d240d7936727620dec3944889911223ea395c96f02ee25ea288c0110b6a1824614817b11d623bc47c830506161c148f6920f0afe14448fb46cd8c320e640bd86cd0e56247c472813b12551cae0bd801302be082c10682110e56222c4c0813b1399222e0d7817b0be616843a4839b0e5e222c14288b5060a0ca44bb896d026a305446448b58c161af48fe4881837e070416d82ba8e5708440bd860b0d7a23ac18291fc8d9b05ec009815f0c161af41cc90350d9a05ec30586bd04224172366c1bd038224d4472875d06ea024412f892312360e7c1c083dd04f50e6630c839902f6182c0df86cd060a0dd4475896f030e1c0c35e87f91dd91c0e0e083210c1618242da87148d9b06fc8ac43998c3205ec2fa85eb0c1606fc1cc901d08ef2f1435e439982f617d42f5801324fa057a0bdc60b0c124b9c96d85b70e2a05ea133c12b05ed05ee97792db0b6e4c0c0bd88fd13b605dc4d6417b93964b6c2db930302f61c0c38089a482f74c044e583990e9211dc008801325de4b6c2db93030c162b7c97392d325d21adc1b1869b0b4200340de872b1102222c446817b134a23bc04a8175115645948a380110c1207048dd857f1b7611948d9417b837e06f40e083b713b236846b7919d223246ec133817b050a23e41068095125e34b445a417b876e182c2e7817702f61cfc47a832b09c61b324ecc1bd04be0dd489249cba5de4b6c2db930325ce272a23bd2ef25b616dc98192e708ee272e47d89ab111305dc4ec4477a5b616dc98192d308ee22244d08177139511de00992ef25b616dc98193010c162b7c0de81c111de23e438292e508ee37449768d3f9a7e46ea976c37504c24822972c1c125e931b697689a49113222496d85b718da1c1438189da98db4b6c2db9303134a1c044d64889a6020e6497792db0b6e4c0c30592e725a64ba435b83630d364b942f985eb0b4206f40e08b9d11121db40c48131026a0c641ec9305134a23640b98171122206a463692f5a5ea3bea636c01118d94c16009800d002205dc572916ca603) (ReplayFast.packedGroup 6 0x57449581970ab604dc2d488e5196a1d82161c14b001a1814269838b08820fe4213892b164a17942ad892f11fe24dc2d182c287af0d9c3ac892901660d8c48f835d12421d241ca86f3029600340de81c10c0a0f8c1f583db0f32249c269838b0882109c65f827d08da1794498891b24ee23fc3a682d307220f5c48e4799802206f40e083e307d6119c3cf47598eb21d2405983950de600440de81c106c60d741f183eb07b6011c45488a70f321e6c3cfc27d01791e6e45888a9029600340de81c10c0a0f8c1f583db09a60e2c2208427197e09f423685e5116e228c93b889f0e9a0b5c1c888a507af03441eb4799914e06fc0de81c104f6228c0e28c6705de0e0445547598e9202cc009836306d244b41ca86ef0de60d9c1b1835d06820f8c1ed87990d5e1d64490891f12561cbc09b8e088eb306f41b787590e5e1e6c4c681371c1e0844702475986de052c0df88a712ea1d644bb84bf05aa381c2ad813502ce23ac3cf819726fa2f923ccc60b0d7a14540de87991242247c37c872f0c2638da397c1bd0f360cac3978e428f3706fc0de8e35060a381a3ccc60900220fe423081bf037a0dbc3cd84410f3217bc7288e471c6a381c7248541060a14b44bc479b8c16003430481c10c0a109c38d8da70e2a0e0c11b436f837a0dba3a4c0b3072a1bbc00681bd0c0a0d9c1b1835d08460ffc2928a110f36261c49285a70e921be43cc82111c6d1e6e3cd804d009222823cdc605001a108c3a487990982184c72f4799837a1d643cc872f060a24841088e0e8f33381471c8e431c7a38ec195852d1086205a3acc1bd12da247c37c832b0422390a3a4c1bf037a38d43098e4a8e5f0c141958e168df306fc96446898422381a1b7c36f1c6d1a1e1c0899a8cdf07041c045a7808e01344564237838238cc71283731c3d02ce009836306d244b41ca86f3016608dc508457b85de4b5a1b7c1bf06dd13060de8e37223610b488f438f9c860cac71a436f9c8a084472f42378296136c22085bf0715051648e81c5127102ce1ca86ef0de6052c305800d002218240e0860506ce0d8c1ae836906820f8c1f583db0982135c94e838b023a046c04880b306de11b421384410b4e178406f846507021c7c3cd838f028a04cc11b896112ba25644b184051a6108de11b857b0b5e3fac328c32b1ff516be490804d130d15ee2bd8e091c2e383468d8e18828b25b448f897112a601340a245a7872a130426b800d07b60fac08d81bf0022070407b82bb09ae18243028b6c88db052c1c5800d037e004430481c10c0a11b21b7c14b0716182c00886090382232446188c5038a169c2ee846511b20e0438f836e8b4f234c00681bd0c0a109c46b8441119e101483b44c189820ff22a3c137026623d2260c3950de6052c00681bf002218240e0860507d60f6c26d838b02361104213846d8bca03dc5b682ba872b1bbc379869b029600340df836706c60d741b4834107c60fac01f806300d2136c1c585cb0eb21abc337826b07f21454292854711d21a1c1ca89d511be24d42aa88bb02ce07743cc89690f6e49dc06f80c3122e0eec0cf4395801a01a403183e307d60e542d384c111a2234c2d784bb0b661944397846d0df2221a328c1bd0382194432e8cbf04fa296a2d9c14b037a0704048827b032e231404e88be8b4f052c0de81c107c60fac4e189bb0b5e12ec2d3872f110e1be4236809104f6065c4a4809d11ed169e0de81c107c60fac328865d197e09f45b044c1836200fc0df834107c60fac2aa88bb02ce0a3426085af0b4e16cc49389bd11e207745cc895b020e49da260c7490d1232fc26089b9097a26fa260c4bb09822712343c1bd0382232c4c48997131e262c0d885af09761d241ca85550d0e4ec439786510cba32fc13e8b4491d3052c30580110c1207041f183db0bbe179c38a846307064ddc47d88e911da26440ba890691d323e447448fb81c649da474c8e912c605d44814237837e07046d08d11129608dc4d248f98c12182c38a8145125e23fc0bc8922828b06fc0ee8d1113b623640a289ce8cdf052c006806900c6136c1c58341123e26043a488c9036225b42e5803f037e0fe421c851512e6151c2d789790aaa059c14688bb0d12077425d84c112a625d4337897c9177422c84b852d21191d66379836906ce1bbc1b1835d0eb2100245ac8c303ba231a445c93d016223b23cdc8e711d6239447c81c506dd1d66009815d02960034034806309b60e2c2e3803f0d3606f40e0834107c60fac3ac827b16ae10e444585470f3625dc4a388d511ea04cc0e28fe48f3706f445a879b11ce23ac0e285111fc922d60de88c9118a235c28881c5201e1fdc8034759801a018c34d8341012202d4059810724ee1d621c7c38f072e0e4c5a047598026057401f81bf11161d644af898d12ee235447a81dd02663f9a3acc1bf0eb223a447688eb03ba14447f347598b5a1e6c46488c50a2207143ac488b9256230c3cd88e491130f8c278470585d606fc0de8704909706fc69a47898baa176c4eb434f8d4a0d3c373475d837e0cea354c60b00261aa239bd27d07fd1cae30580130a1a13da394c123060a320a391c98f080a261a35cc2dd05711aa62b5856509ed1a560a5800d0c0a109441385e30927124c1c545c986ea1cda2e3c60b002613dc2ee84f88b7f182c009800d0c0a14e421385df09f5))) (q (ReplayFast.packedGroup 6 0xf8c1f583db0726018c03485711b5e0e2c2bd89930b5e0aec4aa8189042211143328d89222911163058605088a1b7a2d7c6090c0a19ca2bdc3eb0d190e4e1ae836312da013416180b3037a3a0c10886111c81086e16b82cf129906260de81c112da264c4aa82d71762217c430876d0f9a086c0e2893d04f602d4048888b13120e4c09985b10311144e4ae89c50cc627221c7c98b03ba2572026c32d058602cc0a5800d0c0a0da401f8b7507160134289889b00960e3c4674513865a052c5ba838b009a00fc16180b3001a18142d3838f87ea11041b7c53f084d01361f5832d007e046c28982c3016606fc0de81c10c0a0d9c1ae836907c60f6c1c7836f0af601342d782ef0d0d15ee009800d002207041f183db0af6232a289c03f065a0b0c059814b0c0a0d8c1b483eb1192144c02688a712e2046c2b8836f0715111600681bf002218240e0860507d60f6c2f28673057603da1b7c57107ea333c220432d85860d8c1b4832d06de2324289804d114e136c4b8432d86d20d9c1c1832c87c306fc0e083eb07b649dc15d80c30cbe0f821c1c00d00c6136c034436f86de1bc426d836906ba0d9c16184450bf202cc009800d037e00440de81c107c60f6c1fa838f1b3a0bbc1c188ab008e45b2378c36f06d20d741b382c3088a17e405981bf037a0f8c1ed83f5071e0bbc0e086f1009a169c4cd84dd182e0e0a378c013001a00440e088cf22da012c1c1889b09ba305a1b7c36906ba0d9c1618445016606fc0de81c107d60f6c15d836f09821bc4379872f118e233c332804b11b6137444d472f809a169c4ac84dd0cca26c2379c8d3009a26ba378c1c11b4206f40df84c1001a004426d80f10de2231c02388a48de30a542ebcf690c323e22260d179042e4422222c8cb0b5e011c26d88a886df22d40ee804d008e256426d88a4865b0f5c161c0b305860fd4196836306ce247c059800d06d215c4034836e85870cb41b18367123e0da446180b3001a06f40e0835d06820f8c1f586f1088a0b0c26884cd099e132c25c80631142249449884c11c2a157c16c827b026202449de44458de2052c2eb8369001a0d9c379806909b60e2c4948363123e230c1ae80b30c16004c0088609037a181449b86df0bba1194497872f088a249c44483f9126a1c540ae892b0e0204dc7fe472fa1ae41e418390b08de70cb41b18367123e02cc1b7466f89ae197626d83fc8baf0d9c1968363123e02cc006836900c60dba2d9c38b076713541c6c4d907f90dbe0de8e1b1c420c1c717432d86ce0da446181b106c6247c1ae892106820f8c1ed836f0b661b042eb84db09b2228449882d90e9a19bc49182ef07660e3419645d791862494024913f114116ce5ba80b307e90e5619590af0a5a42ca1b7cb7501660fd41b4835d06ce02cc1b1891f16ea0b0c0a5838b0b9600fc4618921001a06fc00881c107d60f6c360836f0a7e1794220893711fe24941de80491142046c06180f7033e0aec3a7865f112e4bea1b7c60b0c0a1b7a161c14b0716182c3028d691242052c0de838b0bc624dc49686c9217a421418390fe8167052c30580130c1207041b3835d06d20f8c1ed86f30dde02cc161836f1242230c1ca85b30716177c2f1892f09f624b436490ab217a43941ba84e3124624ac1c186af0e2916ce26884cd114216a60248924872b0d9c1b782c301660e5437786f302960d742d9838b09a216a22d9c9210bc624b43648e308b530dbc1b380b3072a06f40e083e307d6133c265827d0983249c49888a1002202f448d80990caa378a1b7c0b3072a1bbc379836706ba0da41f58bff09820dbc46544c182960e2c1b783d7008e16bc4548441094e046a1ebc1bf037a0f5c714436f837e06f41b786f907af386c1088e1c86df06fc0de838f06de41c410b908e86df083c1eb42c381660e5437786f306ce0d741b489370586052c3058013037e0e2c2ef85e311c2266427d89d70982110445d89b7009a0dbc1958e308983179c48c81bf03820fac1ed84a5094e0aec08d896b117a077406380471bdd0b0e5ff80b386ce02cc16189290bae24da161c0b306c60b0c4ba85d713050b0e1ed836906ba0e5405982c30de6052c2e5838b07c613042d985d70b5116ce1b781c113160bbc1c0899e8b5302cc1ae86ef0de6052c2e5838b06d20d8c1ca82c30982004c4cc912d0b511306026804708da175c45e84db136d11b64d784db11610f5e10a832b22810e3e633820f042e455a161c8d30bae2382059c1bd03820da41f183eb058602cc23641978096233a059c369058602cc44d83d711a20d9c461836311920d7446583950dde182c00681bf037a18140e281970d7a0fe421188cf00960e3c260419786ce0da416188c306c623240e282590166226c009801107c61abc0ae88d518ae065a2d4c72f06dd156e7ff82152011065e0a581bd032e22fc28880951d5d0f5e1b4836711860d8c464814b002600440de83e307d6119c1eb86af02ba23542d9855b118a02f40e281970a223aba2adc1bd038209f21ebc89b037a07041f183eb11be0f5c236c27d11890f5e2338011037a09640e280990cba02f476e42c381660e5437786f3037e06f40e0836706c60d741b4834107c60fac3a487591242247c49488a1097e0f5c13d891b07220b441618927013211b435789350cba3ba4782832b1e6d11b648f814b0026) (q (ReplayFast.packedGroup 6 0xd2a71bc60526ba013430591730dbd38d64ab834b1239141e2d6850698db01342354aa18c0a4d74026860b0dbe182438b83c522e51b360e08c6c873706f4366900b07364512289c5131542199c33289de988706f46214e1f892e0e2a636c3a1070105de636817725e538661e387169c2b0f1419b4db5878e09ba1c7cc35071d30560c38de093db3a6c01b8ee28eab049c812468985b21d522adc689182a156a4f3c0c71f9d27962db85dd07151d5e3ab89ed13ca03444f3438f9eb23d847a88f57071e3d4a6d7c5b70bbe44ea6d2d0cb21b2120c7b2452f8d9214bc2e24d898bbe162c246838a9b07188429e841e9adf10fc1ff856f00c92dae5b7846f08e62dac5b3830c9ad317742a485f30b352ece094857f17650cc619983310711146628c815c9acb3a541328f7481ab121406a897e9abf002c49a84249aab14f424c848d0c420e2c196856d084a002c4394d518d2e13ea3d3c5810f4e01520aac36102a9351e3238ae09a6b4244696c60f211d3466307909099ef0dfc1c448278072209a5f6c5ef0c7e2fb20fcc02f03f132d6148883d00564aba3cdc79b0cba462a646c03b0c4a080a643c029002e31c2641c127217107e67c8928703f1079e19581e698f71cc423e480b89122a9c14c87c3101619aa633cb1f080131767828c4d8c1e3c0a625c0ef18ba03c261dc00f257130561078217202d30167f68c051ff5171636485c4846708cc1154c058a5a3fc2358c3a90d612fb624f8b6c97cb0f741c046e9877e1ba22d3c1bf037a169c3444977826604d44bb4bd585d608aa5d8c6090c0a2db425846899c1e1a247024a598aae157c52c4ba985260a647a944c18e8613047274743841e084474045c5877a1d0a297c5c50a5d2b3e3a383b7159e0d2a5d0c5c307691ac61b186b106351cfe1e1873e8bff17fc2c885cc973317bc2fc854296c31c3c6284b578a76305c5a5c4d507152d162ca83fc9683119c5f64b3988de0e2a47dc6430d3e2e3c3b184cd11f52c8618b8c0f157249d435d4b1b8116309258ac5390a1e0e2a219c2d108652c2e0388cc295e711cc2378499163e188429b838a95d702ec5ea80bc95bf1a4c28a840107fe1adc2b885fe95b7181c35d4ad38c061aea1b7c62106dd2afe26684db01dd2a66248846087af021c1eb44a59abe183c6b24493894a124a549caaf25762c2a394c0270e5129fe29684e494b714cc1c54a4f8c060814624820303ee07524fece550c1e394a4edc0371aa127662ee859a93ab3a043078e868feb0acc3fa49cf80762baa4e6c00500060ddc50e47d789121f5a3cec275000a44c41b6879c93972ce462b49c3901a17d608d85f526ed26fe37881d8937b16042c191a69377439486781d721bd26de869860f21a126d62e68400931304847f84981a4f24b343ca4445884e1c6c222497f80f62c824bdc2db04f925ce2f08a8292e3022c5694969868e05924afc3c7162925461ce8c3a9297177c265838a92930b741f583dd0c8a2c6a49ac5e30f0524be2b68d5491fb13f423389fc91f7190c5e283f90b22118a47cc2a103fd23de1ec83e5057123d603c8d1890e71a5c27c84f70b0e14d41c546d38016002428b92f70c0e118c1ff83f909f213d43038d9e86bb0d7436985fa8b5f21b4244887315b907e61498a9883ef07dc0fc85ae91d3438c30a90de91bf0d9411846f789a611022e2c6f7112502b619e85c515d6076405683a70329130e2c5838b09b2130a46cc6430d223012468c08d1849231e625815c916b0f941f5831a914f2a4c0ad485b9b5213e23e6c56902b51ece2c984f88bfb17f420047998d26146427b47518ba61f32259c5d30f3110ce21980950f65116e0ca80bd08b6020c25946e98bb60344333852a85374bec3a8829a8bb3173c1de86c50e7e216c37443bb877617640cf42bfa6e20b6c1ec82be91170e1419083c704a519463288fe69113143c2004887865620ba437c49b0c7e4ab430e850f0a124acc1c580090a7235c2430c3c51629217e54f808125b90e7e1cf838906fe0a02421c2eb1695205e357846a8f9b1b0c39f45598d5e10aa1a7c559069d14c60d684bf01921764298436986d215d498a479f89a60e2a3cdc4d725391e66364873e8edb132496347598eda1d648d082691de11db68948edb04ca443a3b0d19f234219fc8d1475984c2097c78945bb8b7606423a4c4cb15b51cbe7c08d99229d1bce14c82931f351bc61ce8687878e0e222d8c03b0c4a080c55f8c4903aa16be1e58cf68af714241c544458ec6369c5d443d78c7e0e4e23a8b64871f1204149886e8587142499340b38a2a36d2026c35d0c0a182c059804d058617b42f186df07e90cb62b884cd07150b0e026814b16ea065e5ff838a8313169c0cb889a809b013416183d703120cb416180b3029600341b3836306ba0da41f580690ae236bc1c5868d037e07041f183eb07b616bc22282bb071e25d44be89530cca0774849438f838206fc2d782bb037a0e4c1c7857b03ba368414a8f7b060e3e222bdc1bd038209f40a2438f837e06f41c791070c22442a1c7c1dd15420e3a1c9d08107260844935830723f50e4e1c9918683130cb405981bf037a07041b1835d07d60f6c4b6898b031215ec4c985af05762554332918722120e4e183915a83130da41ae88cb13160d8c026832d058602cc0a5800d037e06f40e083670682) (ReplayFast.packedGroup 6 0x269c4be82ef16ed16862f7814b002600340df80110382132c07882bb07ca06549bb84710b4102764578097812e0274451490d9146012446248ad837e06f4174805b0451167e04c86550b3d227e00681bf037a0d94448c06504591bee0de81c11166228c45888ad080a1d6215cc1bf0c12070430284d1057219da245d37d0df62994080848b08d22f9a419c32917bd202624b800d0022182430280f109ba19da3fbc2dd05751fce0df81c11ea63d441498f608193032448180cb113d1ee626984608193034406488a48f4706fc0de90930e8642023c4c04d0f111e6600684dd09b2019a3c4c1bf037a2f523b7c00d002203b426880f68aa7154c2a889b28e4f00443048bfa8deb06f416042b985be0ae22d5d0e5065642ca2d1c00d037e00440e082bb029a0b7c0774585801a06fc0de8d2e8a0f4cb41c54217837e06f42838215042e3da22a7c291052a45e2283c1bf037a3dcc1078f828a0b13541fe441b8a0a06fc20d8f7a8a0b06fc148829522b510ae0e08da11b2e3e2a20dc2931f4d0cb60e08da1065642aa164c60b037a0e9c18c8bb7063505461648507065a05440df833b131e0cac0de81bf069f1dbc8384151859206fc19d8150869b25ac361896685e726b436189a882a30cb428381c102a2368419582c90296182c009860911c62304026834d0ada10ac2ac86b30e2e1c544b6834f08360bcc3cc921b26f2232c47681331fd1106e296909c869b182c00981c109ee2634179852d09c642741a7899085e707048504151865a141c0a887890592182c00981bf0676238c46087f310120f0c36482f308361a6c1a687130d5e13ec4c8898d0a9e138c2d1858510661414098813715ca232a2c2c00d037e1bfc44686f50e8216145ec81d722e10d360df833b11c6230440486c905e60bec20d869b009a052c30586ff0d7a265c2b6852502da4de446588ed173a1e8c1a642f38d920f0c1b688e3118201343c4860b0c1206f437f896d05e6310c35886b3073a1f8434d8715132e263418c9299069e04c42d588910f721d0447a819e8b57153c2d593b1268e1c9c28286170fed20260df833b11c62304026860b002618240de8999065620244c18c430d621acc38a84f7069e22ea404c1bd037e41c4026801305f60c143288809085d1fce28382c9037e0cec47188c1065a182c30481bd0e2e1ac43f98999135a0bbc4c147f38a0e0b240df833b11c62304304860b0e3e0d3c0de87170d62013400986c908361abc27b898d085e06fc19d896d002615d440488cb026e301220dc04d08351a7634e8305060e410a34ec7f320050cb616485070d3a0cb4296860b002606fc19d90b311c613dc460856d009a36ac215432d8d3a141c164814b0c16004c00681bf0382181419d90af084a109c47188c1069e0cb427d8499216e42c484d8cc12165238e36186c7133123064f086c913290d3e0068605084a15c41a7469d93ae141c164869d037e0cec4c786c516ea274a3a8c35f18851aae1e383808d3b0b2428389d7037e0cec4c786c513a60134217466789ba19ca281c00d0c0a140a283c2c90b69140e2128573069d12ce19d8984876f01e46be4165837e07040aac3c711ee0e020a8c2c9037e06f437f890f12320cec48383bd0d9212cc449828d02ca0edc0a888c10aaa0d1c4b48167212e4214098820f060a23fc482835f073a0c620a8c2c9123205444868165076e243c37f81bf0676241c1de84b311321b243a38155120a06fc19d8907068606f40e08d2b212e421417f828521560a2412d820b1206240447f836512bd0ede48781bf0676241c36490bc82cb243c48c82c9037e0cec48386c902c90d3e0a5800d0c0a2eec95f842682cb004c008800d22ca070485e83752155054648c890f0592182c00981bf09fa13dc0a881651222138c19d890f120e1b2487241519232243c164860b0c121bfc38b8917069e01341cc8907077a1b24259889111264ec414681510d361aac621890482a30e6448389170a9e13f430581bd21fe1af41ce8b9d0632238c098815112d223021ccc1bf1c290d3e48b84fd121e182c35b89150d3a1b0c87f41658026182c27e84f7121e153c48c82c9001a004437f871322ca0edc33389150d861d444488893268e4d54146834f120a0e644608b9306aa4394281816487330ea427e81bd07320d8409881510636238c34d85068ccf246448782c9037e199c364833b120d199e0de86b1120a004c008800d0e2645941648667120e0bbc85e466785921d721a5c32d07fd0b26302935d009a182c36f82c905fb0f648b942c98c0a182c36f81c1264618149ae82c90296182c304871f0bbe0cb417e894b07f90bf60a585df059f0cb45b942c98c0a2a8430586df0c120704164871f07464c8a164c605001a06f49ae8aa10d62182c36f86c1002606fc008860903821bfc3898e3707620f741e5867d01ee0b3c8b2890f1232242c48289030ba6199c17e88ff05922b3c2528ceb0522352a17ec04d037e06f411542cf809a06fc0de822b0f1206b430486050cfa06f435882cf135a27244c1893712d60b2406882fd17c20d2a17ec1bd038e3362167c1ad037e06f43a3873f111a38e416780d10cce38ec7bb8f871f4e25bc49182ff04160bf415e42cf92a6247471a82d7059e259438189389c77070406886671f2e0dd47d34e39933e25d4494895d0592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39a04ac133002606f40e08159012a10cc0fc872d204609a4800434583120b960268b32812b025421880470ac60d1463682e4868b011c2f2814b0ac60e2c04a84310c16182417286af0e2a1c9c07a40958862011c2f2814b012a158c282838a812b004c0ac813304b2011c2f2814b0c1610cc04a86bb03f2159c5a58096812b10cc00981590266096402385e5029602541c584d5012e07e204ac0470266025421884330026056400680650ace169c0068065037e06f4116801302b2003403284df123d0b469bf838a8313003403281bf037a08342ad848a826706f40e0827f012a0034218806502ce011c2f2814b002624f44a088a311ce24341a3855f098e04cc106891b05aa062409888a7277a158c04b838b09aa2f2c1724189923625040de831f031204d44a386b3129e18ec60a4189837a0622099c013037a056409981899c22185c70240958862059c0de81c11196025413f88c4812b233c44d84c7117e003403285a1012a08344618189068a32740df839705a202540828dd710663762172c1bf001a01940de822d038209fc17289251186246c45081af11ca012404a8de085cb06f4006806503120d3473f86171c7902760e081bd04fe06fc7528ef9013a348c77541a985ca06a22a3c6b502b5116e0de8edd0c263ca2219c3b30aa623aa218c0470bca052c2ca800d0022312c1f0cb05008d059e577804682a3003430284950845011e023816702960f840a8860b0c1206946528431094632a2218c6090c0a30e40d34047808e052c1f0838b02a2182c009860909ee142c0d38ca507b2326a1c1c69d23ba10c488d427b802607041c083a1073a05620b3c151008e052c1f0838b194a18243058717034e0f641ee83cd0e3e10cc009859f165a16a46dd8daf02ce181436f827b05ae116a13dc011037a070405d827b012e3b5a0b3c6050c161b7c0a58013002206f40e0854702ce15c42b686b102ba4ddc575827b012e0e0a2d4c6050c16069c1e686df079e0f740a5838b09da144c87d8b7502cd167e0a8860b07c21824652871f008e052c1c580130b2e14249ba44338c12182c0a883e1194a1c7c0d2804702960e2c009800d0c0a2e3468493748707004405c81bf0b3e3b5c21983830766194475a443391da24f44c3898d1152131c09a85ad009210ca2cfc1bf11ae232c2cf88ba8b4306cc0d8889a85cb003400882e505b603c22cfc3951dad15d60e08299052a36822a9c3b312ee23222a5c1bf1b45151e360857506a2059a1f0c1510c1618240e085e107c21c541e48c3e8a23062445085a91185137e0df81bd0766156c499892b1142239435280951d85122e0068069037a230c48f8925035e22840248e8287c3182c30485e10e3d0ece288854711a90e0e0df897912da0e5445d4337837a3612023c3b302a2011c02686050bf2182c21786df079a45ca16bc1bd03824cea04ec1bd03823b7c77c82611e65025e04e8097128507e60de81c10e5a3aca081c1bf03820e0a023c6050bde054430480470cea19cc24b8a82808f0544302860b0daa011c1a88167037e004430481c10cde0b5c5ff8513079e0aec1f283eb0206134c230843d0bf217bc0a5860b0c1207040b892c5070232a2081c1510c0a182c36a804706a2059c33782d717fe144c08181c1079e06fc15d83e5110205340068bbb0022182426f806707021c7c2d080b907c207e40d7833713c219844ee41f9837e06f40e0922d22fa47048a08e851e5e083c12f81f887c3004405c88f3116226bc4e389c5128a025431a8f2e870703ac0a642d787062ffc16b4383837e46240de914903820f3c0a688810206030c9368211114224c40d7891b09a6167c49342d7801a004407882d686a306fc1e68a7485af18140068bbb037e004430481c11fc2473491c9189052225844ae8405090625643dc925282cf0b5c46089d2808f19bc302860b0daa17bc0a8800d0c1206f4023820b041a019426686730206059c0d483db067f0f7411942d791c6275c362898e84170f344254103837e07041e787f6808f181430586d5001a2eec25c80110c121bfc1c18103099a134c339846106a2011c49b88a1126224b449489270ba60b6436186610e7a48e492988950906122a023c383020613341a886050c161b540df81bd0416277c4e888b711b61b0c16a8047067e390c1088e5084170e0c08184cd06a2182430286730852182c36a82d70c6e152c19f88e104160f84469433f808e0cfa2a5c8bd116611b436183e18cc249b21a8c6090c0a19cc4f089dd1172237449989c7008e19841a841038706154c081834d866e277431c89b2866f18dc31d89b082070e0c2a981890c0a182c36a8e850206082e46b88e10d862372081c1bd1c7a06fc725820b0382394c302860b0daa3a1437c84b902a20cfc4ee89d3117226541e6833702060f84148834c867f3a1419f88bd0d8622ca19fc1bf1d0a1be419f85ef0972054447183cd0a96030c0d445538c0a182c36a89371266228449688c3035e249436180491d090d460df81bd1c7e1d0c7274167801a06fc00881bd01e21334448410386a20b54081854b0f16274c146855302cd1616023854a8267239c49d81331189025e04e809711cd0d661ac8584913b10f4033409d913a025404e489d913a0264478472d8e5a097c1308ebe894b06f40e08cbb094922be0a789c51326) (ReplayFast.packedGroup 6 0x1a545ed854885cb0b141d1814485a30ebc173427d809a0daa126c05b008e052c00985630a4e1a541fe84eb140e2d5c2a482c514420512119c05b008e182c304860504660f2c1e286750cfa1c7c2678da707fd08ce0238013046609f4622824d02b909f600681bf16c601a2126c0470ac608cc009907b02b2052c17383af090d08ce023805b0296004c0df83ff0ac6149c1fe84eb140e2d5c19d42298702051202dc05b07c6052c243805b03820f6c1f1879280b7070402d83dd07ca0e0402d814b07ca065630586091935016e02d814b0c1618240ca8389078a326a0d7c5db033d065617e805a815306fc0e085751d2e0a4c74c405b8152011c02d814b1689059e0df81bd03820b7411483db0575044e88a8291221103d6134825f2389031e48080c7114502fe1c5859526fd02a6023814b00b616542f184cb05a1016e04a814b0c16182402d85a307b2121c70c4097837e06f40e0827d1eed016e04a805b012e2ca406440978022025400680f7016206f40e080a9012e004404a800d01ee10ac05f8375037a070407a40bf837a07044ab80bf052603d67cc86191ed502fe0df81bd0bad02a67b681a91f1624e41308fa480b7016c0088095001a03dc0de851302cd016e02382e50466052c2438095008e02c404b814b028a032413d823301ea0ba430281bf037a08ac1af830b001a004c116805b0846004407b85290c16182438e8577017e1e0c26b8113098e11840ca8e67115e0d341d9839b0cfe1a74054904c817f1814006814b04f6108c3c1814b09ae044c0ca80be81eb1814006842307c2032400880f70c1606f40d780f506160cdc18f88b5179a4b145cc4233812e182c304823307521c5a05fc0110c1206f40e08461017e0d341268575127225742448758849b06f40e0824c8467052c0238097028a0254064827b07c202c418582e507c60f940de8605046606bc07a427b8aca136c1c54145808e182c30485dd0e3d03d60df81c101ea15d42a791bc81eb06f44ab814505de447a04bc0950162011c07a827b07be144c008800d01ee06f41d080bf1b72032404b8ea70c323a521d0c14b002600440e083a126f20e040ca83db017a310c26e838b0ac6309a1efc0f50bde0da6258851284f7052c13d8a21058909ee07a8047029609ec5b4838a84f7135428940f584f6003407a8011012a03dc023842b0192135c1b482c50f050da60a58a208617254c4ba80d1120909ee07a83fc849b49ac8de913d049a49a2080c01302be0c8c1b440f58162025407a83e507460e8413d810081eb011c04a80b103820e041ed83dd18860c2c20d83f9008e00440a5860b0c12118407a83de885706f40b3441b8022025400680f70162052c009815f02ba065420d80bd09b61da220dc4f104f50c2e2b28011001a03dc294814b0c124ddc080846709a62c941fc838b1602171c18580c9023601741b4c4331fed0c2e7de87711f8d0406008800d01ee02fc2f880c9012e3a92058c0470296182c30492d9020202d405883690aca136c1c585dd06161c7a1f0c907131603444aa4369a5b2040405a83fc869b2ddc0d4895c868b24a406888fe8203011c5b4810085af17e43c141af869a06ba13ecf6b05263da20d4c41b085504061a283ad037a070408082e304f9040616b836902020e9c04a8151008e052c3058609038206a41c585dd1aea1c7a1d3c04702960e5e2ca85e310d20e2a1b4c3450e0602540a5800d037e004430481c10c0a0b5c10b8c010ce9085e07784ab1c3d04061a283ad0e064b6404881bd038222844bd893109920b6404a88ff0dfe247406381010f0e22345518ad1126d05ee0df81c11f0634847e74151837e0704008800d01de05340de87a302f6085c0a88ded042237ba1a2c60b0c12070416b8d750e2d0b9e30586090d9a1c5a073c0e7001a019c00880ed02f60b9c48e89310cca24a2173c34d02a10b16023860b0c12177438a427b808e182c3048b250e290326064890b1162031c4ae41f9921222ac06389568353003444e417b819215d44ae41679fbe18647bb4151842e37e2073c00d00ce06fc0de80e7069a130489e40e7801a004407688ff114224740d789e6812b011c2f280950bf215943c14095812a011c2f2814b0cde0e2a04ac167008e17940a5860b0c0a10c404a85690716039c1f081510dae1522073c0470bca0254218800d037e06f4026836900ce069c1ee822a812b0254073817b074e052c0ab937682f710c41ff40e7812a039c21880470bca182c0098609257a06a40ae9175098e1c7a073c095086205ec07341a982960f2413d937882f7011c2f2814b0ac60e2c3058609098e1c52073c14b0c16004c304815d26f21c5a04ac431008e17943058011012a02ec05c80e702f606a435e81f905ce29aa0fcc433002605641a241a9808e052c2b18479071505ee0738011012a02e405d80910862059c02385e5037a070438183ad05ae09f416282e302f645d426581a882f7004c0ac800d00ca06fc0de84330ab6230c4908931124a228452c8347098a2ad2073c011012a02e4218814b002606f40fc87210d6205ec3ee8547259d025621880470bca052c30580130c1206f404a80e7072e0c7c45385630716122c38e84c7a55603d2245c14b012a287c1cbc09508620e5c35a83fe872f02540fcc0e70c16182438b4133899e135423040e78382)) (q (ReplayFast.packedGroup 6 0x4cc0ca8665183a3a9205cc0110c12118405c865d017902e604b8287037e0b3405c829302f603d63078f84817306f40e08f6b1f1e3e542e08e98813b0a1c04a804702961824302809d018e0e2c05c86090c0a19dc26e80c8818f178c33e409d8aea02c4023814b001a06fc0088609013a0a4406385e30bba2c048b58189230214fc29c85b519823662063c09d0522044c2ba80b1012a052c0df838b2302098448080c701a213444a2409d822615d40618287015202c404a814b00220704082838b0222134426580bd018e03d404e4111838236840898575068a08448de4105838236840898575050e02c404a80470bc605141a281dd041e0f8472b8105120203444a241058192030c0e080f5013a0714185811112a102a60588095008e14a40a5800d002218240e0860502ca041414380a90bde178c2ee80f716023534289817101920ba408d805f084606248d691c52346120c4e289450caa20d20c4c113037e0a448c0916b22c609842418944815304141438165012a011c294814b002606fc008860903820e2c3b781a901523094580857704d2025c0c482d10c2e3e52168c2930c2e3e120c4cfd71f2e06247e342698026004461281a9050e016c0238529037e07042ba811304d236848dc802b00ee2f0400f88fb013909a61488d992302062609584e9271632ba089c575037e06f40e081128153052c1c58047017202a2099c25f04d23e52054c133012a0414143814b07161dbc0588165008e00440c4842904f6134c06480bd012e0b340548665128a11b404c89b8859b3f5c7de85c1013908a61498fd68313059404a810502960e2c023805b016204cc114818884fb0f949bb42298c0a003421182cd0e9a0a1c0a5838b0ede06fc0de81c107fa11e411784d70192129404b822d113e065401f80650456242c458876d06a64b3c1df937d131625d41a183910ce10626143876f12022514068866502e3025c30b8fd682670254082814b071602c40b28047026605c40c4884307f90626143876f0296244c4a68b45001a06fc0de81c10c0a27140688097032a108c21d822c82e30a1c3b7800d0382181459d84d509a6135c4e2894d084603240ca80968267052c1c5804708de052c0088609168a1182082c0b1008e052c00980110c1205c40828c25160216441c58189026625920c4c14b071600443048b01127206244ae894b09a2256c45280bd0caa026422d418982960e2c00680110c12181423f846109a6108c2a14105812a05c448180b11272059402386ff031217bc2e585e312ba25ac1e18d4d12ca144c16984bd0e8222549be8a65020a2bc432a895a820b06fc0de822d007e0b9416285ef00b631ec0488105114a0ba411583db0451062605881711272059404a814b001a18141c5876f0312136c26b84dd09a2256c4b2895d08461954119c233049a48c42429214849b1224241924a846706f40e081951ee906263b78939001a06f40e0860503122cec269895d0192108c0ca8f771ee212047b74195832a3e341308fb2832b06541308f9709023e3a0cacc331fad06260df81bd07fa10f4116417182ca06fc0de81c105ba0cdc15d4165812a011c0a5800d037e004430481bd0c0a05942f1838b05fa133c33a82dd24ee08aa0b2c0950c1218145b686090c0a19cc33e814b001a06fc00881bd05fa08ca05cc59510d1016e05c817100b602540ca815902c902e60de80b902620c7c02385630ad210cc0a5827d26ed02e605c827d02e2016c04a80470c1207043028189032a05942f1824c84fb0f6416841898296121c02385690ac602e40b8814b0c16004c304871726f21d440ae40b980b6011c04a8171032a02e413e815902ca15942b38189037e06f418d833787b608aa18dc171008e025402d819502b205942b2827d0172159c0c481bf037a08ac0e083e3070105960a5800d00221824302838b05fa0d340df81c102c90bf624b8667042d09f605c819502e2016c04a8047029600340df80110c120704302856906ca2cdc10b87050cea05961e386b882b3011c30486050bc60b9413e8228817305c40ca87510026056400880b102e20d9445680b90296016c02382fd02ca0c6c6d387051b3a305c3a483fc8637182c30481c10c0a1c541d1932316690596008800d0296025402d8013008e0b9c0b88365115a085c17e860b0c1206f40e0860507322bd438a83a30702059419f42fd8026056c0af836118850b9e2b187cc832b05c40df81bd0a460652119d27717a906260de831f05d20bac0c44171837a05c4119860b0c120c6c1d48c430e2d08ce1f183db03820e040ca417180b6011c0a58609038218140b8859504660514172824d8d5619f2119c04702e215940a5859500b61824302838b09b219ca0b8c14b02e20f941198487058a09341c542b98bc619ca126d37f008d08ce0b883eb046617bc2fc82e682e308cc02d80470296182c12685690d2a0bf41ec83e305ca0e2c57183370a820ae49628170857300340338799021e0ae21a6c675099e19f217ec23305fa09320cac14b03290bf602d80470ad21a5417e83db009a0cdc1148548866f182c30286d68453070411442fd80b6011c304860505ce0e242f1814504fb0f1c33e424d8466016c02380130c1206f4302827d049a231c2b182e70bc6051417286870cf9093612683fe85cf016c023860b0c0a) (q (ReplayFast.packedGroup 6 0x9022adc0b10eb5156657483b5075207622a9cfc71f961cec7e445458a8a32cc8c645458a8a0dec8ef454f87520ed218ec31d074b0e9414044f58a2e04b427a44c58a2a1a4c27942ed94d60bb426245478c421a5c6aa86d48a8b0de41ba91a48a8733945d083e30752338a29bc5390a66136c2a185390a66136c58a840088bb4ab4185845c8833021c0a38537002a10645c74543886a0ff22a0c2e30f5514de23a80870c12052c2308595171d14c60a38cca8a5f2e8c1da45278a2e21ea291c69319ca170c50445058a2a282427f879f07fd140623c83fc89ff143c3fc44f1886a0ffa0dac643255a00e40458971093a06d412f85dd0d3e21ec08e44e9887a0e2a26fcc3b1412367c508411d9896047451783dd0f19136e2398b3889932cf46c48c08898f022c54c44c391120e2a260c48924f22b7225ec6972589126e21c822e883f09940ef430b8b1a0c2a099c49b0c3a18fc09992ad097a00245d384610b1a161c58f838b0a66107a25ec86f0936187421184c1080104ce24d861d097a04cc5d380090846130630e8bed163d04ce25e85b7026618745f68598897b126c31f845d026611840048d710bba371a099c49b026613040048c25260e162c2c8863f08c2130c1c584bd14f513165358c8907ca315a261c61d0bf213542698c170a8a107a260c49b0c3a108c31f84c108ba134c5b644c1893618742118d710aca18fc2c884c28267003c0058bbe817302e474c81331ed512f630e849b0c7e002495944a9843a087c1c444a5843a087c6a98497862a0e22146cd0f17b908661ff925b07f905a62b09355051a2fe410c8168891717bc2f5847d076a1644321871e85570754624825905f627320f4c32b03d10a76614856b071509be14e82ab04de1bc46b5410d87122ebc0188089021a323a243c07b18e1088e1958375076d06a611181a888db0cac1bb885688b704ac22cc52d1b1d115e0238456889f15a44f244458bf217bc9478b98887702d451b44158aca150a209c07905224b4431740a588d2061c00e80a4828f002c00784750ec62e3c0a384150f6a104c5c68435093a1264681838a828f002c0a3860108b211121b8c071003a061c27f8501087629dc02b800709c61bac3bc8cc302fe02841b88530887701c4219c01d0f1d10c60078763171e1a7c215cc290ad6106e250838a87e31d8c23a84ef18110f7e285853509e50f1e005839b001e108c1b78b1f07164dac22f43bf8c864dca1d9c2650fa10e9e21b853308490e8e24f838a80a7014c55e43a180fe3dfa1c0c3811ea2009c6f5438180560e021cdc4370a6d0e6658281a50bce109a1cbc36517350e461c891f70b0647821c8c57f0b0247b21c6c3dd06710e060128e1c86d7007402b4369890a4a241a6c7a126c90d16234801d04b90d0e2bb8be8867f344c32b433786622de218dc0811931058619e816084ab222c12a430b8b0e0e2a172c07b05321f6216fc5b70b9a166a169c2db05be315a168c03b0c4a0b365528439058a24d421142c597fe1c6a14dc3c105350ae6312877684f7021c47d42698ba614ba130c02d0fad097e24e929e849700e4125425d8252308a12bc12918c908e603f8c06846701e42d7421b8bbe2a42108cc6b0ff906be1e181ae841f176c39f41c5825226220d4c03711f1065634c87b2831301e4436417b8ada15620b8c081047502a630f80a882cb12a441341598b6e252a0a8c621199d05160958238822736dc693411189b6017c69b41058b1e1c3c56f40b18016003c07b80ef016244fc51741018dbe1b5c62c8b990bca159c1c540c78c8e1a7a058c00b001e2afc52140a98016003c62d82a907e219041018c6f10c2095a04ec0271955025623480750afa4b7a033c5df089d016e12e8284808f011c5b4805b00ce0e3402d83a7020a030c04a804702961824302838b028a02740638b27019102760df81c10221019e02d83a709aa2ec202dc3a7020a030c04e80a901620254023814b037e004430481bd0382181437f805b0716177416282b91602053448e8939120625744b280c90a2625ac10d84bd15a2225453286810d06195431b895b12ce454402688170d62040202dc00d0c0a0e9c2f78067008e016c60b811309a6289c5048b9482270e9c2f78067182e181402d8047001a044a082c04702960e5c04e80b1012a0034008810502b2019c0a2815101ee0f1c2d14151837e06f40e0814d1272144c7bb8fd704c23e5a033c09d015202c404a814b001a06fc00881c10716059426984d700ce03bc0a8814d12390596006801102ca2afc1fe41658c120044230800d037e0704302814d127225744ad89650caa1c6c1194159829616cc08281c10bde05141728be509d904160a5810502ca13541c5815902890596082805b008e052c00686090c0a0ae460b838b09a6044e2118a110a81041604a80470296003400886090c0a041410b8113057209ec1fe411380220254006810501ee0adc0a58217038213741c5814505ca0e02082c047029606fc30481c10c0a04141c581450572031c088c3c7183104163048605071a19ca05ccd6504be0984751409d808e052c3048605050e0e9c04e80c70b6619da04ec3a7013a02e40088095050e003407b836902e102e60088095050e00341d380f7013a025c05480b1038218142f780b909aa134c26b842300ce054448d89291262) (ReplayFast.packedGroup 6 0x34302838b095e15a42b984248203025c37a805b02960344080817506f2141c0e080471f36016c0df85e7093e0534173857502f2240a0bac05b012e034408081c11b42011c190814b037e2694996838b093e05344ab81750b021bcc8e74175837e07042d791b88203177c0d140d1808e052c00886090bde16645dc409780b6052c305801323b6065c034c60b00262cc202dc0e700d2011c0e08321002218240de899f012e1184232805b12ae05d406881a308e2040433340d1808e0704190899f012e0044304846500b6255c00686050026178433e847722ca03447b041a3808e052c30580130b32476c1c5410184b2003430284270022182423081bd038211c426b84d302021bea0bac1bd0382113c23884d704fe22ac49f8101819602e202dc6090022025c2328461038201a40df8605029a19cc02d84d5089d016e02381c10642268c0098011001a182404b846512e645940d681bd037e23dc4bd893f029a197c37a860b0c0a26b416487470786261436f86c90b8a0cb484b90851132096c193805a812f011c0e08321133e01a4305860502ea0bbc28189a3135a025c16489850dbe1b246d2409782ea011c177859d002600440e08321001a04048b2899f0c1218144ab867d08ee034404b86191b563f7a0bac069034615a402381c1064226940098011001a04048b2860b04d249dc116816d09f2054c0ba88ee82f7011c0e08321134a1bd43058013037e1d0497d87010d820cac36289ab1a2226a40bd84f88347004c30584fb0459040602381c10642267c305800d0c0a0b5c0648399160a068c4d183cd130a04041ca8da482f307046d080470de605e44b142e785ce1bd2164c1bf0c120704302814d11ee49dc6d8867284d3011c0e08321133e182430289570cfa11dc0688fbd1fc60dcc7cb406980d2011c0e083210296004c00681bf0022182430282c909c20b5c073916d133e45941ac89a50b360bbc2df89a3135a155413489570cfa03441c74269837e07040a682e10cbe09a44c243598026004402381c106420b5c0069165133e0d644ab80d107063e6c2c18f8e8707011c0e08321133e004c00882d7001a45941ac895701a215dc1c183731eb10e0e4cf895701a2011c7b343598aee011c0e0832105ae052c30581bf11ee05dc47792c526ed0c7e02381c1213e160c85642e1837e070417042ef808e052c4ec42e7808e070487e8377214d0b863728cb685af182c0098c37160a13ea164c069045b011c2ce81c10642039c4d281370b0616048674137a1b615fc8734117838226f402381c11a7d039e02386f50382039c1bc90ac81cf0dd437a40c9808e167437a81c1064206fc6888da106ea2692034c6f5008e0704190860b001a06fc00886090c0a039c3b2842701921b7c0348da111760dd44d1406980d2039c08b40c980d2011c008860901ce11940a585990bc218142f78461037e07043728cb7197e19f42898f61019211d408c4117801a181402380110c121d9421381c1037e045c0a6867305c232fa08bc04703820c8430486050cfa045c5d4895d12ae15142448c34822f1bd402381c106423d8487e90a706ee0a444ab4069808e004430480e70eca11940a585990bc2181437a860b037e07040348117026e19cc0a685131ec208341ac86df07c20cac87d420d837e424a09bc0110c1211940a5804701ce16642f78bb0822f0834034c04700221824073800d08ca052c2cc85ef08c201a409b8475022d04de288800d00d2011c008860901ce11940a585990c12004423285e10bde06fc0e0860517da12c40a68513019237f2073c60900221194230858d09b6182400884650b1a1184023814b002600340df81bd0c0a17e435481a5026e1cac173850d114e05742b3818b1b7a01941c382c916da08b4258927701cd04de304801108ca011c3058013026e142c27b85670d761adc1d485b8826f0704302800d0d52108c02381370a8a1bd43058013037e06f418f82d709ee366c2b682ef07061b5419d43838e46262a16bc609002211942c686a905ad04de302800d0d52108c304801108ca1bd402381c10642004c0df81bd133645b44cf866f063e0e0c4b78405134613ac29a89a1067604dc32889848cdf17e437a804703820c843058013037e142c27b85c71342159c19d86b7130a4af4328813511dd199e13f893e8ccb0ff40088609099a0a7232ec60b00260044304885b09f5195e023814b0bbe166a32ac14b07fe10042b2879e870706f418f804703820c842a2838312dd0276017842d17e2027231dc29524fd18e62259313270d103e016840e8137026c0c04637810208fa2f8c6d5194e1b7a16dc2db26720aea2f5c6210d2e1b521d7c3af1b7d175e51d83fc8ba7146c3b145c78d2e21cc2c684f88b830f2c33c43a3891e0e8a2d9c37905ed106e248841a88bb0ff42008a9b0ad611021fdc3fb08b916be32f85ae81db03b42f384ac8b5f1cbc14c8c2a8b0f180c3038676898736647e343fb8a1210dc1fd445d8b0e4ab422e84990985161e29b86010c0e1004284850f07fa10d42c3838b09f6126400584268ac315845c244ef89de0ffa2d6d2450c2249422bdc5bd0af516a62c492948b4f180c2a7842f07c60d8c5be454f8c062b4c2a786b68b430e2c2b3856d1711167e01c84208b0f1424185455b8482161c30085e10ab5161e4b885618c02)))) (q (q (ReplayFast.packedGroup 6 0x19f41e0838b094603842a68657115626940d982cb012e2614577854b1346314c1a0804d06ae37444d482f3017225ba04bc04703820c8402889ad0092181430480690cfa016c2518657134a173c4ab80e111560b2c0d9814b162e20241c5854d078219d43a3865f0dea06fc0de809706560c9c0ee92fb1246224c44c878905d64d5414289a90dce0c0c115835f12dd025e02381c1064201444d680490c0a1824034867d00b6128c32b89a50b9e255c07088ab0596202458b865f0186052c009829b01921b142d089a880d3011c0e0832100a2016c075899f01be22ac25f80c300260034008806906a2152c105916d009a248c4d482d50b0901a602381c10642014402d80eb01be003400889851896011c0e0832100a226b42f281031345014602381c1064226b402381c1064206fc02884b30026004402381c1064200348b283c30bb6012432f805b0186052c30486050d921b140d789a313521d3c2b3804d112e039c10b82fd01c60e2c2ee8ba702f501460098011008e0704190800d22ca0f0c2ed80490cbe016c061852a8093016c02381c10642003400886050092268c04b899f084e045c4d6806900a203dc4c286c921f6432c3308405134e266c26c8a8680d3011c0e08321022e26b402489a300d20bcc364804d0a962612034c117008e01a40e08321012e267c87d81a7079e11da034c117012e011c0e083210092268c305801300d226144d686c9026e178427d89a5220216048724137808e070419080491346025c0348985022e26b4364800d0c0a109c4cf86f5002600440de9165210a0cb488090cb0dd2049c03e840724fe07340e789cc80d301a402d4117812e012402d860b0c0a1b7c034c06900a1025e024860b0c0a025c36f804703820c8404b89850092268c4d681038d9216d205cc74b060e0bfc3f64097809201a4024860b0c0a025c3ae86d5013301348b94097808e070419080491346004c008800d22ca175402d80c3037e0ec41ee83cb033e255c3a78897067626b44d185d50d824bec3318a01134d01a60df833b0c1618141e686d5009a0cd2028c00d002203dc1e585a28093011c0e0832100a2255c02485ef0bc617944cf85a3135a0f74034866109da269a034c04703820c8402889570092178c2f285a3079626141ed89ad002600440069165078617742f6860902962c042e5805b018605ec44b874f035d012602381c1064201444ab805b029626b405c838b0092267c03484dd021e269c0b386610f46248a034c04900b600340088c4a8093052c05c838b0972011c0e0832100a2255c4d6874700b6030c009800d0022106c2ca84d1099e132c081859b133622ac4d3899d22ca26940d982d90b4a176c02488cd00d24e8c2ae89a9009a05dc47785571a7a2682034c99d037e06f40e0809905b624fa024c1b30abe01242f489c10ed90146028805b001a0a1c0088aef01ee039c2b1814b0b2a0ffa028c28700b6011c0e0832102960144466856900d2039c2f280970715039e0a5800d002203dc3b785e3071501a602381c1064201a44c240d1a3620a4c9294051808e07041908051130902e62b18654812f011c0e08321135a0a1c02d814b037e025c2cd89a51b9611dc331899f099e269a04bc00d00221824263849109ae03c2028c3b90a521bd402381bf037a07040348da1213241c48498127051602e417b87e50c321a8c84a8051012e423205cc1bd037e41c41a381b102c61bd400980110c120bec183830505fe42547f3828d0172057436080c915ea36a205cc1bd037e41c400982fb060a14647f340698a5206f40e081e100d20a4c83986192152025c0e08047215a0c840a590a10b02359c4d240978c16004c95b40698dea011c30581bd038243f48408c83214e01f40e586a318e2014401090e1258a3fda02dc04703820c840df80e700b605344ab87f30aea02e4849405b80b6052c04b859500d2123c49a409781ce07040df805b00d2025c24f814d008e0c844ab87f30aea083405cc291214d025e034805b008e182c00980970cba13dc0338664812f06fc02d81a5029601a4068838b012e045c37282e10c120044023859908c6070419081bd01ce11d4605827f03f202e449f41178296182c302892f06961b6a04bc14b008e166404b86f503820c840df833b01ce26944c289a3117616ac19581018b02440204bc00d00d2016c0a586051ae212345eb8a7b071501a602d8657012e01a426684d1022d01a602d814b16ce01a4064804702021bd40e083210c16181417086df01ce2fdc2da4101820201a409b80c880d3016c023814b0c16004c0348c5314b612ba09bc05b0cae011c0e0832101ce255c4d2831f05223d642c18f66822f0034032804703820c84009801101ce08dc8b6899b009222aa080cbff00b5025e02d809702022ffc0ba4101808e016c0a580970c16004c08091db0716133432e806707f9040604b814b01a2141a04bc6f5012e0dd402d804703820c840a581bf002218242f185df0bce01a44d189a502ee23bc080849f08c605344ab811709c626840a984750321045e0df81c10b5e130a080c04703820c8437a837500b6177c4d280690bc6049c3058605019204041b985811f6e088c1db8c1f2481040602d8069008e070419086f506ea177c09b89a4812f016c02381c10642025c0808657022e039c4d241758296) (q (ReplayFast.packedGroup 6 0x1a5c29e8621099e15dc6a884f300162e342f844cf8a7a201423f8d83182217aa1a7d08f099e0d3c26c908f00f6194c40e84dd0f62183c26f44dd89ba423a26cc4d9211e133e26784dc89b301ec329881d09b2137406f861d00f6110c504846707aa372c22544dfa302282423383d489bb183c3d644cb8fca1f5426544d980f6194c40e84d922f6037c504861d08ce0f548bc44d98c2a45da267c26107010166242805889970ddc3d444c98c0e2b821d0c07b07410dfe037837e85df00ac17741178256045a1f2c5150a45029603880a4878f18841e342d387ca0b4a263c3490bb10ae601d82b883f3142c0fc4137826e303a261c46f080112fe2e1855884571894115406180c22ae225cc47308010e6e310839a81ab01ec06a44b380fe160c40244af9c4200947aa43df80fe04a41ef44ab892a1c6a248c6ef0d75123e0448cfa891b048c7f944778c1e47c2238c6111ff103b65ff80ec85ff0bfc8ff446588ae3cba227c039251910c68f1860f23c910ae30c90ec884b49e49668424884f342c22b8cdc884b12045a08866884738c422b8e2c883b432c22b90c8882b04948154413824240a2204c07d00e23bca0b0c20902c1101e824860f20951016233883f142d0fde30e816887c3120469d43df8ca6207469d43d5890a4e72145cdff051638021e9cf5d0c223d8a145c32b0516079a006c61d00190e3e3af8739071d059e31792850656059c0f343c39a4a46c20eec62103b90f0621c83fd11fa21ea1dfd05508ae415a1dece850c1e3a221ddd0ff0c2a43da1dcd0eb0c1e43ca1dbcd731e5d0ea6738860f1ce50e7622b904e8733115c86c439590024a640c4429f853e328c1c4425784ae13f4200846704b90e3e1958c2102850e1e19292c0870701fc03b8cc680931a642c9864300910dfe015801701f610b410a804e86e73fcc1afc60f1fe90d6e1fb8b8e86b342dc30790b486a301e431d434b825e06c21a3d07d06831844841432d9ef218447b9430986060cb20f4c30903d10bce16682f2865f3dcc3078f74865b21dc83f431f9b2a449a184c6a324f214b456b4307860641f213ec60f2145046e52f827d02350c160178be314ed0c0e309861721d10bfe22b91fa8207040c53f42fd80e201dc75040b5816a312a179c4db09910bbe03b8cd285d700d40e542e7a046183c81041b58c8625c42c8849d170a00e40da8b1f08410b86038807d00ee3a6216dc475098e10c216ac0271be50b3e16782d485af00ac20942d5971e11d434f83f717e90b3e0438b8f0ec61a7c5fe842a821b04345d7837f19f50b3624c82cb8b220c32164d25924ba2f648da42c580620052157c5930c860a3214dc12702423faa146c4df098901260078aff177211cc02483ff1b3e13ca145c41d109109fe04482af16bd09a6316866a84c3145443d425b8ae21102125c42908ce1f2211bc481149a13f42044179806e05e2116c57d100908ae01d8ced1af21f8a111cbc50d6d038e071820d8d2e17cc2f6859b07bd082e1ce871883f31a5c1ef86ed16c1078606f853d0d2e13dc28485f083bb037c29e8697074e17c2026c04d00a1039607283fe839b02044169386815f2ef4648400d801a02ba0e5c00d0a6105260068148838f00341df41c1801a27ea0dfc00d1a9106f600693c28367003412541b1801a2a320c2c00d030906be0068d80834700346c54197801a2fba0c8c00d254905ee006868482f300349514015801a00520bbc00d0c1905d628a8dab07ce148c4ec4169806a0b3206fc0df01c1059e0e3882e82c719b43e14161885236320aec02b090d056618b8c0f045e4c5c09b4153973210543c14061862e303c1178061026d052e3108439006a1094162853f0f05045e6208116826f14940b08400822f0514081c84710a103ae4f188470f1d039e195882f18e20bec3e38c490412079a071c51514121bdc1ff40e18166131450483a702b2109a06fc53d0a7214cc28a852309e20e2a064c02b1a5102fe14c82608173003466540998b22162c1ff8097887e13a2034c0750865019628a8a0907fe119c214928080b710a45084051981a0192026c56f0ad60192024c69908fa14545114047865e011c92284832451011e24484852425004e1bb8a2880230cac86c400d801a184c008400d801a1bd402381bd0382337a008c00d0dea0dd400686f5008e07041bc91c2801b011c0e0832100d20134024805b0c16181436f805112ae0adc5e7804703820c844d6805112ae01a4305804d0c0a1b5c36f8567130a0ef436080490cbe016c061814b002600340089165042e176c07192fb133e225c3a783ba80d3013436080490cbe016c37a804703820c84009800d037e004404b83d307aa01a44d4809915de26b48b280510bb6255c97d82b711264d5419a875306b60d5c491916d12de05a41848b928133013430586050dc21b5204bc04703820c844d6804d0d82012432f805b0dea011c0e083210c16004c00681bf002218143a3805112ae0adc03489a90daa2bbc8b281ad0bb60f0c97d8893111a4d5419a834106b60d5c15e916d12de0c0c5c940698092016c02381c1064201444ab82b701310146024805b029618243028287101219f4255838b059e012402d814b095601343058605017e1b52026c04900b61bd402381c10642052c30580130c1206f43028051135a01a44ab8b171012) (ReplayFast.packedGroup 6 0xffc3da85bd06060e9c06e850d0b5a2f6401040dd87fe13f428d8cd1084214a406e882b07ed0e9e89b911117b244ca068c14b021e151c19683c1087204a4006816907fe1804301861d09fa034418183a71062139c2bb871f0e2a0db4184828b0d6a0764624825904120fdc65a82f106563efa1fbd1a90c1e46aa1d3c75f0ed61ce41fb8a2d074e3e3a068c1db029a1674190854b06f2160468d80d116fd152e8d9925725063f022a3c10f05a213a229fc60f23c512560158d0d147a20ba23bc3790f4d0fde8888cb922650f06087800d05cb48ec307923c821f0f041fb800d021e0b2623b91ee821f10e4006830902960b9408784950592183c2a3853f24c1151e21c8309001a052c172810f092a0b2430791b68a7f00345ec9262892b00345498538821f05a4300843907fe0ff42de803501122b8423e85cd092a043c62542e5801a052c21c83fd15260b9492c860f24c10b96233853905ca14f67e1860f1f890b961ea82e5102a4a146928aa70c5a497229cd16f0c1e45c21a6c34d1a75079e39c875f1a0e079a284c1270b6513a6284916683bb15c42f8400d801a00e40ee84e88a6f1b8c95445358c1e43ba276c08904ea041c4e544e989d213b41af45338a621854796801d20b914c6794801d20b114ae30787848a4f428c291c60f2149146639d870c89eb15c42a744ab807212aa1fdce5f0787183c73040d981b2029206fcfd30c1e3f6a006c00d0a6e0fec23a83c309ea037a20bc60f21e101660158058872f0e5c98a4021a4aa1844923400d882e0084006828a80430084276c4ed0611105e00684170515144628892468a2718448f445118c1e4932286d1af0c2246a206fc47301be0d7a177c019042a0bba284c60f22d113d629b83fb08e64ab42a383c71b060fe42e340df81be145450884370b4d110e5578b3f09322c7a1e1c04916590e9e1e191ac865b01f403b8f8e8517435c30890d082eb05d400c801d1bc90986286850883c310d4280418d831a006400e8dd8831b382400b8eb4801b13a400641759d82005c70940e19d62005c7034059852205ba006c00d00431a5c29e862101c20784005839b0be1007e17882591d39006e1bb816e801b144402c800d00360984293832d00423cfa00dc059001a0014000844309ea04b400f8175065a006c627828b1be1007e00684f5003e110c28c85130c4a0e9c0c644f589ea37b40108de889eb006c00c8f40831b2b1c0c6847917160e2c29c84f48a27144c7b4401f8a46006c00f8dd28a4737b400b8e948a3300ec5158513803637ba02cc0590a2313b41af450d803200746ea45099c06141e00b8eac899f47fc25ec60f240d0d3e3079158868f397c00b8f0286834614307917e85830064725860f1c99073e0e78de7003a385a0e7c01700323b120e4c017003212f202cc00d00b241d400d80211c42149c7f5405980b207240e78261068d073e27084431c36006464a817506bd0726010801b03923fec2938e3083930014000832b0392073c62a81e680b30164838862520fa037c1a040598036016471982d12131016600d82c100b2425c1688e3080b3006c02c8261069d016602c8e2c85830b041a744bd9d86184475e431f8c1e3782006c07f0019078e7b28e931ea63d5413a80ad86563a72006c31f1eaa0c7c0f18621001a02b40ed84bd02d2037c79f83810246133a0f1c31f001a02b40ed835f0d2614541308f551eca078c1c0811f01cd140e3e387d51a0113ee3078f9489e33e943078fa289db1a4c504851501be12fc53d8ce509e64dac2d3431f863e13a61af84179412145406f83ff14f6134c20b85a889bf312462381d888e3183c90143a188e23fca1c3c60f20bd0d7e1af86150c2243a21afd0f50c1e43b2197d0a50c1e13b218fc31f0c42037c215835f063e188434b853d00f602b4015800d065e133c08f8beb0aee25fc40a9285070e1b7a197c4bd099e048c7fb431f86be02b418f90bd217e42e424282990f5e214c96683d508ce42dc30a8a0921750c7e1af800d015a0cbc349831f023e4ada18fc07b0056121c32987c7103a282418f846707aa43ea1afc61d09be14f41af90b701c20e821afc2c1001a137c03d80ad005613a425e84cf02460d7a274c07b015a00ac00684bd091a133a26fc2c108560b0419740c98192057a197c127015a0034015848700f61f1c1dd831f910e28f40f343078fb620ec16b4167a062058e307902e8193312454481d8801b0c0c7a7807b015a00340b183030d32059c310853d20ea42040938c1f0191059e1819075015a058c006830300f61a640b3400d801a058a160c61d01bd058e18381630c4214f4070416385820c1c0b1832f0d2602b43098fd304c24b141958df9189e1ca47a24163860e02b40b180df0c3a184c03d869302cf4214840832b258a03240918fe482c702b420184df02ce4bf40b1831e82cf01ec01590ef024e059a26fc0df060d058e8a184850532058c692442ba16e0e8630a90ba869f184c215430789d20c1a0adc443074102b627884fb069e056c14d811f09be00ec3128169074e02b20adc4f1216902b698f8517158e4c54056815a89f74224278c127069f0d3c31284f101be13a630784e889e3189406f8a0b21d113b630a91be89d7183c7d244e98c2243d2271c6151f99137e309907489b31844717434f869e03d607a8f82899f))) (q (ReplayFast.packedGroup 6 0x9c6fd46b9906220740cecc2d033a203a1c9c0870725125603784948ceb29c433a45598bda15621c7c02f071d0e4e32183928d631eec145401f86ea049c017801e8d531a4435446af9fb6045c7e246ab8c1e39e2354c52500c22c82318d18f232218c48cd46a7956634ec27e881925d6203a1bfc09d06fe3be21a3d1ef23fe0d1c09485468a97478472d8eff23d604a42a546a5824e0dd402c46a1822e47220f2c02f25e20794192828707a11a7e11c87750a111a760ed86638cc60c2234acea31bc63ca404e8f3284df00bc6ae425384de094a343c02f0902185620592c3088d0e6e73286151cc10b5601582d482a3054401c8621073612ac1c546859faa0ddc7d14683810200bc281848124f24b345654681a49205947dc42c78afa132c96686a3058d15a677d85691cb119f667c812718e119de79a86111e5119d69198611244d19ce03980811e3919c61bb812b00b108a60b78059045119be75080171bf1125600b84948cdb15f495a4667a352394c77a80270ad1199640c837901b5198e1af855780c2198a16ac02f05a902c601c849d0346097c0e58557016217942504663981e2ae409b82e311bd148633183fd0802148404b466388e611bc04b87368cc3005c04a465d852200ac2b1875f0ed6079441d883c8b57183c92e459f83b2312412c82091969156e01885aa89eb003427a42ef82420bba2abd2ad0b3d0f1e0458556832701e40c940fb802e03ea111c5ed04450d6e95683c685b70b6c1ad436b82420daa287c07f065904de18b813689ab1d9c18444b98a1e12e21b8c12906e11286250855a85db1354176410d811204321f2c6410d26065c1f24657833a4e1a2b8c653103a20c4181456d86561efc53c4555825215522a7c07b0ad90e3e1c78612898700742a3428d8d2614541468177098612e4185854f0ae2284232ac37902850a7e322829e8843108463444618c7e11842378b6c8ca33d743078f5e8c77183c90f46338a2a2aca2b6c4830ad915ae241802d0a5a15ac526424b8006000428a8a0904960ffa318c4830ffd18b6090902e8c3b213478045938a1e164c511461980fe4b343519013192e34ea30bc02d0a8d184e4038831059d105620a91e08c1b0824618460b8c5e06ac94d81410f29182609490b280a700b4244829500a60622161c3a70585046e08d8af914bd181630f863f02ed0b3e634884714fd04b630082ce818f04b406345fd805237aa2f8cf450c1e3d1a163c2c7270d17ae28a87628bd315cc22045e78c1e48da2aac0770aa9177e6fc860f1bf503ee012806f01f6013a231c60f23b10d6e007869f08ea0d6c231429d8c4a003c32192ad195a12646af829d18cd1776788860f1e25176e7d985d98c1e3ec22eace6b0c1e39a22e7c60f2429172e6668fae8b8f048c095903a8b8b46842dfc60f233d16ee862860f218d169e3078ef48acf019490143e582ee1a4c28a83e509e610042db859b0bda169a1f2c51507ca159c2d341098212315a2dcc60f24750ebe1d78cdb0b761c722dac4810ef5164653791d88ab316442ac44a3a36e183c8da426b84ce1a9c3f284fd259a09aa15ac037056a187c5a384a30c7e484458b8aec83bf01f40938cb103bd102603f84088b6714b486c40cf834e033a2d7d0510c1e414a2d6c0291c4916ae083816a8b4b00a4719437b8c1e472211ec37b0479168e3f490de8b430c5435e404d809a0ffa2cfc039093a022c12f81cb02390d4601283508b331a6428a8a0907fe10f421f85890b5214ec2828c7b0e29145e58d864305b6012227ac0890c8e12744b88b850eca37142cf83f90ec6156a202c629262218ca12fc43902d221ec956860104bd04ee09d818087cf14542028a0885871a4c16183e689df0ffc1f8c4d317690e9e46883f100910b0e28a8647051a2b5425c84c3074e13d427740c7811a145c00a84b90da617f42c680c705850f9e32384030a2a1a4c14683e709720ffc2618a0d09eb163427a838a87cf145434983e71b5612e456a858d0a92159e2b3854e8adf04ac2b740d7806e035a2c5c09908e610fc2ac458585322604134c7c710a609a455342238d1e1bb411143df89020f7a0f4c02f03d115d6335864b0e1515be2c083790c6115b64ff856b89fa2aca0f4c12b0c8e02340f44139827201522b4c01704ad158e403881d0f2908de29682368abf26043ea455d8102217c3c88a76847b01cc11e801719611566045841b260d155e28d851f178a106c2c893068647005c1914555905a015211ec07304791536014854b802e151e29680ea87df0de41f7450d88ea1d8c28f8afa89f733fc22044d78d264b1224dc807142d123e6a08054890f0a4c93d440f8912103a222c48917a110863508a7e86d701c41b543ef8b022c2a1e0c01d19090b0e59e88a70586136a1d3c5150986171a04ec48905320272191c029085a1e3a181d3870afa0b1e27e826ba6361002113c025090d064e01582c71ac505961bb8058823313ec7c9410f82d21874300843907fe0ff42de803515c200342e6847d167611142104051887200d424d851b00a2135c08c83eb05d2294c13540c9862e032206ecbaf091d0086010810f08610346924860f249d008608780210606064c14587b502d21804570843907fe16f401a849b08fa2ffc26b842107de1dfc11383228043151c08783c101a2052c21c8165006a) (q (ReplayFast.packedGroup 6 0x1bfc1a586c106560dd467c818703f6196c54e87070e4a06040be87df05120a3c12c8263035a1744431819f03b21c0c3db874f05f60af444b813f06aa2b44365434b8696115c90c87bb24450d2e90b87bb2441026e04d86e7000e1a741a585bf000e1b9c04d8ed90697001400180010d3a0ddc02c816f052611647f6869d0696138438a81b10be11c56649860f193d0d2e34e801f06963d147a48f4d0c2206fc7a54459800a000c265872524f20074765845903920a3450485150d26114c50b4459803a00141bb800308b20c6a04dc6e70d3a026c76c85bf803a3ff204dc69d000a000c000800706ee132c2df805902de1c9496682870e36026c74887151d71026e003869d0e36000c00284cb259a1c941bb809b080d1c6e002800106ee05bc14380030b7e132c966872500b200747668e930e2b00140018583259608e40c1847f08ce06641fe805f01e51166670858119410c6e790860f1e4504f600e831b0afa04f422c46e7824e01f46ad85ba8d7340f4307903e8bcf179c917463b8c764872355cf0d0f763c3a33bc1bf06bd0b5e01582d7147a199e1ba807d0dcd16fe15586f88137160c04d8238800f001c2bc45a78dea048c70645938f76377226cc4d91c5115e671485698c1e38aa2a5ce7d0f7639d2258c6ab1ced0e7600c80171d7502be03a80ae832b012495c8194860b31c4281830487330c1c2a54371a3a6151c8f541958d3201242c98194850b006467940af89020a140574347873a4132197cff708ae3fea071c39921a9001e003869d0535001e071800708550c161838fa681c7001c071832e850b119c18240e3800e038c03981c994ae19da071c0070d3a07242b440078d3a038c00681c501c6001c293828500f201cc20481b506073a843078ea2850b009c34e85070f6231c428183b8800f038c003869d001a071200dc12b1311001e071801b000e08f212dc60f2329068e8ce8303231d001e03e80e300361a740c6802718e2140c003813306fd001e01380e300361a740c680070ef2194c62e800d014b1a7405283708037006c29340f1893a0d6c0d1401b804e096c0998285068e33cc18380f11d56006c75240f180da4ab40998039093a068c1ad80f102de0ddc79c860f1e6103c6143829301e23cec5e480ac868f009c34e801902ea3b1c00dc29300350a16013857884b70a141a3825b01020ebe3078f1a868f009c00b826503bd096e00680270d3a33cc00c8ebb0f763ae2071c71501c5040e34e81c481c7096c11e807d04b6038c38e802721661a740c685910ca620c440381030d3a063463885030b221c741d792070c1e0d1a052c60f01490ebe22b837fa406183c8fd40e384b6038c11ed1950c1e464a071c25b01c601f434e818d004e31c428184b10c7e06fc14683af06fe477c11e91d88a973e747d085471f5112c69068f07047a480a071c25b01c60b8e0408cc481c7096c07182e30a2a28241ff85cd05be134c23e8dc309890b8e34e818d004e194c40e83af05c6152c1b884690722112a1d7cefd1e02151c784437fa166151c85e40e381c6009c34e825b031a194c40e883106fe3c040ce8efe86ff063432983710c1e001c3bc80a5a05e02948f14371903a20c48f8819d23c90b8e8ef91d523b219848e9425b8e36096c03885a71ded096e12d869d0e360b8c01380e721561c6c333871d08ae42942df85a706e20dfc8514371804e1a74171860f000e1de40e386430d221a748da90211ac23e4c0c3808b16ca2ff41d7846709620f1c0e883ff0c9e10a41b88aa88ccf1a7438d82e30e3a1c6c35c871d0c1e199c8da46b99dee46dc8d591a100ea2ef435c471b8d3a1c6c283c0190a0d1c863078ebc8e3b145495c8a0907fe0124269847d0be611022b4c02719e5096e34e871d04b60b8e00c80171d65096e17185690d26145450483ff08de096c39145698e3a1c842b480710b4d1c8e25f87728e431c742b4860f1dea1c7401380e70ad2183c34e91b50e4247441f790268e431a3c8e180558ca620c41bc80550b0213f46a24569804e1a7477b91b723960fbc81142e38e3a009c17186930a2a282425f84090d7a31c417d90ad0fca1422171c4090e3a009c63887e5004e076c17191b30ad246ea171c50905f607641718c488e3f095c8d5471d8d3a098438dc02700fa33ca384cea9022e3a7a339c60f1e2115e600b807319e50a16013869d0ce633cc00c80171d7d050e1bb865318e249fc3cb887f0fca0a3c1498659050a050c3858709113215e497d47158d3a1c3e08f92b903891c3622087058bda15942cd84c48df30ddc37c8a28850b31c43f2837726b649fc6a78a2906520c9c144830105091c0e3a3874b1b260cac36546fb824631c43f28377185e1be63d28796890f0a4c95084868deb04ac0928e088de7049c81646f19402281459e406383aa2d0c3a280628dd311fc3e446c9805e1b22373c12714511b8e09580e685bb09c40ea82dd049d1b863708e66897700bc857431b8afa0204095837705ee28743f287e1259a4a6443c866d1a2a0c6c38584bb0512208a370cd6d256102fe7cf80bf23cd15063218d770a821c5a171c2e305020f8c11845cf8b9e484a00fc32b003d1b6e0108e5a8da72e1c0ea46cd8c1e487206ec39f01b91b260158fae88b304ac27341e7825600bc0f384588d8b1d7c3b58d008a3b147453d46c38056) (ReplayFast.packedGroup 6 0x61c616912f16a2206406e86eb245e0de40c0425381ce0e72086c35f081202540348253003a048c086834500ea09bc329881d023b1dec3078046821b0d7c204809500d2094c1a286cd081202242348075003a0254091835f0d2602cc50485150b9a0ffc269847d095a170c08e8c4b0b422d4408680f900be075412c88370dba1de40d5881304720d521a2c35f0d9a0af663a85150a020f92129cf0f0d26282428a84670b9a0ffc2698bb508fa13142f985c30a921af435b82fb0da21a7c6998f1881d70d1406e4069812a102403482bd02460ebc2dc802f04a6183c92280eb008e3ee41e0829910a619ac326864f021503ae1af8117248e00740178123011221041f78071249203ac322852918ee0c941a280dd0dde1b621a2c27112920752129c11706be31d4307924681bb0224322825304e6037215ec2bd005e0d1415e8075005e0254091801d06be039c057806908120efc523425384a607621dfcc750b550af60348095081200bc1af83bf18ea0af43078f2b07c312041f0881510324a6c975840b108e203a1dfc2bd022e183c79742bd8c1e3c82034c02f012a048c204835f0d26282428a85cd07fe134c5da847d098a285c2f985c31002200c2a486bd0d6e05049708c7505f61b4469980690a123c7c00e82bc80d3282428a83ff09a62ed42628529085201a4504846700fe019422585831e79025604a8a6e85ff17342cb4095989a0efc29f801d005e01d430791ef024a02542a380af05fd0efe204835f0d3a1a4c504851508ce17341ff84bb09a62ed423e84c50be6170c2a486b718ea1b44699843323a60fc477e91df00ea0efa219c35f141214541ff84d3176a131429484292572047c3498a171002050429f80690a663c2a204c01f14de102421981250af600bc307919323c60b8c42e809b0a8e0bfa2bdc01d189910ce00f84092322475478091e105c600bc00e80d888130d7c504851507fe10242698bb5003e0d7c95c84bb098a14a428a83ff0852047c30791d708663c0a250d12f1b922aec5a989be893b11bc2bd809e863f006418f41b5801a191c4b8849d036a12846e2413b86f21604092855500ee015c51486eb027516165ad846704b2042a2a0cb6f16b6119c12c812102170074038810a87e3063400e80211df90af6038802f177a0af440384fd07fe10041f88a168a6f01fc1df4533a5263c1a280c00d07fe10042e684d3176a11f46e1929489c72b9c33c44cfa4f233e2260c4c10a05119672f846523dd126e74284571d011196052920082c34a1494d802f08160584609445982461052209c127082510e600c801d1bb5109e017802b1f65107682380191cdd0e76307922c86870e741a18e0c877f04840d5814104710c9e0ec8327189105b62fc816c85d309d40428a4105d2315a1b5c02f00563d0a1aac02f21990d2e70580171d6d0d1e017887086870e7400e8dde865f00bc44240a5804e0292194d0ad0a9e3d4a193cacd06ce137a052c1250102006452580a4860f007412b40d982420362180c01d002e384216cc2930cd50b5e00c8de0857b14dc1b5410981060422147c9c318ad0a2627f858f0b12025c280426d9fa2183c7ec42638c22138a084c389170e04220fdc389170e089204dc01f0136317434e801d02cd026e00f8c5d0d3a007c04d81c500e616440178c710a060b242a384cf039b10ac0df837e8137007c34e82e301363c2c780861d1dfa3bfc0178bbd014b073440e84fd143219b204dc09b003e0b8c081802f03561b745de80a4812b025430792008137007c2c8408b838e190c0458bfd16ca0f1c04d419fa572282428a811f07fe2ef421f85ff0935064e504851505be285a056c4810b09027e20083ff087e136a04dc58b07fd007e00f8526809b00bc01ac4a3006a183c38f403584ae46a200fc0070d3a007c0108035029610e412f87b50266049c04d8001013e02b421d804c813f027c00e86a51d51027e34e86a51e99026e093809b03260c0c195807306ea2f6417882651fad026e09382d701bd007e04f800500060004136809f000a000400f8293041d026600180010d89007e04d809f0d3a007c00e832e803f1a7404d809f033e001c00f86a5013206b6799860f1e5502660ca84570e122fa45c081c9013211bc1e3419f833e115c0d6401f813e000c04d8263003e0014589869d051200741a387bb03f6109c95c828f20d61844299428f88ae0eea144c00516263b5422b8d7308c9098e04f80050006000404d869d04c60a4c0d68457033e09b619580ad04b21f02131c09f000a0004107c37502dd07ee0fd801d077d07ee79384571e4906b678a801d2081067e78b801d2089027e04d869d013e065400d807d0136027c0ca8d5b0d3a1ae434e85c7060e0dd467c8725033e19d465c86910fa64b8417b82fb03b21504624419f835a183c9148f11033e3ec20d6cf131f6648c40cfc3430c5105f63078ed0813f01f404f817d005e19f20bec69d1fd9027e03e81231ab6048c03e809b19e6008c04f817d0d320dd465c87d325c20bdc17d81d9189219d44228d770a2a16820bec09b083a173c09fc03d218d027e355813f17b204fc1498123060e1bfc1ba8cf9030e32e413686fd0e4a06040be87cf0fa60ca419381ad0ba2067c33d92e10f6e1d3c6c382f7112e0bec180820f03b20af4334825905b2027a09fc123060e))))) (q (q (q (ReplayFast.packedGroup 6 0xd603480af005e01640268cef01de043422b80351ca646f48da801907bd00d6677802f0c1e395400c8034821b33bc082c1050c1e041e8e081172369041635091b681df1a74017835f0d2233bc50485151876119c23c83ff05da10a42208b750aca1adc35d84c50e660c442bb81050d0e185423f8483214e00bc091809106be1a740cb867905a60e2415b81e281d7026442a40af82420164034804d19de03ac08680af0cba1a0c3dd8fc6815f0d7c5a881db0106041c01880ed050e02bc23f80ef079e2e1c11282ba821b1a741af863d014a065c086860f0cba3f4c08b8fc2821b197435740eb83b61a741af8b5101021a4467792b91412145427f8c3b01d60bb423c83ff0ebe1dac21f80970b5217942f1853b19ca0cec39981fb021a05763138a0d0e2207941e882090ab60532090c04d00b20204091812108ae057400c8d5a82bb1a0c4ea412180d2013402c8121010200bc091815d0032039c3dd90e482bb1a0c0ae860f1cf2045c744415d8936045c73b41218102048c1af869d0d06282461d80eb05da1dac5de8a45049611fc716810d8cf20a1c1ba863680b301642c840af810205843e7881502e2084c2244059824201a40268cef00b208f432e84f080b301a41af804d19de1a740178059014a02bc341837e815f46548c99197090202bc8c880ed050e0d32076c031020e020c07692d4815f335c03240a58062041c6b78083023a282428a84ff0a0a11e42d485e5042d0166034804d19de08f40178683014a157423f837f014a0d7c0ed869d00b207540ec8b55062a043202cc35f010200bc63887d50ca6207412c81710f2e0a1c1b68058814b00641fd4059904215dc95a867908ce175a026c0af009a0294034805902ba09bc2f3415d810a2ab467e82fb03b6048c52082dd06da0bdc3f281a302ba176a02cc04d00d202bc052812304d609fc2e285e701020ddc26592cd0d46016432b866c80b301647d7427f86be2d443498a090a2a13fc23384bf07fe1adc04b854500fe48ac29d84c50aee112c40c881d01b61dac8d28d911f6909ae05782d5009a029413585c4815f01a41af869d03b609fc67e8b4f155a0c54057427f8d3a01a41af819f023a0134052869d06be01a40cf85c504d61eec197426b8bce020409186f9034700642ea419f833e064a026c069014a01340d1869d06be09d40428aad19fa0c540e18209036e00bc09181db04d609bc15e807b1302158c3e387e504fe2ef215ecfcb07c23f8a137c35f155a33f418a8275010a1a74137427f98260a1c3ce426f85f6315c02f83fd08ce1a7a135ccfd062a2ab40428a4107ba0e1416e41c38a2a0ffc0888c56815f13b40578230834701a4026813d86be1a7467e831509da2d3c55681db021b02bc520404d834601340528069021a048c09e8329094504f609180810cba356c09e87bb1f9504f604081230386132c351813d0a79043634e835f16a21a4c0598a090a2a13fc08684bf07fe025c00183210b421adc07581fb15ca48ac3af853b098a30dc0f2820918fe0752129c3e12389068e34e835f00d2013408e819f820e020c5a886930ab6282428a84bf0b42460c62b404d814a067c0d1825300320132129c1a30032048c0408d5a834727f401781230102068c37c854a8347020409181c30a96132c351813d0961067e034835f0327282428a84ff08f21c341ff40a58b2201a434e80a5036e2ab4104819309da13c44c087c7154e0dfa0c9c069014a0d7c34e81db02072ab467e831505d102be1ee8108814b02bc086810300d202bc08680a50326020411e41938d3a00bc3298807103a1e5408e84f0814b335c0178653103a20c41fd82c903461194052860f24110436017835f2572047c03f865301d502be034802f003202bc1fd810d03260f841bf4193a3221a0c8f9410d815e1a74017810d023a13c432e8630823b020c09782c4821b02bc002869d06be065c164810d09e219742a7919c821b04bc95340af80061a741af92b90d2602cc61d8a090a2a13fc075824b05da11e425f83ff0ed611fc24186b70d7a1c1422083630a0a10bc29d84c518c23e2c5bb8fab159219e204ac6ef159901a604a806921a50256057810d012a01a41af91d91e26007403a811d2462095c01384271cd62d4406e857f246e0de423b840504d613f491a82fb08021a3c25f86bc823b01a40578f1300ea007404a91d9021a13841af869d0c8231d491a832b0dc6009c2138e6b011209fc5e1912f16a2322c139839f070a15fc2ce83c5030e2a3a057c02f021a025403480af060e045c017835f1e6e31d41f08f32815f00bc092835f1e0a007403a80af0a8e480c63a9206821b01a4086801f23b1043600f802f012a04942708069232a3c141718683003a151c901920708ae026a04ac069012a0434863802f02460d7c08e801d00ea039c0578bbd100e064c9318c7524c1064e1af8693141214542778a16823b3c8c15e8f3300fe0192086c09500d247641af8f0500ea00bc8f882bd0acd025600f806923b20d7c34e870f000e00bc0348f0500ea00743298807012903ae40e880706be1a4c1f3409586be47c4349819f032501a604a80690c1e484a06ec08901d5025604a810d00d2048c20480dd0ce6007408e802b0bb1047603a835f0ca6094c40e8c7502390376091835f0ce6007403a846904ba009c3078e690afe) (ReplayFast.packedGroup 6 0x2940088b6f16b6096423380d3024607443be92e10206183c91a8655246d040e9168655245d034e0088b6f16b6096423380d281df34cc313869116b609cc1388b6f08e611bc046829f062228e41b386bb0a362f141d182ca814b0044076835f0c8e026c046804b009a048c2ee831b071e0eda025c04d024600441af81db0d1e03b45b78b5b08ce096404a804b014a027c16a810a814b012c00880ed16de2d6c0ed835f012a096423386470136013409180a501de183c213810a81df034c7d8922f00560fba069c123005e042a052c6c90215012e0ed835f002203b404a868f037e013409185dd005e029404f869501de06b4181860f09120a646f082fd10d64a2c317804b01a5027e5ad827304e22dbc237864716a20e7c38b848b013d03be18f8694814b0044076835f0c8e026c0df804d0636177401781db012a1a740528303015e183c09d8f38815f04ec79840a5824606b41818489053202bc2988f3906f2029413440af8246183c79883790b020294429887d0ae902962c080030e4a1a8c09c8180812b2d6c139827116de11cc23780af012a12fc5a882230712029426d40ed803e0136068804c81bb0bcc5e28a7a81a31a741af801100a2001c5b78b6b036a2d6c12c8467001a071462e84f10fa20fea028c7b510f6097c02840bf8d1e1bb428586b6809b01342c840af8d1e2dbc23783c701ba0c44248404d805e01340088b5b04b21a745b7846706be191c04d81c502163172052c08d0062106c0d08baf01ed02565b7846f097e088c5ad827304e22dac04a844106220ffc1c486b316e21b6204fcbc5013d026e0ca828c809b164411e802f06be02bc003869d002202940e2809b011601f4026801d060901360178f031e0a3c1c74d867f1836122402640af8b2200441af81bf015e001c34e808b014a071401780bf23223bbc8cd82e1098502fe017835f0022001c057808b0d3a02940e2807d18ba00741cc40af814a026c11e40a586be0044003809796a21a4c5048515032a127425f858d0d6e131429d922a8023004434e8ff50d3a183c7f940698c1e383a008c011136d016600c83a8806b43c41bb90a2802301fc02c83590022008401a8069004e048c00c8c710fca076c04b808519fa2ab417d8a4103760b7204bc12318e20d7c006852721ba347487481430a0643c43d890ea80d300341af869d03b639dc08187bb1ca500d602c83590246004401080690032009c638835f0c1e00d467787b10a4e140c8794069801a0d7c34e81db0206183c72a87bb1cf1016603f8059002200841ac80691c520064013812301ce43ba034c05906b2048c0348027003208543078afd065643da034c011004215a202cc01100420d6403f801f0af200641af868f07e6048c006803521ba43a401381231da219848784035804e003430790df0ae243e2008c0350b9e00d40088059015d004602c81db014a189c034835f029200443228096814b00d42e7803500b20294057c4310a22045c17240a580d206dc008c0af00b200d4034835f0d3a076c5048515014a0cec23c83ff213e11042f48dad0aca4af42628713086200441ba8bc7151604d453040af80b201a41af80978d26282428a8193097e0ffc5a885fb0d6d016601a85cf00d20164677803507ee00d40578097086202fc34e803508b22c4c92240bf8d3a00d422c8b13006a02bc056c60f2495025e057835f00d2016467780350d1e076c0598a090a2a30ec052847907fe10a422085ed16ea159425686bb06221b6419286e5066a2bb411883cb03aa03dc12c850f012e427c017837503be285424380191bf9025e8f280bf23c5016601a85cf015e00d4034835f0d3a076c04b805907ee09d4556813d0412053c06880ad2486011c9228fb92476202c327859d0b022d72056c02f0c1e492c7dd824d10162a9c3158bf080b300d41af8069015e0164091802f0d1e02b407680d10d020ddc307822881db03b4143816f06ee034204bc68f0326067c504851509fe30ec07584bf07fe168435b80970a7613142f080ef04ea070c55640ef8c920534190814906ba0f42057c035015e173a04ac68f03b2025426f40af80d206dc01a83f706be01a430d81c10d1e00d434e8059024602b4057811d0d02183c92781651f7503ae5a88b8719ce07ea057cb510c3607043478a090a2a13fc61d84bf08f2168410682ed071607ec29d84c50dbe086c2e040ad805e00d41af81db064e0bec1d480190ccd016601a8430809b03ac16c4035806a01a40268cef0b8a01a40268059006a02b43dd863a815b076c1af8cef141211e405680ef015e1712077c51507fe282423c8c3b09fe02cc3488cef16a210fc04b85a90bc614ec67285e50c4e0cec399814903f61c441e8819b029902be040835f0a2a0ffc5048467068e11042b284c50aee4ad440e92cd148a140c73640ad99de17141af865f016604fc1af863d032e432a01ac0af005e0164034804d19de00d405280ef020a043408c860f015a4712082c069009a01640578035014a33bc077802f01da0a1c082810da37a0f848da4105805e04143078252820b46dc8dc848126ca214c03f842481df0d7c677863d032e0412052c35f16a2076c34e869119de4ae4504851509fe30ec23c83ff05da10fc04b82890b52178c50b853b19ca1794403833b0e661d7c0fd815d19de029433c81551041)) (q (ReplayFast.packedGroup 6 0x183c08f90a30b92434209dccd521a638ac879802900c904b608f800d027204b48604139801a1642096c07f08962064375818306ea171205ac51709d2145408183ff1412134c00684d70d260c2405f810907ba1a3423392b9023e30ec0598441016a159415b92950cf215dc23f8447103a0134125812c82130ffc22081091b5902fe28a83ff1412134c28b8c3b0d2602cc26b800d08ae04e422080b5017e04265ba87330d760c4408440b587ba0f6c2698441046217b40ea84ad016904e64ed80d0825b01fc43286528207003438e405f88a60a32024d2b90a2a0124280405d87fe10f421f8a0908ce30ec05987630a0a13a427f805d001a013202ed0990b5214a42ca85e5033620d407a4031a5720ffc21f843d020630ec50484d70d2e00c400684570b5216642c4853b0c8a12b41c58c5f1896170c096805d00be2eac031820b063104d6354852a825b16f42e186bc8243039c98a411d8afa18e208dc00d0a2a1c742cc8500823304648ae848522c50466244848322d5045e26a8309044200cc68283e91536084415f83a50c460e340ff410d95ee17ec557410b9faa3f0c7dc80511f25041e5a18b970711041624084b28207282424e830b0a761312078c1ef04a103be2fe8f5681db0a9c56040eb95c20c22073c36106ca3122072c03f0032038206ec08d0179036e21680fa81a70e4c0ca40d1903e129436940bd86120aa430f8b59165502be11081b9189213541ab82a71b8102966db809b1b99027e6db8b5b013e0e7c6e6409f811a00541d3931f025d02765bd809b86fa33da04cc43b02d5025e0b5828302da17da04aca9b061101c60e080698036187c69a4051810204ac163404da2be183c8b0404b8aae137201cc12702524552017c079197900ae016908a804f18840bd401f8dea397200dc007061100460438475171e044405e400786be00440038d470036007c8c9802f0d3a04b42f58107233e009c20c8240803f00441af80070d3a007c0138011000e00e400fc02b003e012c00d8011000e351c3b184fd094605142e2404b8022001c6a3801b005e0dea015c0950037012c003801106be1a7400d8027825a01a200dc011000e0e4c00f802700a201c400d859f05220bec026846d24be00ac2b6404d804e0144017869d20be49c4091816480370144013804b0d3a1a1400d8fb11aae3f3a013c027000e00441758027000e0044025835f0d3a0132013c011000e0e4c013801f009601440388099012d00e601c81ca80e300441eb800680a342d40038011025a0d7c34e804b00a201a60b4804c80a3012c008835f000e2e3c21485eb07ae01c4238404b8022001c23a804b08321582025c00700220d7c2e9869d0bd614345c7827b010e13ea017c04b029600440038d470d3a0144173869d00220d7c0df8051003e01a4817905b207a4144149802f0256083a034c01f00a2012c03480978d3a0044003835f04f61434307869d20a641a43388f4680a3014404b8011000e351c85140978022001c1c98051012e048c008835f037e001c025869d171e1434214809b013a48bc0b28fb0813b00bc6ab868500f2130204dd26f02ca3f3a04bd1d700220d7c0df91fb0526001c8fc8d4700961a740ed84750ec62e3c075851f0a1a175c21483d9029a3e8c11983b50cb2193c5d6405180a200440038d470a45014600880070726014404b801106be06fc04cc1230022001c6a3860f084e4be4114409780d2025600880071a8e096a034c051003e00440348007171e10a4038c4630d3a0714017807101322c3c2754071900e102c30784891f4901a60e6801080a300441af800700961a74286404b80220d7c003869d009603c4026c08708ea1d8c956851f0235012e00880070726009e0038011003e0d7c0438b8f0ba613ea00fc35f000e17ac008400780220d7c0038051009a1a740258007001a01a4829812b06be004400f86471af6419c75f83011c22009c03880e680d3001c1af801100a2001c1af8011003e02bc0088007003e13d4026869d00960044003835f003e191c6bd83870656183c2f88ebd1c1e049c24a404d81a2001e008835f003e191c046800700961a7404d85af02ce0134307903f03ce419a026c0110d3a16bc81e81e920bd001e025801106be1a740ed868f037e001c00f804d206240fc82c9063005e0b0c04a809f20a63d1c8348489053201a440187c5109e102c6ac8aa680d30de42c0812b25d6123a026c007003e00441af84a104e62d44897838916e206fc34e804b0d1e076c04a8b6b013e025c1b586d9038a01340b185af0c1e40f48308f4509120a642c0837900d2192c405866b0412213c62486b301b501a63858ba510ea13f4072404d8c1e416a00fc69d0096007c0b340078d3a012c008835f037e076c003804d207e41648318e11013a02547a3404d80961a74008835f000e191c04681db012a2d945ad809b08ce09640e280690e42183c3e88f4480970d7c008804b01da02bc008804b06be0144025804d004e00ac00880ed09ea37e430786c2809b029400880ed0c8e023402681230b0a2d92052c01101da012c1af80a5015f0b3495680dc814b029400880ed009604cc1af805116d606d40578f331e523a8c1778de2815f03b4008804b06be2dac02881b5009a0c7c30780af1d410296025800d0635012e026801106be076c02580ed01de) (q (ReplayFast.packedGroup 6 0x43e486f80910ade431a048c309001643a43128a9305a210dc1cb861121ea04dc097408b80ba022c3078309023e431454982d1028e16c42148e291da2082407d80b11eb9022e1ac8049147e1fa420b80770c1e15bc877404980ba0a742dd80d30612017402480770c860b6c08f8091011643dc86f8ed321d238ac29680730645022e069808b0fd1012632182db0016027c0078b6508e634141f4811700920c742ac85208117190c16d8077023e183c1af90ef1da201cc024854d1c510126007864316ca002c030808b0091024632182db00160c2402e809f0a4d01de03b805b80b60d7a03bc01b0d82024437f864300ee2e0c68c409180360c240058091012602cc84880db214902ce00d8309001602cc13e80db9b6e2d6c061c273066d02ce8438d4309b9024e00d80928123006c04880938c4634d2048c0910166006c18490911da6030c04940b380360c2469680c302fa024e0078475171e33fc22e4091803634d4184809106be1fec4ed868f103e0e245a1831503b22cbc367918281230c240618a9b06b201cc048800b023e0d7c049846708de12fc0598223072e04dc13086f9018f038407740938d1e1a6c184867701862a6c1ac8073012208d4360800b023e003c1fe840108ba2c3427e84cd1732098422f85770daa1acc0ec8259057e081c1928a97219a439c0498c028187002c00792ad15260d6c5798411093210045b28bc50c0e077468b40b3a1f23d9c1d98e32814b082406d40a3827242ca049c02919021694718864317e501de84790f11afe43ba037d223020a499202ec01b1a690116246862c80830104052805d0c8e207c98f81c5011a2b8404f802316de2d6c12c8467015e01bc072404180ee191c570808d015e2dbc02e80dd17f62dac22180c3018e17b422083ff09fa0104117812f002a008c02281c516b609645b784670c8e2b8413080930a823b3a049c1ab0dba07442aa8ed8808b16bc13085551ff90106046864717f62dbc5b5844315c202bc061805d01ba031c2f6844107fe36dc3788b5b067a0864098931f022611ac5bd83b116e20a941e480b300de010c020802509b101065ad825916de119c046864715c202bc02080a28087049c304404196d61b645b78b5b15d202343238ae1015e36dc061811501ce2c7402080450086295452e89e88087010c4f889ef13e627d44fc89f70aa218d438084c68087010c26c404581fa294453389eb14d2298c1a480930d11010626c8017008a010407e8a35144a1b1c76b40e781ce1d5c02284d881cf2b0c5018a32818f371c25a830c80bb2dbc5b58443011a191c0618ae1015e031c02e80e10536191c570806f16b609645b7846701cb028c26c80190741038601680251c4501be03781c8814706ac36e81c901461362032c0e101ca019206cc439069502fe30981ce816b478420a818d06e102ce0739318815b009400b8b4c81330f641e6920480cf00ac26e4065803a375a015c00d0a2a1a4c01586ff00ba28240328309000e0ffc2b2806680cb282402d805d00561a4c28a800d25720ffc08f856506120ffc23386ff000e019427485830131017e1a3886480b7282401586ff00ba1a4c28a8a110aca016c26d405d80561bfc28a84c50802017c02e40998cca08e2033c065211101761848007001a02cc28a8693187600ac37f8401142213142db870500ca13a42cd85e108ce019c269842905be12fc35e82fb088201740cd8ab101e9017634f9152806343442168e24805700c401586930a2a00341ff8a0900ba0c24032c4d3103e110454d83e90c462ba491586b680bb14541ff805d005617cc382405d80561a4c28a84b9051a0ffc50484d308a613cc2b2838b00b714ec2a1403180364264015c01b0166135c157805b141200c4024802b09d1012618483e90442207c04c402b8036016c0188651055e145426b800d02b600ac319901522c2017408d8ee50c8a007406c914c806314541ff843d087e16a461d80b3001a00c42a480490bca178c0cd405b80b602d432882af001a28242338065041202fc056830903aa1c7412c8275218208cc84f40bf9412119c0328209016a194400680f9061202fc0ea871d04b209d455888830b8903e605a86511412119c0068ab10099019605a865100ca02b4558800d016a0194056804d017f1944059800d104a0c2405f871d156233bc9189239007a468a056c2af09d22094056924480cb02d432882af0a2a30ec34984d7001a197c0a780f900ca13a4184840107fe36b438e881f09a64af4068922b08820f7435d85ed0aca20340d2929503a61c4c2e7848914e62adc0b98b1080cb03e400680b5055e197c0a786510a2a30ec34984d707aa121440e876b00ca0c241ff8dad16121c7440f92bd15620344677922b07ba1aec406825903a606243b08b2280cb01ec26b800d1722019420990151022391a07cc0b5055e003405f84e90702056c032908a817f14540068b8308020ffc0fc86f6816b145461d86930166135c006851702064ae450483ff023e119c2698429061233bc05f8109016a209415884410bda1594256929501ee312c2bb819915da03e40ff8209025a04ec63e90b50c1e39848188cd50032013a09dc51702064ae450484670a2a0ffc18480b319de02fc05a8825001a135c34984d3021211042b292950aee30ec15885ed095a03dc0cc812d0276) (ReplayFast.packedGroup 6 0x984417835880cb00041848db706be207c0ec831507120a94301860700ca2de2033c35f005601ac06380390612000400a808506be207c025804300420104915807b09fa0984033806f0202300a037d24100de499a033c30906be00e40008db7103e076418a8389054a005404282fb0096010c0108041011a01c41b68067064a20bc8ea83cd0111023660185471a61022602580210ca620c4403830906be010400a859d03b20c540218085031e00046db881f07120a9417d803900d60b3c038836d00ce1ef41928553105e182c8f0407b8d6e12fc2004075945242fa038c34318e228a443e91f723ea47cc28c91e080d7045400040679632094201cc001061236dc32082a918b600e40ec806592a2094201cc0010c3e0aa463783091b6e09cc01c8388809b00540428001022a010c1848221009a075202fc0a9014a339a026c4d5012d012e14d8043861200046db8041009a021407c8275099233c40848115101a062c02f82fb061e055c007838904aa0a94300824f00960db4063804301ae35a406f4043808610ac17b8739077623a4309867480bf33f4184404d80020c2498f804d061200041898d05023d0136184831706bd012e00083091b6e0e241998b348073000432087f480430c240008db700da010401c81b9009609d467e8115101a30f40268c0f0041013603f828a809700040208115070500e601c800100820f6c1f1821f169e0e141c180cd17a500e603680010082191400783db043e2ab40578383006e03b41538c8f179217bc26880ce804317d462b400180020234010804109d2022412b400189ba0c24000834119de02340108403008213a401c855700ca01ac07a80e10d4d00e626e800100e20d02000c001009a019c01c802100ea017a000c067007201d403d800100960234010804109d20f84727407b89ba0c240338039036e155c0328075811a008402084e900d6153c07a404b804200a4026801700320c240468021008213a40258eb1036e0f8480d404d808213a403f808d00ce00e4020857109d10086184804d0082046c08780670a72013403a811b01ea008402084e900f6381c032802504ad01ee050807b026a0d02050c04d00f60d0405086a909b90286010901880f701ec02680210096406203dc04109d20134010811b01ea01d429585571462381c75880250cc101d602084e9023603d403d802100ce021413a8aad03c233bc5a78cfd1a6e0d0417d8ac508ce14e4948881904624b8416e836d04ce4564307804b202d008602084e9011a049408d80f500f6008404280eb01fe33bc0118341058215c2010c08d023603d403a80a10082008470e40a1808213a400c802504ba02842348bb31dd502865d99180811b019c846407580ea06cc0338069026206dc0b48ee71c920d0c04683410142019c02084e908d245c2050c0f5004a010429b84e8811b01c426e4075836603d4034813102d201d404680251c9902360db806902d20194020825709d101d609881b700d205a40328125008213a40d980f500f6190403a8571068201c42954075808213a40128dd708d2007402084e900ea04942bf818704ba30b40698813103209643bc86eb014218a40bf836d018a35ac07a4089804600b407a80890029010602080670119002e00580c8823f002c370411b8016113a08cc00b142503fe00580fe822b002c0d74113801605e205cc00b0171042600589ce820b002c4144103801606f207ec00b036103e6005845481df002c95840eb80160612073c00b10b10396005819080d7002c03540df801613da06bc00b09f102c6005815e802b002c00a408d811a14e4020c04101ae1942020c0410611023669a83090082002c42c8647011a2fcc1e9408d80160c2442c80e50c8e02345b2846716b6096427885db002a008c0758263060609b440f80b101be116c39a81d11e7d035e00580d681cb002c6d940e182323df2052c271014903765bd830881330f6c04c405f8806017a05ec6410179036e2fc822281a71f9c22540c381f60722059cadb0d7e1e041da40b180c20562054cdb70c460cda052c623018502760e9820503ee080a049ce7305723952048ce531cbe0ae4738408b9e723f7407d8e8a80a33ccc74380fb1fad01261f583e305022d52007cdb70c8a0272005c05d001e002c003888e801f002c00382968017003c024800b0116014404889bb2141024602489b70122003c04990a5013f1eec1844093801e09f4028808b0016075c29a409180a2022c0078049001642c485b909b2166330485e405186b2168c02489b70612003c048860f214a014487c4091a146437402890f0811734d4184835f0c46002c02d812e80ef147c2d0405b953604dc1178573072d003e02489b700ee1384097805b001e022c18480a9263e06e404990f3012238aa049c08b001e01dc2708309025e4c7c0dc80a900b6183c8758e29012300a41f0408b80ee1384331812e80ef168c02ec02b06bd016e2dd8309000e34d40248021152610dc090805b026e0d7a02dc00d025d0126184805b009218fc16d81330016047c0039091218e3b4c30282b5042243a45278f5f014a38aa02dc0490c7e01dc005800f00b60c243fa8605149e087c254922b06be18fc5b28bfb0c3e209418a84bf08c21afc24f8bc480b7223c0038d2c8093016c024807706b2017404590f721e6)))) (q (q (ReplayFast.packedGroup 6 0x2b602e8085205a0cfc81c40a9801a0184053808f0209029e18485b104122a4c2148105220a04cc04384f1014e02a402e8e6123e23c1409480fa815302141328c4c814f021405381890f9e1a2c1fd80ad18b9029e02e8f0723e6398c094805680c301841ac406780ba0a6c033860f1f4647bc30b91fe80cf01747d291f10c2e481a030c0850b760c24053835f103e01840548063018e02fc03380c50612207c06880630666032400c83dd019e02e420340cf810a00340018325061207c40fe8c490fe20aac17d829505ea1ce406681c700d641b2066c05d209e184c82340c9810a000c18480d107ba0c9406480cf0fe20aac14a80cd03fa389400681c700d63a3a067c1f1019b02e41d440c9810a0c24062c98119f102fe1af83090152207c03080bf00c70c2407c80330442018a05fc0850612029c2dd806718e633e2033c08506be0c2405480d10666029c67c805d018e49e435180668153021418480a903aa312412c82fb0ea902f602e853c815f01740428fc3005e4962054c1f106120c940538015015e076412c80a88157017405540a981520212057c05d061207c400a806d043a08841af8061014e16ec19282fb062a0cc406380ab85ea20bc39c80bf068502a603687c0814f029c02e812b11d1029e02e812b02461bcc030c0610611007e02e85a7003d029653e80848143021403c83ed1071026e02e800d012239da020c041010902660428395081d025e40f8496811b021430c8cf880ff04a403f8570811301748674085801a149a041d22b16ea207c1fa406180c2002a00dc025003501d644187910465018e0b580a707d1018609b8b0d045e01842b984790881006e0928019161d0006184808500360d3c0428463010a020c00d800100ea022472d91eb0a5a039477f8c6b23ce088401b8b490a262d4400580212056063c0ff818723ca12dc031867f06a62aaa044c083010a0f0c25e8c6b01ca14b43f587711e0e11a49014085810601d47148309010a31ac8fd91e323fe1fac8eb40858036455a041c05d059101d6073830901fa001c72240718076072c15c904c80df0ae4824406b83aa31241eb83a480cb18f43c040498566012202fce2d004a3d8202aca1b047d014e18485ef0b9a1172005c69d00021494005404d80ba042c7d1404b822616c454981110a3a042401d931f1536012c04e804d26620462026c1572689012e0ec80ab01dd0126184861f09520a8c1c4404381e603dc041918a8083014c63c8232802701e40094039844200cc0248d0507d22d2408b83a526e20f7489c81a8803b007416b8ebc803b007400b8e0e805701b400a803705c1008615082b10711003e858832d1fde1bec86d400d803600061af8001001a00cc004806b00860c246db804b001e09d4147400f80020c246db804100720084015800e809733a41844041801a002405e800080432544581400f80720c2400680090002207c00780330076008c035804b00860084020804d05f60db402a86230d1e1b5c36f8bcb136a054a02ac07104c228a403a8b77045a02d2026c001001a00cc03583090072010c40f8009001e00ec011804b004201040ec8c4904b209cc124820917e60214181922b0a5e017c35f806509fa3eb40378fb680730004006803300860c2440f8009001e00ec011806b009636dc010804101ba181c320803904b209cc13a8245071201341998dcf041200ac042830300be01947e08f9f00aa3eda032c1ab028201947d78fc70b6a3f1202fc05f0cdd021604282611d9a182c765408580ae175471483a90c16017e307830080af1f443c880fa809b00041848db7103e00e41398389001a002406e824504ea1904303800f006600ec011806b0096010c0108041009a373c19283cd0056312417d80570a3e10042338261035620bc0a08b77089202d202bc18f103e0ed49158c5109fa0232026c1d324562b3201cc00d00120c2400081d503da093a006c001061236dc1af881f00be0134006864519ea026c01c80f103a900e6020806b007200041af830900be01340068cf50c4a207c0078db719de026c34886450096010c010824300ae07cc38b8c490d6a1cc4156802b05fe100202bc81f0d2248ac0ff81d30d7613f401580c700ae098486090cf00df16cc4f14057818e015c0ba80d9068608dc0e7405780ae18bc32992eb25360194037806680cb06ac0a0805725d6067202fc35f0612017c000400d80020c241af881f1b6e01941398389054a00341048c8d01090036184800106be207c021806504e601ac13a804b00420034042c06b00ca0004184835f103e36dc1398389002a091c02183ab054a09d401c804b00420104015922b0a5e021427e8089159a180c5bc8099064a023613080c718e2015c0d586530fca4bac0a0808d016a0be41bc90da811b167404693870f7a11442a984830b9502360468d3109ce4892046c5631ecd022606382fb03a609840ff81ab064a05044178b77016a0e4422640858d6e1afc301809c80df430c2b190ce80cf3d5c7ad82cf1ec900360068625021a027454984290a5e1afc27e82610af2019c975808880cf015c012865080cb0c24000835f103e01ac02580431b6e00840ea81d904120bec18a801507120214152806500ce00340868a85064a2a4c03d806f085213f425782f50fca1a8c044c5a309ce160420b808a80df) (q (ReplayFast.packedGroup 6 0x8dc74880e71d71007e007800b003e141c042802b003e008c0168079001e0964005830906be006c14d80a1005e1be414382010412015c76a80651db100ae00f8023012a003c12c800b0036063414d8ec90142183402b401f812a388404a800b0046003c130808506120d7c04a800b003e00b403c8b0f0df2201c40e87951c4a347c7194023801a017404a800f04b2002c184801b038a008c01b80e7040e00ac1438261014a31f42d6808d18c5008e02e80850036003c00581c5012a09640118015040e01b4143823b0faa0c0c64385de80470034042802304c20b8402d400f801a021412c830906be207c00d8113170e00f40e985b10b76003c21483fd07fe2e3c2338ad902061ad43568039040205dc1438db505660144324823b0e321f542bb92cd256a00c201cc08500ba002c14d802308520ffc27e83fd08ce16ec03486230062020401c8f5b1eca08dc7b04039810a017403a803921c1012e307824c801f0214184803d03a616c42dd8259009608cc00780690771003e0428309007a074c2d885bb04b2012c1198079001e044c1af881f0016018c063829b170e006c1008287056608ec3e7876b2536184c20690fb0a522e7a025c03d04b2012a028c07d0109012e042811305f61d547aa404588423d92007c085061200f40e985b10b760d7c40f8277022609640058063017a08cc02e8085001a0c242d880c700160d7c14d85bb1fe2389c870801900d201940359297001d00f6184827906be044c0058c49008a147c02883fd022200f49bb80ba807b017404283091a0a006c1af881f170e044c12c800b00da021c0e2803d150a0a1c159804b00a6017c05290b900e2016415c808480a70174042801b150a0a1c11d87d50612002c0e28d050226014c307806f1fea00647af822721a501be006806181260fea029c05d001a0214184800b038a34140898f5d01221f2c017801900de01fa025c05d0612002c0e28d050226013c3078f5d0f96012c057404f80ba437a025c3091a0a002c507403d80ba0214184835f00160714043806d001201441fe8429008a146c27e8d05103e006c08982590b7611040308233005a013c02587d504760a1c103860300d2188c2fd8acd24c248fc01e9264809f017404285bb02260c246828c490412002c004806d010e01840168233038a006c210808f009e025c103828700a6157c11d409780d2188c746404f805a0064050886b0196013a047c05d010e0d7c00d8b99011e188c5cf408f810a002c18490370f76413a030c05d0612002c0e280270052018400c8f3e80c30214006805b986a1e5a028c05d008a13f41848d050226096423383f908ea040c54980230b7601447ad81131eb2177c02ac055085a3d7202ac08500160d7c14d8081023a4a047b388251ec101462dd83091a0a002c028803900a600c4042800d053610841198fef01c600640074053861234141d44039810a01e4005829b090615ac5588075023a1574507842d00710146042805d0b76002c184829b1a0a02242418ab10aba12c402e8019085a4142025c08500ba01e40058c7113021072022c3091a0a0d7c624827908020ffc3fc8479020600ec0fa844116ea02ca005c35f06122c342928c0f062e002c05b80b080870214205842907fa119c54f91e3085a396a01cc4231c65009e02e80851bee37d43dd8df0804b011402a401b86be006c01289db0612044c3fd810703d6188c04a8b9701ce1a3c04b81d9165e1e6c06d86bd0a3e054402981a707162ffc0794025801a0174184801b0226009400581c500562e5c07383250fde0ce41e680270b76010c025800d0612006c089803880970174042837505e209640ec82fb0156318c3dd85ac808b0dd4042404380ba02142dd81c5000200fc014818d016a157423f848101e6138c85c402786b2003402e808506122a4c012801b006e189425591050b62044c5cb8339079a1fbc02184a7178a10dc66884010b860f641ee828103b20bec1e2936b0e32119c23f822b0016063c0e280e7064a0bd43f287e1259a4a6454f8ecd083e1ef4925924f0e764932012c3090036039c215805d010a1ac4474401b80c2006c3288027010a0c24312804b024e041403691050af200941428372804f0034042801b0612018401d81270ca2041403685b1043a08245498429220a1894192802707b202a4056828100b6076417d808f05ea1f8494c80b906ee0bc447a80450c1e014205cc085061216c41048a9308524414045860f083e3cc2013c01b0612018409386510b62087c19c800d061216c410f821d04122a4c21a84290076441405480ad012e009c3478b2f0d7a023c5e2864909320dba056c0c309b10116042801d008a20bc056802504ca3782056cf2901f639fa047c00d020a236404740a9801a0414051c133011d006e7aa800d00c2029c082801b011e021402e829506124414312804b053601fc04d86db1cba0da4730407f8862021402e8295090a01fc816902f069a40c203fc085004a0a54082806d0032194c3178351103a2c1c06a401b80ba021403080a7061200ec88286250152012c03f91f31cc6479c819801b199101fe02e806115260c242d8803b0c4a012c10e8a49014e07ac10f8111086e441433c84930ff211ec28f912b018212bc12c8b8710360e6c8588309007618940258403015a0064051807f217d) (ReplayFast.packedGroup 5 0x2c1af800303b20a6c00285bb0ad601a400d83e915660ef435686b30dad0026042805d003600040348309000607541af81d9062a12a415982070012002c14d800507d22d1c06385bb043a02f4241855d051e0d0a000c05d010a01f400780050b760c2400181d905f60fa4005801d022600042d680b504c2199a000c08500ba0c2400e81130016071403e800f000a16ec00183e9000200a400f818d0045007e042800f00fa0c2400e8113000a16ec00080290f76021402e83090016071400285bb0006076417d83e90686199c011400180ba0c2400285bb00060fa40008e26803b017404283090016071400780050b76000c1f4801d004e38941de856b1cf62a0473c401d80ba00142dd80290612002c0e2800303b20bec00e8021003e10a421683fd07fe119c27e90eb004a3f0c02a8fb8804b021403e8295004900860058005003a16ec02380210096017404283091f8e1eec7de4021891212047ac401f810a00a4267840a803b021402e81c500fa16ec5bb90b5152a183c00c8ff4801f0d7c311868f00ba0014184800303b2006c1f486df0dae2e645ba8bcb1a71001600e8005010a0c24082801b00060764542801d00160a6c036828705f60094007401d810a002c184835f0036000c14d810500da076418a881f150a008414382fb004a029a007c35f0612000c0ec8315103e006c54280210092002c14d8f5500fe42e2002c00d0612000c1f4809b0c1e0184027400386120d7c40f801b000616ec542800500420eb400781510d1e01da007c08500ba000c2dd801b150a0c24082800501d22cfc294835f103e00841d6806d04b20a1c11d87d50d46002c14d86250076027408686bf09fa13942d14005801a000c2dd8105001e028c006801b000616ec542800f057d000e02e800b038a00340078309003600ac042805d005e00b400280730006007c034800f04b2002c00e80971cf605d42a3402f8006007c311800f003600c42ef805d0962039c1d48001810a100c04f8000800b01740428003003e188c034800f04b20c2400d8005005e00c46ef8dd301ce164a018c00d00560c22017c00d001e0c2400f800300d20964005801b003a3794015c03304422d249b881fe803b02140168309005e062411987cf0cf61114315801d00660884020400580ba100c0008f011e123c1c04c8e9a8007021400f862300d2003c00581db007e00a400180050536008c036807300f227b400a402380ba100c00581ab0ca605044038017016a010c24091f30a8e482a00bc00b01ce019a002c08504b200a40ef800380ba00a401f801f0c4601a400782590016000c0028343002e00640ba81cf0132))) (q (ReplayFast.packedGroup 3 0x1a4032800921b610c4042800b003600045a3830900060fa400480050b7607540ec8f5905f60a6c1d48a6d003e031c1bb801304ce006439c80cc801300341848003003600041af806900ca2d1c00285bb07d2002400e804d004210b46f54021810a0074040806906120d7c032800303aa006c536801f0106002c0ec831509520a6c00283e9168e031c15985bb008a13f4200807b08ce1ba42c3401d810a01a4184835f00ca000c0ea801b14da007c005829b000a0fa45a380c70b76120c2b5855d003a00642a7906e803f0174184800303aa0d7c0ec831509520acc034800500361a3c36f8679173231645b3401d8612) (q (ReplayFast.packedGroup 2 0x2c0e381f5002a01b4311800507d2039c06385bb03b20bec0048667002d002e042800f00fa021418480030002039c0ea801107d2002c14d80050412031c2dd81d905f6002400b86f914520034307808b085a3a2a006c00d00690026184800307d2000407381d50022002c130400180120224184835f0002) (ReplayFast.packedGroup 0 0x612001c69a80850612000c0ea800106be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38662 : (runProg 6 (evenMask 217) (s38662,get4 s38662 0) p38662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h11 h13 h50 h66 h75 h77 h89 h98 h116 h118 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s38662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7203,(R u1 Z3 1)⟩,⟨Z984,Z4768,(R (R Z7722 u89 89) u116 116),Z984⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5720,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2511 113),Z6746,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R (R Z7316 u11 11) u75 75),(R u1 Z213 1)⟩,⟨(R Z1145 u118 118),Z5107,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1989,(R Z5859 u127 127),Z1989,Z1989⟩,⟨Z2864,(R Z6870 u116 116),Z2864,Z2864⟩⟩,⟨⟨Z377,Z4194,(R (R Z7397 u11 11) u75 75),Z377⟩,⟨Z1313,Z5352,Z1313,Z1313⟩,⟨Z2143,(R Z6212 u116 116),Z2143,Z2143⟩,⟨Z3108,(R Z6985 u89 89),Z3108,Z3108⟩⟩,⟨⟨(R u13 Z643 13),Z4462,(R Z7623 u118 118),(R u13 Z643 13)⟩,⟨(R (R Z1513 u77 77) u89 89),Z5538,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R u13 Z2314 13),(R Z6528 u89 89),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3380,Z7100,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R Z7232 u116 116),(R u1 Z43 1)⟩,⟨Z1018,(R Z4825 u127 127),Z7778,Z1018⟩,⟨(R Z1813 u97 97),(R Z5746 u127 127),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2615 113),(R (R (R Z6768 u11 11) u75 75) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z269,Z3986,(R (R Z7336 u11 11) u75 75),Z269⟩,⟨Z1180,(R Z5164 u127 127),Z1180,Z1180⟩,⟨Z2018,Z5960,Z2018,Z2018⟩,⟨(R u50 Z2960 50),(R Z6895 u116 116),(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u13 (R u1 Z411 1) 13),Z4266,(R (R Z7517 u89 89) u118 118),(R u13 (R u1 Z411 1) 13)⟩,⟨(R Z1358 u89 89),Z5391,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u98 Z2180 98),(R (R (R Z6272 u11 11) u75 75) u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3158,(R Z7016 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z770,Z4526,(R Z7655 u118 118),Z770⟩,⟨(R u96 Z1548 96),Z5573,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2348,Z6620,Z2348,Z2348⟩,⟨Z3437,(R Z7121 u89 89),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z152,Z3759,Z7261,Z152⟩,⟨Z1070,Z4878,Z7801,Z1070⟩,⟨(R Z1869 u116 116),(R Z5788 u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2720 113),Z6803,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u66 66),Z4054,(R (R Z7362 u11 11) u75 75),(R Z299 u66 66)⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨(R u48 Z2044 48),Z6052,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,Z6913,Z2999,Z2999⟩⟩,⟨⟨Z483,Z4330,(R Z7555 u116 116),Z483⟩,⟨Z1413,Z5432,Z1413,Z1413⟩,⟨Z2236,Z6416,Z2236,Z2236⟩,⟨Z3235,Z7039,Z3235,Z3235⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4618 u127 127),(R Z7676 u116 116),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1581 32),(R Z5649 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),(R Z6680 u118 118),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3500,Z7151,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z187,Z3832,(R Z7282 u116 116),Z187⟩,⟨Z1102,Z4991,(R Z7823 u118 118),Z1102⟩,⟨(R Z1920 u97 97),(R Z5827 u127 127),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2795,(R (R Z6834 u89 89) u118 118),Z2795,Z2795⟩⟩,⟨⟨Z335,(R Z4118 u127 127),(R (R Z7379 u11 11) u75 75),Z335⟩,⟨(R u96 Z1236 96),Z5280,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R Z6128 u89 89),Z2083,Z2083⟩,⟨Z3052,Z6956,Z3052,Z3052⟩⟩,⟨⟨(R Z511 u66 66),Z4398,(R Z7600 u118 118),(R Z511 u66 66)⟩,⟨(R u96 Z1451 96),Z5495,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R Z6471 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3323,(R (R Z7064 u11 11) u75 75),Z3323,Z3323⟩⟩,⟨⟨Z953,(R Z4726 u127 127),(R Z7705 u89 89),Z953⟩,⟨(R u96 Z1647 96),Z5684,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2431 112),(R Z6725 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3557,Z7168,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7209 u116 116),(R u65 Z24 65)⟩,⟨Z989,Z4779,(R (R Z7726 u89 89) u118 118),Z989⟩,⟨(R (R Z1786 u33 33) u51 51),Z5727,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2517 113),(R Z6753 u89 89),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R (R (R Z7321 u11 11) u75 75) u89 89),(R u65 Z232 65)⟩,⟨Z1149,(R Z5126 u127 127),Z1149,Z1149⟩,⟨Z1996,Z5864,Z1996,Z1996⟩,⟨(R (R Z2888 u116 116) u118 118),(R Z6876 u118 118),(R (R Z2888 u116 116) u118 118),(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨Z382,Z4210,Z7497,Z382⟩,⟨Z1317,Z5359,Z1317,Z1317⟩,⟨(R u98 Z2164 98),Z6228,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6990 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z697,Z4478,Z7628,Z697⟩,⟨(R (R Z1517 u77 77) u89 89),Z5543,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨Z2327,Z6576,Z2327,Z2327⟩,⟨Z3393,Z7104,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3699,(R Z7239 u89 89),(R u1 Z92 1)⟩,⟨Z1036,Z4846,(R Z7783 u116 116),Z1036⟩,⟨Z1818,Z5750,Z1818,Z1818⟩,⟨(R u50 Z2639 50),(R (R (R Z6773 u11 11) u75 75) u116 116),(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z277,Z4002,(R (R Z7340 u11 11) u75 75),Z277⟩,⟨Z1187,Z5174,Z1187,Z1187⟩,⟨Z2022,(R Z6008 u116 116),Z2022,Z2022⟩,⟨(R u50 Z2964 50),Z6899,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z4282,(R Z7534 u118 118),(R u13 (R u1 Z424 1) 13)⟩,⟨Z1371,(R Z5407 u127 127),Z1371,Z1371⟩,⟨Z2189,(R (R Z6284 u11 11) u75 75),Z2189,Z2189⟩,⟨Z3180,(R (R Z7022 u116 116) u118 118),Z3180,Z3180⟩⟩,⟨⟨(R Z774 u77 77),Z4542,(R Z7661 u116 116),(R Z774 u77 77)⟩,⟨(R u96 Z1558 96),(R Z5580 u127 127),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z6636 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3446,(R Z7126 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z159,Z3764,(R Z7266 u116 116),Z159⟩,⟨Z1077,(R Z4897 u127 127),(R Z7807 u116 116),Z1077⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z5801 u127 127),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z2731 u118 118),Z6811,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z309,Z4070,(R (R Z7366 u11 11) u75 75),Z309⟩,⟨(R u32 Z1206 32),Z5230,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2050 48),(R Z6080 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3018,(R (R (R Z6921 u11 11) u75 75) u89 89),Z3018,Z3018⟩⟩,⟨⟨Z489,Z4346,Z7562,Z489⟩,⟨(R u32 Z1420 32),Z5455,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2240 u75 75),(R Z6432 u118 118),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7049,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u50 Z899 50),(R Z4646 u127 127),(R Z7680 u118 118),(R u50 Z899 50)⟩,⟨(R u96 Z1601 96),Z5657,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2399,Z6696,Z2399,Z2399⟩,⟨Z3506,Z7156,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3859,(R Z7286 u118 118),(R Z191 u66 66)⟩,⟨Z1114,Z5019,(R (R Z7833 u116 116) u118 118),Z1114⟩,⟨Z1934,(R Z5831 u127 127),Z1934,Z1934⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6850 u116 116),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z342,Z4134,(R (R (R (R Z7383 u11 11) u75 75) u116 116) u118 118),Z342⟩,⟨(R u96 Z1244 96),Z5288,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6152 u118 118),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3077,(R Z6966 u118 118),Z3077,Z3077⟩⟩,⟨⟨Z591,Z4414,(R Z7607 u118 118),Z591⟩,⟨(R u96 Z1458 96),(R Z5505 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),Z6480,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3327,Z7082,Z3327,Z3327⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4739,(R Z7709 u89 89),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5695,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2471 48),Z6731,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3564,(R (R Z7176 u11 11) u75 75),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3660,Z7214,(R u65 Z29 65)⟩,⟨Z993,(R Z4812 u127 127),Z7769,Z993⟩,⟨Z1796,(R Z5731 u127 127),Z1796,Z1796⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z6759 u118 118),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z247,Z3882,(R (R (R Z7327 u11 11) u75 75) u118 118),Z247⟩,⟨Z1160,Z5135,Z1160,Z1160⟩,⟨Z2007,Z5869,Z2007,Z2007⟩,⟨(R u113 Z2924 113),Z6884,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z391,Z4234,Z7504,Z391⟩,⟨Z1348,Z5365,Z1348,Z1348⟩,⟨Z2168,(R (R Z6244 u11 11) u75 75),Z2168,Z2168⟩,⟨Z3140,(R Z7003 u116 116),Z3140,Z3140⟩⟩,⟨⟨(R Z719 u77 77),Z4494,(R Z7636 u89 89),(R Z719 u77 77)⟩,⟨(R u32 Z1530 32),Z5551,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,Z6592,Z2335,Z2335⟩,⟨Z3399,Z7111,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,(R (R Z7243 u89 89) u118 118),(R u65 Z115 65)⟩,⟨(R Z1040 u116 116),Z4854,(R Z7787 u118 118),(R Z1040 u116 116)⟩,⟨Z1843,Z5764,Z1843,Z1843⟩,⟨(R u50 Z2643 50),(R (R Z6777 u11 11) u75 75),(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z287,Z4018,(R (R (R Z7345 u11 11) u75 75) u89 89),Z287⟩,⟨Z1191,(R Z5191 u127 127),Z1191,Z1191⟩,⟨Z2026,Z6024,Z2026,Z2026⟩,⟨Z2985,Z6904,Z2985,Z2985⟩⟩,⟨⟨Z459,Z4298,(R Z7541 u118 118),Z459⟩,⟨Z1395,(R Z5416 u127 127),Z1395,Z1395⟩,⟨(R Z2214 u11 11),(R Z6381 u118 118),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3190,(R Z7026 u116 116),Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4574,Z7665,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z5584,Z1572,Z1572⟩,⟨(R u48 Z2363 48),Z6652,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3454,(R Z7139 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z173,Z3823,(R Z7272 u116 116),Z173⟩,⟨Z1090,Z4911,Z7812,Z1090⟩,⟨Z1901,(R Z5813 u127 127),Z1901,Z1901⟩,⟨Z2748,Z6816,Z2748,Z2748⟩⟩,⟨⟨Z320,Z4086,(R (R (R Z7371 u11 11) u75 75) u116 116),Z320⟩,⟨(R u32 Z1215 32),Z5255,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6092,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3033,(R (R (R Z6926 u11 11) u75 75) u116 116),Z3033,Z3033⟩⟩,⟨⟨Z497,Z4362,(R Z7572 u116 116),Z497⟩,⟨(R u32 Z1430 32),(R Z5463 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z6444,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7055 u11 11) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z904 u17 17),Z4678,Z7687,(R Z904 u17 17)⟩,⟨(R Z1624 u127 127),Z5661,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2405 48),Z6712,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3521,(R Z7160 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z3863,(R (R Z7307 u11 11) u75 75),(R u13 (R u1 Z199 1) 13)⟩,⟨Z1122,(R Z5072 u127 127),(R Z7842 u116 116),Z1122⟩,⟨Z1954,Z5835,Z1954,Z1954⟩,⟨Z2832,(R Z6857 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z349,Z4154,(R (R (R Z7387 u11 11) u75 75) u116 116),Z349⟩,⟨(R Z1275 u17 17),(R Z5309 u127 127),(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2122,Z6164,Z2122,Z2122⟩,⟨Z3088,Z6973,Z3088,Z3088⟩⟩,⟨⟨Z617,Z4430,(R Z7613 u118 118),Z617⟩,⟨(R u13 Z1478 13),Z5521,(R u13 Z1478 13),(R u13 Z1478 13)⟩,⟨(R u112 Z2285 112),Z6492,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩,⟨⟨Z970,Z4746,(R (R Z7713 u89 89) u118 118),Z970⟩,⟨(R u96 Z1655 96),(R Z5701 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2475 112),(R Z6737 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3614,(R (R Z7181 u11 11) u75 75),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3666,(R Z7222 u118 118),(R u1 Z37 1)⟩,⟨Z1008,Z4818,Z7774,Z1008⟩,⟨Z1800,(R Z5742 u127 127),Z1800,Z1800⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6763,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z263,Z3886,(R (R Z7331 u11 11) u75 75),Z263⟩,⟨Z1167,(R Z5147 u127 127),Z1167,Z1167⟩,⟨Z2014,(R Z5934 u118 118),Z2014,Z2014⟩,⟨(R u113 Z2936 113),Z6889,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z403,(R Z4250 u127 127),Z7511,Z403⟩,⟨(R Z1354 u89 89),Z5374,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2172,(R (R Z6264 u11 11) u75 75),Z2172,Z2172⟩,⟨(R Z3154 u127 127),Z7008,(R Z3154 u127 127),(R Z3154 u127 127)⟩⟩,⟨⟨Z724,(R Z4510 u127 127),(R Z7640 u89 89),Z724⟩,⟨(R u32 Z1534 32),Z5562,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),Z6604,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3432,Z7115,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R Z7247 u89 89),(R u65 Z127 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4868,Z7792,(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1848 98),(R Z5782 u127 127),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2647,Z6797,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u66 66),Z4038,(R (R (R Z7349 u11 11) u75 75) u89 89),(R Z294 u66 66)⟩,⟨Z1195,Z5208,Z1195,Z1195⟩,⟨Z2030,(R (R Z6040 u11 11) u75 75),Z2030,Z2030⟩,⟨(R Z2994 u114 114),Z6909,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z477,Z4314,Z7545,Z477⟩,⟨(R (R Z1409 u75 75) u89 89),Z5426,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2226,Z6396,Z2226,Z2226⟩,⟨(R Z3210 u118 118),(R Z7030 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4590,Z7669,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z5603,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),(R Z6664 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3462,(R Z7146 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z177,Z3828,(R (R Z7278 u116 116) u118 118),Z177⟩,⟨Z1095,Z4945,(R Z7819 u116 116),Z1095⟩,⟨Z1911,Z5823,Z1911,Z1911⟩,⟨(R u50 Z2752 50),Z6828,(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z329,Z4102,(R (R Z7375 u11 11) u75 75),Z329⟩,⟨(R u32 Z1221 32),(R Z5267 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),Z6115,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3048 u127 127),(R (R Z6931 u11 11) u75 75),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z506 u66 66),Z4382,(R (R Z7583 u89 89) u118 118),(R Z506 u66 66)⟩,⟨(R u96 Z1444 96),(R Z5480 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),Z6460,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3319,(R (R Z7060 u11 11) u75 75),Z3319,Z3319⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4702,(R (R Z7700 u89 89) u118 118),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1643 96),Z5674,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R Z6720 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3528,(R Z7164 u118 118),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3869,(R (R Z7312 u11 11) u75 75),(R u1 Z206 1)⟩,⟨Z1138,Z5093,Z1138,Z1138⟩,⟨(R u98 Z1963 98),(R Z5852 u127 127),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2837 u127 127),(R Z6864 u118 118),(R Z2837 u127 127),(R Z2837 u127 127)⟩⟩,⟨⟨Z353,Z4170,(R (R (R Z7391 u11 11) u75 75) u118 118),Z353⟩,⟨(R (R Z1280 u17 17) u57 57),Z5332,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R Z2134 u97 97),(R Z6192 u89 89),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3101,Z6978,Z3101,Z3101⟩⟩,⟨⟨(R u13 Z634 13),Z4446,(R Z7619 u116 116),(R u13 Z634 13)⟩,⟨(R u13 Z1485 13),Z5532,(R u13 Z1485 13),(R u13 Z1485 13)⟩,⟨Z2307,(R (R Z6512 u89 89) u116 116),Z2307,Z2307⟩,⟨Z3372,Z7092,Z3372,Z3372⟩⟩,⟨⟨Z980,(R Z4750 u127 127),(R (R (R Z7718 u89 89) u116 116) u118 118),Z980⟩,⟨(R u98 Z1749 98),(R Z5706 u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2481 112),(R Z6742 u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3618,(R (R Z7185 u11 11) u75 75),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7206,(R u1 Z4 1)⟩,⟨Z985,Z4774,(R (R Z7723 u89 89) u118 118),Z985⟩,⟨Z1765,Z5721,Z1765,Z1765⟩,⟨(R u113 Z2512 113),(R (R Z6748 u11 11) u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R (R Z7317 u11 11) u75 75),(R u65 Z221 65)⟩,⟨(R Z1146 u118 118),Z5111,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1990,Z5860,Z1990,Z1990⟩,⟨Z2865,(R Z6871 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z378,Z4198,Z7489,Z378⟩,⟨Z1314,Z5353,Z1314,Z1314⟩,⟨Z2146,(R Z6216 u118 118),Z2146,Z2146⟩,⟨Z3109,(R (R Z6986 u89 89) u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u13 Z644 13),(R Z4466 u127 127),(R Z7624 u118 118),(R u13 Z644 13)⟩,⟨(R Z1514 u89 89),Z5539,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u13 Z2315 13),(R Z6529 u89 89),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3384,(R Z7101 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3677,(R Z7233 u118 118),Z88⟩,⟨Z1021,Z4830,Z7780,Z1021⟩,⟨(R Z1814 u97 97),Z5747,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2616 113),(R (R Z6770 u11 11) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z3990,(R (R (R Z7337 u11 11) u75 75) u116 116),Z270⟩,⟨Z1181,Z5167,Z1181,Z1181⟩,⟨Z2019,Z5964,Z2019,Z2019⟩,⟨(R u50 Z2961 50),(R Z6896 u118 118),(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R u1 Z414 1),Z4270,(R Z7519 u89 89),(R u1 Z414 1)⟩,⟨Z1359,Z5393,Z1359,Z1359⟩,⟨Z2181,(R (R (R Z6274 u11 11) u75 75) u118 118),Z2181,Z2181⟩,⟨Z3163,(R Z7017 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z4530,Z7656,(R (R Z771 u75 75) u77 77)⟩,⟨(R u96 Z1549 96),Z5574,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2349 48),Z6624,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3439,(R (R Z7122 u89 89) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z154,Z3760,Z7262,Z154⟩,⟨Z1071,Z4879,(R (R Z7803 u116 116) u118 118),Z1071⟩,⟨Z1871,Z5791,Z1871,Z1871⟩,⟨(R u113 Z2724 113),Z6804,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z300,Z4058,(R (R Z7363 u11 11) u75 75),Z300⟩,⟨Z1200,Z5225,Z1200,Z1200⟩,⟨(R u48 Z2045 48),(R Z6060 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,Z6914,Z3005,Z3005⟩⟩,⟨⟨Z484,Z4334,(R Z7556 u116 116),Z484⟩,⟨(R u32 Z1414 32),Z5448,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2237 u75 75),Z6420,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3236,Z7044,Z3236,Z3236⟩⟩,⟨⟨Z883,Z4626,(R Z7677 u116 116),Z883⟩,⟨(R u32 Z1582 32),(R Z5652 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),(R Z6684 u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3501,(R Z7152 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3852,(R Z7283 u118 118),(R Z188 u66 66)⟩,⟨Z1103,Z4992,(R Z7825 u118 118),Z1103⟩,⟨(R Z1922 u97 97),Z5828,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2796,(R Z6835 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z336,Z4122,(R (R Z7380 u11 11) u75 75),Z336⟩,⟨(R u96 Z1238 96),(R Z5284 u127 127),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2084,Z6136,Z2084,Z2084⟩,⟨Z3054,(R Z6960 u89 89),Z3054,Z3054⟩⟩,⟨⟨Z565,Z4402,Z7601,Z565⟩,⟨(R u96 Z1452 96),Z5496,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R Z6472 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3324,(R (R Z7065 u11 11) u75 75),Z3324,Z3324⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z4730 u127 127),(R (R Z7706 u89 89) u116 116),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),(R Z5686 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2432 112),(R Z6726 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3559,Z7169,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R Z7210 u118 118),(R u65 Z25 65)⟩,⟨Z990,Z4780,(R Z7728 u89 89),Z990⟩,⟨(R (R Z1788 u33 33) u51 51),Z5728,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2519 113),Z6755,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R (R Z7323 u11 11) u75 75),(R u65 Z233 65)⟩,⟨Z1152,Z5127,Z1152,Z1152⟩,⟨Z2001,(R Z5865 u127 127),Z2001,Z2001⟩,⟨(R Z2890 u118 118),(R Z6877 u118 118),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z383,Z4222,Z7498,Z383⟩,⟨Z1327,Z5360,Z1327,Z1327⟩,⟨Z2165,Z6232,Z2165,Z2165⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z6991 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z714,Z4482,Z7629,Z714⟩,⟨(R (R Z1518 u77 77) u89 89),Z5545,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨Z2329,(R Z6580 u116 116),Z2329,Z2329⟩,⟨Z3394,(R Z7107 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R Z7240 u89 89),(R u1 Z100 1)⟩,⟨(R Z1037 u116 116),(R Z4848 u127 127),(R Z7784 u116 116),(R Z1037 u116 116)⟩,⟨Z1824,(R Z5751 u127 127),Z1824,Z1824⟩,⟨(R u50 Z2640 50),(R (R (R Z6774 u11 11) u75 75) u118 118),(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z281,Z4006,(R (R Z7341 u11 11) u75 75),Z281⟩,⟨Z1188,Z5179,Z1188,Z1188⟩,⟨Z2023,(R Z6012 u118 118),Z2023,Z2023⟩,⟨Z2965,Z6900,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4286,Z7536,(R u1 Z426 1)⟩,⟨Z1375,Z5413,Z1375,Z1375⟩,⟨Z2201,(R (R Z6285 u11 11) u75 75),Z2201,Z2201⟩,⟨Z3181,(R Z7023 u116 116),Z3181,Z3181⟩⟩,⟨⟨(R Z775 u75 75),Z4546,(R Z7662 u118 118),(R Z775 u75 75)⟩,⟨(R u96 Z1559 96),Z5581,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),Z6640,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3447,(R Z7127 u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z160,Z3820,(R Z7267 u118 118),Z160⟩,⟨Z1078,(R Z4900 u127 127),(R Z7808 u118 118),Z1078⟩,⟨(R (R Z1896 u33 33) u53 53),Z5807,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u50 Z2745 50),(R Z6812 u116 116),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z310,Z4074,(R (R Z7368 u11 11) u75 75),Z310⟩,⟨(R u32 Z1209 32),Z5231,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R Z6081 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6923 u11 11) u75 75),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z491,Z4350,Z7565,Z491⟩,⟨(R u32 Z1424 32),Z5456,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2241 u75 75),Z6433,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7050,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u50 Z901 50),Z4654,(R Z7681 u118 118),(R u50 Z901 50)⟩,⟨(R u96 Z1603 96),Z5658,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2401,Z6700,Z2401,Z2401⟩,⟨Z3512,Z7157,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3860,Z7287,(R Z193 u66 66)⟩,⟨Z1116,(R Z5028 u127 127),(R Z7837 u116 116),Z1116⟩,⟨(R Z1946 u34 34),Z5832,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6851 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z346,Z4138,(R (R (R Z7384 u11 11) u75 75) u116 116),Z346⟩,⟨(R u96 Z1245 96),(R Z5291 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z6153,Z2110,Z2110⟩,⟨Z3078,Z6967,Z3078,Z3078⟩⟩,⟨⟨(R Z612 u75 75),(R Z4418 u127 127),Z7608,(R Z612 u75 75)⟩,⟨Z1463,Z5506,Z1463,Z1463⟩,⟨(R u112 Z2279 112),Z6484,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3328,Z7083,Z3328,Z3328⟩⟩,⟨⟨Z967,Z4741,(R Z7710 u89 89),Z967⟩,⟨(R u96 Z1652 96),Z5696,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2472 112),(R (R Z6732 u11 11) u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3566,(R (R (R Z7177 u11 11) u75 75) u89 89),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3661,(R Z7216 u89 89),(R u65 Z31 65)⟩,⟨Z996,Z4815,(R Z7770 u116 116),Z996⟩,⟨Z1797,Z5738,Z1797,Z1797⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6760,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z258,Z3883,(R (R Z7328 u11 11) u75 75),Z258⟩,⟨Z1161,(R Z5137 u127 127),Z1161,Z1161⟩,⟨Z2009,(R Z5870 u127 127),Z2009,Z2009⟩,⟨(R u113 Z2927 113),(R (R Z6885 u11 11) u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z4238,Z7505,Z392⟩,⟨Z1350,Z5369,Z1350,Z1350⟩,⟨Z2169,(R (R Z6248 u11 11) u75 75),Z2169,Z2169⟩,⟨Z3141,(R Z7004 u118 118),Z3141,Z3141⟩⟩,⟨⟨(R Z720 u77 77),Z4498,(R (R Z7637 u89 89) u116 116),(R Z720 u77 77)⟩,⟨(R u32 Z1531 32),Z5557,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,Z6595,Z2338,Z2338⟩,⟨Z3412,(R Z7112 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R Z7244 u89 89),(R u65 Z117 65)⟩,⟨(R Z1041 u116 116),Z4860,(R Z7788 u118 118),(R Z1041 u116 116)⟩,⟨(R Z1844 u34 34),Z5765,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 Z2644 50),(R (R Z6778 u11 11) u75 75),(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z288,Z4026,(R (R (R Z7346 u11 11) u75 75) u89 89),Z288⟩,⟨Z1192,(R Z5192 u127 127),Z1192,Z1192⟩,⟨Z2027,Z6032,Z2027,Z2027⟩,⟨Z2988,Z6905,Z2988,Z2988⟩⟩,⟨⟨Z471,Z4302,Z7542,Z471⟩,⟨Z1404,(R Z5417 u127 127),Z1404,Z1404⟩,⟨Z2217,(R Z6384 u118 118),Z2217,Z2217⟩,⟨Z3191,(R Z7027 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4578,Z7666,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),(R Z5585 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2364 48),(R (R Z6656 u116 116) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,(R Z7140 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z174,Z3824,(R Z7273 u118 118),Z174⟩,⟨Z1091,Z4923,Z7813,Z1091⟩,⟨Z1905,Z5814,Z1905,Z1905⟩,⟨Z2749,(R Z6823 u116 116),Z2749,Z2749⟩⟩,⟨⟨Z323,Z4090,(R (R (R Z7372 u11 11) u75 75) u118 118),Z323⟩,⟨(R u32 Z1216 32),(R Z5257 u127 127),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6100,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3034,(R (R (R Z6927 u11 11) u75 75) u118 118),Z3034,Z3034⟩⟩,⟨⟨Z498,Z4370,(R Z7579 u89 89),Z498⟩,⟨(R u32 Z1431 32),Z5473,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z6448,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7056 u11 11) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z920,Z4682,(R Z7697 u89 89),Z920⟩,⟨(R u32 Z1629 32),Z5668,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6713,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3522,(R Z7161 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,(R (R Z7308 u11 11) u75 75),(R u1 Z200 1)⟩,⟨Z1126,Z5080,(R Z7847 u118 118),Z1126⟩,⟨(R u98 Z1955 98),(R Z5836 u127 127),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2834 u127 127),(R Z6858 u118 118),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z350,Z4158,(R (R (R Z7388 u11 11) u75 75) u118 118),Z350⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z5312 u127 127),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2130 u97 97),Z6168,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3094,Z6974,Z3094,Z3094⟩⟩,⟨⟨(R u13 Z621 13),Z4434,Z7614,(R u13 Z621 13)⟩,⟨(R u13 Z1480 13),Z5526,(R u13 Z1480 13),(R u13 Z1480 13)⟩,⟨(R u112 Z2286 112),(R Z6500 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3337,(R Z7089 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z971,Z4747,(R Z7714 u89 89),Z971⟩,⟨(R u96 Z1656 96),Z5702,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z6739,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,(R (R (R Z7182 u11 11) u75 75) u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3668,Z7223,(R u1 Z38 1)⟩,⟨Z1015,Z4820,Z7775,Z1015⟩,⟨Z1808,Z5743,Z1808,Z1808⟩,⟨(R u113 Z2612 113),(R (R Z6765 u11 11) u75 75),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3974,(R (R (R Z7332 u11 11) u75 75) u89 89),Z265⟩,⟨Z1173,(R Z5156 u127 127),Z1173,Z1173⟩,⟨Z2015,Z5942,Z2015,Z2015⟩,⟨Z2946,(R Z6890 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z404,Z4254,(R Z7513 u89 89),Z404⟩,⟨(R Z1355 u89 89),Z5379,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u98 Z2176 98),(R (R Z6268 u11 11) u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R Z3155 u127 127),(R Z7010 u116 116),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R u13 Z738 13),Z4514,(R Z7641 u89 89),(R u13 Z738 13)⟩,⟨(R u32 Z1535 32),Z5563,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R Z6608 u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3433,Z7117,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7258,(R u65 Z130 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4871,(R Z7797 u116 116),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1851,Z5784,Z1851,Z1851⟩,⟨Z2648,Z6799,Z2648,Z2648⟩⟩,⟨⟨(R Z295 u66 66),Z4042,(R (R (R Z7350 u11 11) u75 75) u89 89),(R Z295 u66 66)⟩,⟨Z1196,Z5211,Z1196,Z1196⟩,⟨(R u48 Z2032 48),Z6045,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2996 u114 114),Z6910,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z478,Z4318,Z7551,Z478⟩,⟨(R (R Z1410 u75 75) u89 89),Z5427,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2227,Z6402,Z2227,Z2227⟩,⟨Z3222,Z7032,Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4598,Z7672,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5606,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),(R Z6668 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3465,(R Z7147 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3829,(R Z7279 u116 116),Z184⟩,⟨Z1096,Z4962,(R Z7820 u116 116),Z1096⟩,⟨Z1912,Z5824,Z1912,Z1912⟩,⟨(R u50 Z2753 50),(R Z6831 u89 89),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z330,Z4106,(R (R Z7376 u11 11) u75 75),Z330⟩,⟨(R u96 Z1229 96),Z5269,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),Z6116,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3049,Z6950,Z3049,Z3049⟩⟩,⟨⟨(R Z507 u66 66),Z4386,(R Z7584 u89 89),(R Z507 u66 66)⟩,⟨(R u96 Z1445 96),Z5482,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),Z6464,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3320,(R (R Z7061 u11 11) u75 75),Z3320,Z3320⟩⟩,⟨⟨Z936,(R Z4706 u127 127),(R Z7701 u89 89),Z936⟩,⟨(R u96 Z1644 96),Z5677,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6722,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3533,(R Z7165 u118 118),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3870,(R (R Z7313 u11 11) u75 75),(R u1 Z207 1)⟩,⟨Z1142,(R Z5101 u127 127),Z1142,Z1142⟩,⟨(R u98 Z1968 98),Z5855,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2838 u127 127),Z6865,(R Z2838 u127 127),(R Z2838 u127 127)⟩⟩,⟨⟨Z354,Z4182,(R (R Z7393 u11 11) u75 75),Z354⟩,⟨Z1307,Z5334,Z1307,Z1307⟩,⟨(R Z2135 u97 97),Z6200,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3103 u116 116),Z6981,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u13 Z637 13),Z4450,(R Z7620 u116 116),(R u13 Z637 13)⟩,⟨(R u13 Z1486 13),Z5533,(R u13 Z1486 13),(R u13 Z1486 13)⟩,⟨(R u13 Z2308 13),(R (R Z6516 u89 89) u118 118),(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3375,(R Z7096 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z981,Z4760,(R (R Z7719 u89 89) u116 116),Z981⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z5707 u127 127),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2482 112),(R Z6743 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3619,(R (R Z7186 u11 11) u75 75),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7207,(R u1 Z5 1)⟩,⟨Z986,Z4775,(R (R Z7724 u89 89) u118 118),Z986⟩,⟨Z1770,Z5723,Z1770,Z1770⟩,⟨(R u113 Z2514 113),Z6750,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R (R Z7318 u11 11) u75 75),(R u65 Z226 65)⟩,⟨(R Z1147 u118 118),(R Z5114 u127 127),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1993,(R Z5861 u127 127),Z1993,Z1993⟩,⟨Z2866,(R Z6872 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z379,Z4202,(R Z7490 u89 89),Z379⟩,⟨Z1315,Z5357,Z1315,Z1315⟩,⟨Z2159,Z6220,Z2159,Z2159⟩,⟨Z3115,(R (R Z6987 u89 89) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z671,Z4470,(R Z7626 u118 118),Z671⟩,⟨(R (R Z1515 u77 77) u89 89),Z5540,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2316,(R Z6532 u89 89),Z2316,Z2316⟩,⟨Z3388,(R Z7102 u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7235,(R u1 Z89 1)⟩,⟨Z1027,Z4839,Z7781,Z1027⟩,⟨(R Z1815 u97 97),Z5748,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2617 113),(R (R Z6771 u11 11) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z272,Z3994,(R (R (R Z7338 u11 11) u75 75) u118 118),Z272⟩,⟨Z1185,Z5168,Z1185,Z1185⟩,⟨Z2020,(R (R Z5968 u11 11) u75 75),Z2020,Z2020⟩,⟨Z2962,Z6897,Z2962,Z2962⟩⟩,⟨⟨(R u1 Z415 1),Z4274,(R Z7521 u89 89),(R u1 Z415 1)⟩,⟨Z1360,Z5394,Z1360,Z1360⟩,⟨(R u98 Z2182 98),(R (R (R Z6276 u11 11) u75 75) u118 118),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3175,Z7018,Z3175,Z3175⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z4534,Z7659,(R (R Z772 u75 75) u77 77)⟩,⟨(R u96 Z1556 96),(R Z5576 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2350 48),Z6628,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3441,(R (R Z7123 u89 89) u118 118),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z156,Z3761,Z7263,Z156⟩,⟨Z1072,(R Z4882 u127 127),(R Z7804 u116 116),Z1072⟩,⟨Z1873,Z5792,Z1873,Z1873⟩,⟨(R u113 Z2725 113),(R Z6807 u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z305,Z4062,(R (R (R Z7364 u11 11) u75 75) u116 116),Z305⟩,⟨Z1201,Z5227,Z1201,Z1201⟩,⟨(R u48 Z2047 48),Z6068,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3006,Z6915,Z3006,Z3006⟩⟩,⟨⟨Z486,Z4338,(R Z7558 u118 118),Z486⟩,⟨(R u32 Z1418 32),Z5450,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2238 u75 75),Z6424,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3264,(R Z7047 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z894,Z4634,(R Z7678 u118 118),Z894⟩,⟨(R u96 Z1599 96),Z5653,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R Z6688 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3503,(R Z7153 u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3854,(R Z7284 u118 118),(R Z189 u66 66)⟩,⟨Z1105,(R Z5001 u127 127),Z7828,Z1105⟩,⟨(R Z1923 u97 97),Z5829,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2797,(R Z6836 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z340,Z4126,(R (R Z7381 u11 11) u75 75),Z340⟩,⟨(R u96 Z1241 96),Z5286,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2107 u33 33) u57 57),Z6140,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3074,Z6962,Z3074,Z3074⟩⟩,⟨⟨(R Z588 u11 11),Z4406,Z7605,(R Z588 u11 11)⟩,⟨(R u96 Z1456 96),Z5501,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R Z6473 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3325,(R (R Z7066 u11 11) u75 75),Z3325,Z3325⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4734,(R (R Z7707 u89 89) u118 118),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1649 96),(R Z5692 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6727,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3560,(R (R Z7174 u11 11) u75 75),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,Z7212,(R u65 Z26 65)⟩,⟨Z991,Z4802,(R Z7729 u89 89),Z991⟩,⟨(R (R Z1789 u33 33) u51 51),Z5729,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6757,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R (R Z7325 u11 11) u75 75),(R u65 Z239 65)⟩,⟨Z1155,Z5132,Z1155,Z1155⟩,⟨Z2004,(R Z5867 u127 127),Z2004,Z2004⟩,⟨(R (R Z2892 u116 116) u118 118),Z6879,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z385,Z4226,(R Z7501 u89 89),Z385⟩,⟨Z1333,(R Z5362 u127 127),Z1333,Z1333⟩,⟨Z2166,(R (R Z6240 u11 11) u75 75),Z2166,Z2166⟩,⟨(R (R Z3131 u53 53) u57 57),Z7001,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z715,Z4486,(R Z7634 u89 89),Z715⟩,⟨(R u32 Z1520 32),Z5547,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2332,(R Z6584 u118 118),Z2332,Z2332⟩,⟨Z3395,Z7109,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3703,(R Z7241 u89 89),(R u1 Z101 1)⟩,⟨(R Z1038 u116 116),Z4850,(R Z7785 u116 116),(R Z1038 u116 116)⟩,⟨Z1828,(R Z5752 u127 127),Z1828,Z1828⟩,⟨(R u50 Z2641 50),(R (R Z6775 u11 11) u75 75),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z282,Z4010,(R (R Z7342 u11 11) u75 75),Z282⟩,⟨Z1189,(R Z5186 u127 127),Z1189,Z1189⟩,⟨Z2024,Z6016,Z2024,Z2024⟩,⟨Z2982,(R (R Z6901 u11 11) u75 75),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z441 65),Z4290,Z7539,(R u65 Z441 65)⟩,⟨(R Z1383 u11 11),(R Z5414 u127 127),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2203,(R (R Z6288 u11 11) u75 75),Z2203,Z2203⟩,⟨Z3182,(R Z7024 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4550 u127 127),Z7663,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5582,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z6644,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3449,Z7137,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z161,Z3821,Z7268,Z161⟩,⟨Z1082,Z4901,(R Z7810 u118 118),Z1082⟩,⟨(R (R Z1897 u33 33) u53 53),Z5809,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u50 Z2746 50),(R Z6813 u118 118),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z315,Z4078,(R (R Z7369 u11 11) u75 75),Z315⟩,⟨(R u32 Z1210 32),(R Z5234 u127 127),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2061 112),(R Z6084 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6924 u11 11) u75 75),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z492,Z4354,Z7569,Z492⟩,⟨(R u32 Z1425 32),Z5459,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z6436,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7051,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u50 Z902 50),Z4666,Z7683,(R u50 Z902 50)⟩,⟨(R u96 Z1604 96),Z5659,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2402 48),Z6704,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3515,(R (R Z7158 u116 116) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3861,Z7289,Z194⟩,⟨Z1120,(R Z5053 u127 127),(R Z7838 u116 116),Z1120⟩,⟨(R Z1950 u34 34),Z5833,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6852,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z347,Z4142,(R (R (R Z7385 u11 11) u75 75) u116 116),Z347⟩,⟨(R u96 Z1247 96),Z5300,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2113,Z6156,Z2113,Z2113⟩,⟨Z3081,Z6968,Z3081,Z3081⟩⟩,⟨⟨(R Z614 u75 75),Z4422,Z7611,(R Z614 u75 75)⟩,⟨Z1466,(R Z5508 u127 127),Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z6488,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3331,(R Z7084 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z968,Z4743,(R Z7711 u89 89),Z968⟩,⟨(R u96 Z1653 96),Z5699,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2473 112),Z6734,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3572,(R (R Z7179 u11 11) u75 75),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3663,Z7218,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z999,Z4816,(R Z7771 u118 118),Z999⟩,⟨Z1798,Z5740,Z1798,Z1798⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6761,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z261,Z3884,(R (R Z7329 u11 11) u75 75),Z261⟩,⟨Z1164,Z5139,Z1164,Z1164⟩,⟨Z2010,(R Z5871 u127 127),Z2010,Z2010⟩,⟨(R u113 Z2930 113),Z6887,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z400,Z4242,Z7508,Z400⟩,⟨Z1351,Z5370,Z1351,Z1351⟩,⟨(R u98 Z2170 98),(R (R (R Z6252 u11 11) u75 75) u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3152 u127 127),Z7005,(R Z3152 u127 127),(R Z3152 u127 127)⟩⟩,⟨⟨(R Z721 u77 77),Z4502,(R (R Z7638 u89 89) u118 118),(R Z721 u77 77)⟩,⟨(R u32 Z1532 32),Z5560,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,Z6596,Z2342,Z2342⟩,⟨Z3417,(R Z7113 u118 118),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R Z7245 u89 89),(R u65 Z118 65)⟩,⟨Z1042,Z4862,(R Z7789 u118 118),Z1042⟩,⟨(R u98 Z1845 98),Z5775,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2645,Z6793,Z2645,Z2645⟩⟩,⟨⟨Z289,Z4030,(R (R (R (R Z7347 u11 11) u75 75) u89 89) u116 116),Z289⟩,⟨Z1193,Z5197,Z1193,Z1193⟩,⟨Z2028,Z6035,Z2028,Z2028⟩,⟨Z2991,(R Z6906 u89 89),Z2991,Z2991⟩⟩,⟨⟨Z472,Z4306,Z7543,Z472⟩,⟨(R (R Z1407 u75 75) u89 89),Z5420,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2218,Z6388,Z2218,Z2218⟩,⟨(R Z3206 u118 118),(R Z7028 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4582,(R Z7667 u116 116),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),(R Z5586 u127 127),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),(R Z6658 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,Z7144,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z175,Z3825,Z7274,Z175⟩,⟨Z1093,Z4925,Z7815,Z1093⟩,⟨Z1906,(R Z5815 u127 127),Z1906,Z1906⟩,⟨Z2750,(R Z6824 u118 118),Z2750,Z2750⟩⟩,⟨⟨Z326,Z4094,(R (R Z7373 u11 11) u75 75),Z326⟩,⟨(R u32 Z1218 32),Z5263,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6104,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3046 u127 127),(R (R Z6928 u11 11) u75 75),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z501,Z4374,(R Z7581 u89 89),Z501⟩,⟨(R u32 Z1432 32),Z5476,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R Z6450 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3317,(R (R (R Z7057 u11 11) u75 75) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4686,(R Z7698 u89 89),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1636 32),Z5669,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2408 48),(R (R Z6715 u11 11) u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3524,(R Z7162 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3867,(R (R (R Z7309 u11 11) u75 75) u89 89),(R u1 Z201 1)⟩,⟨Z1127,(R Z5087 u127 127),Z1127,Z1127⟩,⟨(R u98 Z1957 98),(R Z5837 u127 127),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2835 u127 127),Z6862,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z351,Z4162,(R (R (R Z7389 u11 11) u75 75) u118 118),Z351⟩,⟨(R (R Z1278 u17 17) u57 57),Z5329,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R Z2131 u97 97),(R (R Z6172 u11 11) u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3099 u116 116),(R Z6976 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u13 Z622 13),Z4438,Z7617,(R u13 Z622 13)⟩,⟨(R u13 Z1483 13),Z5529,(R u13 Z1483 13),(R u13 Z1483 13)⟩,⟨(R u112 Z2287 112),(R Z6504 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,(R Z7090 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z972,Z4748,(R Z7716 u89 89),Z972⟩,⟨(R u96 Z1657 96),(R Z5704 u127 127),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),Z6740,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,(R (R (R Z7183 u11 11) u75 75) u118 118),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3670,Z7224,(R u1 Z40 1)⟩,⟨Z1016,Z4821,(R Z7776 u116 116),Z1016⟩,⟨Z1811,Z5744,Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R (R Z6766 u11 11) u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z3978,(R (R Z7334 u11 11) u75 75),Z267⟩,⟨Z1177,Z5157,Z1177,Z1177⟩,⟨Z2016,Z5955,Z2016,Z2016⟩,⟨Z2958,Z6893,Z2958,Z2958⟩⟩,⟨⟨Z405,Z4258,(R Z7514 u89 89),Z405⟩,⟨(R Z1356 u89 89),(R Z5381 u127 127),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u98 Z2177 98),(R (R (R Z6269 u11 11) u75 75) u116 116),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3156,(R Z7011 u118 118),Z3156,Z3156⟩⟩,⟨⟨(R u13 Z739 13),Z4518,(R Z7642 u89 89),(R u13 Z739 13)⟩,⟨(R u96 Z1546 96),Z5564,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),(R Z6612 u118 118),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3434,(R Z7119 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3756,(R Z7259 u116 116),(R Z139 u75 75)⟩,⟨(R (R Z1067 u17 17) u53 53),(R Z4875 u127 127),(R Z7798 u118 118),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u98 Z1857 98),(R Z5785 u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2718 113),(R Z6800 u116 116),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4046 u127 127),(R (R (R Z7351 u11 11) u75 75) u89 89),(R Z296 u66 66)⟩,⟨Z1197,Z5213,Z1197,Z1197⟩,⟨(R u48 Z2038 48),Z6046,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2997 u114 114),(R Z6911 u116 116),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z479,Z4322,(R Z7553 u116 116),Z479⟩,⟨(R Z1411 u75 75),Z5429,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2229,Z6404,Z2229,Z2229⟩,⟨Z3232,Z7033,Z3232,Z3232⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4602,(R Z7674 u116 116),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1579 32),(R Z5624 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),(R Z6672 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3467,Z7148,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3830,(R Z7280 u116 116),Z185⟩,⟨Z1100,Z4967,(R Z7821 u116 116),Z1100⟩,⟨(R Z1918 u97 97),Z5825,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2754,(R Z6832 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z332,Z4110,(R (R (R Z7377 u11 11) u75 75) u116 116),Z332⟩,⟨(R u96 Z1232 96),Z5274,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),Z6120,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3050 u127 127),(R Z6954 u118 118),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R Z509 u66 66),Z4390,Z7597,(R Z509 u66 66)⟩,⟨(R u96 Z1446 96),Z5483,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),Z6468,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3321,(R (R (R Z7062 u11 11) u75 75) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z941,Z4710,(R Z7702 u89 89),Z941⟩,⟨(R u96 Z1645 96),(R Z5679 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),Z6723,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3543,(R Z7166 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z211 1) 13),Z3871,(R (R (R Z7314 u11 11) u75 75) u116 116),(R u13 (R u1 Z211 1) 13)⟩,⟨(R Z1143 u118 118),Z5102,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1974 u118 118),(R Z5856 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z2839 u127 127),Z6868,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z374,(R Z4186 u127 127),(R (R Z7394 u11 11) u75 75),Z374⟩,⟨Z1309,Z5336,Z1309,Z1309⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨(R Z3104 u116 116),(R Z6983 u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u13 Z639 13),Z4454,(R Z7621 u116 116),(R u13 Z639 13)⟩,⟨Z1501,Z5534,Z1501,Z1501⟩,⟨Z2312,(R Z6520 u89 89),Z2312,Z2312⟩,⟨Z3376,Z7098,Z3376,Z3376⟩⟩,⟨⟨Z982,Z4763,(R (R Z7720 u89 89) u116 116),Z982⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5713,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2484 112),Z6744,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3620,(R (R Z7187 u11 11) u75 75),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3651,Z7208,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z988,Z4778,(R (R Z7725 u89 89) u118 118),Z988⟩,⟨Z1783,(R Z5724 u127 127),Z1783,Z1783⟩,⟨(R u113 Z2515 113),Z6751,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3877,(R (R Z7320 u11 11) u75 75),(R u65 Z227 65)⟩,⟨Z1148,Z5123,Z1148,Z1148⟩,⟨Z1994,(R Z5862 u127 127),Z1994,Z1994⟩,⟨(R (R Z2887 u116 116) u118 118),(R Z6874 u118 118),(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z380,Z4206,(R Z7495 u116 116),Z380⟩,⟨Z1316,Z5358,Z1316,Z1316⟩,⟨(R Z2162 u34 34),Z6224,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3121,(R Z6988 u89 89),Z3121,Z3121⟩⟩,⟨⟨(R u13 Z676 13),Z4474,Z7627,(R u13 Z676 13)⟩,⟨(R Z1516 u77 77),(R Z5541 u127 127),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2326,Z6572,Z2326,Z2326⟩,⟨Z3392,Z7103,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3697,Z7236,(R u1 Z91 1)⟩,⟨Z1029,Z4843,(R (R Z7782 u116 116) u118 118),Z1029⟩,⟨(R Z1817 u97 97),(R Z5749 u127 127),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R Z2626 u116 116),(R (R Z6772 u11 11) u75 75),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z276,Z3998,(R (R Z7339 u11 11) u75 75),Z276⟩,⟨Z1186,(R Z5171 u127 127),Z1186,Z1186⟩,⟨Z2021,(R Z5988 u89 89),Z2021,Z2021⟩,⟨(R u50 Z2963 50),Z6898,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z4278,(R Z7533 u116 116),(R u13 (R u1 Z423 1) 13)⟩,⟨Z1362,Z5404,Z1362,Z1362⟩,⟨Z2185,(R (R Z6280 u11 11) u75 75),Z2185,Z2185⟩,⟨Z3179,Z7020,Z3179,Z3179⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z4538,Z7660,(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1557 96),Z5577,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2351 48),(R Z6632 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3445,(R Z7124 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z158,Z3763,Z7265,Z158⟩,⟨Z1076,Z4891,(R Z7806 u116 116),Z1076⟩,⟨(R (R Z1892 u33 33) u53 53),Z5794,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2726 113),Z6809,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z308,Z4066,(R (R (R Z7365 u11 11) u75 75) u118 118),Z308⟩,⟨(R u32 Z1203 32),Z5229,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2048 48),Z6072,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3009,Z6916,Z3009,Z3009⟩⟩,⟨⟨Z488,Z4342,(R Z7560 u118 118),Z488⟩,⟨(R u32 Z1419 32),(R Z5453 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2239 u75 75),(R Z6428 u116 116),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7048 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u50 Z898 50),Z4638,(R Z7679 u118 118),(R u50 Z898 50)⟩,⟨(R u96 Z1600 96),Z5656,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6692,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3505,Z7154,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3856,(R Z7285 u118 118),(R Z190 u66 66)⟩,⟨Z1107,Z5017,Z7832,Z1107⟩,⟨Z1924,Z5830,Z1924,Z1924⟩,⟨Z2807,Z6849,Z2807,Z2807⟩⟩,⟨⟨Z341,Z4130,(R (R Z7382 u11 11) u75 75),Z341⟩,⟨(R u96 Z1242 96),Z5287,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6148 u116 116),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3075,Z6964,Z3075,Z3075⟩⟩,⟨⟨(R Z590 u11 11),Z4410,(R Z7606 u116 116),(R Z590 u11 11)⟩,⟨(R u96 Z1457 96),(R Z5502 u127 127),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z6476 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3326,(R (R Z7067 u11 11) u75 75),Z3326,Z3326⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4737,(R Z7708 u89 89),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5694,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2436 112),Z6729,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3561,(R (R Z7175 u11 11) u75 75),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3658,Z7213,(R u65 Z28 65)⟩,⟨Z992,Z4808,(R Z7731 u89 89),Z992⟩,⟨(R (R Z1791 u33 33) u51 51),Z5730,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2523 49) 50),(R Z6758 u116 116),(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩⟩,⟨⟨(R Z244 u77 77),Z3881,(R (R (R Z7326 u11 11) u75 75) u116 116),(R Z244 u77 77)⟩,⟨Z1159,Z5133,Z1159,Z1159⟩,⟨Z2006,(R Z5868 u127 127),Z2006,Z2006⟩,⟨(R u113 Z2921 113),Z6880,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z386,Z4230,Z7503,Z386⟩,⟨Z1347,Z5363,Z1347,Z1347⟩,⟨(R u98 Z2167 98),(R (R Z6243 u11 11) u75 75),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3139,Z7002,Z3139,Z3139⟩⟩,⟨⟨(R Z718 u77 77),Z4490,(R Z7635 u89 89),(R Z718 u77 77)⟩,⟨(R u32 Z1522 32),Z5548,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2333,Z6588,Z2333,Z2333⟩,⟨Z3397,Z7110,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3704,(R (R Z7242 u89 89) u116 116),(R u1 Z104 1)⟩,⟨(R Z1039 u116 116),Z4851,(R Z7786 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1840 u34 34),(R Z5760 u127 127),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u50 Z2642 50),(R (R Z6776 u11 11) u75 75),(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z283,Z4014,(R (R (R Z7344 u11 11) u75 75) u89 89),Z283⟩,⟨Z1190,(R Z5189 u127 127),Z1190,Z1190⟩,⟨Z2025,Z6020,Z2025,Z2025⟩,⟨Z2984,Z6903,Z2984,Z2984⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z4294,(R Z7540 u116 116),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R Z1385 u11 11),Z5415,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2212 u11 11),(R (R Z6292 u11 11) u75 75),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3184,(R Z7025 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4558,Z7664,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),(R Z5583 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z6648,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3452,Z7138,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z164,Z3822,Z7270,Z164⟩,⟨Z1089,(R Z4903 u127 127),(R Z7811 u118 118),Z1089⟩,⟨Z1899,(R Z5810 u127 127),Z1899,Z1899⟩,⟨(R u50 Z2747 50),Z6814,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z318,Z4082,(R (R Z7370 u11 11) u75 75),Z318⟩,⟨(R u32 Z1212 32),Z5252,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2064 112),Z6088,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6925 u11 11) u75 75),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z495,Z4358,Z7571,Z495⟩,⟨(R u32 Z1426 32),Z5462,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z6440,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7054 u11 11) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u50 Z903 50),Z4674,Z7684,(R u50 Z903 50)⟩,⟨(R u96 Z1606 96),Z5660,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2404 48),Z6708,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3519,(R Z7159 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3862,Z7292,(R u1 Z195 1)⟩,⟨Z1121,(R Z5056 u127 127),(R Z7839 u116 116),Z1121⟩,⟨(R u98 Z1951 98),(R Z5834 u127 127),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2823,Z6856,Z2823,Z2823⟩⟩,⟨⟨Z348,Z4146,(R (R (R Z7386 u11 11) u75 75) u116 116),Z348⟩,⟨Z1255,(R Z5306 u127 127),Z1255,Z1255⟩,⟨Z2116,Z6160,Z2116,Z2116⟩,⟨Z3082,(R Z6971 u89 89),Z3082,Z3082⟩⟩,⟨⟨(R Z616 u75 75),Z4426,(R Z7612 u116 116),(R Z616 u75 75)⟩,⟨Z1477,Z5513,Z1477,Z1477⟩,⟨(R u112 Z2281 112),Z6489,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,Z7086,Z3333,Z3333⟩⟩,⟨⟨Z969,Z4745,(R (R Z7712 u89 89) u116 116),Z969⟩,⟨(R u96 Z1654 96),Z5700,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2474 112),Z6735,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3613,(R (R Z7180 u11 11) u75 75),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3665,(R Z7221 u116 116),(R u1 Z36 1)⟩,⟨Z1005,Z4817,Z7772,Z1005⟩,⟨Z1799,Z5741,Z1799,Z1799⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6762,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z262,Z3885,(R (R Z7330 u11 11) u75 75),Z262⟩,⟨Z1166,Z5143,Z1166,Z1166⟩,⟨Z2013,(R Z5872 u127 127),Z2013,Z2013⟩,⟨(R u113 Z2933 113),Z6888,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z401,Z4246,Z7509,Z401⟩,⟨Z1353,(R Z5372 u127 127),Z1353,Z1353⟩,⟨(R u98 Z2171 98),(R (R Z6260 u11 11) u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3153 u127 127),Z7007,(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z723,Z4506,(R Z7639 u89 89),Z723⟩,⟨(R u32 Z1533 32),Z5561,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),Z6600,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3418,Z7114,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7246 u89 89),(R u65 Z126 65)⟩,⟨Z1044,Z4865,(R Z7790 u118 118),Z1044⟩,⟨(R u98 Z1846 98),(R Z5778 u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2646,(R Z6795 u89 89),Z2646,Z2646⟩⟩,⟨⟨Z293,Z4034,(R (R (R (R Z7348 u11 11) u75 75) u89 89) u118 118),Z293⟩,⟨Z1194,Z5200,Z1194,Z1194⟩,⟨Z2029,Z6036,Z2029,Z2029⟩,⟨(R Z2993 u114 114),Z6908,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z475,(R Z4310 u127 127),Z7544,Z475⟩,⟨(R Z1408 u89 89),Z5423,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2223,Z6392,Z2223,Z2223⟩,⟨(R Z3208 u118 118),(R Z7029 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4586 u127 127),(R Z7668 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),(R Z5597 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),(R Z6660 u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,Z7145,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z176,Z3827,Z7276,Z176⟩,⟨Z1094,Z4929,Z7817,Z1094⟩,⟨Z1907,(R Z5816 u127 127),Z1907,Z1907⟩,⟨(R u50 Z2751 50),Z6825,(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z328,Z4098,(R (R Z7374 u11 11) u75 75),Z328⟩,⟨(R u32 Z1219 32),Z5265,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R (R Z6108 u11 11) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u127 127),(R (R Z6930 u11 11) u75 75),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z504,Z4378,(R (R Z7582 u89 89) u116 116),Z504⟩,⟨(R u96 Z1440 96),Z5477,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),(R Z6452 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3318,(R (R Z7059 u11 11) u75 75),Z3318,Z3318⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z4690 u127 127),(R (R Z7699 u89 89) u116 116),(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1642 32),(R Z5671 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),Z6718,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3525,(R Z7163 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z3868,(R (R Z7311 u11 11) u75 75),(R u13 (R u1 Z205 1) 13)⟩,⟨Z1133,Z5091,Z1133,Z1133⟩,⟨Z1959,(R Z5849 u127 127),Z1959,Z1959⟩,⟨Z2836,(R Z6863 u116 116),Z2836,Z2836⟩⟩,⟨⟨Z352,Z4166,(R (R (R Z7390 u11 11) u75 75) u118 118),Z352⟩,⟨(R (R Z1279 u17 17) u57 57),Z5330,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R Z2133 u97 97),Z6180,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3100 u116 116),(R Z6977 u118 118),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u13 Z628 13),Z4442,(R (R Z7618 u116 116) u118 118),(R u13 Z628 13)⟩,⟨Z1484,(R Z5531 u127 127),Z1484,Z1484⟩,⟨Z2295,(R Z6508 u89 89),Z2295,Z2295⟩,⟨Z3352,Z7091,Z3352,Z3352⟩⟩,⟨⟨Z979,Z4749,(R Z7717 u89 89),Z979⟩,⟨(R u96 Z1658 96),Z5705,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),Z6741,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,(R (R Z7184 u11 11) u75 75),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7227 u89 89),(R u1 Z41 1)⟩,⟨Z1017,Z4822,(R Z7777 u118 118),Z1017⟩,⟨(R Z1812 u97 97),Z5745,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2614 113),(R (R Z6767 u11 11) u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,Z3982,(R (R Z7335 u11 11) u75 75),Z268⟩,⟨Z1178,Z5160,Z1178,Z1178⟩,⟨Z2017,Z5956,Z2017,Z2017⟩,⟨Z2959,Z6894,Z2959,Z2959⟩⟩,⟨⟨Z406,Z4262,(R (R Z7516 u89 89) u116 116),Z406⟩,⟨(R Z1357 u89 89),(R Z5389 u127 127),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u98 Z2179 98),(R (R (R Z6270 u11 11) u75 75) u116 116),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z3157 u127 127),Z7015,(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨(R Z749 u11 11),Z4522,(R Z7654 u116 116),(R Z749 u11 11)⟩,⟨(R u96 Z1547 96),(R Z5565 u127 127),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),Z6616,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3436,(R Z7120 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7260 u118 118),Z141⟩,⟨(R (R Z1068 u17 17) u53 53),Z4877,Z7799,(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1859 98),(R Z5787 u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2719 113),Z6802,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4050,(R (R (R Z7352 u11 11) u75 75) u89 89),(R Z298 u66 66)⟩,⟨Z1198,(R Z5221 u127 127),Z1198,Z1198⟩,⟨(R u48 Z2039 48),Z6048,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2998 u114 114),(R Z6912 u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z480,Z4326,(R Z7554 u116 116),Z480⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z5430 u127 127),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2232,(R Z6408 u89 89),Z2232,Z2232⟩,⟨Z3234,(R (R Z7037 u11 11) u75 75),Z3234,Z3234⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4606,(R Z7675 u116 116),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1580 32),Z5628,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R Z6676 u118 118),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,Z7150,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z186,Z3831,(R Z7281 u116 116),Z186⟩,⟨Z1101,Z4971,(R Z7822 u116 116),Z1101⟩,⟨(R Z1919 u97 97),Z5826,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2787,(R (R Z6833 u89 89) u116 116),Z2787,Z2787⟩⟩,⟨⟨Z334,Z4114,(R (R (R Z7378 u11 11) u75 75) u118 118),Z334⟩,⟨(R u96 Z1235 96),Z5277,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2079,Z6124,Z2079,Z2079⟩,⟨(R Z3051 u127 127),Z6955,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z510 u66 66),Z4394,(R Z7599 u116 116),(R Z510 u66 66)⟩,⟨(R u96 Z1450 96),Z5484,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R Z6469 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3322,(R (R (R Z7063 u11 11) u75 75) u118 118),Z3322,Z3322⟩⟩,⟨⟨Z944,(R Z4718 u127 127),(R Z7704 u89 89),Z944⟩,⟨(R u96 Z1646 96),Z5681,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),Z6724,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3555,Z7167,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z3872,(R (R (R Z7315 u11 11) u75 75) u118 118),(R u13 (R u1 Z212 1) 13)⟩,⟨(R Z1144 u118 118),Z5104,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1977,Z5857,Z1977,Z1977⟩,⟨Z2841,(R (R Z6869 u116 116) u118 118),Z2841,Z2841⟩⟩,⟨⟨Z375,Z4190,(R (R Z7395 u11 11) u75 75),Z375⟩,⟨Z1312,Z5337,Z1312,Z1312⟩,⟨Z2140,Z6208,Z2140,Z2140⟩,⟨Z3105,(R Z6984 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R u13 Z640 13),Z4458,(R Z7622 u116 116),(R u13 Z640 13)⟩,⟨Z1507,Z5537,Z1507,Z1507⟩,⟨(R u13 Z2313 13),(R Z6524 u89 89),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3378,Z7099,Z3378,Z3378⟩⟩,⟨⟨Z983,(R Z4767 u127 127),(R (R Z7721 u89 89) u116 116),Z983⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5714,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2487 112),Z6745,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3644,Z7202,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38662 ok38662)
