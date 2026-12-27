import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s17954 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 1157559254048997388) (lf 1171593) (lf 1171593)) (node (lf 16845856947) (lf 9076743938051301589042) (lf 16845856947) (lf 16845856947)) (lf 958573) (lf 6862891436130552741904)) (node (node (lf 12080873624) (lf 1157536166049300518) (lf 12080873624) (lf 12080873624)) (lf 179226167279687) (lf 68727597867093) (lf 9371765730346996776988)) (node (node (lf 1368103) (lf 1098953083654602760) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 115457138711704186634616894) (lf 7896134297435675148328)) (node (node (lf 1466419) (lf 891797395863027738) (lf 1466419) (lf 1466419)) (lf 138003407855819) (lf 3522881) (lf 9371873833230728282170))) (node (node (node (lf 13490266249) (lf 1157562552718147598) (lf 13490266249) (lf 13490266249)) (node (lf 12685058221) (lf 1108000964973789266) (lf 12685058221) (lf 12685058221)) (lf 16174882985) (lf 9297942718657935556624)) (node (node (lf 32437673631771) (lf 1157555958064201778) (lf 32437673631771) (lf 32437673631771)) (lf 1663051) (lf 66528440148023) (lf 9372026939125384740892)) (node (node (lf 11879653543) (lf 9002812826777043746830) (lf 11879653543) (lf 11879653543)) (lf 1777877) (lf 2105585) (lf 9297996778346138517550)) (node (node (lf 16443154611) (lf 9224119724561060380708) (lf 16443154611) (lf 16443154611)) (lf 14832853197) (lf 3293523) (lf 9372062994310682837068))) (node (node (node (lf 1171471) (lf 17247862806) (lf 1171471) (lf 1171471)) (lf 12819325087) (lf 69826438094895) (lf 7600770210677578252312)) (node (node (lf 10478164998020239958028) (lf 1157560357721391178) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 1695823) (lf 113643749955258445950812216) (lf 8043600158137004769310)) (node (node (lf 11611185293) (lf 801731996492808214) (lf 11611185293) (lf 11611185293)) (lf 1108007568553951430) (lf 3522833) (lf 8043618184630142189620)) (node (node (lf 855785096552530086) (lf 9224317882944665042980) (lf 855785096552530086) (lf 855785096552530086)) (lf 17114587355) (lf 3408241) (lf 9298140915524447191126))) (node (node (node (lf 82209907429036952849072136) (lf 1157540563290570778) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 2105533) (lf 13577380161132323012656) (lf 7379409283991684235292)) (node (node (lf 8191210140627843104910) (lf 1157562559160598638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 8191291231262545068174) (lf 2072701) (lf 9150512888952648220702)) (node (node (lf 16040452239) (lf 6125057707475405668378) (lf 16040452239) (lf 16040452239)) (lf 67626206978075) (lf 3457321) (lf 9371873831031705026614)) (node (node (lf 16711622837) (lf 1071947978162143270) (lf 16711622837) (lf 16711622837)) (lf 1827033) (lf 3187075) (lf 1157502079175065608)))) (node (node (node (node (lf 1630351) (lf 1157509776159227918) (lf 1630351) (lf 1630351)) (node (lf 4094124085) (lf 8781596043866528170054) (lf 4094124085) (lf 4094124085)) (lf 2023655) (lf 6715326490739862650896)) (node (node (lf 116560313417880) (lf 1157555957258895398) (lf 116560313417880) (lf 116560313417880)) (lf 14430101703) (lf 139104664576213) (lf 9150422815860589019164)) (node (node (lf 161631833538599) (lf 9002704740385986658318) (lf 161631833538599) (lf 161631833538599)) (lf 1089990970954121427) (lf 9445881521099734106302) (lf 9371765739143089799212)) (node (node (lf 133603213631667) (lf 909811794372542490) (lf 133603213631667) (lf 133603213631667)) (lf 9224371956933029675210) (lf 3227975) (lf 9298122885732774887482))) (node (node (node (lf 24740957921293) (lf 141298250317846) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091053) (lf 1108019656671527020) (lf 16980091053) (lf 16980091053)) (lf 131956832010408) (lf 8043618164838932889616)) (node (node (lf 50031738740763) (lf 1157562555134066738) (lf 50031738740763) (lf 50031738740763)) (lf 181425459019851) (lf 140204444672243) (lf 8043555122140730982430)) (node (node (lf 12416524453) (lf 1107963581578444814) (lf 12416524453) (lf 12416524453)) (lf 65426781003847) (lf 3449251) (lf 8043708253324154880046)) (node (node (lf 16443154597) (lf 801730900873592868) (lf 16443154597) (lf 16443154597)) (lf 14832738461) (lf 3318163) (lf 9150548944137946316878))) (node (node (node (lf 43433863667727) (lf 135250735710230) (lf 43433863667727) (lf 43433863667727)) (lf 17114325167) (lf 140203907735727) (lf 9371765728147973521432)) (node (node (lf 17044242358287) (lf 1157555960211685458) (lf 17044242358287) (lf 17044242358287)) (lf 61028197556239) (lf 9445854497302812229816) (lf 7600896314765679738910)) (node (node (lf 34637770711055) (lf 945853783786012694) (lf 34637770711055) (lf 34637770711055)) (lf 8120901705) (lf 3490073) (lf 9298239976024551850036)) (node (node (lf 3825655833) (lf 9003083054849314373668) (lf 3825655833) (lf 3825655833)) (lf 14967038111) (lf 3506545) (lf 9298276023513268551766))) (node (node (node (lf 7674638256168252850312) (lf 1157559254988521498) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1450145) (lf 16846332147) (lf 7895918118056491204636)) (node (node (lf 270365) (lf 639585921125171208) (lf 270365) (lf 270365)) (lf 7583965261) (lf 68727732019293) (lf 9371909846634584522782)) (node (node (lf 3288702993) (lf 7748371185964799000602) (lf 3288702993) (lf 3288702993)) (lf 67626072694811) (lf 3195187) (lf 9150548930943806783542)) (node (node (lf 1531963) (lf 9224471006431507546150) (lf 1531963) (lf 1531963)) (lf 1810649) (lf 3441021) (lf 1157516372826439688)))) (node (node (node (node (lf 22541666230281) (lf 1157533965415399438) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107765) (lf 1126008766681940038) (lf 8389107765) (lf 8389107765)) (lf 16040911015) (lf 8855148803294062952464)) (node (node (lf 47832447000599) (lf 1125991177113255974) (lf 47832447000599) (lf 47832447000599)) (lf 12101460473106039095304) (lf 136905641074869) (lf 7600977378459460927516)) (node (node (lf 1035927981531660455) (lf 9002749776382260445198) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 133055538446547) (lf 2105473) (lf 9298140892434703007788)) (node (node (lf 133053390700723) (lf 1098962979259252762) (lf 133053390700723) (lf 133053390700723)) (lf 6241869909) (lf 3457353) (lf 9298140900131284402234))) (node (node (node (lf 112710479126669) (lf 141299189956630) (lf 112710479126669) (lf 112710479126669)) (lf 8523341883) (lf 68727060930637) (lf 9150512881256066826256)) (node (node (lf 981886983952629915) (lf 141300532609094) (lf 981886983952629915) (lf 981886983952629915)) (lf 14631420107) (lf 140204310421719) (lf 8043564129339985739806)) (node (node (lf 12550791341) (lf 84669643309078) (lf 12550791341) (lf 12550791341)) (lf 119311441748167) (lf 3383707) (lf 9371900848231422787630)) (node (node (lf 30239992635415) (lf 9002902910864219226148) (lf 30239992635415) (lf 30239992635415)) (lf 6376087583) (lf 3473761) (lf 9150566958536455831630))) (node (node (node (lf 13892722831) (lf 738678859909857306) (lf 13892722831) (lf 13892722831)) (lf 96718788214909369626001440) (lf 140203773255855) (lf 9372026936926361485336)) (node (node (lf 52228882915343) (lf 1157562557281550418) (lf 52228882915343) (lf 52228882915343)) (lf 114912858267791) (lf 68727731871803) (lf 8855274911780210950174)) (node (node (lf 11879702671) (lf 945864778902454294) (lf 11879702671) (lf 11879702671)) (lf 14564384969) (lf 3440925) (lf 9371846809433940754486)) (node (node (lf 3825541145) (lf 801732000385220646) (lf 3825541145) (lf 3825541145)) (lf 778329) (lf 3342711) (lf 9372063002007264231514))) (node (node (node (lf 679959) (lf 1157533966891794468) (lf 679959) (lf 679959)) (lf 14295867593) (lf 16577880275) (lf 9297870667660967264284)) (node (node (lf 1319069) (lf 9224065665972369047560) (lf 1319069) (lf 1319069)) (lf 7583965201) (lf 114852675792889672121417788) (lf 9371927861033094037534)) (node (node (lf 7583703057) (lf 9076536759274302636058) (lf 7583703057) (lf 7583703057)) (lf 138003542139091) (lf 3522871) (lf 9372026953419035902006)) (node (node (lf 11584834534455804051482) (lf 8781541989675883348018) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1777873) (lf 3359103) (lf 141296371859464)))) (node (node (node (node (lf 11342585993) (lf 1157555955648282638) (lf 11342585993) (lf 11342585993)) (node (lf 12685107381) (lf 1098989367538319434) (lf 12685107381) (lf 12685107381)) (lf 16711999689) (lf 7895990169053459496976)) (node (node (lf 84628054252200188107210760) (lf 1157536166854606898) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1646791) (lf 1135043461982617780) (lf 8855419025868775440412)) (node (node (lf 10920724719606218129416) (lf 7453286324582622838798) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 14832804051) (lf 1056881) (lf 7896026214343152943150)) (node (node (lf 11363716799950966136868) (lf 7305658340891777351716) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6241820701) (lf 3244363) (lf 9372081006510169096264))) (node (node (node (lf 112160656195725) (lf 141300800765974) (lf 112160656195725) (lf 112160656195725)) (lf 8523341871) (lf 1957999) (lf 5829873772398985314328)) (node (node (lf 33537051025421) (lf 1126008769299300422) (lf 33537051025421) (lf 33537051025421)) (lf 14027432139) (lf 9372063017957968363702) (lf 9371729702649489375262)) (node (node (lf 1417261) (lf 945846087204503574) (lf 1417261) (lf 1417261)) (lf 999917878962176198) (lf 3408145) (lf 9298276001523035996206)) (node (node (lf 65424633159703) (lf 945846088949710884) (lf 65424633159703) (lf 65424633159703)) (lf 6375989279) (lf 3211631) (lf 9372062995410194464846))) (node (node (node (lf 927837191354318991) (lf 891801247240732698) (lf 927837191354318991) (lf 927837191354318991)) (lf 2105535) (lf 1144046262788145326) (lf 6420178592157042720796)) (node (node (lf 52231030431767) (lf 141303753916524) (lf 52231030431767) (lf 52231030431767)) (lf 122609439694991) (lf 1144052860663513274) (lf 8043681222930297585694)) (node (node (lf 11745419407) (lf 1098993765584617494) (lf 11745419407) (lf 11745419407)) (lf 16711885001) (lf 3227943) (lf 8043708257722201391158)) (node (node (lf 12416639145) (lf 909818391442309158) (lf 12416639145) (lf 12416639145)) (lf 1056857) (lf 3449251) (lf 88520216551438))) (node (node (node (lf 12147990681) (lf 1157560355171254308) (lf 12147990681) (lf 12147990681)) (lf 1736904) (lf 16309182643) (lf 6715398554930970476572)) (node (node (lf 99517413531813) (lf 7748542312855034740744) (lf 99517413531813) (lf 99517413531813)) (lf 14027432137) (lf 2089087) (lf 7896026211044618059816)) (node (node (lf 11879686313) (lf 7453286331179692605466) (lf 11879686313) (lf 11879686313)) (lf 122610245066907) (lf 3408193) (lf 9371864826031473524794)) (node (node (lf 12819325107) (lf 8781560004074392862770) (lf 12819325107) (lf 12819325107)) (lf 1712289) (lf 3506559) (lf 1157509776025010188))))) (node (node (node (node (node (lf 1368201) (lf 1157562552583929868) (lf 1368201) (lf 1368201)) (node (lf 138001260109979) (lf 1098976173398786098) (lf 138001260109979) (lf 138001260109979)) (lf 892965) (lf 8043483056850111528976)) (node (node (lf 14228357272) (lf 1157540564095877158) (lf 14228357272) (lf 14228357272)) (lf 179226167328839) (lf 68727597867061) (lf 7600896313666168111132)) (node (node (lf 30239724216359) (lf 801717706734059532) (lf 30239724216359) (lf 30239724216359)) (lf 1522266157846528083) (lf 115457138711704186097745982) (lf 9371909852132142661672)) (node (node (lf 1378133375436881971) (lf 9002902905366661087258) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 120410684874907) (lf 3547567) (lf 8043735281518988918842))) (node (node (node (lf 110512261243017) (lf 88521021014038) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058205) (lf 1126015363751706706) (lf 12685058205) (lf 12685058205)) (lf 16711753897) (lf 9371729694952907980816)) (node (node (lf 50029859676187) (lf 1157559256599134258) (lf 50029859676187) (lf 50029859676187)) (lf 1486237360290627659) (lf 69826975031351) (lf 6862945487022662680606)) (node (node (lf 12416524455) (lf 945833994321805326) (lf 12416524455) (lf 12416524455)) (lf 1810645) (lf 3219847) (lf 9371783754641110941742)) (node (node (lf 12416622757) (lf 7305712384087305895972) (lf 12416622757) (lf 12416622757)) (lf 14832804045) (lf 3391829) (lf 9372081008709192351820))) (node (node (node (lf 25840603766799) (lf 141303216979990) (lf 25840603766799) (lf 25840603766799)) (lf 17114325179) (lf 1648386740299874350) (lf 7895918115857467949080)) (node (node (lf 10537361549) (lf 1157562556744679498) (lf 10537361549) (lf 10537361549)) (lf 44535523106831) (lf 13872528070710259286072) (lf 9371765731446508404766)) (node (node (lf 846773498580074636) (lf 945847186716147734) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973401625) (lf 3408153) (lf 9371864822732938641460)) (node (node (lf 9076653869361651925158) (lf 1071946878650515492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14967070879) (lf 3441009) (lf 9371927891819419615318))) (node (node (node (lf 82209907429036952849055752) (lf 88521021685786) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1515697) (lf 13577380161132188794928) (lf 7526983236581629083676)) (node (node (lf 999903581619609742) (lf 1157560360539963508) (lf 999903581619609742) (lf 999903581619609742)) (lf 8781650092566125265038) (lf 68727732084845) (lf 9371873817837565493278)) (node (node (lf 8781505959783715618958) (lf 6567779565245240213530) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 67626341195803) (lf 3506473) (lf 9371900852629469298742)) (node (node (lf 12416524441) (lf 1098969576329019430) (lf 12416524441) (lf 12416524441)) (lf 1827025) (lf 3219847) (lf 1157503178686709768)))) (node (node (node (node (lf 1630375) (lf 1157515273717448718) (lf 1630375) (lf 1630375)) (node (lf 4094124061) (lf 9002956972751445442630) (lf 4094124061) (lf 4094124061)) (lf 1892551) (lf 6862900443329807499280)) (node (node (lf 2080579607) (lf 1157559255793827878) (lf 2080579607) (lf 2080579607)) (lf 15503909063) (lf 139104664576181) (lf 9297996768450533867548)) (node (node (lf 100617059377319) (lf 6567779558648170446862) (lf 100617059377319) (lf 100617059377319)) (lf 119861130461395) (lf 9445881521099733975230) (lf 8043618180232095678508)) (node (node (lf 102266796671155) (lf 9002920919765170602010) (lf 102266796671155) (lf 102266796671155)) (lf 8191345281055680184474) (lf 3260743) (lf 9371909862027747311674))) (node (node (node (lf 42333143965709) (lf 91270269943830) (lf 42333143965709) (lf 42333143965709)) (lf 4228341815) (lf 136354878521512) (lf 7600977371862391160848)) (node (node (lf 120409073901723) (lf 1157536168196784198) (lf 120409073901723) (lf 120409073901723)) (lf 120410416455883) (lf 140204444672215) (lf 6862972508620426952734)) (node (node (lf 11342749833) (lf 738675003700232214) (lf 11342749833) (lf 11342749833)) (lf 47834326425623) (lf 3482023) (lf 9150512897748741242926)) (node (node (lf 9002857885867424759972) (lf 9002812838871671652388) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376087639) (lf 3375457) (lf 9298122896727891165262))) (node (node (node (lf 1216014783430656015) (lf 141303753916438) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 9371806279240076607646) (lf 132507191861423) (lf 8043618169236979400728)) (node (node (lf 34636696870935) (lf 1157559258746617938) (lf 34636696870935) (lf 34636696870935)) (lf 61028197523471) (lf 2056315) (lf 7822257243650597011486)) (node (node (lf 61026049777679) (lf 97863783038998) (lf 61026049777679) (lf 61026049777679)) (lf 5973286937) (lf 3522841) (lf 9372026952319524274228)) (node (node (lf 8120639543) (lf 9076897052742051069988) (lf 8120639543) (lf 8120639543)) (lf 17114587343) (lf 3539313) (lf 9372062999808240975958))) (node (node (node (lf 7674638256168252833928) (lf 1107974029354909722) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2105521) (lf 16443662547) (lf 8043492070646436053020)) (node (node (lf 270361) (lf 74774038626312) (lf 270361) (lf 270361)) (lf 5436448785) (lf 68727329366109) (lf 8855419026968287068190)) (node (node (lf 7583703085) (lf 738675008532152346) (lf 7583703085) (lf 7583703085)) (lf 67626072629275) (lf 3391797) (lf 9298122883533751631926)) (node (node (lf 67624059232283) (lf 7453376416366379712562) (lf 67624059232283) (lf 67624059232283)) (lf 1810641) (lf 3473789) (lf 1157533965012746248)))) (node (node (node (node (lf 40133852274697) (lf 1157536164438687758) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094009373) (lf 945866979670638666) (lf 4094009373) (lf 4094009373)) (lf 16577781959) (lf 9150296708473952649232)) (node (node (lf 3691241495) (lf 1157562554328760358) (lf 3691241495) (lf 3691241495)) (lf 1477229061658451976) (lf 1135043461982863572) (lf 9371864809538799108124)) (node (node (lf 1384489) (lf 747675610717143054) (lf 1384489) (lf 1384489)) (lf 12544308438262711230546) (lf 1056895) (lf 9372026947921477763116)) (node (node (lf 1482805) (lf 1107970178648211482) (lf 1482805) (lf 1482805)) (lf 8389369947) (lf 3490121) (lf 9371927876426256826426))) (node (node (node (lf 112711552868493) (lf 108862456250390) (lf 112711552868493) (lf 112711552868493)) (lf 4228309023) (lf 68727060930605) (lf 9371873810140984098832)) (node (node (lf 119859250954395) (lf 1157555959406379078) (lf 119859250954395) (lf 119859250954395)) (lf 1679437) (lf 140204310323415) (lf 8855220868584682405918)) (node (node (lf 1425580) (lf 801730896981164054) (lf 1425580) (lf 1425580)) (lf 122609976631495) (lf 3178761) (lf 9150548926545760272430)) (node (node (lf 65424633258023) (lf 7748542328248197529636) (lf 65424633258023) (lf 65424633258023)) (lf 8523604055) (lf 3490145) (lf 9298140911126400680014))) (node (node (node (lf 11745353871) (lf 747686059164614682) (lf 11745353871) (lf 11745353871)) (lf 1564861) (lf 1144046262788341966) (lf 9372080980121890029592)) (node (node (lf 52231030431771) (lf 141303216980076) (lf 52231030431771) (lf 52231030431771)) (lf 122609439695047) (lf 69827243499579) (lf 9150422816960100646942)) (node (node (lf 16040468655) (lf 945866977925742614) (lf 16040468655) (lf 16040468655)) (lf 14564368585) (lf 3490077) (lf 7896125297933001785398)) (node (node (lf 8120639529) (lf 9002812839971183280166) (lf 8120639529) (lf 8120639529)) (lf 778321) (lf 3375481) (lf 9372063014101892137072))) (node (node (node (lf 417819) (lf 945846092506480676) (lf 417819) (lf 417819)) (lf 14228750536) (lf 16577880243) (lf 9371657643955939688476)) (node (node (lf 1319065) (lf 738665112927502344) (lf 1319065) (lf 1319065)) (lf 14027448525) (lf 114852675792886373586534460) (lf 9372026940224896368670)) (node (node (lf 11879702701) (lf 9224110711864247484442) (lf 11879702701) (lf 11879702701)) (lf 138003542139083) (lf 3359035) (lf 9372062982216054931510)) (node (node (lf 11585104751533025091634) (lf 9002902918560800620594) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 2105561) (lf 3383707) (lf 1157559253780561928)))) (node (node (node (node (lf 13490069641) (lf 1157559254183215118) (lf 13490069641) (lf 13490069641)) (node (lf 12685107373) (lf 1107996566927278154) (lf 12685107373) (lf 12685107373)) (lf 15503794345) (lf 8043564121643404345360)) (node (node (lf 10330573028833030774792) (lf 945853789087875122) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1712329) (lf 2023543) (lf 9150566931048665137180)) (node (node (lf 97318121824421) (lf 7748434229762512535566) (lf 97318121824421) (lf 97318121824421)) (lf 16443416787) (lf 2105599) (lf 9150404811357684154414)) (node (node (lf 12416622771) (lf 7453232293481722200100) (lf 12416622771) (lf 12416622771)) (lf 8389369933) (lf 3293515) (lf 8043708269816829296716))) (node (node (node (lf 112161729937549) (lf 115459526115350) (lf 112161729937549) (lf 112161729937549)) (lf 8523341855) (lf 69826572574799) (lf 6862891440528599253016)) (node (node (lf 51129237069837) (lf 1157562556476244038) (lf 51129237069837) (lf 51129237069837)) (lf 14832738507) (lf 9372063017957968232630) (lf 6862999530218191224862)) (node (node (lf 59926403915789) (lf 90167201529878) (lf 59926403915789) (lf 59926403915789)) (lf 1108007568621101266) (lf 3440913) (lf 9372062977818008420398)) (node (node (lf 93696104730989123407855638) (lf 8781596025174830497828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8523603999) (lf 3244399) (lf 9372081009808703979598))) (node (node (node (lf 9346855575561) (lf 1157533966220705818) (lf 9346855575561) (lf 9346855575561)) (lf 1548473) (lf 1144045712428351662) (lf 6641539521041959993372)) (node (node (lf 86441664369572614550765582) (lf 137449758998636) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 131405532717199) (lf 1144052860663316666) (lf 7600977379558972555294)) (node (node (lf 16040452263) (lf 134148204101654) (lf 16040452263) (lf 16040452263)) (lf 14564270233) (lf 3309863) (lf 8855364996966898057270)) (node (node (lf 16711622839) (lf 9002920926362240368678) (lf 16711622839) (lf 16711622839)) (lf 729121) (lf 3473785) (lf 17247862817))) (node (node (node (lf 14295474329) (lf 801732003941990438) (lf 14295474329) (lf 14295474329)) (lf 1736908) (lf 9224480056519836713138) (lf 8043564128240474112028)) (node (node (lf 11544101029) (lf 909801898767892488) (lf 11544101029) (lf 11544101029)) (lf 16174948557) (lf 69827243729007) (lf 9371765736944066543656)) (node (node (lf 11879686289) (lf 7748434236359582302234) (lf 11879686289) (lf 11879686289)) (lf 138003676356811) (lf 3440961) (lf 7896134307331279798330)) (node (node (lf 12819325083) (lf 945853785531105330) (lf 12819325083) (lf 12819325083)) (lf 9445732885817342951584) (lf 3539327) (lf 1157516373094875148))))) (node (node (node (node (node (lf 1630345) (lf 88520215674894) (lf 1630345) (lf 1630345)) (node (lf 16845856923) (lf 7748542346939895201862) (lf 16845856923) (lf 16845856923)) (lf 958501) (lf 6420178585559972954128)) (node (node (lf 14228553880) (lf 91270270517286) (lf 14228553880) (lf 14228553880)) (lf 13893181639) (lf 66528305913909) (lf 8043618171436002656284)) (node (node (lf 161631296618535) (lf 6051225688587089690638) (lf 161631296618535) (lf 161631296618535)) (lf 120410953392339) (lf 140204578889967) (lf 9372026945722454507560)) (node (node (lf 102816619602099) (lf 9224263834251578359834) (lf 102816619602099) (lf 102816619602099)) (lf 138003407855771) (lf 3162439) (lf 8043744288718243676218))) (node (node (node (lf 900812294652559497) (lf 141297579147286) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16980091061) (lf 9076870056433054236754) (lf 16980091061) (lf 16980091061)) (lf 136355549855944) (lf 7896026197850478526480)) (node (node (lf 50031738724379) (lf 1107983375673507890) (lf 50031738724379) (lf 50031738724379)) (lf 181424653697099) (lf 1684412239320891446) (lf 8043537107742221467678)) (node (node (lf 11342766217) (lf 8781596013080202592270) (lf 11342766217) (lf 11342766217)) (lf 2007253) (lf 3350935) (lf 7600977388355065577518)) (node (node (lf 12685058213) (lf 7453286336677250744356) (lf 12685058213) (lf 12685058213)) (lf 14832803997) (lf 3424597) (lf 8043744299713359953998))) (node (node (node (lf 43432789811215) (lf 134151224066070) (lf 43432789811215) (lf 43432789811215)) (lf 12819292335) (lf 140203907735783) (lf 8043492068447412797464)) (node (node (lf 8117414157133615939724) (lf 115459526328402) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 61028197556295) (lf 13872528070710125068344) (lf 7379535385880762466334)) (node (node (lf 1433647) (lf 91266713174038) (lf 1433647) (lf 1433647)) (lf 8120901717) (lf 3424537) (lf 9298086853637220974644)) (node (node (lf 1107989974287311026) (lf 1107975676206350372) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 14967038159) (lf 3457393) (lf 9150666042126304673878))) (node (node (node (lf 79724190736521) (lf 1157555956453589018) (lf 79724190736521) (lf 79724190736521)) (lf 1515681) (lf 1153054011731607728) (lf 7600770212876601507868)) (node (node (lf 1318945) (lf 1126035157578367094) (lf 1318945) (lf 1318945)) (lf 7583965263) (lf 68727732084829) (lf 8043735266125826129950)) (node (node (lf 3288719377) (lf 7305649328194964455450) (lf 3288719377) (lf 3288719377)) (lf 67626072694859) (lf 3522857) (lf 8043744286519220420662)) (node (node (lf 16711622825) (lf 1107976775717978150) (lf 16711622825) (lf 16711622825)) (lf 2105567) (lf 3391869) (lf 88519813021704)))) (node (node (node (node (lf 108862792384648) (lf 1157516373229092878) (lf 108862792384648) (lf 108862792384648)) (node (lf 8389107771) (lf 1071965570348187718) (lf 8389107771) (lf 8389107771)) (lf 1892519) (lf 7895918111459421437968)) (node (node (lf 30238650343447) (lf 1107976778603741222) (lf 30238650343447) (lf 30238650343447)) (lf 1035945575865450695) (lf 139104933028053) (lf 9371783744745506291740)) (node (node (lf 11745435815) (lf 7748371179367729233934) (lf 11745435815) (lf 11745435815)) (lf 133055269994707) (lf 9445881521099197104318) (lf 7600977387255553949740)) (node (node (lf 133053122248883) (lf 945840591391571994) (lf 133053122248883) (lf 133053122248883)) (lf 9224371956933029675162) (lf 3293511) (lf 8855419042361449857082))) (node (node (node (lf 42334217707533) (lf 141298384551958) (lf 42334217707533) (lf 42334217707533)) (lf 4228341807) (lf 136355549610152) (lf 9371864802941729341456)) (node (node (lf 102265185861787) (lf 1157540566243360838) (lf 102265185861787) (lf 102265185861787)) (lf 13826097355) (lf 140204444672183) (lf 7379481342685233922078)) (node (node (lf 12416524425) (lf 801725399422943254) (lf 12416524425) (lf 12416524425)) (lf 65426781003799) (lf 3514795) (lf 9298086850338686091310)) (node (node (lf 1499191) (lf 7748524313849688014884) (lf 1499191) (lf 1499191)) (lf 6376087631) (lf 3408225) (lf 9371909873022863589454))) (node (node (node (lf 1216014783430770703) (lf 137449758998550) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 516153) (lf 140203773452495) (lf 9371864807339775852568)) (node (node (lf 52228882915351) (lf 1108000967859552338) (lf 52228882915351) (lf 52228882915351)) (lf 114912858300615) (lf 69827377979483) (lf 7896044219945569435678)) (node (node (lf 11142328850567662002190) (lf 1071954575231434774) (lf 11142328850567662002190) (lf 11142328850567662002190)) (lf 8120901657) (lf 3375389) (lf 8043618185729653817398)) (node (node (lf 3825639449) (lf 9224471005331995918372) (lf 3825639449) (lf 3825639449)) (lf 14966972575) (lf 3252619) (lf 9372081014206750490710))) (node (node (node (lf 221207) (lf 1157560354500165658) (lf 221207) (lf 221207)) (lf 2105505) (lf 16443662515) (lf 8855148809891132719132)) (node (node (lf 270353) (lf 1071931485487022088) (lf 270353) (lf 270353)) (lf 7583965257) (lf 68727329235005) (lf 9150566932148176764958)) (node (node (lf 3288670225) (lf 8781388854094412939290) (lf 3288670225) (lf 3288670225)) (lf 104576584825608357357895706) (lf 3424565) (lf 9298140897932261146678)) (node (node (lf 67624193450011) (lf 7748524321546269409330) (lf 67624193450011) (lf 67624193450011)) (lf 2105565) (lf 3506557) (lf 945844441561317384)))) (node (node (node (node (lf 40134926082057) (lf 1157540562485264398) (lf 40134926082057) (lf 40134926082057)) (node (lf 8389107757) (lf 9002956974950468698186) (lf 8389107757) (lf 8389107757)) (lf 16577781927) (lf 9297870661063897497616)) (node (node (lf 47832447049751) (lf 891810593559330866) (lf 47832447049751) (lf 47832447049751)) (lf 14027399367) (lf 1135043461982863540) (lf 8043708243428550230044)) (node (node (lf 22542605918217) (lf 9002758783581515202574) (lf 22542605918217) (lf 22542605918217)) (lf 1531287651155116117) (lf 1056893) (lf 9372080991117006307372)) (node (node (lf 64324987412517) (lf 1125984577426128922) (lf 64324987412517) (lf 64324987412517)) (lf 6241869853) (lf 3539273) (lf 9372026955618059157562))) (node (node (node (lf 112711552966797) (lf 141300532297750) (lf 112711552966797) (lf 112711552966797)) (lf 8523341879) (lf 62129722466349) (lf 9372026932528314974224)) (node (node (lf 119859250970779) (lf 1157559257941311558) (lf 119859250970779) (lf 119859250970779)) (lf 12249052440094493458444) (lf 140204310192311) (lf 9150368773764572102686)) (node (node (lf 1523884) (lf 891802890870751254) (lf 1523884) (lf 1523884)) (lf 135804116164807) (lf 3244303) (lf 9371909855430677545006)) (node (node (lf 65424633258007) (lf 909817291930681380) (lf 65424633258007) (lf 65424633258007)) (lf 6376054815) (lf 3514795) (lf 9371927887421373104206))) (node (node (node (lf 13892837519) (lf 1157516374034399258) (lf 13892837519) (lf 13892837519)) (lf 1564849) (lf 1144046262788341934) (lf 6198817663272125448220)) (node (node (lf 34636696838159) (lf 134151224066156) (lf 34636696838159) (lf 34636696838159)) (lf 131405532717255) (lf 138005018534075) (lf 9297996769550045495326)) (node (node (lf 131403519221927) (lf 115455969345558) (lf 131403519221927) (lf 131403519221927)) (lf 16711885013) (lf 3490079) (lf 9371864823832450269238)) (node (node (lf 8120639513) (lf 891803992932794406) (lf 8120639513) (lf 8120639513)) (lf 761945) (lf 3408249) (lf 9372081028500401651824))) (node (node (node (lf 679963) (lf 141298250907684) (lf 679963) (lf 679963)) (lf 14228750536) (lf 16846315731) (lf 8043537106642709839900)) (node (node (lf 1319057) (lf 9002749773083725561864) (lf 1319057) (lf 1319057)) (lf 14027448521) (lf 1153060609606779068) (lf 9372080983420424912926)) (node (node (lf 11879702697) (lf 747682207786909722) (lf 11879702697) (lf 11879702697)) (lf 122610245066955) (lf 3350935) (lf 9372080996614564446262)) (node (node (lf 12685107379) (lf 7748542335944778924082) (lf 12685107379) (lf 12685107379)) (lf 1777825) (lf 3441023) (lf 1125988426656464904)))) (node (node (node (node (lf 11342651529) (lf 1157560353694859278) (lf 11342651529) (lf 11342651529)) (node (lf 12685107357) (lf 1071972167417954386) (lf 12685107357) (lf 12685107357)) (lf 16712081609) (lf 8855220860888101011472)) (node (node (lf 972878685320454280) (lf 1157540564901183538) (lf 972878685320454280) (lf 972878685320454280)) (lf 1777865) (lf 69827109511255) (lf 9298140883638609985564)) (node (node (lf 101716168335525) (lf 801718806245687310) (lf 101716168335525) (lf 101716168335525)) (lf 1745107) (lf 2105597) (lf 9371765740242601426990)) (node (node (lf 12148170917) (lf 7748380198661611896868) (lf 12148170917) (lf 12148170917)) (lf 8389369885) (lf 3342667) (lf 9371900864724097204300))) (node (node (node (lf 112161730035853) (lf 141301337702422) (lf 112161730035853) (lf 112161730035853)) (lf 12819325111) (lf 69826572574767) (lf 8043483061248158040088)) (node (node (lf 10478164998020239958042) (lf 1157540566511796298) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 13758980237) (lf 9372063017957162926262) (lf 8043591150937750011934)) (node (node (lf 11879686309) (lf 1071946878649925654) (lf 11879686309) (lf 11879686309)) (lf 1108004270019068102) (lf 3457297) (lf 9372080992216517935150)) (node (node (lf 93696104730989123407757334) (lf 9002956954059747770404) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14967070935) (lf 3285391) (lf 9372026969911710318676))) (node (node (node (lf 44531361882121) (lf 1157536165243994138) (lf 44531361882121) (lf 44531361882121)) (lf 1548465) (lf 1974385) (lf 6715326497336932417564)) (node (node (lf 855771900802187406) (lf 1157559260625666158) (lf 855771900802187406) (lf 855771900802187406)) (lf 122609439662223) (lf 1135045111048782010) (lf 9371864810638310735902)) (node (node (lf 12819226767) (lf 135247849947158) (lf 12819226767) (lf 12819226767)) (lf 16711884953) (lf 3326247) (lf 9150512902146787754038)) (node (node (lf 12416622761) (lf 945847188461338662) (lf 12416622761) (lf 12416622761)) (lf 106390194915959185433296928) (lf 3506553) (lf 141303216980001))) (node (node (node (lf 14295670937) (lf 1157522971909570598) (lf 14295670937) (lf 14295670937)) (lf 1630279) (lf 2007157) (lf 7896026204447548293148)) (node (node (lf 12080971941) (lf 945830695786921992) (lf 12080971941) (lf 12080971941)) (lf 14027432081) (lf 69826975227999) (lf 8043618178033072422952)) (node (node (lf 16174686381) (lf 801725403315453978) (lf 16174686381) (lf 16174686381)) (lf 122610245001371) (lf 3473729) (lf 8043708259921224646714)) (node (node (lf 16845889723) (lf 8781596032871411892274) (lf 16845889723) (lf 16845889723)) (lf 1990887) (lf 7895891089861657165840) (lf 1157533965281181708))))) (node (node (node (node (node (lf 1368207) (lf 141296773808142) (lf 1368207) (lf 1368207)) (node (lf 9224227824150620029082) (lf 945864780647383110) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1958119) (lf 6641539514444890226704)) (node (node (lf 14228553884) (lf 141298385125414) (lf 14228553884) (lf 14228553884)) (lf 14430052551) (lf 68727329169461) (lf 8855274910680699322396)) (node (node (lf 161631833489447) (lf 693632415188598798) (lf 161631833489447) (lf 161631833489447)) (lf 133605361377491) (lf 140204578693311) (lf 9372080988917983051816)) (node (node (lf 133602945179827) (lf 7748542322750639390746) (lf 133602945179827) (lf 133602945179827)) (lf 138003407790235) (lf 3211591) (lf 9150548933142830039098))) (node (node (node (lf 1155085) (lf 90170758299670) (lf 1155085) (lf 1155085)) (node (lf 12684992669) (lf 9076897078030818508882) (lf 12684992669) (lf 12684992669)) (lf 136355549855912) (lf 9371765723749927010320)) (node (node (lf 6107160603) (lf 1157560356110778418) (lf 6107160603) (lf 6107160603)) (lf 181425459003467) (lf 1684415537855774774) (lf 6862963501421172195358)) (node (node (lf 11879653541) (lf 1098956382189486094) (lf 11879653541) (lf 11879653541)) (lf 1761367) (lf 3416479) (lf 7896134300734210031662)) (node (node (lf 16443220149) (lf 7748434241857140441124) (lf 16443220149) (lf 16443220149)) (lf 16980353229) (lf 3359067) (lf 8855401038958056620110))) (node (node (node (lf 43433863553039) (lf 141303619682326) (lf 43433863553039) (lf 43433863553039)) (lf 12819226783) (lf 140203907735759) (lf 7896026202248525037592)) (node (node (lf 1302559) (lf 141301337915474) (lf 1302559) (lf 1302559)) (lf 43435743043599) (lf 16712130805) (lf 7527109338470707314718)) (node (node (lf 26941189316623) (lf 1098969576328445974) (lf 26941189316623) (lf 26941189316623)) (lf 5973385241) (lf 3473689) (lf 9298122882434240004148)) (node (node (lf 1107989974287311014) (lf 1125990074984267812) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 17114587351) (lf 3482023) (lf 9372026971011221946454))) (node (node (node (lf 7674638256168252850316) (lf 1098966830100152346) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 2105529) (lf 16577896691) (lf 7822131141761518780444)) (node (node (lf 270367) (lf 1157562559697469558) (lf 270367) (lf 270367)) (lf 5436465169) (lf 68727732084797) (lf 8043744273325080887326)) (node (node (lf 7583703087) (lf 7453223280784909303834) (lf 7583703087) (lf 7583703087)) (lf 50033349713947) (lf 3359023) (lf 8855401025763917086774)) (node (node (lf 16711622809) (lf 1125991174495895590) (lf 16711622809) (lf 16711622809)) (lf 1826977) (lf 3416479) (lf 725164211529007112)))) (node (node (node (node (lf 1122313) (lf 1157522970298957838) (lf 1122313) (lf 1122313)) (node (lf 4094074909) (lf 1098987168515063878) (lf 4094074909) (lf 4094074909)) (lf 16577847527) (lf 8043492064049366286352)) (node (node (lf 47830836387863) (lf 1157560355305472038) (lf 47830836387863) (lf 47830836387863)) (lf 1646665) (lf 139104933028021) (lf 8043681221830785957916)) (node (node (lf 12282355879) (lf 738668411462385678) (lf 12282355879) (lf 12282355879)) (lf 133055538430163) (lf 9445881518900173848766) (lf 9371864818334892130348)) (node (node (lf 133053390684339) (lf 1071941381092376602) (lf 133053390684339) (lf 133053390684339)) (lf 9224371956933029609626) (lf 3342663) (lf 9150566947541339553850))) (node (node (node (lf 95118293082253) (lf 97867339808790) (lf 95118293082253) (lf 95118293082253)) (lf 4228341791) (lf 8389533805) (lf 8043708236831480463376)) (node (node (lf 119857371906203) (lf 108862456561734) (lf 119857371906203) (lf 119857371906203)) (lf 14631403723) (lf 136905775308983) (lf 7600842271570151194654)) (node (node (lf 6789194545579406164104) (lf 945840589646282774) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 65426780905495) (lf 3547567) (lf 9371873826633658515502)) (node (node (lf 65424767508519) (lf 891802893421166628) (lf 65424767508519) (lf 65424767508519)) (lf 8523604059) (lf 3440993) (lf 8855419053356566134862))) (node (node (node (lf 11745239183) (lf 141304022384662) (lf 11745239183) (lf 11745239183)) (lf 466993) (lf 131407143362735) (lf 8043744270026546003992)) (node (node (lf 34636696870927) (lf 1157560358258262098) (lf 34636696870927) (lf 34636696870927)) (lf 114912858300559) (lf 69827377979451) (lf 8043618172535514284062)) (node (node (lf 11879702695) (lf 1098976173398310934) (lf 11879702695) (lf 11879702695)) (lf 14564384981) (lf 3391773) (lf 9297996782744185028662)) (node (node (lf 8120639541) (lf 7748434242956652068902) (lf 8120639541) (lf 8120639541)) (lf 17114587295) (lf 3277175) (lf 9372026973210245202010))) (node (node (node (lf 417815) (lf 1157562553523453978) (lf 417815) (lf 417815)) (lf 9445588753034933305504) (lf 16846348531) (lf 9150296715071022415900)) (node (node (lf 1319071) (lf 693629116653715464) (lf 1319071) (lf 1319071)) (lf 5436416017) (lf 114852675792889672658288700) (lf 9298140884738121613342)) (node (node (lf 7583703081) (lf 9002749782979330211866) (lf 7583703081) (lf 7583703081)) (lf 121510733439179) (lf 3359031) (lf 9150666024534118629430)) (node (node (lf 67623924949019) (lf 891810590002561074) (lf 67623924949019) (lf 67623924949019)) (lf 1810593) (lf 3539325) (lf 1157540562082611208)))) (node (node (node (node (lf 1188989886728896521) (lf 141296774512654) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8389107741) (lf 9076743951245441122378) (lf 8389107741) (lf 8389107741)) (lf 16175128777) (lf 9371657637358869921808)) (node (node (lf 10330573028833030774806) (lf 1157533967831318578) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 14564270279) (lf 1117027414004367540) (lf 8043744272225569259548)) (node (node (lf 10920724719606218145800) (lf 7305712371992677990414) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14564368595) (lf 1056889) (lf 7600878309163263246382)) (node (node (lf 11363716799950966136882) (lf 6567788577942053109796) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 8389369941) (lf 3195211) (lf 9372026963314640552008))) (node (node (node (lf 94568470151309) (lf 111061479538710) (lf 94568470151309) (lf 94568470151309)) (lf 4228243487) (lf 68726792233005) (lf 9372080975723843518480)) (node (node (lf 1286173) (lf 1157560357452955718) (lf 1286173) (lf 1286173)) (lf 12249124504285802504204) (lf 9372063017957968363734) (lf 9297942726354516951070)) (node (node (lf 1523886) (lf 909817289648668694) (lf 1523886) (lf 1523886)) (lf 9076798002144061571270) (lf 3293455) (lf 9150666020136072118318)) (node (node (lf 65425170161703) (lf 9002920925262728740900) (lf 65425170161703) (lf 65425170161703)) (lf 8523604047) (lf 3539297) (lf 9372026966613175435342))) (node (node (node (lf 13892968591) (lf 801729254693158938) (lf 13892968591) (lf 13892968591)) (lf 1564833) (lf 1080995317645164718) (lf 6346391615862070296604)) (node (node (lf 52228882882575) (lf 141303619682412) (lf 52228882882575) (lf 52228882882575)) (lf 131406606491851) (lf 1144052860663513306) (lf 9371783745845017919518)) (node (node (lf 12819226791) (lf 1071972167417741334) (lf 12819226791) (lf 12819226791)) (lf 14564368537) (lf 3211559) (lf 7896134305132256542774)) (node (node (lf 12416639157) (lf 9002902911963730853926) (lf 12416639157) (lf 12416639157)) (lf 761937) (lf 3424633) (lf 9372081032898448162936))) (node (node (node (lf 679987) (lf 1157555957124677668) (lf 679987) (lf 679987)) (lf 1671368) (lf 16846315699) (lf 8043555121041219354652)) (node (node (lf 1351717) (lf 801715507710803976) (lf 1351717) (lf 1351717)) (lf 16174948559) (lf 1153060609204125884) (lf 7600842277067709333544)) (node (node (lf 11879702673) (lf 9002758790178584969242) (lf 11879702673) (lf 11879702673)) (lf 138003676356819) (lf 3375425) (lf 8043681238323460374586)) (node (node (lf 12685107355) (lf 909824988512075826) (lf 12685107355) (lf 12685107355)) (lf 2105553) (lf 3473791) (lf 88520081457164)))) (node (node (node (node (lf 13490135177) (lf 1125988427059118094) (lf 13490135177) (lf 13490135177)) (node (lf 16980091067) (lf 1098993765584830546) (lf 16980091067) (lf 16980091067)) (lf 16712081577) (lf 9150368766067990708240)) (node (node (lf 1269787) (lf 141299190431794) (lf 1269787) (lf 1269787)) (lf 1646729) (lf 69827109511223) (lf 9371927859933582409756)) (node (node (lf 11342766245) (lf 8781451897892126474254) (lf 11342766245) (lf 11342766245)) (lf 16443416787) (lf 2105593) (lf 8043618181331607306286)) (node (node (lf 134702322573477) (lf 747687705345048612) (lf 134702322573477) (lf 134702322573477)) (lf 14832853205) (lf 3391821) (lf 9372026965513663807564))) (node (node (node (lf 918828892453732493) (lf 10805411862) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819325103) (lf 62129856700463) (lf 6862900447727854010392)) (node (node (lf 85837127663781805736280076) (lf 1157555959674814538) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 990906280989769868) (lf 13872528070710259515448) (lf 7896026205547059920926)) (node (node (lf 12684992677) (lf 1098968476816801814) (lf 12684992677) (lf 12684992677)) (lf 1108007568621101254) (lf 3490065) (lf 9371765743541136310324)) (node (node (lf 135802505322663) (lf 9076743930354720194596) (lf 135802505322663) (lf 135802505322663)) (lf 14967070927) (lf 3375473) (lf 9150566962934502342742))) (node (node (node (lf 82209907429036952849072140) (lf 945844442769276954) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1548449) (lf 13577380161132323242064) (lf 6862900449926877265948)) (node (node (lf 999903581619609754) (lf 1157560360137310318) (lf 999903581619609754) (lf 999903581619609754)) (lf 8781650092566125297862) (lf 1144052310303523002) (lf 8043708244528061857822)) (node (node (lf 16040583343) (lf 1108016358136594454) (lf 16040583343) (lf 16040583343)) (lf 1794139) (lf 3424553) (lf 9298086854736732602422)) (node (node (lf 12416622745) (lf 9002956955159259398182) (lf 12416622745) (lf 12416622745)) (lf 1827037) (lf 3539321) (lf 137449759055994))) (node (node (node (lf 14295670941) (lf 1157533967026012198) (lf 14295670941) (lf 14295670941)) (lf 179225630408775) (lf 8389599349) (lf 8043600157037493141532)) (node (node (lf 12081004709) (lf 8781596009781667708936) (lf 12081004709) (lf 12081004709)) (lf 16174948553) (lf 115457138711704186634747966) (lf 9371864816135868874792)) (node (node (lf 16174686377) (lf 9224173762259030786074) (lf 16174686377) (lf 16174686377)) (lf 138003676356763) (lf 3506497) (lf 9298086856935755857978)) (node (node (lf 12550824091) (lf 9002956961756329164850) (lf 12550824091) (lf 12550824091)) (lf 1982694) (lf 5829873768000938803216) (lf 141296640294924))))))
set_option maxRecDepth 524288 in
private def p17954 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x159607585c30a52151404d42938a36147c3b980d10c920754075804f0ea20d24290877105da1d841498027006a00cc340862702e22be429c853b0a7a149c294852b0a9e15142be85b101b20262149c7610a36147c3b9851d0eea1644241873f01a219240ea85210ee2013c3a8834905da09ac130814301ee03e414986fb0b2a05bc08c852f0ac9164628d851f0ee6034432481d50d8614843b8804f0ea20d24176851d0eea144446b84c50862176c3aa852b0b220a4c3b0c51b01a219240278751001e004c576862681a30ba428d851f0ee6013c3a883490a3a1dd4288826b04c21d8c3b0807d00f61cfc3408211039e131406885d50286149c07b8ad88ec30ba428d851f0ee614743b087748ec71b0c174851b0a421dc428f87730a3a1dd4384843311ae1d86241807d0e7d1b0e174851b0a421dc428f804f0ea20bb428e87750a2211f421283fd092a1b0c384816b0866085423185c10a4e1794279839d00fe1a02361c51f0a3a1484027842507fa1254206842d08fa0ba428d826b04ce09840bc80f9001e050c57780270a3614843b8851f0ee6013c3a8834905da14440ea84c50bae14a406880eb0a761a04017862702e2018a068c0270a3614843b8851f0ee6013c3a883490a3a1dd42888af301a210c431380330ea90ba60278278856f148428f851d092601461fe8424809f1d8c13d851b0a421dc43b1875505d214743ba84310736147c3b98511009e189c0b884630b82149c2cf82b700561a0403f83250e7e120c46b404f8a3614843b8851d0eea1d8c3aa843115ce003c1fb826d04d601a402780510e3a1d8422c843f11a5034628e851b0eea085c1ce85210ee20bc40b880ed0a3e1dcc288826d098a17542eb85270a52153c29d85af017e017c1ee809f01a2010407086c28ec7146c28e877515f6147c3b9851104e21d8c2408345072e298626285d50a4e168c18a40d98a3a146c3ba851107ca09b412c839d042e0f7405f825101b2027c5304ae795f62bf45734afb8a36147c3b983f304ce075457f8a9d0c912b9e28d851f0ee61d8c1a2851d0eea1204290877115f610c43aa84330e1214441358261098a175c294853b053e2bb43f9862702e212642498af907fa2b9c0a14af9804e00cc31380ed15f12bfe0e981d50df6008c3244afd8a3614843b8851d0eea09c43aa843115f70a7c3f84af985e2018a57bc36b11792bd60b882f108c52bce10b839d098a13cc2ea8af18bce1792577c07d0c912bb61fb826d04d600cc0354ac189020d141cb84c506262b042ea4aeb88d62912574c41b07fd152e297854a95cf03e42134ae5873a0302571c26104b228b41034ae188ee080c0c845e191760b14470419f88da067a299c5e10a652b7e458888704d6099c13082590002013c42087f1156a0fcc1f2826704b2126c19781b9067e071c32381090c4a004c53ac55d14ea0a020bcc17901f204ba566c3e50a362b32070c25907ca038256ec22702692b1e1ee8ac70b5d2b6e1ee85010be216aa56cc56b03312b5e2388acf88120ffa155c2f5077e2b5456783fb05560d4c13d4ad5873e0e8413d4ad385560b82568c57904a12b3e17a8acf07f52afe55f8250882712ec20984b908e20a1c19c4acf852e0b82566c45505c512ee25d83fd09792b2e29785b69593042c0e04ac789862b1629485d6958709ec1d4c0f1075200d40624ac18bce168a2d9c52d0b660f7255fc5770be317cc2f84abd868a0c5255dc157026d2ae619281aa956f08f409b4ab581e62a741f9826e956703040cc85510bb215b2558c46f07fd2abe23483fe86b70d6c13c4aad81f208840d54aab844205e41374aa9874e13da553c40113a12a9620683fe86af02041ab8086938f273420089c6954726dc20089b486af0d5c54e4aa1833a020254fc0f306b6027254ec0f301390376077824101b9104e20a841300192a660268a990b112a6e02685591533173429a4a97881e0ffa54ac31d06192a4e2f985729523080409b4a8f8bce153a546c51908c22a2e12885c50b8e15f2544c29905192a1e0a08036950b11cc1ff4a83835203fa540c3f704da09ac019806694b311c452c4a7f88ee29f610084d894e329c413f4a7b8b52163253cca4704fd1496292855c94ef15741418a758a4a163a539c5210a3e1094213828f022609fc0828a718b1a16a42ad4a6f880e109251aca3504fd29b613f85238b0e148c2cb82a894d711a45314a6988ea298e20383fe8b3317342cc4a6181be1b0a516ca2d14c20ffc234847714c5299e23b83fe94cb0af413d4a618a3a146c1fe84d9040228b45308a639146100444f4a618a3a0ff428f8325092528b61458a2c8eb7110421e875a805b00b43ff476f8a42147c28d87730ede10ec3ae4a5f8532109252ec8e308022362516c0771459296e0a58108851711d414583fe94b3147c28d826704b2070425c428b88ea0c741f983e5061a0a2c204833e94af06c44254a55863a021a522c51f0a3a2912529c01b00d1294618e827a949f102446f4a4d89461cea525c4a10f71067e28f851d033e12522cdc5a90b3529261548283148f28f42cb4a458636124a521c40111b9290651d88b4947f068424a4a3d8bc6161a51dc401116128e63da843d0f5d28de19c84b6946b0a3c2124a338bc6155a518c2c5050528be290851b02b61152516c07310c128ae03b806f1079) (ReplayFast.packedGroup 6 0x19440ea834d01d6009c28e87d50a220fcc1f2826d04ce09642ea85dd0a4e14b42a785490b22025c35080c301be1bcc047808d0f8e005419c81c10602060456080d10dbb1ef403f874a8d87148428d83f307ca099c12c833f038e1a4e3e3809100290a2628d85210ad619441f983e504da096407186f305121a4c04787c7050e0ce419f8471148a0c742b5851d0a3614843ea851f0fa61ef40418481018621a4064881a8d27146c28f85210fa615ac32881d5069a03ac013851d0faa14441f683e51072025c340854308fa149c2a785e50b2213bc35084cb01860e3c412864d86d61f3a144c2bd0c990a1e290851b07ee09b41358289000a0a1c3db80690f2e18d400980450fc5193628d852107ca096413680e30de615ac32881f10d02023c3e382ad0512193415746818a36147c29087d30ad619440ea834d01d6009c28e87d5108e025c24084830a861ef43a5852700fe153c2c886a08c9b146c29083e504b209b407186f30a3a1f5428f87d307e60ce418283830f7a1204434881b0192211a324c51d0a3614843ea851f0fa6120424187bd00fa1d2a2b7c5f30add15ae135826704c2096455a85210a3e15aa316c38d099613ba313c8b5108e148428d83f307ca232c19c85e786561f1a2e1c1d50982026c2ee85bf8b6a15222cac39d07b9164610b80c08a5f228c445826704b214bc42345799116211c1338259038e238c0dc80148a5f0704297453d8a8a17642d7452b8a5614f22b9c3f307ca09b41338259153a0004071456b803e007421644359162231c19488d8856f148428e851b056e10d43ea416b8a3e14740b5407b80d618d203cc51f0a3a01ec03c84988acb12843e345418a3e147428d87d709421f3221ac4350e290ade290851b056d14e6135826704c209640018ab489db229c52b888e886f148428f842c856f10c421b87128273148428f851d056e109403f813883e30c9413d4197840e04da068c4830422065c262856b0bce1752067c5210a361e7c28e87a3085e09ec06880cf0a3e146c3d0851d0f4607c43a18483064a235a0f8c26704c22ae2092c29f04ed035e290851f081a049421340d181a207c400380d683e31fc406788750a3609ac133854081af148428d879f07ee09ac13680690c5a05c428882f108c6171429585b10afa170c29485d7102e1f6c28f87a10a3a1e8c1f2826704c209644208ab501c6193436e834d03aa035c06a84c507ba13b412840d1807e009c28f851d001e034446b816b88da28fa01fc0cf0a3614743d185210f3e14441f683e504da09ac130825902861c3c0b58433042a1f6c174862d007e0bc43498463018a16fc2e4809f0a6214b42b9853f0aca003c000853900c22104071818103fe1b743bc80d503e1159606785210a361e7c28e87a304c209ac0a1870f08660ba431687ff10ea099c3f8805b102e001c2a0c12f110e045437f4539913e099c12c8003110e0704420852f83620052174c26b07ee09b4035800100cd0a4e2978540819f033c149413987fa1252067c1390a36147c3d0851d0f46033c24184810e861e7407c807f0079033e09c802701ee147c28d87a10a3a1e8c067862d05d21a4c01e839d042e03e43a181cf01d22aca174c1390a3614743d185210f3e00bc38784331506235a067c51b0a3a1e8c290879f019e03e438784330352235a067c5210a361e7c178817101da04e401380f70a3e1e8428e87a30a221d0c10881cf05d219340cc856b0ada149c29485390af2154402f8251019e2b9434940cf8082147c28e851b04da030c03d80e109321b7406788688973144422fc5d509890ba628f851b0f420d340e7851d0f460844290879f05e205c40768139004e03dc28883e504da09640cc856b0a4e14e42a1857900be025c128804101aa038c36e41398a3e146c3d0851d0f4614843cf81390e86117c14980f905d21c3c349843311ae01fc240879c8527146c28f87a10a3a1e8c23f85210a3e109c28d845f02721d0c149819d1145117e28d813903521d0a174c51b02721d0c28e87a30a421e7c1fb826d04d603e4095870f00d600fc316419f8a42147c206811f084d04e628f851b0f4214743d1852104ce09640c9848305d2235c0cf8495113e0ff4233842711b2047c09c888685d3146c28e87a30a4210bc3cf42938302099c12c840d0812222c4718139838603660d9801481a3147c28d87a10a3a1e8c24184810e861e7403f807d0d261934074839d042e03041a681d5013601962a785e70a85013e29585c4807f02dc09c8433005200fc3ff4039881212e200ac5210a3e147428d85110eea1dc43b9804f0ea20bb41a480d10c9203ac0ea80150e1205ac21984630b8614a42a2809b0072009c28d80d10c92013c3a883f704da09ac007801300d6189a01cc51b0a421dc4027875105da147c3b9851d0eea005438484330a2205ac23185c50a5616c42be85c30a5215142e085270a9e1b0c46b84830e7e034432481d501d60ba41a4807f012e036434040158a36034432482e90a3e1dcc02787510a3a1dd41fb826d04d6099c130859109061cfc149875508be050c03f80650072003c00a80690df6001c0bc445f8a42147c07c842c80cb146c29087710a3a1dd421887f10a3e1dcc027875101a219240ea834905da144413582590aca118c22f816702de05c421c871d0df6189c092806502c5)) (q (ReplayFast.packedGroup 6 0x206c28d852107ee09ac136803100d618d402a87f3007e1a8402e865100221c140168267000e04e4297812f033a021202ec3f304ce2a72016c51b0a420fdc135826d006201ac31a805507e6099c0f887f3005a1c140088a9d0ca1015628d8521007e1a8428e87d50a3e1f4c24084830db900b628d852107ee09ac136803100d618d401681f10a3a1f5428f87d300ba1d2c24187f31002016c40d81f104f60c740048626805b033c01885210a361c4c15b802c807f00c428e851b0a421f5428f87d307ee09b4135826704c2096402a806b156a18d4328803f019e00ac3f080110e0a07c440084830e96017415b87fe80bb09ac13080f9028500fe1fb8031007e0fb415f40558a361484007805d0f7a01ec328851d0faa0e7410b80650a3e1f4c1a6805480f7019401f851d0a3614843ea8217073a03a4018851f0fa614441fb83ed04d60984324807d0e9602f42a885530a5214b42b685ed033213cc07b8143086d019601f85210a360fb41f2826d04b2027c06f86f301461f3c18e838a80bb00fc28e851b0a421f5410b839d0a3e1f4c28883ed07ca09b412c8481068a017404f80df0de6028c3e7838f0716132c18084ef0bd214a4189405d8a36147c29087d3068a14743ea8481042e0e7407480bd062a154202ac0e903aa026c03280bc807f146c28f85210fa601543de83450a3a1f54240803f00ba027c10b839d01d202dc28880bd0106153c00e85270e0a17540e984c480ab00fc02e85210a3601543e78383017e148428d83f307ca09b412c8001000a038c19c86f30f8e023c3288649064a189a01fc5210a36017404f807b0f7a00fc28f87d304d609641308267017e2ad432881d5069a01543e78383070e14743ea8217073a03a428883f307ca02f42a785270baa1314261847d0906126c3a5847b0676061c349407b8a36147c29087d304d609641308267156a19440ea834d0a3a1f542888481042a0baa01fc51b0a4209ac12c826104ce02fc55a865107ee09b4018806b0c6a017402a87cf07060fcc1f2808b007e004438280d108360ce403d87c7011e1bca01fc51b0a420fdc135826d006201ac31a87e1005609c401f408b8a361484135825904c2099c55a865107ee09b4018806b0c6a0fcc1f28797002603443f783390bce1faa02ac35f00a901ee1f2825904da038c290851f0a360fcc2b98009000e194419c84b70d85015602e80b707ca09b412c82b1015e0154071405d854200c4290851b07ca09b412c80df0de6022c3e780a307621fe40e586510a36147c29087d303aa0d3428e87d5042e0e7407480310a220fdc136826b017a153c29385430b5a026c1ee800f00ba01ea0e5c51b0a4209641f2826d01be1bcc1d880a30a3a1f5410b839d01d2098432480bd10d2153429885a706da132c268879502d6081a045c51d0a3614843ea8217073a03a415a808b0ca2192405e88690aa614b42f681ca811702fc28d852104b20f9413680df01161bca189c5a506250c5629485a506290ad603680be8397085c1ce851107da0f9423e8aeb0c5904ee02a80e0817f072c293854f056a210428d85210062098413580bf02861c4c09d8828817f02fc14f83d6886f0afc15b80ce87af02fc09584368333120c0e78198817f072c293854f0a3a146c29087d5073a03a4018851f0fa60fdc136826b00d618d41eb84830e961644014871301f210dc28d85210396149c17580bf0f790f5e290851b0396149c17587bd0bca153c28e87d5042e0e7428884ef0996146c290851d0faa085c1ce80e907da0f9405e809f064a0c741c688cb06d21f3a175c51b0a42168c28e87d5073a147c3e9848115790ad628d85210a3a1f5410b80c1873a030205fc51b0a420fdc135826d006201ac31a81cb0a4e167c2a7851d0faa085c1ce80e907da0f9413880cf00560bac05f82b5013e28b41508803071e1932060c0e90181072e28d852101d2147c3e98543039619441a681d5012d072e28d852109721d2c2ea851f0fa6147413382590c9201f442387bd03420d141eb81cb002a0714233849287af099c324884704b2146c28f85210fa61444260849b038a005457583d68973150c28d85210a3e1f4c2a2865109720d243cb826b04ce098412c801f156912e628d85210a3e1f4c0e7851d0faa120c25c45618f8e128400a4545839e03a41a6809688bf171c2b043978a3a146c29087d5073a0e5c350807f0f790f5e28d851f0a421f4c1f983e510960cec2b2439b8bb21512143c57b04a10856293845e8037148428f840b14bd006628f852107ee09b413580690036006421642118a42147c53740d58a42146c1358259021a114c0b140d18a42146c28f83e504da096400480e30de6102c14384250f8e0a1404787b7008a201a018c51b0a4214743ea82610062085c10882150d421d2c38980c300fe2b0a018c51b0a3e14843e9856b0ca207541a680270a3a1f54288826d01a20f5c1ce839707361a843de80cf018601fc01a80310e961c4c31a848302d204e407086f301aa1312144c0eb0136018c2a285d90a75035607585d70bba14a4296853b0af6152402f825101aa025a09cc51d0a3614843ea851f0fa601fc3a584830ca2000413887970272004c3f940d18a36147c29087d30ad619440ea834d0a220a24004800701a2130c262849b08fa1b0c34040d18a36147c29087d30ad6) (ReplayFast.packedGroup 6 0x6340cc801502f2040c38142e98a36118c444413b919201d44324055856209b41f9826704b221b44678369000204ec0e384ed109602743738765011a193a017c3f307ca0cdc1fe826d07ee099c12c82df0a8a00040e380df09da06340cc805902f20ba40178aed00aa154c44482ed0881154e08181b90e020bb442145458a42146c46f88c1119e0b141b285448aa3234403a886e8a9f220c03a88548a9b051427d801d0af2138c56f454987fa2a541f983e5067d150e20485428a8b28e439443df8a3a146c1ef87848a87208440e8407103213ec00e802d085e205a172c4090a420fcc1f2826704b2070c203853905ca0cdc2a084b709da00543b3807b09f610ec21e84371125150645080771191118e441885509f60ca41b487c285cb096413381c307ee0fcc1f282e5067e12dc260801505be14f429f84fb08c6230a29fc8a100de210a29ec8a700de212a172c25904ce070c1728527096e005427d88a900e621ba29cc25904ce070c45988bb116e21fc06c88968a63162427d85cd0b76110a293c8a700e621b2172c8a100e621920b3c8df065e210a02ac0150a42147c28e85110ed61d5c38c87690ece1afc33e87530df20b9411c816701ce085c218805489e313b429388b689db13b427844418a42146c22087268a5f1d5c296c49f0f5114a6290851f0f8a127c3b34527915a13ce196883489db0ca4197883c896f12dc41684ed036a21f2278c8cf0656212a260c3fd07060c4225cc25904ce070c40c880d103a203c06cc4fb01b112de27681b3037220c2244c4fb0885118e2f088a908b322ec1f983e5067e213c19781b50ead066628f851b033111063d6843d0f4d06660cc8441093e127438c44418a36147c0cc801509421cd221fc5e30b7110de53b81088827238c57588ce87bf1f0426787c287af0ff41338259038e06421d8c51d002a1d34266874e872f134c268801c86db0d143da84cf0f650d1628e851b0efa1e04266877e862b10ec30e80450d650c4e38584cf0e210bb6220843f00590bae432836b11c10ade15a860f0092186a15ac045008e1ac2148c51f0a36007423f87b8827709b409d428581d2074404d421589120ffa108c17b00cd066638d8a4d0e6504e61798ad2825f0be41d083fa821f1464230410d8a3a078424784c881ab085c27840cf87be0f8c15f40bf86a20f1417a83fa817b03a428a8594816f11ac18f830e813307541a683dd0a7a025a032c51f0a42109a01cca75020d00761368267003a0fcc000809d000e006c290851f07ca09ac12c80650072071c2048473084e02f40978339033a0c7404240398a3614741368267003a0fcc000809d0ca6006c28f8775016e147c28d83f307ca0ce419f84790071019628d851d04da099c00e83f30002027432980070036147c3eb83e504b207043ba806501221f3419c833f08122962032c34d03aa03ac2888097106220b42a481b30b6a1774261403b82b204da010c1d30231007628e851b07ca0964136806501c61bd40738003000a003c016851f00421e6417685210a220fdc1358019085a18dc00e81710ca60264230843905c6058c01d40998a3a146c28f87d703aa0d2401682ed0a220fcc1f285c50b92171c2da85db0a8e164c26180990522126c19780be80cb147428d80210f3209b41fb83f307ca09ac133825900d218dc032800b013a038c32986f500261f8c021821102c61cf2032c51b0a3a0fdc135826d00d218dc01085210a3e0f9412c842d04220b8c01d810d02c500ee28e851b0f7600b439e843f01a90086290851d0a360fdc1f2810f0c6e0194160828505c204e4010840700762b32010c065027210e4142802d0a361474087863705e205c4076851f0fae144413683f307ca09640078021003e038c38386530dea074c1a684610b8a171c2ed85470986026424d80ce8077051408785210a3e09ac1338427021a04bc0cc803b039629cc3f4805b0ff5072e3f5805b0ff900ee0a082bd007506664088a731019035628e851b0f76148439e8459008e2062032c51d0a361eec0cc8065021e18dc290826d07e60f941338259013a038c32986f5008a1f8c40c801108b21c1c20d80d48333019401682e50a361474087863702e203b4288826d07ca096400780e30dea011423080610b92061e2da853e821f09b41fb826b14a5019628e851b005a147c1f983e504d6096421c843f0e7a058c29c810f0006002c32987750826019209cc3f707ca0a1417140d182e20bc402f40cf811e02fe19f87cc817b147c28d8409096d019619f8064816f12ec032408b88ce2b3a032c51d0a36150403287cc80ff16d42a9407b914e01dc467407988ce0ffa032c091109500fe01f869f0d1a02a4339403f807e1b5c051879280bb147428d846909b101560e98a8b08c500fe05280a10de100c614c8278805b00b4002851b0a3e14843e9803f0d42015401880790ca203ac016800f0a220d342e1849b07e60f9413382590006071c19f8560806300b402a83ed00620984136851b0a4200fc35080c507ee0f9413582590002000c0028067103614bc31380e30c6a1bcc02287b705c207fc1c180b4805b0154018805d005a200202ec51d0a3e0174192849880bb148428d803f0d4201fc3de83970a3e1f4c03c865103aa0d3402a851114c100b628d852107ee09ac136803100d618d402a87f300b6))) (q (q (ReplayFast.packedGroup 6 0x64c16588b6817b147c017804104b209ac0b1814902de0f941fb82e309da0ac417483fd0a42147428d841b017a01143118621062a127430c830508fe15ca05ec51f0292148428e851b0a22181435c86b30d6e1ab432c82f102e20edc18a8349017a118402785b082931ad4022861e828f01240178041080e0964135816307ca0fdc17182e90602147c28e872b0e5a051c204847f0825051e024802f0082101c12c826b02c6074a024c26d005e0104203825904d6058c09b81ff01c204cc1f283f705c6148428f851d0a36098414584ed0a8a011c02482ed055a05240a387dd11662a041d482c30c2a17fc30886170c26085c0c9849f0c12061454681cf0c0d0a2e017840705161024193c88f0296237a145c25904ce126c0e3828a85d71b8c021863285231b840218630851700bc020840704b209ac0b1813307ca0fdc171856507da04dc0ff849b05160e3c1568a8104da03841f9833f046a147c28d85510a5a1eb2145c2e907fa0fcc1f2833f062108d628f851b046a292c00a4235893a128c3ae41d387ca0fdc017804105c6099c12c849b038e06ba0b7c40d005e010413582590a9a05ba0dbc5bb086d05be205816f052206dc0b7813705d200bc02085210a3e147428d83f707ca0a2c0e98ae3080e0b8c0cc84ed0e5e1cb4204842d116e239c460828f099a29b20e9c02f036e05bc09b80410a42147c28e851b0a2209b41fb83e5030207fc070840705c610242168193116e21b414782cb0e5e1cac39686f70d5e0f7c11a81d3019206ec2b8858308fe177c25f41b782de06dc148c409111d06de0b7802f0296064e2038a4e82df102c0c9849b005e010428d83f707ca099c12c816f080e0b8c44485450e5e06bc27d81c30aca224a0b7c193093604dc174802f00820fdc1f2826704b205bc0e18ae3080e0b8c0d784ed03330e0c158416f8326126c09b85210a3e099c12c81ff080e10b414781c707ca0fdc017804105c60ba414583fd0a3e147428d819902de06bc27682cb056222ec18284fb0926007439d8731090222d20d7c2910e2d05be0cc832707ca0fdc017804105c60ba414583fd0a3e147428d87dd1166238414085870b1a178c2d485970ab60bac0848105056206dc0d783050926237414882c302de127c00e84810e6105be290851f0a3a1cdc39c816f09cd0a4628f851b0e5e127c3954193826e0ba401780410a42147c1fb83e5080e102c21682e3051e169c0c9887f1112151413f85870bc6165c24a8205112613ec1488aeb111512561fe851d0a36098412c820709ae16941af82a91101064e24d825904ce070c28f8521085a0a3c205840703d20ba401783fd0a3a0a2c0a58ae30a7222840d984c1064e0a042c385e30ad2060c0c9849501fa23740ca88768983005417483e507ee00bc02082e30a3e130427687570b7712743ae45b9819220b22d3c13703fe147c290842d08160f94203849b07e60cfc2d344e789ce2a32175c4ed117e0bac15445a7805e0104174856507ca0fdc17183fd07da0c44186838f04e20ab22d2c2e907fa147428d838109ad168e2de85ce85d3102c174459f870e28b21b4c3690dcd0ba620682e88a5f14bc3d6459387ca0fb41c683f3066e148428f851b028a15ac2a4833b0f621ebc3da849d087a237a2b5c4410b262382174c409005e010412c826b080e058c1f282e904ce070c1f983370ad616542a0856d0296066403d456b805e010412c826b080e058c2b581368b2b010412c826b02c60f941fb82e307e60cdc29c8541059611022a4c8bb0a92239a2b6c56d111d15ae174820515c50ba620482e88a8b21fc165888889db15ac27688b285d30ba445b802f00820fdc1f683e504d609642b288e7080e0b8c0b1813703fe0e3415885448b27147428d83ed07ca1eb43d58463099e0e340ff877a8ae7124c46e456d90fe0ca4441456b85920b2c455456587fa147428d8a7c8ac306e441e80751049154e43f81b91069154631280430d7d0ba6017804104d60964174854d880e058a2a4c32911a1150e44981b9109d0ba61338259038e0ba2279c3e507ee010417188e1116622fc2798531858e118a279c8b306522322174c3e507da2a4409b81ff071a0fcc19b802f033213cc21c814b10fe0ba444944f3826e07fc203813a89db0b1c45f402f881a102c017433b86762bdc430433b86d20d9442e40559192237c44483f307ca099c12c81c70676015442144b9897220821d8c3b1072e147400a83b1099e1db2017c02f0a360ff428e84d905cb0814516402f85ca150c204802e894310f421d843688c7147428d87ab0f5a13343d243df94e204221ebc51d0a360f7c1cb878b099a1e22196c8c90656210a0c6c531050505ae2e685ba82070d9c3d2405583720cb43b2402f805e07fc1eb402f805e05841f983e50a920cdc28d83ed071a015445988bb116e22b442d84fb06d213cc3e1405587ca0fb42a4838d005e015402b82b080ab152401781610aa20f941f6838d028a0fcc19b83f705be015456f816b0a9a290a02ac8df1182233c162836509da1e92017c3f307ca152419b83fd0a3e147428d83ed026e07fc1c68407005e22cc45d88b7115a216c27d8369003a1f0c3e884a1002a061424a847f116900be2a4813703fe101c1f283ed071a04cc1f983370aa200bc02a82e9027613ec1fe851b04ce096400081c709da) (ReplayFast.packedGroup 6 0x136003804b809600b60178049117622cc45b84fb005a007421788b0805f01241fb83e5005e013400382e300aa0ab40cf80e10032148428f851b07e60f94135826704c2096419c84bb084e2b2415e8143026501561f683e507120fdc024802f009a001c17180e10032148428f851b07e6099c12c83390976109c564805511c2234442782ed0656110202ac3f307ca0ce41fb82e301c20154176844114562274195883080ab22fc40c832d0a610136017804b81c20132017c04907ee0f941338259005e0b8c0258055038a019447088a911ce2084165845880cb01240cf806509e20a42032c8770806234a02ac04b033e0f941fb8049005e0b8c13683ed04d6098412c8055055a0ac41c681ff026a050c01a80e3015901561f2804904da0fb412c838900aa07a408181ff01c602d202ac3ed07ca0e241f9833711be13cc40c404b809200bc025854109721654165856d02960612025c02f00920964135816307ca0fdc17183ed00960ac40e08136809700bc024825904d6058c1f283f705c60fcc19b804b11c215241768440809706bc02a402f800e0fcc1f28337009214841338259005e15040e1804b112622a44738549036600542508766809700bc024854104b2099c0e184b705860052017c06507ca0064290851f07da099c12c802f05620e340ff8135038e109c0c5800102f100be1f983e5066e0b0406c81cb0276152444988e70a42099c12c81c70a86012c01741cb83fe06de02b8136827703641f283f3066e13c40e5801907fe11b409d84fb14b904ee00e847f0af103660248019111204ec0ff8137028a29ca032c00707da0f941c483f700920b7c133825900ca15040e180d9112622a447381b3036d036612c826703860a2c0e982c51182036444c41d387e60f9419b84f108c501961f683e507120fdc02482df07e60cdc02a81af0a92230c08185e103fe01942b541af87da0f941c483f700920b7c1f983370516074c1a482c5035e07fc1a2434991820ca445e434587ee01241f282df0032164c539405587da0f941c4804911c2232445f836500a9038600c851f0a360fcc1f280e0867713541ff432787ca0fb41c583f3066e099c12c81c509e208d43d288cf11820d9c436410387ee0f9416f88c30bc20f941f6838b07e60cdc46188d10a92040c4374315809202f42a0430787ee01241f282df00320fcc13382591112223c4408893058a02f40e18235066e0c1623a83fe846b08d428f851b0a5d0c0e00c816e85d3146c3d684fb05d22302176c4ed058a204a175c30707fd0ba6231828306be148a148c3f307ca0cdc02483f7000e0b8c14882c389f601ea148c51b0f5a0b2c407807710290a2e1f683e509960e241f983370ada2204162846283d30fcc1f2833700920fdc16f84f103a70fb41f284cb0712146c23183d7058a07fc460833b09f61f0a0e5c4cb0a3e147428d83ed07ca1f243e584cf099a1e1c3df81c183fe0e320dbc01511c2148428f83f707ca0b7c461875b0bc206da0d7c345072e147428d836c830722840d988de80cb014c05a404b802a10f43b34049803228bc02480650116012a032c51b0032148422982c108aa0514024818501162902026c0190a3e146c1f983e504ce09640e083390979012600c8a2f0092013400c8a2f0092220c032807710f9019600c8a2f00920ffc236804a809b00641ff846b0097221c200888a809301241fb851b0032148422983e508aa05841708145058228bc1338259035e070c0e78185102222dc45d8897036604242ad85570b52178c29b856903a60e0c1d881e90306013402580c7016e019405788b5018606540e5812b10e1074e03b88ac839f147428d82050b3e136a0d7c0190a36148422a804908a60f940a282c10a3e0fcc05e81ff026a109c1ff8a73022611b423c88b7117622d44568337020a156c2ae85a90aea16842e881af031606b40e784010869073e28e83d7094a0d7c181848509021d1a0d7c0f9080a21c20c2c01914e5012600c851b0a4211540b08453028a0b04517851f0092203443f8855084a0a3c13f85890b9a14d42dc804c8093012400c851b0a4211540a28453058229cc0c2419380320ffa0c2c89700e6216a024c019009205be23c83fe82932a6c0844147865e0a0a024c0190a3e146c1f983e5009203862398a368093146c00c852108a611540b080bd04da03840a282c1145e01240a3406580320192024c3f307ca0cdc1f6838d09e2012446788e7109621b40648368828f202403a8814817b147428d8a7e809313c41338259038e0fcc1f28339009200bc2a7404990b620d42a980c90d7d00be2b084368033102c206804905d200bc02083f707ca09ac12c840705c6058c09b801909da06645714019805e010412c826b080e058c09b83e507ee0b8c02482e904da102405e8199040a14e40a380e30031051e204802f00820964135816302de044c28e851b064e223c46088e70e5e1cb408284cd0aba0aa42ba859c8033096402482670812070c11a82830b1a16a42ad82590092099c20481c3005e01041358163035e05bc08985210a3e146c00c82eb0522127c3ad8107111100660178041003102f612c8049005e0104135840702c62b8c09b4049881a102c20383e507ee00bc02082e304b209ac0b1826d04c204cc09b81ff01c201240a384ed055a2a041d480bd0812)) (q (ReplayFast.packedGroup 6 0x4c4088823d01fa075c1374175828205d2232c409156105d6099813508ca05d210fc3a7043d12f61248243026d12ee1ac835504f112e61228ab6893f136c26f846901b1087e24e807b043e04d21efc2ad04f60abc13b8353077e0e7c17a83fa825f0ef4097417582820f7c24f817501fd0f5e1eb81ae843304d409980fb01fe12dc10c84b882eb08640ba40b3840a02ca25cc23f02eb05d413744b781fe077407d449f82820f7c0ee80fe879f047c07d4195879606521e6c40d155d0d4609b821b026505f60a7817d026504be1a8812e87930aec14b83fa81c70f24071424182b610441e6849f0482038a1e6c3cd079e116a0ecc1d904dd129608f840d0855128e07780f103fe02b2250c0f101e62a8224fc15b026d0f6e1a783c507f5037e1c082ae815709041e180ab01bd05de0bb813286e30f541ec83db099e08c41b8449d845201ea20bc07b082e125655780d88917122c1ff448588de2a5a232c133047e04d21a4c3a107460c3a00ac01506910c1e00a830685d30054174412f802a04ba05fc015017d0aae00a82aa83a700540e943fb802a0fea137c01504dd110e251844288c7104c377446181461a2a22cc7210e46133438f4197832e043a220c3bb04762b6a21ac385015d10b632b86a9014a1a9a20dc2050269006e19781b90071005600d801488271e44050869c87ef0af415643f3851e0fb616383e594f20a921efc14101f50f760d9843687af2bc40c943b1840a04da127c1ff026d065e02785f6832b114406b40ed81da065c0ca852b07360184127809a875303141118084843b0e9410e80c4872f0e7c1c7437788ee06740c74371835e2bc4568436d870a0b7a1b4c1a901f90d26110817304dd0d16430885f04dd0cee2008866867305f4070433786520a02198cabf03810cb617e8178864f0acc13d4315853e09e2183c475061e0c3419882e883b7076c05e4303880224fa17bc40113790bb614c827683cb079405e42eb86a20cfa174c37106ee0fea172c31b04f50b7e23a831085870bec070429185ee0382145c40112210a1627c84a685070bcc13b426d83720422135c0711281099e06180ac833f067c0c1426186be0aa212cc32504f109460d280fe846b175457881ae842316cc2fc40eb858e0a0a04cc0eb013107a61a3828481ab145406a40e981d216420e9c1dd1555073e28b84c48397145c26141c58a2614020e0c5130a0506de28984fe80c703b4031405f81da017a04dc0eb0135025e0758096835f1454277419f8b6a15520ccc5b707b9065e2d883dc832b16bc1ee41938b5a0f720c2c5ab07b9060e2bf825081cf15f4128406181da018206dc0e701b504e61df813882f303d410840d181da03420b7c51915e9059e0ee817882771474554410383ba2ab2035c0f500d501a607a806880cf03d403340c581e20312071c0ef01c5037e07780de81c3148423240d98a3a13da06bc51b0a1d02f628f84c8813b146c28640958a36142a048c51b0a1101ee28e84f480bb089c1d44055822e09442bd804d8bb2157a024c25107ba2b2c2c0403b8806284a017c57704a100b612885830b01006619483651491005601680150032007623883fe802b00b400c8305005a012400a88b3117622dc27d801d15d622d427188b0802b0054026802d07ca0fdc024802f05c60ab4135819f04c200ec12c8199040e015409a404d8076099c12c81c5002a0f941fb8049005e0b8c00c85210a3e09b41f98259067e038c02e82ed046a239c460884b05d201341af82a90b2e178c2c38a34809b09b41f98267009a024404a80d7013a190202ec3e507ee0b8c46f881909da08d201dc02d07e60f9423c831d067e0c32017c007002b00b40248019002a05bc29c4015805a01241fb83e504d6098412c803b005e005417181630332065a00ac03b005a006403d82b105d600b401d802f00ba01ec0cc84b704b2099c0e180150ede149c24e8235087614a203dc259005e00ec016826100f60e0c10381b680f70fcc1f2833f007600b415780190a42147c1858271084901760248889005e017400c85210a3e1094213828f0226059c01c406588d60ffa02ec1831111013628e80150ebe13343ac403b87ee01241f282df07e600bc19f803b0a7d012e2f985668077096413381c30a7a12dc11a8015058a13ec461402f860600b6016802f08de064a017c02d005e006451d8aaf116900be017819f009600ec02682cb1016100c40b404d809a00b41f283f7009200ec17182b1005e006402e833b0032148428f81370216109a02ec03b07ca00b41fb804905c60fcc19b80bd046a01ea01dc04d005a00bc00c8159007604cc19d819f04d609841578055857a050a026c02f033e0fcc1f28337005a012400c85210a3e0fdc1f682df000e012c17680550716081402e8137084e042c11a804c80ab0124017802d017a001c02582ed07ee0f9416f851d0a36136c1028326809b238c202887880970c54016402f87e60f9419b802d017a01241fb826704b2070c01788b3112e22dc43f81b3145a00540e782df046a1dbc21d849d0a5100be017802d0b3e147428d82e509b500be01680bd09960064290851f060e1094213828f022613c425b8038805b0124290851d07ee0f941338261005e22cc45d802d01c2225c025819f10e20134171808b116a06ac458819509c600743a4843b0e89) (ReplayFast.packedGroup 6 0x7240ea81cd0d821bb435e841f0dd60bc4085803f009e126c25786e7076607142fc85b301ce043624780d8809f03bc07880a1021600fc07a860f05e2082c1fa80e5021a076c07386ef09b611f447281af0bd617b402785b309fa0d02085c3f507ce095c256817b03b500be02280a101de0104078802f045a08ac11886b10d8200fc085814d0dd606dc3778169037a0f9c1328257012a070c23b84dc837b141421788da82d30f9c12b8168836f097c1f7819f809603620b4c0d7013a11bc26e414d87f209a422480e0805f011405080a301ea03bc307804101ca03c412f83f907de09a4017816502e21ac437580e1084210e422584490db21b7c01f849f05de0edc03d81c101ce0842017c0450142028c07a80ef0c1e082c06d80e5050e0e6c07686d9005e108c3764103835e1bba017c045014203bc06d80f50c1e0394051820b050e0e6c07686d908421bac0178a93005a17bc2ef825f07de040c06c847d039d040e022820b0142010407780f101ce1bbc06a81af090610cc23e86bd085a040c0c081f281db004c04d40a381de146428b86eb083e1bb2046c48f091a0222030c01102da138c04d404581e2011434e83ef04be01ec06c846909be012e1f38257011605ea022c0ef01e219ac11780f50c06036c1fc84e1041a018434d81d5069a023426d804502d205940b886770cf61a642248338808b138426d834d03aa145407880f50c0603bc33583e701ca095c016802f0bbe172c02581cb0936035c21c819f151a1a6422384490d2a19ec022814c811b03c4077804107ce095c46d808d012a00fc07780f10cd60eec28a80f50c060394051869902e20bc401680490bbe13ac0e740a381de03c433583bb0a2a03d430180e507f209a40708439038217d42fc85fb158a00b40e7816509d619ec2d9844b05ce1a52046c51501e203d4301804101de03941fc849b0396174c2ef85f1005a05a40b281710cee19ec34c8339089210e40db803e80c3138406d806109b6010407880f50c0603bc335808d0fea004c008868f084619d2046c001103e0324426406189c20fd41f3826504ae018404a80bd08d21372030c4e101de03c433580db008212a4256867f011a1374426404187ce095c2658041012a0274207806109520ffa030c04107de097c265807b01de03c403080a30152029426886708147132c1f38257012a126c04e80f501e207b407681bd0146180417882e70d0e111c34140ed81da06ea0f7c0f501de182c0b886d083db03bc07886d301461a220f5c0ef01e211820dec0f501de182c17882e70da2111c36441bb81de03c4079863b014618fa076c36306c20394047406189960f9c12b8041012a126c04e83ef04be01ec07780f100c207bc0f581ed01da06ec34d80a10dd906ee06d849b01ea0394078851703aa0d340e585d30bb6177c2b7804f005a06f4047831301420ee41da80cd0c061a5434b81bb02ca114425a8678862710e407a80ef0c1e0d040b286eb08921ac20dec43901ea03bc0cf80a10c1e0d0417386eb088e1b7a0cfc43901ea03c4301834105ce1a64223869481db0fbc12f84cb00f603bc07880e70d3a1394274808b11a9039e050839d0ddd036e07780f101e61914050863c811f145c0ea834d158d018621c80f501de039407880f30d9e18a43c886850c961e3c28a839d03aa0d340e585db0bba013c1a0878d088e1df41dc82e70b6501061f7825f099601ec07a80ef01e20fe4079803f0a26118c26686cf0c521e44342864b07760e74020806102d205c40b6816506261e3437e84590672107c210844b0f1e1ddc3be834d00260bbc02280ec80c303c434283ef04be132c03d8791073a085c07786cf077608ec079864b01ea18a428980e500c200b42ef808f0f1a036c3c7841d0eee0bbc1a5804881b70fbc12f84cb00f61e44079864b069a11fc0e7408f81ca00b42e580f5068218a2030c0ef0d9e0eec079864b01ea18a428980e503a2075437e878f083e1e341788423021e1ddc2e4834b0b6501061f7825f099601ec07780f1007e118c26683f904d210e4070878d087a010422c405580c214ac073404187de097c265807b08c613341fc8269087203843c6843b01ea18a40b8843d09f603bc36780f10d0a1e4410b83bb047603cc325851301ca095c02081630202015437e810b0e9a02340e4802f0ade06f202ac1710022074402a4041887203d431483f904d203843c6817101e21a1410b80f30c9603bc36780e5008200240ac80db085e22bc4428437011e20fa06dc08d0392067c06d446381de03c426984cf08c5133607780f1099a118623086d48a0305cc0a1417b812a29ac06b406b82f601aa27fc161026d13e61d082be83b307fc0ce818b049e04d407e8173048a04fc0ec415d83fe04d20a8c15d02a209ba1edc18f03ae064214bc29704f10d261798475069211d416f83db061d13de18b827889eb094c0fe84bd093d13ce20582990851115e208815b08ad13c62058a8889df0ca4195884889db100441f44e78806231200ec40f0039138e1cd828689af085c0d744d5833a03f2264c60d011a17f21a0c17105e2043a19ec34107c20cf2262c2bd04ed130616d82ac8593130426282c9059627aa262c9f9058e27c225fc13d097d130e09a8137027e04f40ab826e8983247c48b82c51231078608f81e101f912fe09f840d023e)))) (q (q (q (ReplayFast.packedGroup 6 0x18e40ea809a809b00ac07780f101ea17fc0798639083a1084337865503aa004404d402b81de03cc078863906960d34330841d0cdd009e01080ef001e02a405280f107f209a4070804b0ce2083428a843901ea17fc0798639008203941e982e705de199433080610896107401f86590cde08c40b281d506610086007804101ea03bc07280f104be0fe41f782690376008432f860b00c601340f681d5004e0f4c17882e705de1b4436486c501c201842258417087200fc35581eb0472059410b8330804f003c0dd804d03da0d340ea806301de03c4010865f072a03d430580e5004e00fc1d781990a9600ac076807f0d8a004421086a28057003c0dd804d03da0d3407280ef01e2008432f839500c6009c01f83af0b6617242ee81d501ea182c36881cf080205ba013c00f037601340f680ef01e2008432f839507ce039412b80270056035c24d808e8057018c00781bb009a07b41a680ef01e2008432f839501ca009c0cc854b052616cc2ee81d501ea182c04b86c9011a053402586ab039e07ac0b28047090203b402f86cb00561b12046c0ef004210e4031800f037601340f6834d01e2197c1ca80e5004e16cc2e4808c812f10e4031800f037601340f6834d01de03c4010865f072a039401385b30b920184046c6d103de043a03fc54b0135015606b84b309620ffa013c02101de003c1d686c900c20eac36683e704be0fbc12b802701ae0274258808b01b21372013c02101de1b4400781bb009a07b41a681d501e2197c1ca80f50c16010421c840700960d040f585c90b82085c03f8af100aa03542408483086210cc36586bb0d8e009c216406187f209a422380e0809b018c0778021001e03c4046804d00c20eac1d786cd009e00fa031c0ef004203c412f83ef0a26145401f819f0da90136077802101e2003c0dd834706860d2c36586cd0d8a013c01f802b083a07bc07786d1011a03d4305826904ae108c351801103a2018c29d8187009a172408b810f020210e421e843b0d561b2402bc05702c500ae07780f50c1603c432f802b04e21b1a046c0ef01ea182c17882ef0da210743624061801e03bc07880210cbe0e5407a860b037603942d98193033217b42b18a8f0a960184368841f083a1a8c36281d101d9018600780ef01e2008432f839501ea182c0dd804107ea099412f83ef08ba05c4030847d01b202f40f5840901aa10c421986c7085a023436580270d76073407682710d89009e07780f10cbe085c04b80270181025e12f8269028603e41388428811b03bc07a860b01e2197c12f8269090e03a435d8027028603dc07c86a30022074408c406181de03c432f825f07de03cc26b86d5011a0362022c197038100be10a80d88043029c007c0ef01e20084367800f0f1a00bc11d8237007e053438f402f81e2008434280ef0d9e0fe4134800f0f1a03840258413042e0e7421c80f30c9600bc3c7834d03aa011407a862900820394030803f077607042fc85fb0b6600b417381650efa112c38f406187f209a407080f50c5203bc36780e5029a111c38f877d02ca0ee4173804880ab08d40e7404b84be0fbc03d8a6b01b1003e07980210c9600bc3c7834d03aa0114078868501ea18a407786cf01ca097c1f7817105e20154209807b01b211a40258061041e084c05c87410e160a2400780110dfa2a940b3404b81de1b3c078823b009600fa030c06105e205c402481830176061c2df80d10192025a030c17100c101560b8834d03aa085c02a806181a603340c185bf012d015610b839d05e205c41a681d50092032c04c402f808a0084079864b01e21a1407a862901de1b3c02083f504ca039412f83ef014200bc0e881c9039a1bf43a68741083e042c3c6803f05e20eec02a80d9017a108c209849b0eee0e741a5844080ab03cc32580f10d0a03bc36780e508fa1244247878308260e641a383d6808b008407786cf008203c412f83f907de09a428c85130a2a1f7c3c6803f082603842228494805f008405180a1005e03cc32580f10d0a03d431480ef0d9e0104072825f07de09a40c18ad1050e061c2df805515e201343bb80610dfa00440f48783008a0364209841d073a035408c878d01ee0bc421980630e16009c0a140618042028c050802f00c1028e07786cf01e208ec119803f02161d32050c0f100421a1407786cf04be0fbc10782170e820434209406181e6192c07a862901ca060c02a84230eed01562df834b01d9011623e848d08260e740d7402f81ea18a40b681710dfa107c3c64021808203d407780e501e2036c02280a10416183c01083d107b20f541a3834306960d3437286e70db21bb4017804f007e0154030802d02da05c435284210dd5018607781d108461a9202ac3f504ca03bc2fd85ef038a126c05e847d091a040a027c3f507ce099412b84ab02f602f2017c0ef01e208ac11886c1021600fa010c0ef008a028407a860f0416036c07280f1005e1a94008816d03a2013c01f80550dd61464178806104561b0408586ed051207440b6801101de03c412f8269004e00a4216809b0286151c07b845f004101860e8806080ab03d4077860f01ca0fe413480e1088e053436f80590d620b9c15a822d0fb20152027c0db03a203d407780a10c1e082c072851304620182017c0ef008a028407a860f01b6010407280f104be0fbc051802f049a) (ReplayFast.packedGroup 6 0x20cc16382a107ce0fe417083ef040a208c04980af071600b6016879b026200dc15f40af8022201402f883309da21141f6828f0095024e276884506be0d9c049405f89da211402f808f88162aba02fc2a109da211420583ff01aa11ac0a9805e8023004407a883f054213b442283e701e20fe41f7808f0712100c18d827b104e2a1c15f408f801e13b4422825f04ae02bc10381a1011d024e05b883a809b0d7c1b580af1045004e1c180ae80230004004846502de05c400383f507ce0cfc009855b009a0044049815910f606d44464093800e099412b81c701250046026800704ca095c0e38093000e099412b81c7002201bc452401181ea03cc197806f0c4a191c43d8011020d0136003882b009a04240a28a91076220bc0398822809b001c1328257038e0552009c00704ca095c0e3816f14f605340268281002605560ba809388ee08040c8401381ea03bc07984c90026024c321404d84ca095c0e38167009a05d41978155111905d6424882b036620ba026c2010099053653d80ef000e099412b81c701e205ec0b3843502ea01b40a68073040220ba0bdc0f501e6189432380130501059e2778167107505d6411832f10d505c6419817100de22520b8c833094601b442c416f8fca03bc078816f086a01b43f3416f8fca01c43f64047880e299a021c043008e1b6a0b6c4a110e502be07780f1015d05ae07880f3063a020a0b4c2c507c9017e1f3805e82cf0cac19788cc82cb047c206811082b306c40dc88a482ab06c4452402d81ea03bc15b802c82a70f9c07780f107de02bc056820507110536036807300ea20bc026883a825f0c8419183fa80830c94020409d823e03f204bc1d7013a025c5484081810202141d280c480730ca401c412182aa048408840f982be03e2091c41102fa115208dc1f91575046656e80ac822f046c09e80fa821f0e7c1a783bd07f504360868278817f04bc15d80bf0561043613d812f061d040e0b98102821704ac26a4103816a091c0b140f982a609ba076c2ff067103a654e83e90189039e09580fc81bf0bec06f40e58856037e0bf80e081b7119c263849281af11cc56740d588da0ffa069c1b314b5017e12b83ef04be081c02f40d1827e0942066c467098e125a065c14101fd03060ba8141006d02ee16e82d107f502e60d3849881630e1c1574027836a009a054c2c7149102960fe813681472a6413f40a1870e0ac201cc1b300710276100813481370efc1cb40698186020a01bc0f101ea00da01ec223044200f412e8223044201a401b40998246044204bc245002900f601e82fd006d023e07980f1010102360ad835080ff0e7c1d182ae80c70e0406f8349056101860ff818e80bf0e340074057852a0f2202ac29d09ed013e1d3849c809b11e40c8404b863609e2024c2cb029610da022c16b0ab101062368496807f0bd4156402f89ba136c2378194805b03d407786df0c5e010c394402b85b60ac2013c4fb094d008609580fa801f03bc07880b1001e218c010840103e2219a010c0ef01e202c40078863004e03d41fc83ef00420afa013c0ef01e202c400782b1004e04dc1f383f90056214c0ac800b05c500ae134813704ae040402b4027826e051415882c101de03c4058800f10c6113c16a815b10b2214c1ff833b04ca097c134825708ce11ac236886b068a215c19483dc80432a1c2018850801f03d407780f10082003c01080a9014a17fc013866d02e20bc4015802d087200bc01f8231008900be0168439005603c40078021015203d407780a50bfe009c33682f10a32039412f83ef009a101c1a085c90b660e4c1c88671005e199a016c3e704ae0124016808b01ad00b6024847d009600ac078800f004202a407a80ef014a17fc013866d05e205c428c80f30c720104072825f07de00fc24f823100f619c41c9820d035e17b42f7840d081616cc016889111720d0c1a581d1039200e2024c04b005603c40078021015203d407780a50bfe009c33682f102e21464079863900820fd4132825f07de03640278671007e0e4c106823100920d3420480bd0cdd012e01580f1001e008405480f501de02942ff80270cda0bc40b8851901e618e4020825f07de012c06c867107260834027803f09b608c446d84310cc601241a3834b0cce09c4330404981de03cc078863907ea03940c280490be207240ea81c50cba19bc24d81da809f0fbc12f80d902d1013607880ef01e618e41a1834d0cd2013c337404b805603c40078021015203d407780a50bfe009c33682f102e2146407986390082039423e804b0ce20e4c10681af0bda16cc1a38343069a199c334866f0922013c32d803f039a0dc2025c3ef04be2abc03d402b801e008405480f101de02941f3825707560ebc334803f00aa03c40078021014a02a407783ad0cca0ebc01f825f07de1134015820d041219c432d848b01b100ae010800f0152029407780f1075e00fc1d6866508a21964116843901e618e41d58669009e19bc0ea80f50bfe009c33682f102e203945464027801e008405280a901de03c41fc826901c2009c1d783ad007e111c3324027801e008405480a50056009c07780f107f209a4070804b0ce208341c9851501ea17fc079863900820fd413280e50b6606642f6854b035e11f402686610026017c337841f017a00943fa850509b5017e07780f301e2)) (q (ReplayFast.packedGroup 6 0x102c00c8193080e0284201898f080626341948a310b1e14940c38325062a23bc4be81150371006620584070812064c201898f132602845488147028a163c292826d126100564b48019002a07da0e6c14b0911069e1068004803325cc4b8896912ca00644b64005800a069c0e6896881170b1c06d40058416001404580a1080a100c107831b120e04344c0420f930601fc484420b800a022c050896500fe24120ebc403132a263c4c680191301051e16281471461069e20181a6828f051c194892e834f082c4c64005800e001206dc32504b209ec14782b307c9022e005800480f3100c4be40058116001403c8186819b07c419280cd03ae036a045c0050116069a105c07112610736038892a821701dc038892c800b00140a68960800b00140e88970800b042c002820b041e061c05081e504220d9412c8325051e09ec15984031302073419b4211930a084401488f0842325fc08a8039051e0962107c0050362061a105c005030e054c0d040058216082c0d3800503ef01dc4b141e5853209620d3c1f712dd05ee2798a5f034e079200cc2c5003100164b980a102f600144b2417b815607cc4824005800a05ea105c96b041610044b7420b82a625a20fbc40112d5074620189928217042c5578187880a061a0d0c403131902de0fb80b6821725ac200810a829b100c4ba410b955e25ba042c1a904b22a7c042402383520964011808481430744050814d0216082c0e8817b01410216192808482f701040d0832502f508361fe800e83a30744105c98b080226220e8c153130d039e159828f02d102be12e816281370c640e880af01ce026c14641cf87fa073c105849280f70e841d1830a809f013c03d822501fd082e112807a84130c741854203863611ac18440e5897603920fbc29504f10396205829901c902fe280813680970b9405f804a83ab0aec0ea412b855a04ac157403f807e09ca0dbc375036d019e14c827905aa019a0f9c32500820684000817b82f602120c2c227006a061402e41ef865203aa0d8c1a1036102ae163801880ff0c74086403380660cb202cc2290a0101361fb82cf00fd00ae01584c105b613fc0b080ab0266013402c407f94ca13141fb807f06a60b6404440df8856037c21240e581ca10920f6c26304b6050c0cb8134836f0dbc04440e3870a038a09fc13f036d06c619281b0829f0e0c0da4123829e048a020c1a100810486206812083770e840dd41eb800e0902066c4c708ce124c11280cc824f049c07d41e9878a0f1c22d41e78806244a0eec19f06ad02be05782de83b7092411f84d883a713741e084d882570efc1b982cd0111039e0e98379011101f614f831501ce04ac03e409783fe093c04b813483b309ec13b82f5025d01f603e8024837306cc08341a788160a6421283550061012619781b90091015e16982cd025e069c02b827a81c708141d880b500a6091c07141d7874e01ea0eac2b90111074e188830f03a30ccc18c8088839f0ff424b41cd8b12166415341cb859e0ab20e4c31d0061071623c800e838711d400741c1863a09e20d5c2b9025d00f601e81aa837b23cc20088f4833711dc00a41678336059a0ddc3bf05e602220dbc13d097a01aa0c8c359017902ee14c840b066a11c4146803101760c420c7c2c704fd0056100818f002a06420dac31d055e09e413880bf061506c6236849704b202140f3801e802b075c09b8135097200520d7c4b701f204ca0d3c27704f20bcc097419f84ba098c0d54199840a13fa059c3870165020e1d48082827304e413d4027828e0cbc2c585a3004d024e0c580930269025e0c783db0029018623b8ae1012e01820cbc207047e04ca0cac31904f5064e2018980830f100c4c841858a020ec20c1c21b03fa01aa0bfc29d04f105ee0f3835d1539007e00f8a9e809b0bf4026417986ba079c05e40a180ee01d44bc402f81420ec41c38205005d05de1568175813e0aba0b8c2bd01dd05be18b835a82db0a74044416b86e60aba007c31d001d02ee1df839f062e02ec044809f0505059e0ff8137002a05720acc1ff032104660fb811882ab0a6c13b409b861a026c188415388d60c6c007415184b60774040414d9312100c4b3400f801e0c32086c27b04f20acc1f9400f801e043207cc00f01f104be007812e812f003c04b40bf801e02fa05dc00f0175018e00780628263003c0ec410f801e130a07ac00f02a103ce00784be81e3003c10c4057801e015a077c00f07bd00560078014816f003c18340af801e0ba204fc00f0555024e00781d28113003c1fd406b801e09ba033c00f00d6019c278406b852a0ae413b4067821e0ac202fcae108ee080c0d6828509bd0136019806a8087019c0bc8176805b279c20089e8801f003c038802d02d6139c0b6402d82d600b201bc415150900b6007807100de226a008c2c70549003e2768845064a0c9c0078011106d00a614f82588027056c099401189da211407880f30022208c0398075105e20ec0d0831f0111004600984a3107601dc417400f85420f9c07a80ef01e20fe41f78011100a017c41982e1058e00dc426804d001e0e3c056802d0fee0afc3158691008600a439281310e1900b6078883f01ea2a1c2018826801f0fe41f7802d001d00de07780f1006e024c0568822812700dc00782a107ce0fbc04f80af071500de008880500be) (ReplayFast.packedGroup 6 0xd4207818c80cb0ae415d8063825e05fc0444035807a00dc01a8a6308f605d402c806300ca100403a896a80cb01d44b74063800607fc127815d02be14040b3825b038e062a01ac03d1546052c03180350156271a031c9bd0156273201ec153007a0724107403d807a0724024c14f009100f603f89b5006e10044db846b14c500765318036801724e40e489348007007401e80370006002c0d8820e807b000c0e2803d0006103406a812a807b000c20680d5003f01c401f401d800610440ad8a63011a04dc0fc81890242018a001c01f0006025c061803700ca0532001c003003e026400e806d018600dc0ad808d026e00f4061801f006e056c2088207047a090c08884550842070200ec0bb003e026403680c3006e07ac0ad8119002604dc0a181fb02fa048c22b83cb003a025205dc0bb00e6001205dc15100d9026603680c3003e032204bc01f01cd01b60ac801f80da054c00f840313f6023e038894a80db007c0754063813201aa00fc01f02a6100c037807712a9007e059808f018601fc058801f029e023a01dc4050235007e00f803b026a025c06d897a8077007c01d806300ea054c48d4063803e02ea01dc01f018600ec031815300ea022c4fa4063803e01b4202894e807704d400f803b080601d44fd403b80c600ea09ac01f01d5046e2018900803f01cc002818704b20c940bb8a6505760f340f6801f0105019620880648187030c00589a300de24d206ec0771345030e00581d701ba002c0a9816c807b030c0a9803c81bb002c06e410b84c6077206ec06f00ee254206dc46b1549032601b84110609024620281d880d3036c214403f880a100c4ad4037806e071401f403d863a00f452a403f807e00dc0a9810a80970524057403f807e01a401b403f807e26940378936807f00fc01b4049863a01840da813906ea0fdc09a403f829e05ac4998073125500ee18d846b0096018413c803f07fe0dd40448359039d00de01b89bb00e224f201bc159006e00ec0cd89a68077056401b819b00f100de01d89a7032606544868037133a012406b89be806f046c01b890d0596270413e89bf067a024419784fb02e6051409b824f01ba25a406486e8832b00ec4d381f300b1064e49c803b80e200ea0c6ca85029900ee03a803a830b093c280815c807724cc49d892b007611b4181417b88da00ea057c0af0a02050c09b8255040d0526129825d02c60d42069c2ad05620df40ea404581a601140a44173865e06320b5c06d00de258a073c079134e01bc49c4069863a09ec0738278807b01a40ef803c82b301bc03b893882a3070402a829b036e06d20a6c9ab080226a20a5c9c50802272a0a4c2cb039904d6156808302de0752085c9c308022722084c2bd14a1040e0e4806f080a0a6412c895881c7100c4ec40af826604d411f80af032d037e100837681b7064421340c7834603f205fc401129d02d605e80de815b05dc13b40a783c6054204dc40b02f500fe15c803e809f0e9c027409780ea042a011c02306d1018615d8194802303dc008403b82b2025c122824e802300ec07180610022023e03b808e80c300ec0718061002205342028071129d004601d841b0762004410281f100a60614056403b8386066c01d802f0326001201dc02f00ea0012008c02f0076029c03b8011000a100c07189228077026c053802f0022001403b803b017e0b1c23281c3080a036c513403b8076040c16381b3021205242ad80c70b36081413080b48077070c01d40bf805e0044002810108ca02fc50b409b814e00bc008800500ee052c04d840b155e023e037808e8297038c0d34103828a0ec2071c0e306d902fe1c28a69016d029e0538103017d03ae20180ea8207100c53580ea817f00bc0088005020208141d8841b017e05cc0b1824704cd03ae2028a028177101449040b7840a0ec4081841a814f00bc00880610009026e205847501760a6405b831b062e05ec04d82fb05d9029612e819f010100460e180108083010412c8419155d028e20188fc811f10144ac4015814a01aa008c075037211940cd807300ea023c017816b1402080c163814b01d6165c1548011014e0acc00a80a281d7052c1638a3d146610fc075844314b505ae0b5807313e905ae20281b11429023e03a819b02d6023c095c403025505ae03989ec8257101450f40b38806101449340b18806101450c402f80c600ba02cc9bd006b10044dc402f805e05ac0ba802f80b200d4017820b12d100d60588035005e02c6105805900c6068201ac0b1016600d420d40598396016203cc07702550166017820b00b2066c0fb4059805e01dc105819b00f100be05882bb070e0ec420d84f500b200ba0e8c28b121d02fe09b813502e6058c12980be825701c449940e583a20394095420f9362083620089ae841701d4031807300da066c4a4420393fa29ac0a641d9880628a2072c3f100ce0392095c1d50255072e15e83f7055e0dec0ec416b857a05aa0b6c4050806283a0b5c1cb055e05ac13b837b02d905d626282bd02ea0fda0ebc40313dd0746169837b056106e62018922834f100c503404b8096080a0c9c07300da25220a6c40513fd051e20189fa803305840994015851e09da002c00507fa02842068409080e102c0d38015029a028400283fd0812101c20581a7002a00640e884070816075a00cc40903a2))) (q (q (ReplayFast.packedGroup 6 0x4410640158016005401c80df001a119400e8032802b002c01c8017002a007606080e5005d00560058039001a01dc00a401788ca002a00aca0b0802281a006c015001a002c008819b126601c44d3400d801600340088158801b03040058011001a00e400e400d801a002c0088017002a066401b4017830200340058011002a00dc0b084ff02660d440a182630002042c052821d00ba2a7c13a4015801a002c0688007003e03d400a400d801600440028039001a002c00880050202001c23280d1076201f400f8163016e2b541bf80d900c6076c1f8829b02aa0ff405a400d8016003400880c1000900360058011000a001c068800d00720094015829b002e09ec191812f0022001400f806b0a0e11940c8829b051e07f406c849f03a6027c1e183fd006a038421381130052156c53d827f031e00c4162803a802f002c01c829b002d00ae0058011000a03440038039003e01ac0fe8465001a09e413b8321064602f4015403b80ea2492015c0cf057e04ec1c5802a807311a412c8ae906d100960058011000a00340688465000e007c03581fd004a0fac1f183f105360e2c05e8277027600ae26e82fb00a100960058011000a0034050809701a2001c012827704f60c8c0978011000a007c035850708ca06440fe80d9093e074c04f83c307fa00ac07d8427067200d607c845a80570a3c13e81130842114c014855b14f609fc03982c88053041c08281ad028a092a012c00b00220014006801781a2001c00f806b03fa13e409d84db049204da006c0d1000e03bc15d80f1005604f409f837b0306127a005c00b0182005c006801b863a09e45288ad703920004012801b019e0baa006c01700520404006403380da27ba018c9090802241a012c31d00c2053c0418025153d00a6010800a8037070452882f90035009612d8083018a077c043401b94a213e4104400b802e071400b81c906020094014801b006e268c037800a8037005c56b81c1051e0c7418a8153039205b401d8091003600fa014c00f07fa2b5c0e0829b063a09ec02a81c902c200a403d820900c606ec1e0845a805307a419f401b822a006a012c0170392012418e8153000a0724058800500be04340b6400d8392003200bc025002e025c07b803313f601bc4aa4025802e025c07b803300ee023a00fc13d024d005e00f8025064a09640f881b114ca00a401a801f002e00940d88057034e051c066802b0086100c50e8a23124601145104025811a005e00f8035004a0c9412c81f10362299400b802985760a7c032803903da2a7c041401780ae00a412c828f064a29940d88101019a00ac0bf80430096034c160803104fe16142998077080602a447b80171205010e0f8821f064a29940d8825905ae025420382b103da0f0422d845301f2107405c403987c20b640694025806a009402d403180ee075a015c06501590096012801f006a00c4026802b049e06140298118806304040a48175030a00ae03a8186804b007c080802b0002101c14f812501ae05c404482b905ae010c15883c108b6057c012812d038e03e40fa8092804b10ac0bc80248057007c08080670056003200fc039003e0c9401a805900620c5447c403184b20a3c1928115019a00c450b809b14090166192831503ca096414781b1019a01e201cc01f064a0c5402c8035003e00e40f882b304b20a3c19280990062100c0b48a068133096414781b111fe27f44ab81150206282400d80cd144900e61928315007202ac12c828f03e20acc1b280a303620262055c03903e20acc12c828f03ca100c0b48a108073096414781b103ca100c506807111da253408a80cd0072257a051c2c504fe291c151409b8036254a02cc059003e096414783250062033401a81a7062a00d40518035022a100c510801b12a901e604d840300f1026e03b89ea80b3007c12c828f064a0c54531846d019a00d404d8071080623ac4ae8059129502a648e88e900b224a204dc01f14c611b401a809988060c94018807713dd007e00f808d825600d202dc07701d5007e00f8034802f016c08a801680f323ec4fb8a1b00b3045401c4035806600d44dc403380b2013c019809700f201bc0464033812e01dc019409781a2067407f813d026203f406580a700d607e40c58245026d0236200895881170004015405980b200140f980e680b30bdc200805880fb03e40d78137027a07ec035403380e202fa010c125004200cc03e404f864a09641b481f10352108c027849880f310044ff406d880227ca01dc03b0379017e05981d0807b000c4ce40078252031a001c00700050016002803d00be054c486405f807a001403a890502f601dc485403d83a2001601e800500be26b40f2805f00d9015e03381f1064a0a5c0d88056808f011c03a807712c205ec4cb405f800a017c02381b101b9015e001814900ae0af406980ae80bf0794023c04700b301c449f4047880200d6038893a805f0bb4018809b019e0bec0974005807a00140178037008e00d44d34047808e022c4d94047806e01cc4b481f104b20a740468064806b101c06a401d88d20072017c005006e298c2368078800b00f402c8035005e01dc0238037090a052c19481ef00ea02a42c5800506be168c02f814c808f00dc02389a4812b0f84046c2d701a5022605681ab04f100d601a807700db00f402c4035806e) (ReplayFast.packedGroup 4 0x600089cf000201bc4a14005800200c4004802f002a011c03b840102622742000c1c90002054c00e4001800a0004003802a800b00140a9802f080a100400c801b0282267a002c00502a600ba002c005006d001e03f8016800b003c23a800708e211e4000802b058a10044e889e5004e2512000c00100460424000c001000a27740088403007900460008005006500060028000801b04742068034800b004400140018002001403b840313a200040028405036200ba000c001001a00840178077154d002603a801e800b001404580090051008e03081b5063a053c1ba808302de07545284007800e279c20189a0800f001c011802c806300c4017402380460212008c117002600441e7840d023e109c07981e1021d00de20089e0806b0784213403393ba1004010802e806310044ee402f805e274c0378946805f07144ef8071128d00ae01589db08022762015c02101c6266a014c037133100961f880bd0949005e00b81e7000a008601c804e802f005c48940138006004c0ad80f3026d007e4bb840112e900764ea840113ad005e2008914802b101420189e280030004010401185220b0c156400d833a032c09880d10022003404040118346029c07e400d81d20d5a005c00b0386002c0088015000a003400489ad00ee268c02089b10016)) (q (ReplayFast.packedGroup 1 0x2002c3cf02ca06fc002400380060002002c005023e103403480ed004a0ce2002c00d03c203b42524001800a000403b826a80030004002c1b10009) (ReplayFast.packedGroup 0 0xb0002000c04e80030352068c0008117034a01ac0ab80050026)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17954 : (runProg 6 (evenMask 217) (s17954,get4 s17954 0) p17954).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h3 h9 h50 h69 h74 h75 h85 h98 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have good : Claims4 f s17954 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z6092,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u85 Z1510 85),Z7716,(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u50 (R u49 Z2527 49) 50),Z4757⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z6420,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2958,Z5137⟩,⟨⟨Z936,(R Z6875 u118 118),Z936,Z936⟩,Z2083,Z3234,Z5391⟩,⟨⟨Z1254,(R Z7456 u118 118),Z1254,Z1254⟩,Z2338,Z3619,Z5731⟩⟩,⟨⟨⟨(R u67 Z177 67),Z6168,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R u96 Z1556 96),(R Z7825 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u116 Z2673 116),Z4824⟩,⟨⟨Z621,Z6520,Z621,Z621⟩,Z1871,Z3009,Z5189⟩,⟨⟨(R u116 Z1022 116),Z7125,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u98 (R u74 Z2177 74) 98),(R u112 (R u96 Z3310 96) 112),Z5540⟩,⟨⟨(R u74 Z1343 74),Z7500,(R u74 Z1343 74),(R u74 Z1343 74)⟩,(R u112 Z2376 112),Z3704,Z5815⟩⟩,⟨⟨⟨Z300,(R (R Z6276 u75 75) u118 118),Z300,Z300⟩,(R u96 Z1601 96),Z2807,Z4929⟩,⟨⟨(R Z697 u10 10),Z6624,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1977,Z3075,Z5253⟩,⟨⟨(R u85 Z1127 85),(R Z7321 u75 75),(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2241 u75 75),Z3399,Z5603⟩,⟨⟨(R Z1407 u75 75),Z7551,(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u112 Z2430 112),Z3827,Z5855⟩⟩,⟨⟨⟨Z378,Z6324,Z378,Z378⟩,(R u96 Z1651 96),(R Z2865 u52 52),Z5063⟩,⟨⟨Z774,Z6700,Z774,Z774⟩,Z2025,Z3158,Z5289⟩,⟨⟨(R u85 Z1190 85),Z7398,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2305,Z3512,Z5686⟩,⟨⟨(R u96 Z1452 96),(R Z7623 u118 118),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2473 112),Z3866,Z5956⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z6112,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1520 32),Z7778,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u116 (R u113 Z2603 113) 116),Z4772⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z6436,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R u67 Z1809 67),Z2978,Z5145⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z7079,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R Z2130 u97 97),Z3259,Z5453⟩,⟨⟨Z1293,(R Z7463 u118 118),Z1293,Z1293⟩,Z2342,Z3645,Z5741⟩⟩,⟨⟨⟨Z261,(R Z6240 u75 75),Z261,Z261⟩,⟨(R u96 Z1560 96),(R Z7846 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u116 (R Z2677 u114 114) 116),Z4854⟩,⟨⟨Z634,Z6532,Z634,Z634⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3026,Z5217⟩,⟨⟨(R u116 Z1030 116),(R Z7165 u118 118),(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z2203,Z3333,Z5561⟩,⟨⟨(R u74 Z1353 74),(R Z7517 u118 118),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2389 112),Z3756,Z5825⟩⟩,⟨⟨⟨Z320,(R Z6286 u75 75),Z320,Z320⟩,(R u96 Z1607 96),Z2822,Z5001⟩,⟨⟨Z735,Z6640,Z735,Z735⟩,Z1993,Z3101,Z5260⟩,⟨⟨Z1165,(R Z7346 u75 75),Z1165,Z1165⟩,(R u48 Z2259 48),Z3437,Z5648⟩,⟨⟨(R u32 Z1419 32),Z7561,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2434 112),Z3831,Z5860⟩⟩,⟨⟨⟨Z404,Z6340,Z404,Z404⟩,(R u96 Z1655 96),(R u113 Z2924 113),Z5067⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6743 u118 118),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2044 48),Z3166,Z5302⟩,⟨⟨(R u32 Z1215 32),Z7404,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2314,Z3555,Z5695⟩,⟨⟨Z1466,Z7631,Z1466,Z1466⟩,(R u112 Z2477 112),Z3876,Z5980⟩⟩⟩,⟨⟨⟨⟨Z158,Z6136,Z158,Z158⟩,⟨(R u32 Z1532 32),(R Z7790 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u113 Z2614 113),Z4780⟩,⟨⟨Z522,Z6446,Z522,Z522⟩,(R Z1843 u52 52),Z2988,Z5157⟩,⟨⟨(R Z984 u81 81),Z7092,(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R Z2135 u73 73) u97 97),Z3264,Z5501⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z7480 u118 118),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u48 Z2349 48),Z3656,Z5745⟩⟩,⟨⟨⟨Z288,(R Z6252 u75 75),Z288,Z288⟩,(R u32 Z1576 32),Z2748,Z4880⟩,⟨⟨(R Z668 u69 69),(R Z6584 u118 118),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z3037,Z5230⟩,⟨⟨(R u85 Z1070 85),(R (R Z7302 u75 75) u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2217,Z3341,Z5571⟩,⟨⟨Z1374,Z7536,Z1374,Z1374⟩,(R u48 Z2405 48),Z3761,Z5829⟩⟩,⟨⟨⟨(R u67 Z333 67),Z6294,(R u67 Z333 67),(R u67 Z333 67)⟩,(R u32 Z1642 32),Z2833,Z5053⟩,⟨⟨Z739,Z6652,Z739,Z739⟩,Z2010,Z3115,Z5264⟩,⟨⟨(R u85 Z1177 85),(R Z7363 u75 75),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u112 Z2273 112),Z3454,Z5671⟩,⟨⟨(R u32 Z1430 32),(R Z7583 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2457 48),Z3857,Z5867⟩⟩,⟨⟨⟨(R u9 (R u1 Z421 1) 9),Z6368,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,(R u98 Z1749 98),(R u113 Z2933 113),Z5071⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6792,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2050 48),Z3182,Z5306⟩,⟨⟨(R u32 Z1221 32),Z7409,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2327,Z3579,Z5704⟩,⟨⟨(R Z1487 u21 21),Z7701,(R Z1487 u21 21),(R Z1487 u21 21)⟩,(R u112 Z2481 112),Z3880,(R Z6012 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z6156,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨(R u96 Z1546 96),(R Z7809 u118 118),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u116 Z2662 116),Z4820⟩,⟨⟨Z590,Z6504,Z590,Z590⟩,(R u116 (R u98 Z1847 98) 116),(R Z2998 u114 114),Z5183⟩,⟨⟨(R Z1015 u52 52),Z7120,(R Z1015 u52 52),(R Z1015 u52 52)⟩,(R u98 Z2167 98),(R u48 (R u32 Z3284 32) 48),Z5526⟩,⟨⟨(R Z1333 u10 10),Z7492,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2361 48),Z3665,Z5788⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6264 u75 75),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u32 Z1581 32),Z2787,Z4904⟩,⟨⟨Z679,Z6598,Z679,Z679⟩,(R u98 Z1951 98),Z3047,Z5234⟩,⟨⟨Z1095,(R Z7313 u75 75),Z1095,Z1095⟩,(R Z2237 u75 75),Z3393,Z5584⟩,⟨⟨Z1380,(R Z7547 u118 118),Z1380,Z1380⟩,(R u48 Z2410 48),Z3820,Z5836⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6314,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1647 96),(R Z2837 u117 117),Z5059⟩,⟨⟨Z743,(R Z6684 u118 118),Z743,Z743⟩,Z2018,(R Z3153 u117 117),Z5272⟩,⟨⟨(R u85 Z1186 85),(R Z7380 u75 75),(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u112 Z2285 112),Z3501,Z5682⟩,⟨⟨(R u96 Z1444 96),(R Z7607 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2466 48),Z3861,Z5883⟩⟩,⟨⟨⟨(R u74 Z497 74),Z6396,(R u74 Z497 74),(R u74 Z497 74)⟩,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R u113 Z2939 113),Z5103⟩,⟨⟨Z920,Z6856,Z920,Z920⟩,(R u112 Z2067 112),Z3211,Z5357⟩,⟨⟨(R u96 Z1238 96),Z7436,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2334,Z3615,Z5724⟩,⟨⟨(R u85 Z1503 85),Z7708,(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u112 Z2485 112),Z3885,Z6044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z6100,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1511,(R Z7724 u118 118),Z1511,Z1511⟩,(R u50 (R u49 Z2529 49) 50),Z4763⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z6424,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2959,Z5140⟩,⟨⟨Z941,(R Z6987 u118 118),Z941,Z941⟩,(R (R Z2104 u33 33) u57 57),Z3235,Z5407⟩,⟨⟨(R (R Z1276 u17 17) u57 57),Z7458,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,Z2339,Z3620,Z5733⟩⟩,⟨⟨⟨Z187,(R Z6234 u75 75),Z187,Z187⟩,⟨(R u96 Z1557 96),(R Z7826 u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u116 Z2674 116),Z4825⟩,⟨⟨Z622,Z6524,Z622,Z622⟩,(R (R Z1892 u33 33) u53 53),Z3018,Z5197⟩,⟨⟨(R u116 Z1024 116),(R Z7153 u118 118),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u98 (R u74 Z2180 74) 98),Z3320,Z5541⟩,⟨⟨(R u74 Z1347 74),Z7513,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u112 Z2385 112),Z3708,Z5816⟩⟩,⟨⟨⟨Z308,(R Z6280 u75 75),Z308,Z308⟩,(R u96 Z1602 96),(R (R Z2813 u51 51) u53 53),Z4931⟩,⟨⟨(R u74 Z702 74),Z6628,(R u74 Z702 74),(R u74 Z702 74)⟩,Z1984,(R Z3077 u52 52),Z5257⟩,⟨⟨(R Z1147 u118 118),(R Z7325 u75 75),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u48 Z2249 48),Z3433,Z5624⟩,⟨⟨Z1408,(R Z7557 u118 118),Z1408,Z1408⟩,(R u112 Z2431 112),Z3828,Z5856⟩⟩,⟨⟨⟨Z379,(R Z6330 u118 118),Z379,Z379⟩,(R u96 Z1652 96),(R Z2866 u52 52),Z5064⟩,⟨⟨(R Z775 u75 75),Z6704,(R Z775 u75 75),(R Z775 u75 75)⟩,Z2028,Z3163,Z5291⟩,⟨⟨Z1199,Z7400,Z1199,Z1199⟩,Z2311,Z3514,Z5692⟩,⟨⟨(R u96 Z1456 96),(R Z7624 u118 118),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2474 112),Z3868,Z5960⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z6116,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1522 32),Z7779,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u116 (R u113 Z2604 113) 116),Z4773⟩,⟨⟨(R u9 Z513 9),Z6440,(R u9 Z513 9),(R u9 Z513 9)⟩,(R u67 Z1811 67),Z2979,Z5146⟩,⟨⟨Z967,Z7084,Z967,Z967⟩,(R (R Z2131 u73 73) u97 97),Z3260,Z5459⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z7465,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2343,Z3647,Z5742⟩⟩,⟨⟨⟨Z262,(R Z6242 u75 75),Z262,Z262⟩,(R u32 Z1573 32),(R u116 (R Z2678 u114 114) 116),Z4868⟩,⟨⟨Z660,Z6572,Z660,Z660⟩,Z1899,Z3031,Z5224⟩,⟨⟨(R u116 Z1031 116),(R Z7293 u75 75),(R u116 Z1031 116),(R u116 Z1031 116)⟩,Z2204,Z3335,Z5563⟩,⟨⟨Z1355,Z7519,Z1355,Z1355⟩,(R u48 Z2402 48),Z3758,Z5826⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6288 u75 75),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,Z1624,Z2823,Z5007⟩,⟨⟨Z736,Z6644,Z736,Z736⟩,Z1996,Z3105,Z5261⟩,⟨⟨Z1167,(R (R Z7348 u75 75) u118 118),Z1167,Z1167⟩,(R u48 Z2260 48),Z3439,Z5649⟩,⟨⟨(R u32 Z1420 32),Z7564,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2435 112),Z3832,Z5861⟩⟩,⟨⟨⟨Z405,Z6342,Z405,Z405⟩,(R u96 Z1656 96),(R u113 Z2927 113),Z5068⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6774 u75 75) u118 118),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2045 48),Z3175,Z5303⟩,⟨⟨(R u32 Z1216 32),(R Z7406 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2315,Z3564,Z5696⟩,⟨⟨Z1476,Z7697,Z1476,Z1476⟩,(R u112 Z2478 112),Z3877,Z5996⟩⟩⟩,⟨⟨⟨⟨Z159,Z6140,Z159,Z159⟩,⟨(R u32 Z1533 32),(R Z7798 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2615 113),Z4781⟩,⟨⟨(R u9 Z524 9),Z6448,(R u9 Z524 9),(R u9 Z524 9)⟩,(R (R Z1844 u34 34) u52 52),(R Z2993 u114 114),Z5164⟩,⟨⟨Z989,(R Z7102 u118 118),Z989,Z989⟩,(R Z2159 u10 10),(R u48 (R u32 Z3274 32) 48),Z5505⟩,⟨⟨Z1307,(R Z7481 u118 118),Z1307,Z1307⟩,(R u48 Z2351 48),Z3658,Z5746⟩⟩,⟨⟨⟨Z289,(R Z6258 u75 75),Z289,Z289⟩,(R u32 Z1578 32),Z2749,Z4882⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z6588,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1924,Z3042,Z5231⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z7309 u75 75),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,Z2226,Z3351,Z5574⟩,⟨⟨Z1375,Z7539,Z1375,Z1375⟩,(R u48 Z2407 48),Z3762,Z5830⟩⟩,⟨⟨⟨(R u67 Z343 67),Z6298,(R u67 Z343 67),(R u67 Z343 67)⟩,(R u96 Z1643 96),(R Z2834 u117 117),Z5056⟩,⟨⟨Z740,(R Z6676 u118 118),Z740,Z740⟩,Z2014,Z3121,Z5265⟩,⟨⟨(R u85 Z1178 85),(R Z7370 u75 75),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u112 Z2279 112),Z3456,Z5674⟩,⟨⟨(R u32 Z1431 32),Z7585,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2458 48),Z3858,Z5870⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z6374,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R u113 Z2934 113),Z5072⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6801 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2058 112),Z3184,Z5309⟩,⟨⟨(R u96 Z1229 96),Z7410,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2329,Z3589,Z5706⟩,⟨⟨(R Z1488 u21 21),Z7702,(R Z1488 u21 21),(R Z1488 u21 21)⟩,(R u112 Z2482 112),Z3881,Z6020⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z6160,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨(R u96 Z1547 96),(R Z7810 u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u116 Z2664 116),Z4821⟩,⟨⟨(R Z591 u10 10),Z6506,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u116 (R u98 Z1856 98) 116),Z2999,Z5184⟩,⟨⟨Z1016,Z7121,Z1016,Z1016⟩,(R u98 Z2170 98),(R u112 (R u96 Z3300 96) 112),Z5529⟩,⟨⟨(R u74 Z1336 74),Z7493,(R u74 Z1336 74),(R u74 Z1336 74)⟩,(R u48 Z2362 48),Z3668,Z5791⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6266 u75 75),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u32 Z1582 32),Z2795,Z4910⟩,⟨⟨Z680,Z6600,Z680,Z680⟩,(R u98 Z1955 98),Z3048,Z5236⟩,⟨⟨Z1114,(R (R Z7315 u75 75) u118 118),Z1114,Z1114⟩,(R Z2238 u75 75),Z3394,Z5585⟩,⟨⟨Z1383,Z7548,Z1383,Z1383⟩,(R u48 Z2411 48),Z3821,Z5837⟩⟩,⟨⟨⟨Z354,Z6316,Z354,Z354⟩,(R u96 Z1648 96),(R Z2839 u117 117),Z5060⟩,⟨⟨Z749,(R Z6686 u118 118),Z749,Z749⟩,Z2019,(R Z3155 u117 117),Z5277⟩,⟨⟨(R u85 Z1187 85),(R (R Z7389 u75 75) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R u112 Z2286 112),Z3505,Z5683⟩,⟨⟨(R u96 Z1446 96),Z7609,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2467 48),Z3862,(R Z5934 u118 118)⟩⟩,⟨⟨⟨(R u74 Z498 74),Z6406,(R u74 Z498 74),(R u74 Z498 74)⟩,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z2942,Z5110⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6858 u118 118),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u112 Z2070 112),Z3222,Z5362⟩,⟨⟨(R u96 Z1241 96),Z7437,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2335,Z3616,Z5726⟩,⟨⟨(R u85 Z1506 85),(R Z7713 u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2487 112),Z3886,Z6052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z6106 u75 75),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u85 Z1512 85),Z7769,(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u50 (R u49 Z2531 49) 50),Z4770⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6430 u118 118),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,(R u67 Z1798 67),Z2962,Z5143⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z7068,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2110,Z3248,Z5414⟩,⟨⟨Z1281,Z7460,Z1281,Z1281⟩,Z2340,Z3642,Z5738⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z6236 u75 75),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1558 96),Z7828,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u116 (R Z2675 u114 114) 116),Z4843⟩,⟨⟨Z628,Z6526,Z628,Z628⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z3023 u51 51) u57 57),Z5203⟩,⟨⟨(R u116 Z1025 116),Z7154,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u98 (R u74 Z2182 74) 98),Z3328,Z5551⟩,⟨⟨(R u74 Z1350 74),Z7514,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2387 112),Z3710,Z5823⟩⟩,⟨⟨⟨Z309,(R Z6282 u75 75),Z309,Z309⟩,(R u96 Z1603 96),Z2818,Z4932⟩,⟨⟨Z721,(R Z6634 u118 118),Z721,Z721⟩,Z1989,(R Z3078 u52 52),Z5258⟩,⟨⟨Z1148,(R (R Z7327 u75 75) u118 118),Z1148,Z1148⟩,(R u48 Z2254 48),Z3434,Z5630⟩,⟨⟨(R Z1409 u75 75),(R Z7559 u118 118),(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u112 Z2432 112),Z3829,Z5857⟩⟩,⟨⟨⟨Z380,Z6336,Z380,Z380⟩,(R u96 Z1653 96),(R Z2890 u118 118),Z5065⟩,⟨⟨Z777,Z6710,Z777,Z777⟩,(R u48 Z2038 48),Z3164,Z5293⟩,⟨⟨(R u32 Z1209 32),Z7402,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2312,Z3515,Z5693⟩,⟨⟨(R u96 Z1457 96),(R Z7625 u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2475 112),Z3874,(R Z5966 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u75 75),Z6120,(R (R u67 Z139 67) u75 75),(R (R u67 Z139 67) u75 75)⟩,⟨(R u32 Z1523 32),(R Z7787 u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u116 (R u113 Z2605 113) 116),Z4778⟩,⟨⟨Z518,Z6442,Z518,Z518⟩,(R Z1812 u97 97),Z2984,Z5147⟩,⟨⟨(R u67 Z968 67),Z7088,(R u67 Z968 67),(R u67 Z968 67)⟩,(R (R Z2133 u73 73) u97 97),Z3261,Z5473⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R Z7469 u118 118),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,Z2344,Z3649,Z5743⟩⟩,⟨⟨⟨Z263,(R Z6244 u75 75),Z263,Z263⟩,(R u32 Z1574 32),(R u116 (R Z2680 u114 114) 116),Z4875⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z6576,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z3032,Z5225⟩,⟨⟨(R u116 Z1035 116),(R Z7296 u75 75),(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z2205,Z3337,Z5564⟩,⟨⟨Z1360,Z7532,Z1360,Z1360⟩,(R u48 Z2403 48),Z3759,Z5827⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6290 u75 75),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1628 32),Z2830,Z5028⟩,⟨⟨Z737,Z6646,Z737,Z737⟩,Z2004,Z3108,Z5262⟩,⟨⟨(R Z1172 u21 21),(R Z7349 u75 75),(R Z1172 u21 21),(R Z1172 u21 21)⟩,(R u48 Z2261 48),Z3451,Z5658⟩,⟨⟨(R u32 Z1425 32),Z7565,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u112 Z2436 112),Z3854,Z5862⟩⟩,⟨⟨⟨(R u9 (R u1 Z417 1) 9),Z6344,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R u96 Z1657 96),(R u113 Z2928 113),Z5069⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6775 u75 75),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u48 Z2047 48),Z3177,Z5304⟩,⟨⟨(R u32 Z1218 32),Z7407,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2319,Z3566,Z5700⟩,⟨⟨Z1482,Z7698,Z1482,Z1482⟩,(R u112 Z2479 112),Z3878,Z6002⟩⟩⟩,⟨⟨⟨⟨Z161,Z6144,Z161,Z161⟩,⟨(R u32 Z1534 32),Z7800,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u113 Z2616 113),Z4782⟩,⟨⟨Z531,Z6498,Z531,Z531⟩,(R u98 Z1845 98),(R Z2994 u114 114),Z5167⟩,⟨⟨Z992,Z7104,Z992,Z992⟩,(R (R Z2162 u10 10) u34 34),(R u48 (R u32 Z3280 32) 48),Z5508⟩,⟨⟨Z1316,(R Z7482 u118 118),Z1316,Z1316⟩,(R u48 Z2352 48),Z3660,Z5749⟩⟩,⟨⟨⟨Z293,(R Z6260 u75 75),Z293,Z293⟩,(R u32 Z1579 32),Z2750,Z4900⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z6592,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R Z1946 u34 34),Z3044,Z5232⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z7311 u75 75),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,Z2229,Z3385,Z5576⟩,⟨⟨Z1376,(R Z7541 u118 118),Z1376,Z1376⟩,(R u48 Z2408 48),Z3763,Z5831⟩⟩,⟨⟨⟨(R u67 Z344 67),Z6300,(R u67 Z344 67),(R u67 Z344 67)⟩,(R u96 Z1645 96),(R Z2835 u117 117),Z5057⟩,⟨⟨Z741,(R Z6678 u118 118),Z741,Z741⟩,Z2015,Z3150,Z5266⟩,⟨⟨Z1181,(R (R Z7378 u75 75) u118 118),Z1181,Z1181⟩,(R u112 Z2280 112),Z3465,Z5679⟩,⟨⟨(R u32 Z1432 32),(R Z7600 u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2461 48),Z3859,Z5871⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),(R Z6384 u118 118),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u113 Z2936 113),Z5083⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6803,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2061 112),(R Z3208 u118 118),Z5312⟩,⟨⟨(R u96 Z1232 96),(R Z7418 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2332,Z3613,Z5707⟩,⟨⟨(R u85 Z1497 85),Z7705,(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2483 112),Z3883,Z6026⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),Z6164,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨(R u96 Z1548 96),(R Z7823 u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u116 Z2671 116),Z4822⟩,⟨⟨(R Z616 u75 75),Z6508,(R Z616 u75 75),(R Z616 u75 75)⟩,(R u116 (R u98 Z1858 98) 116),Z3005,Z5185⟩,⟨⟨Z1017,(R Z7123 u118 118),Z1017,Z1017⟩,(R u98 (R u74 Z2171 74) 98),(R u112 (R u96 Z3306 96) 112),Z5531⟩,⟨⟨(R u74 Z1341 74),Z7494,(R u74 Z1341 74),(R u74 Z1341 74)⟩,(R u48 Z2364 48),Z3670,Z5801⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6268 u75 75),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1599 96),Z2796,Z4916⟩,⟨⟨(R Z694 u10 10),Z6604,(R Z694 u10 10),(R Z694 u10 10)⟩,(R u98 Z1957 98),Z3050,Z5242⟩,⟨⟨(R u85 Z1122 85),(R Z7316 u75 75),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2239 u75 75),Z3395,Z5586⟩,⟨⟨Z1385,Z7549,Z1385,Z1385⟩,(R u112 Z2428 112),Z3823,Z5849⟩⟩,⟨⟨⟨Z366,Z6320,Z366,Z366⟩,(R u96 Z1649 96),Z2840,Z5061⟩,⟨⟨(R Z771 u75 75),Z6692,(R Z771 u75 75),(R Z771 u75 75)⟩,Z2021,(R Z3156 u117 117),Z5284⟩,⟨⟨(R u85 Z1188 85),(R (R Z7390 u75 75) u118 118),(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u112 Z2287 112),Z3506,Z5684⟩,⟨⟨(R u96 Z1450 96),(R Z7613 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2471 48),Z3863,Z5938⟩⟩,⟨⟨⟨(R u74 Z501 74),Z6408,(R u74 Z501 74),(R u74 Z501 74)⟩,Z1765,Z2946,Z5132⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6864 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u112 Z2071 112),Z3228,Z5368⟩,⟨⟨(R u96 Z1242 96),(R Z7439 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2336,Z3617,Z5727⟩,⟨⟨(R u85 Z1507 85),Z7714,(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u113 Z2512 113),Z4745,Z6068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z6108 u75 75),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1515,(R Z7777 u118 118),Z1515,Z1515⟩,(R u116 (R u113 Z2602 113) 116),Z4771⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6432 u118 118),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,(R u67 Z1800 67),Z2965,Z5144⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7077 u118 118),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2121,Z3253,Z5417⟩,⟨⟨Z1284,Z7461,Z1284,Z1284⟩,Z2341,Z3644,Z5740⟩⟩,⟨⟨⟨Z247,(R Z6238 u75 75),Z247,Z247⟩,⟨(R u96 Z1559 96),Z7830,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u116 (R Z2676 u114 114) 116),Z4848⟩,⟨⟨(R u9 Z631 9),Z6528,(R u9 Z631 9),(R u9 Z631 9)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z3025 u51 51) u57 57),Z5211⟩,⟨⟨(R u116 Z1028 116),(R Z7164 u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2189,Z3331,Z5560⟩,⟨⟨(R u74 Z1352 74),Z7515,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R u112 Z2388 112),Z3733,Z5824⟩⟩,⟨⟨⟨Z310,(R Z6284 u75 75),Z310,Z310⟩,(R u96 Z1606 96),Z2821,Z4996⟩,⟨⟨Z724,(R Z6636 u118 118),Z724,Z724⟩,Z1990,(R u116 Z3080 116),Z5259⟩,⟨⟨Z1154,(R Z7329 u75 75),Z1154,Z1154⟩,(R u48 Z2255 48),Z3436,Z5641⟩,⟨⟨(R Z1411 u75 75),(R Z7560 u118 118),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2433 112),Z3830,Z5859⟩⟩,⟨⟨⟨Z403,Z6338,Z403,Z403⟩,(R u96 Z1654 96),(R u113 Z2921 113),Z5066⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6712,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2039 48),Z3165,Z5298⟩,⟨⟨(R u32 Z1210 32),Z7403,(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2313,Z3536,Z5694⟩,⟨⟨(R u96 Z1458 96),(R Z7626 u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2476 112),Z3875,Z5970⟩⟩⟩,⟨⟨⟨⟨Z141,Z6128,Z141,Z141⟩,⟨(R u32 Z1531 32),(R Z7788 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2612 113),Z4779⟩,⟨⟨Z519,Z6444,Z519,Z519⟩,Z1818,Z2985,Z5152⟩,⟨⟨(R u67 Z979 67),(R Z7090 u118 118),(R u67 Z979 67),(R u67 Z979 67)⟩,(R (R Z2134 u73 73) u97 97),Z3262,Z5480⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z7479 u118 118),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,Z2345,Z3651,Z5744⟩⟩,⟨⟨⟨Z287,(R Z6250 u75 75),Z287,Z287⟩,(R u32 Z1575 32),(R u50 Z2745 50),Z4878⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6582 u118 118),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z3035,Z5227⟩,⟨⟨Z1036,(R Z7300 u75 75),Z1036,Z1036⟩,Z2209,Z3339,Z5565⟩,⟨⟨Z1369,(R Z7534 u118 118),Z1369,Z1369⟩,(R u48 Z2404 48),Z3760,Z5828⟩⟩,⟨⟨⟨(R u67 Z332 67),(R Z6292 u75 75),(R u67 Z332 67),(R u67 Z332 67)⟩,(R u32 Z1636 32),Z2832,Z5042⟩,⟨⟨Z738,Z6648,Z738,Z738⟩,Z2007,Z3109,Z5263⟩,⟨⟨(R u85 Z1175 85),(R Z7350 u75 75),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u112 Z2269 112),Z3452,Z5661⟩,⟨⟨(R u32 Z1426 32),Z7581,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2437 112),Z3855,Z5865⟩⟩,⟨⟨⟨(R u9 (R u1 Z420 1) 9),Z6348,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,(R u96 Z1658 96),(R u113 Z2930 113),Z5070⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6788 u118 118),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2048 48),Z3181,Z5305⟩,⟨⟨(R u32 Z1219 32),Z7408,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2326,Z3572,Z5702⟩,⟨⟨Z1485,(R Z7700 u118 118),Z1485,Z1485⟩,(R u112 Z2480 112),Z3879,Z6004⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z6152 u118 118),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1535 32),Z7801,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 Z2660 116),Z4783⟩,⟨⟨(R Z588 u10 10),Z6500,(R Z588 u10 10),(R Z588 u10 10)⟩,(R u98 Z1846 98),(R Z2996 u114 114),Z5178⟩,⟨⟨(R Z1014 u52 52),Z7119,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u98 Z2164 98),(R u48 (R u32 Z3283 32) 48),Z5524⟩,⟨⟨(R Z1330 u10 10),Z7490,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u48 Z2360 48),Z3663,Z5785⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6262 u75 75),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u32 Z1580 32),Z2754,Z4903⟩,⟨⟨Z671,Z6596,Z671,Z671⟩,(R Z1950 u34 34),Z3046,Z5233⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R Z7312 u75 75),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2236,Z3388,Z5581⟩,⟨⟨Z1378,Z7543,Z1378,Z1378⟩,(R u48 Z2409 48),Z3764,Z5834⟩⟩,⟨⟨⟨(R u67 Z345 67),Z6306,(R u67 Z345 67),(R u67 Z345 67)⟩,(R u96 Z1646 96),(R Z2836 u117 117),Z5058⟩,⟨⟨Z742,(R Z6680 u118 118),Z742,Z742⟩,Z2017,(R Z3152 u117 117),Z5267⟩,⟨⟨(R u85 Z1185 85),(R Z7379 u75 75),(R u85 Z1185 85),(R u85 Z1185 85)⟩,(R u112 Z2281 112),Z3500,Z5681⟩,⟨⟨(R u96 Z1440 96),Z7602,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2462 48),Z3860,Z5872⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z6388,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R u113 Z2937 113),Z5097⟩,⟨⟨Z883,(R Z6834 u118 118),Z883,Z883⟩,(R u112 Z2064 112),(R Z3210 u118 118),Z5332⟩,⟨⟨(R u96 Z1235 96),Z7420,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2333,Z3614,Z5712⟩,⟨⟨(R u85 Z1500 85),(R Z7707 u118 118),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2484 112),Z3884,(R Z6038 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z6166,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨(R u96 Z1549 96),(R Z7824 u118 118),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u116 Z2672 116),Z4823⟩,⟨⟨Z618,(R Z6516 u118 118),Z618,Z618⟩,(R u116 (R u98 Z1860 98) 116),Z3006,Z5186⟩,⟨⟨(R u116 Z1019 116),Z7124,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u74 Z2172 74),(R u112 (R u96 Z3309 96) 112),Z5537⟩,⟨⟨Z1342,(R Z7496 u118 118),Z1342,Z1342⟩,(R u112 Z2375 112),Z3672,Z5813⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6274 u75 75) u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1600 96),Z2797,Z4926⟩,⟨⟨Z695,Z6616,Z695,Z695⟩,(R Z1974 u118 118),(R Z3074 u52 52),Z5252⟩,⟨⟨(R u85 Z1126 85),(R Z7317 u75 75),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2240 u75 75),Z3397,Z5597⟩,⟨⟨Z1404,Z7550,Z1404,Z1404⟩,(R u112 Z2429 112),Z3826,Z5854⟩⟩,⟨⟨⟨Z377,Z6322,Z377,Z377⟩,(R u96 Z1650 96),(R Z2861 u52 52),Z5062⟩,⟨⟨(R Z773 u75 75),Z6696,(R Z773 u75 75),(R Z773 u75 75)⟩,Z2024,(R Z3157 u117 117),Z5287⟩,⟨⟨(R u85 Z1189 85),(R Z7393 u75 75),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2295,Z3510,Z5685⟩,⟨⟨(R u96 Z1451 96),Z7615,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2472 112),Z3864,Z5951⟩⟩,⟨⟨⟨(R u74 Z504 74),Z6416,(R u74 Z504 74),(R u74 Z504 74)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R u50 Z2957 50),Z5133⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6865,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u112 Z2073 112),Z3233,Z5389⟩,⟨⟨(R u96 Z1245 96),Z7443,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2337,Z3618,Z5730⟩,⟨⟨(R u85 Z1509 85),Z7715,(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z4751,(R Z6084 u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17954 ok17954)
