import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s37290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034753) (lf 6567707499954620760076) (lf 57349)) (node (lf 8117414157133615939724) (lf 119859854393388) (lf 972878680488017976) (lf 8117414157133615939724)) (node (lf 1548349) (lf 963865983540641832) (lf 1548349) (lf 1548349)) (node (lf 876645) (lf 1004418175557320724) (lf 876645) (lf 876645))) (node (node (lf 9740061028098951421956) (lf 3260715) (lf 9003074034455920082956) (lf 9740061028098951421956)) (node (lf 56628540153895) (lf 1135026965952036954) (lf 9003002008747719229510) (lf 56628540153895)) (node (lf 1777801) (lf 1008926169741606956) (lf 1777801) (lf 1777801)) (node (lf 16040960235) (lf 1099000915765919782) (lf 16040960235) (lf 16040960235))) (node (node (lf 720655664502898824) (lf 3408225) (lf 7969939277134040809492) (lf 720655664502898824)) (node (lf 91277957943849737030778894) (lf 8043744265628499492880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 981902380672499858) (lf 1080987063388209216) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599349) (lf 1062957271447494724) (lf 8389599349) (lf 8389599349))) (node (node (lf 101715094462601) (lf 1135014318145765392) (lf 8707836070477622345764) (lf 101715094462601)) (node (lf 16443220133) (lf 9298275989428408090648) (lf 16443220133) (lf 16443220133)) (node (lf 1117015867454570648) (lf 1062972116733624328) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16846250171) (lf 6789032397843495747592) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7231862344203410636812) (lf 1204363)) (node (lf 1564833) (lf 1116999921649516590) (lf 9002902924058358759484) (lf 1564833)) (node (lf 139100906021021) (lf 131948912050216) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925315) (lf 765702102982148132) (lf 1925315) (lf 1925315))) (node (node (lf 10403029131) (lf 3359035) (lf 6936741465019331723284) (lf 10403029131)) (node (lf 2751782949) (lf 8855121781696298680336) (lf 8707836095766389784658) (lf 2751782949)) (node (lf 129207314768011) (lf 963865983540789294) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429788191944845590572) (lf 1004423675128807474) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12013723795) (lf 3309933) (lf 6789167521225479897124) (lf 12013723795)) (node (lf 4362461201) (lf 819738698689347608) (lf 4362461201) (lf 4362461201)) (node (lf 6241853461) (lf 9150593980134220103758) (lf 6241853461) (lf 6241853461)) (node (lf 8121147447) (lf 1099000917913403462) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161576584) (lf 1116999920173121560) (lf 1062940778772955174) (lf 7969822190145161576584)) (node (lf 101717107957927) (lf 1008892084880769052) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1004403881369075724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 8117233999950018412552) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10000343173) (lf 3293453) (lf 6936777489418304241676) (lf 10000343173)) (node (lf 6509830173) (lf 1008913531397734458) (lf 891820483728162884) (lf 6509830173)) (node (lf 581699) (lf 1135043453861691432) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 945860936114782244) (lf 15906676901) (lf 15906676901))) (node (node (lf 9731940491) (lf 3260741) (lf 7748461254658811691028) (lf 9731940491)) (node (lf 102816082649227) (lf 963849490866176016) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062970471896088716) (lf 1080963973643763766) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194343) (lf 1099000916973879352) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268876933) (lf 3219847) (lf 7748461263454904713252) (lf 10268876933)) (node (lf 11289668611578869858322) (lf 1116976278525018136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038939215151126) (lf 115461539487826) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 122610311200848) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 8707746001783609655338) (lf 14698111115)) (node (lf 31339772715033) (lf 9297996768450533867548) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353243) (lf 1004423672578670604) (lf 16980353243) (lf 16980353243)) (node (lf 9335178535360133824700) (lf 8707610875103090622472) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 882782498147827724) (lf 10134560903)) (node (lf 352291) (lf 981897981551394894) (lf 8707809066472044118084) (lf 352291)) (node (lf 12027736550504384708614) (lf 1080966172666970156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 860285396503117862) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 3244369) (lf 7969876226739257507860) (lf 13892722831)) (node (lf 59927477723179) (lf 783705504295010320) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 8265105217603160948794) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 1099000917242314812) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 107212047712272) (lf 7969876235535350530084) (lf 14429642887)) (node (lf 12416606373) (lf 1116976278525181976) (lf 12416606373) (lf 12416606373)) (node (lf 66526963769431) (lf 882780300131205128) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018073) (lf 990910671653404760) (lf 17249018073) (lf 17249018073))) (node (node (lf 121506572230805) (lf 131954482479144) (lf 1098976173398556722) (lf 121506572230805)) (node (lf 33539064487979) (lf 9298167905236374257692) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 846758098034458644) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 7453331357280361742344) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 90119) (lf 17249050873) (lf 7305577262904345001996) (lf 90119)) (node (lf 270359) (lf 136350381572140) (lf 9002956965054864048184) (lf 270359)) (node (lf 33539064438813) (lf 1116988373152940072) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 990896931314827284) (lf 942187) (lf 942187))) (node (node (lf 84122371432581) (lf 3162419) (lf 7231862348601457147924) (lf 84122371432581)) (node (lf 88858040197222780681601030) (lf 1135030262339436640) (lf 8117513259410799607882) (lf 88858040197222780681601030)) (node (lf 50033081278475) (lf 1117015860944044076) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 909820589593149482) (lf 16040943819) (lf 16040943819))) (node (node (lf 87970662154376) (lf 3514795) (lf 8117540251321749930004) (lf 87970662154376)) (node (lf 855780147877691534) (lf 9298140877041540218896) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241853523) (lf 1135039055815114816) (lf 6241853523) (lf 6241853523)) (node (lf 139104933028083) (lf 1099000917779185732) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119307817394325) (lf 107212584615960) (lf 6936741474914936373286) (lf 119307817394325)) (node (lf 1098981675520901284) (lf 85766202261532) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 50033349713947) (lf 860268902083624972) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 8707493781512778776584) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 7748371178268217606156) (lf 7158066364012550996100)) (node (lf 1564827) (lf 927848737836482614) (lf 990895278289190972) (lf 1564827)) (node (lf 532543) (lf 1008919572671741992) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 1004403882979688484) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3178813) (lf 8707628896098669903892) (lf 13624270987)) (node (lf 2751782921) (lf 6862891436130552741904) (lf 9003002018643323879512) (lf 2751782921)) (node (lf 13624713357) (lf 1116988373153087534) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 1004410481391730744) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161436819) (lf 3482023) (lf 7453250307880231714852) (lf 14161436819)) (node (lf 3020234769) (lf 1008889885857480728) (lf 3020234769) (lf 3020234769)) (node (lf 7852499013) (lf 9298140915524447191126) (lf 7852499013) (lf 7852499013)) (node (lf 16712130791) (lf 1004421477716131914) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946378251) (lf 107212853051420) (lf 6936804527508742930474) (lf 1946378251)) (node (lf 135802102669479) (lf 6862972507520915324956) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 882782499154460684) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 6272631650169745866760) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 7969822179145682452492) (lf 13221601413)) (node (lf 4362346513) (lf 113262784528448) (lf 9002902928456405270596) (lf 4362346513)) (node (lf 1663171) (lf 1008901980485435436) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 972867685841567780) (lf 1892455) (lf 1892455))) (node (node (lf 10537279629) (lf 3211591) (lf 7231970434992514236436) (lf 10537279629)) (node (lf 1053944579064422562) (lf 1134986279256391696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 61028331806795) (lf 8265069186607118663734) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943791) (lf 909832140706365500) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691192343) (lf 3441021) (lf 9002839860469435924516) (lf 3691192343)) (node (lf 12550856883) (lf 7895990173451506008088) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 860264503768612872) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 1004421478253002834) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537319477269) (lf 13086588968) (lf 9003074050948594499626) (lf 33537319477269)) (node (lf 66524816023593) (lf 1008892084880932892) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101304989) (lf 1099000914021089292) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 8707628889501600137224) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 9002893890470824935436) (lf 13355835527)) (node (lf 1400995) (lf 1117005970372755534) (lf 9002983993249698086980) (lf 1400995)) (node (lf 15503909063) (lf 117653516058668) (lf 15503909063) (lf 15503909063)) (node (lf 1974503) (lf 1004410480183771174) (lf 1974503) (lf 1974503))) (node (node (lf 13892706439) (lf 3424597) (lf 891794095449096212) (lf 13892706439)) (node (lf 7315234853) (lf 9297996761853464100880) (lf 7315234853) (lf 7315234853)) (node (lf 62128917192721) (lf 963883575726948416) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 1004413780731969604) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 878301992559493136) (lf 8707755005684329529380) (lf 31337759285257)) (node (lf 12685041813) (lf 8265069170114444247064) (lf 12685041813) (lf 12685041813)) (node (lf 6510288921) (lf 909801897895477256) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 1098997069152944216) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 95662008287276) (lf 9003074055346641010738) (lf 88521223348365)) (node (lf 94905178124558541550600218) (lf 102258474057768) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095537232) (lf 882786897200971796) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023647) (lf 7969876220142187741192) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1106053) (lf 17249018081) (lf 7969660049559096819724) (lf 1106053)) (node (lf 221199) (lf 878301994572759086) (lf 7305793462074738245692) (lf 221199)) (node (lf 68723839311917) (lf 1116992771199516712) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 1062954525352886292) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3309875) (lf 8117306064141126238228) (lf 684626317392527492)) (node (lf 100617059360903) (lf 1135043458626453624) (lf 972892974139195472) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 1135043453861691436) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 990896932791222314) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422740499) (lf 3342691) (lf 9003074038853966594068) (lf 3422740499)) (node (lf 8781505959233624260750) (lf 702645107438092312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241804357) (lf 8855401038958056620110) (lf 6241804357) (lf 6241804357)) (node (lf 16980582645) (lf 972886377539240006) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349897) (lf 107212584779800) (lf 828753596270444582) (lf 101715631349897)) (node (lf 1098981675520786580) (lf 1116978477548240924) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 121510733439179) (lf 738667311078342668) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 6567707497755597504520) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483101701) (lf 3260681) (lf 9002749775282748817420) (lf 2483101701)) (node (lf 1826967) (lf 1080971125167358006) (lf 8117513251714218213436) (lf 1826967)) (node (lf 1564859) (lf 1080981565829988392) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 882795693293994020) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3408193) (lf 7453286327881157722132) (lf 7453250302387237781643)) (node (lf 31338833158153) (lf 8264843985735028801552) (lf 31338833158153) (lf 31338833158153)) (node (lf 15906611397) (lf 9150548926545760272430) (lf 15906611397) (lf 15906611397)) (node (lf 16980484325) (lf 122607895183416) (lf 16980484325) (lf 16980484325))) (node (node (lf 1946329107) (lf 3342709) (lf 9002776810074652622884) (lf 1946329107)) (node (lf 7583670289) (lf 783709901133545496) (lf 7583670289) (lf 7583670289)) (node (lf 12544308438262711205956) (lf 9150666042126304673878) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16577880247) (lf 1062972121162809418) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 89620667170844) (lf 7231970447087142141994) (lf 6107389979)) (node (lf 9076653869361651925158) (lf 6863008536317934354460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 1004411577950584844) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 7969732104954111623176) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7231862348606289805445) (lf 3424537) (lf 7305757406889440149516) (lf 7231862348606289805445)) (node (lf 10805813393) (lf 123156241842240) (lf 8117477227315245695044) (lf 10805813393)) (node (lf 1876165) (lf 837769590141796396) (lf 1876165) (lf 1876165)) (node (lf 6912794663) (lf 1004423674189283364) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3162443) (lf 7969840197942238478356) (lf 3154255887)) (node (lf 3020251173) (lf 79169132527632) (lf 3020251173) (lf 3020251173)) (node (lf 100949364644900102929432590) (lf 8265123229802647207990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 945859282216828988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5838921751) (lf 3383707) (lf 846766895268331556) (lf 5838921751)) (node (lf 16308986035) (lf 9150404799263056248856) (lf 16308986035) (lf 16308986035)) (node (lf 8191327264458147414166) (lf 1004384089891045384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130777) (lf 1062964973599031378) (lf 16712130777) (lf 16712130777))) (node (node (lf 51131384569869) (lf 107214866432040) (lf 882803388868755506) (lf 51131384569869)) (node (lf 11511308769138242404392) (lf 7896134290838605381660) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826911) (lf 860278798225293332) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 828737103596027912) (lf 909407) (lf 909407)))) (node (node (node (lf 7305658333200028598407) (lf 3326245) (lf 990868890010124300) (lf 7305658333200028598407)) (node (lf 10773348923201055662114) (lf 1008923977362178134) (lf 9002920943954426413126) (lf 10773348923201055662114)) (node (lf 1630405) (lf 136347495432236) (lf 1630405) (lf 1630405)) (node (lf 2040037) (lf 945860936248999974) (lf 2040037) (lf 2040037))) (node (node (lf 18143082815497) (lf 3490135) (lf 909808493958610964) (lf 18143082815497)) (node (lf 33538124849165) (lf 1008885487811166224) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756624) (lf 1135020364117164096) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16577880275) (lf 1004418178778546244) (lf 16577880275) (lf 16577880275))) (node (node (lf 84626873552489231146975240) (lf 927848735286345744) (lf 972867685371740196) (lf 84626873552489231146975240)) (node (lf 16443138197) (lf 8855401009271242670104) (lf 16443138197) (lf 16443138197)) (node (lf 136904298930391) (lf 945830694914506760) (lf 136904298930391) (lf 136904298930391)) (node (lf 8255135803) (lf 1062972122370768988) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719763613) (lf 102265520603180) (lf 8707709980683172020280) (lf 121508719763613)) (node (lf 102816351084699) (lf 119852807585832) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471083827036192) (lf 1004411578487455764) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9445859000902036996286) (lf 1062924286098538504) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 6125057699778824273932) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 8117450201319434911804) (lf 86441664369572614215221262)) (node (lf 11658900734477227884572) (lf 113254932676648) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1990887) (lf 1098959680724262932) (lf 1990887) (lf 1990887))) (node (node (lf 2885902347) (lf 3506487) (lf 747678907372978196) (lf 2885902347)) (node (lf 1035927981531652258) (lf 684626312492679184) (lf 1098997064119550032) (lf 1035927981531652258)) (node (lf 15772377291) (lf 9297978763947629002798) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930605) (lf 882810542271004722) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10134659219) (lf 3178861) (lf 747687703466000420) (lf 10134659219)) (node (lf 7583686701) (lf 8264843990133075312664) (lf 7583686701) (lf 7583686701)) (node (lf 5570600981) (lf 8855419053356566134862) (lf 5570600981) (lf 5570600981)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543))) (node (node (lf 6789122479188201341064) (lf 981891931351760920) (lf 7969840207837843128358) (lf 6789122479188201341064)) (node (lf 30239992635415) (lf 837755296490553372) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 860280996711710732) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 7453151213295266594824) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 7231889365801174908940) (lf 2483200005)) (node (lf 1318945) (lf 107214866481210) (lf 9002983988851651575868) (lf 1318945)) (node (lf 4362543137) (lf 1080987063388209192) (lf 4362543137) (lf 4362543137)) (node (lf 2007269) (lf 909832139095752740) (lf 2007269) (lf 2007269))) (node (node (lf 9887652997286160605194) (lf 3547567) (lf 8707664924895688933396) (lf 9887652997286160605194)) (node (lf 90067113590792198824411146) (lf 783705503087001616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129757137682628) (lf 9298167915131978907694) (lf 129757137682628) (lf 129757137682628)) (node (lf 7584210991) (lf 1004421476508172344) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268876947) (lf 3449251) (lf 7231952429390097743908) (lf 10268876947)) (node (lf 7583834129) (lf 927825091356885016) (lf 7583834129) (lf 7583834129)) (node (lf 48934106587207) (lf 9150666047623862812768) (lf 48934106587207) (lf 48934106587207)) (node (lf 9150697582724241866934) (lf 1099000918181838922) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 7969840210036866383914) (lf 14698127515)) (node (lf 1515577) (lf 8043618171436002656284) (lf 1515577) (lf 1515577)) (node (lf 8389369885) (lf 1004418175020449804) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345131228) (lf 6936723444023752441864) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 7969840193544191967244) (lf 2617368583)) (node (lf 15100813457) (lf 136352529055808) (lf 1062957271447371844) (lf 15100813457)) (node (lf 47834057990151) (lf 1116992771199516716) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892551) (lf 1098983323445657636) (lf 1892551) (lf 1892551))) (node (node (lf 5301985295) (lf 3457359) (lf 7305793440084505690132) (lf 5301985295)) (node (lf 33538124898341) (lf 1008885487811002384) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998051014) (lf 1116994970222854202) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194349) (lf 990896933999181884) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429659287) (lf 3539327) (lf 8707709969688055742500) (lf 14429659287)) (node (lf 133602945163411) (lf 963853888912883736) (lf 133602945163411) (lf 133602945163411)) (node (lf 1777753) (lf 860278797419986952) (lf 1777753) (lf 1777753)) (node (lf 141303956283577) (lf 1098993770618060882) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 85837127663780156267462668) (lf 117660831105064) (lf 9002902918560800620594) (lf 85837127663780156267462668)) (node (lf 16711622839) (lf 8265105201110486532124) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 801722103908155412) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 8707691939896383438856) (lf 2105583) (lf 2105583)))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 9002956940865608237068) (lf 22541666230281)) (node (lf 125355399856260) (lf 1008926174237950042) (lf 7969939304621831503942) (lf 125355399856260)) (node (lf 1630345) (lf 1008923970718318636) (lf 1630345) (lf 1630345)) (node (lf 7315742795) (lf 990896932522786854) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435957257) (lf 3440987) (lf 972858889278717972) (lf 5435957257)) (node (lf 1433647) (lf 7896134284241535614992) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 1117010363385823296) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 990899682979577924) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210760) (lf 1008913528579162128) (lf 8117513238520078680100) (lf 84628054252200188107210760)) (node (lf 12416491669) (lf 9150566928849641881624) (lf 12416491669) (lf 12416491669)) (node (lf 16711950553) (lf 1004421473286946824) (lf 16711950553) (lf 16711950553)) (node (lf 16980598971) (lf 1099008059235991647) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 13086752812) (lf 9002893914660080746552) (lf 121508719730829)) (node (lf 9224227824150620029098) (lf 138546786959400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005191840) (lf 81370236452884) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067553) (lf 8707836055084459556872) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 90117) (lf 8657969249) (lf 6789068428839538032652) (lf 90117)) (node (lf 8117414155484147122316) (lf 123156241842220) (lf 1062950674377605176) (lf 8117414155484147122316)) (node (lf 35738222026797) (lf 981880382318559272) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 972882532805312532) (lf 942181) (lf 942181))) (node (node (lf 84122371432583) (lf 3359023) (lf 6272631656766815633428) (lf 84122371432583)) (node (lf 56628540203047) (lf 1080987068958376032) (lf 945866977925791818) (lf 56628540203047)) (node (lf 118760544960648) (lf 1080983764853276716) (lf 118760544960648) (lf 118760544960648)) (node (lf 16846266603) (lf 860290894329774122) (lf 16846266603) (lf 16846266603))) (node (node (lf 79724123619464) (lf 3440993) (lf 8117513229723985657876) (lf 79724123619464)) (node (lf 96218744414351) (lf 8265105194513416765456) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 1117015860944044096) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131109) (lf 1062972120760156228) (lf 8121131109) (lf 8121131109))) (node (node (lf 119307280507017) (lf 878287699444989976) (lf 9002983975657512042532) (lf 119307280507017)) (node (lf 16443220117) (lf 85764860084252) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 1098983321566609416) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 6936606350433440595976) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597579) (lf 3293443) (lf 7305649320498383061004) (lf 1597579)) (node (lf 1826977) (lf 1135014320159031342) (lf 8707773033276978577468) (lf 1826977)) (node (lf 16980091037) (lf 136347495432232) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 860285396368900132) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3440955) (lf 7231889370199221420052) (lf 11476770955)) (node (lf 31338833174565) (lf 9297843639466133225488) (lf 9002984000946279481426) (lf 31338833174565)) (node (lf 8634058124478159274122) (lf 981880382318706734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 1098983324385181746) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 14161207443) (lf 3342701) (lf 6936741473815424745508) (lf 14161207443)) (node (lf 7583834159) (lf 83567179005976) (lf 7583834159) (lf 7583834159)) (node (lf 7852466245) (lf 9298167932724164952142) (lf 7852466245) (lf 7852466245)) (node (lf 7986798647) (lf 1004418179181199434) (lf 7986798647) (lf 7986798647))) (node (node (lf 7969822190145161560200) (lf 1135014318682636312) (lf 1098969576328790054) (lf 7969822190145161560200)) (node (lf 101717107957911) (lf 1080949679992438812) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 8707529810309797806088) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 9002812825677532119052) (lf 11074084997)) (node (lf 2214797329) (lf 1080971125435793466) (lf 7748524331441874059332) (lf 2214797329)) (node (lf 614467) (lf 819750793317302316) (lf 614467) (lf 614467)) (node (lf 16443547845) (lf 945846088077295652) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246859) (lf 3293509) (lf 7969822183543728963604) (lf 10537246859)) (node (lf 129205167055019) (lf 1008885487810969616) (lf 129205167055019) (lf 129205167055019)) (node (lf 129757137633420) (lf 1116992771199598646) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194319) (lf 882810542942093372) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312389) (lf 3375485) (lf 7969822192339821985828) (lf 10537312389)) (node (lf 11289920815357227327522) (lf 1134990677302935576) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 103367511432038939215052822) (lf 118760074371160) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259515480) (lf 134155384815696) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698373275) (lf 2953117731) (lf 1062942977796210730) (lf 14698373275)) (node (lf 66524279136297) (lf 927827290380304412) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832853149) (lf 1062954524816015372) (lf 14832853149) (lf 14832853149)) (node (lf 9445872510601273245884) (lf 9002758780282980319240) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 7748515293456293724172) (lf 11208302727)) (node (lf 417827) (lf 1008919577168183374) (lf 9002956971651933814852) (lf 417827)) (node (lf 14430101703) (lf 1116994970222805036) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 860288695038050342) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3293521) (lf 8117450179329202356244) (lf 11745222795)) (node (lf 59926403964941) (lf 8855220860888101011472) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 8265123232001670463546) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 891820484734795844) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429905047) (lf 89619861700624) (lf 8117450188125295378468) (lf 14429905047)) (node (lf 12416606357) (lf 1134990677303099416) (lf 12416606357) (lf 12416606357)) (node (lf 53332287348761) (lf 1004410478170505224) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018041) (lf 1004423677678944344) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386186381) (lf 136352529055784) (lf 8707836078174203740210) (lf 103914386186381)) (node (lf 32439015923739) (lf 9298275991627431346204) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 860290892853379092) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 846751502105542664) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 155655) (lf 17249050865) (lf 7453151215494289850380) (lf 155655)) (node (lf 516129) (lf 136352529055788) (lf 8117540271112959230008) (lf 516129)) (node (lf 68723570860077) (lf 1135002771930857512) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 990873288258060308) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731907717) (lf 3195187) (lf 738671708118220820) (lf 9731907717)) (node (lf 88859811120685952419553314) (lf 1135030264486920288) (lf 9002956974950468698186) (lf 88859811120685952419553314)) (node (lf 12175328519692063694914) (lf 1135030259721961516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 945860936517435434) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3539297) (lf 8707836061681529323540) (lf 1204243)) (node (lf 1071961176664260774) (lf 8855446040869469945872) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5973368901) (lf 1135043453861691456) (lf 5973368901) (lf 5973368901)) (node (lf 16712114419) (lf 909835982755938374) (lf 16712114419) (lf 16712114419))) (node (node (lf 101715094446217) (lf 878301993096364056) (lf 9002812839971183280166) (lf 101715094446217)) (node (lf 1098981675520901268) (lf 963856087935942684) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104575551798932480008470554) (lf 666609717040283660) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732084797) (lf 6051198663690790535176) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1089541) (lf 3178761) (lf 7969732107153134878732) (lf 1089541)) (node (lf 1826971) (lf 963877534855512118) (lf 1062952873400860732) (lf 1826971)) (node (lf 516155) (lf 1080977167783411752) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 860290893927120932) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476885643) (lf 3277117) (lf 9002776801278559600660) (lf 11476885643)) (node (lf 31338833174537) (lf 702640711002193936) (lf 9003074076237361938520) (lf 31338833174537)) (node (lf 15906611403) (lf 1135002771931004974) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091621) (lf 1004411580903374904) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7748434236364146507923) (lf 3228021) (lf 765702101975515172) (lf 7748434236364146507923)) (node (lf 7583670313) (lf 1080947480969150488) (lf 7583670313) (lf 7583670313)) (node (lf 6241689621) (lf 8855446079352376918102) (lf 6241689621) (lf 6241689621)) (node (lf 16712130775) (lf 990902975072010314) (lf 16712130775) (lf 16712130775))) (node (node (lf 3959660571) (lf 878297595318222876) (lf 7231952432688632627242) (lf 3959660571)) (node (lf 100617327796375) (lf 783712101364776988) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 1004410478438940684) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 6789140484234552836104) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 8707691942095406694412) (lf 11074183301)) (node (lf 6509830161) (lf 117660831105088) (lf 909834882237677636) (lf 6509830161)) (node (lf 1728707) (lf 1080959575597105196) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 1004421475165995044) (lf 7449927719) (lf 7449927719))) (node (node (lf 10537246853) (lf 3227975) (lf 7453331363877431509012) (lf 10537246853)) (node (lf 1053937981793255562) (lf 783705503087034384) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028331806791) (lf 8043744286519220420662) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911055) (lf 1004413780195098684) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838675991) (lf 3506557) (lf 7231970443788607258660) (lf 5838675991)) (node (lf 12282388627) (lf 8264925054926368129048) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 630578720997998600) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259286072) (lf 990907379560972370) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 33537050976269) (lf 95668450738216) (lf 7969822200036403380274) (lf 33537050976269)) (node (lf 66524816023577) (lf 1080949679992602652) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103322218653) (lf 860277698713649172) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 9002812823478508863496) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 7748542315054057996300) (lf 11208417415)) (node (lf 1466531) (lf 1135020368882270286) (lf 9003002007648207601732) (lf 1466531)) (node (lf 14430036103) (lf 119852807749676) (lf 14430036103) (lf 14430036103)) (node (lf 2040039) (lf 891817740720455718) (lf 2040039) (lf 2040039))) (node (node (lf 13892968591) (lf 3359063) (lf 7748524305053594992660) (lf 13892968591)) (node (lf 4094009357) (lf 927820693310537744) (lf 4094009357) (lf 4094009357)) (node (lf 1513271053890756686) (lf 981897974504865856) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16846332147) (lf 122608700489796) (lf 16846332147) (lf 16846332147))) (node (node (lf 48929945329673) (lf 878304191582781456) (lf 7969903257133114802212) (lf 48929945329673)) (node (lf 16443220147) (lf 9150512885654113337368) (lf 16443220147) (lf 16443220147)) (node (lf 8120901657) (lf 1004413776705437704) (lf 8120901657) (lf 8120901657)) (node (lf 8389615707) (lf 1098997064119607384) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682645) (lf 107214061027372) (lf 7231970454783723536440) (lf 121506840682645)) (node (lf 103916399648939) (lf 4295327784) (lf 103916399648939) (lf 103916399648939)) (node (lf 106389051217826615441096736) (lf 1004410478975811604) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2023615) (lf 9002893888271801679880) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138821) (lf 17248952545) (lf 8117234002149041668108) (lf 1138821)) (node (lf 778267) (lf 95668450885678) (lf 882808886426894396) (lf 778267)) (node (lf 68723839311901) (lf 102258876825640) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 1062930883168428052) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3326259) (lf 8707601874500905631764) (lf 1138699)) (node (lf 127005875364007) (lf 5756068777307456864272) (lf 990907372917112912) (lf 127005875364007)) (node (lf 14698537163) (lf 6863008546213539004462) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 1004423674591936554) (lf 1941613) (lf 1941613))) (node (node (lf 3422773267) (lf 3424615) (lf 6272640672762163413028) (lf 3422773267)) (node (lf 3154485289) (lf 702645107706527768) (lf 3154485289) (lf 3154485289)) (node (lf 7852499027) (lf 9150548944137946316878) (lf 7852499027) (lf 7852499027)) (node (lf 16712114405) (lf 1004421477447696454) (lf 16712114405) (lf 16712114405))) (node (node (lf 119307817394313) (lf 927848735823216664) (lf 7969822193439333613606) (lf 119307817394313)) (node (lf 1499191) (lf 1134992876326158364) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1004392886252634124) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 6936642379230459625480) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630585349) (lf 3293449) (lf 6936723446222775697420) (lf 4630585349)) (node (lf 1564815) (lf 1116999922186387510) (lf 8707809062073997606972) (lf 1564815)) (node (lf 1564855) (lf 1117010363385823272) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1004410480049553444) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3440961) (lf 801722102901522452) (lf 1155085)) (node (lf 3825541129) (lf 9150287701274697891856) (lf 3825541129) (lf 3825541129)) (node (lf 14832672909) (lf 8265123225404600696878) (lf 14832672909) (lf 14832672909)) (node (lf 1135039063399416036) (lf 945860937456959544) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1946361877) (lf 3252619) (lf 6936777502612443775012) (lf 1946361877)) (node (lf 4362412049) (lf 819738698689380376) (lf 4362412049) (lf 4362412049)) (node (lf 12544200349672228290580) (lf 8855446081551400173658) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16577781975) (lf 1098989367538040895) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 107212853215260) (lf 7305757423382114566186) (lf 10537361555)) (node (lf 9076653869361651925142) (lf 819740898383806492) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389402717) (lf 909804096918732812) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527037) (lf 8707601867903835865096) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3490073) (lf 7453331359479384997900) (lf 1105927)) (node (lf 15100813469) (lf 123158389325888) (lf 9002920942854914785348) (lf 15100813469)) (node (lf 1613957) (lf 100059853537324) (lf 1613957) (lf 1613957)) (node (lf 13208400242012120989734) (lf 1062954526426628132) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5301739535) (lf 3195211) (lf 8117414150532183326740) (lf 5301739535)) (node (lf 4094009387) (lf 927820693310373904) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717255) (lf 927843783054721082) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 1004418178241675324) (lf 1974385) (lf 1974385))) (node (node (lf 10268893331) (lf 3408255) (lf 7748479277853414228004) (lf 10268893331)) (node (lf 16308920467) (lf 837753097870065688) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 860277697908342792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130745) (lf 1062964968028889170) (lf 16712130745) (lf 16712130745))) (node (node (lf 85837127537679366701088780) (lf 10939269160) (lf 7748515314347014651954) (lf 85837127537679366701088780)) (node (lf 11511308765289750265880) (lf 8043708243428550230044) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 794719) (lf 747678908379611156) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 7748461248061741924360) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122313) (lf 3162407) (lf 1062926485121794060) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 1080981571400237142) (lf 945864778902536262) (lf 88255274378863047984037892)) (node (lf 13356277897) (lf 138546787123244) (lf 13356277897) (lf 13356277897)) (node (lf 2040049) (lf 972882534013272102) (lf 2040049) (lf 2040049))) (node (node (lf 1140957193) (lf 3539287) (lf 7748542319452104507412) (lf 1140957193)) (node (lf 59927477723173) (lf 1080943082922835984) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 981902372551442496) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 972885284470063172) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054144109948558278664) (lf 963877532305375248) (lf 1062939679261327396) (lf 84628054144109948558278664)) (node (lf 12685090981) (lf 9150548914451132366872) (lf 12685090981) (lf 12685090981)) (node (lf 123709622509721) (lf 1004418174752014344) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980599027) (lf 1098999268176199772) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386137229) (lf 107214866432044) (lf 882806687403638840) (lf 103914386137229)) (node (lf 138001260109995) (lf 123151745122344) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890961569) (lf 909832138022010900) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105473) (lf 1098953083654373384) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 6272631652368769122316) (lf 1138823)) (node (lf 1319067) (lf 981891932828155950) (lf 8707746011679214305340) (lf 1319067)) (node (lf 11658900736126696652828) (lf 117653516058664) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1892547) (lf 1099000914557960212) (lf 1892547) (lf 1892547))) (node (node (lf 5033517067) (lf 3522871) (lf 7969741118750436147220) (lf 5033517067)) (node (lf 1035923583015338118) (lf 7600743184681767469072) (lf 1098999263142838352) (lf 1035923583015338118)) (node (lf 14698504331) (lf 837765192497971246) (lf 14698504331) (lf 14698504331)) (node (lf 110016824881924623630630956) (lf 1004410480989077554) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403094675) (lf 3195245) (lf 7969741127546529169444) (lf 10403094675)) (node (lf 4362461225) (lf 9297861658262689251352) (lf 4362461225) (lf 4362461225)) (node (lf 7852417045) (lf 9150566958536455831630) (lf 7852417045) (lf 7852417045)) (node (lf 8121147507) (lf 1062972120894373958) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969714099905612644488) (lf 1008895936929988632) (lf 8707709970787567370278) (lf 7969714099905612644488)) (node (lf 93694038668630720082395158) (lf 85766202294300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675210) (lf 860285394758287372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 666607517010395144) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 7969759128750899150860) (lf 4630683653)) (node (lf 2214830105) (lf 927848738104918074) (lf 8707854098070271393852) (lf 2214830105)) (node (lf 96718788228421268288241696) (lf 1117015860944044072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876165) (lf 909817291058266148) (lf 1876165) (lf 1876165))) (node (node (lf 9887652997285959254020) (lf 3178821) (lf 9002812830075578630164) (lf 9887652997285959254020)) (node (lf 90068884532267570048622626) (lf 819734300642836496) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120959836651660) (lf 837769590544482358) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449927727) (lf 990896933730746424) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537312403) (lf 3506553) (lf 7305739405685070168100) (lf 10537312403)) (node (lf 11216124825265393434640) (lf 963853888912719896) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 65426915254343) (lf 105014367084580) (lf 65426915254343) (lf 65426915254343)) (node (lf 2039929) (lf 122609640030288) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 1008913529384468508) (lf 8707709972986590625834) (lf 12550627475)) (node (lf 35737953558569) (lf 8264979100320919928860) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305051) (lf 972882532268441612) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345131196) (lf 7231871349203642138632) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 8117414146134136815628) (lf 2617434119)) (node (lf 1008894837687255184) (lf 138549404860480) (lf 1098986069003206724) (lf 1008894837687255184)) (node (lf 12027736550504854511682) (lf 1135007169977434156) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892519) (lf 1098968476817285156) (lf 1892519) (lf 1892519))) (node (node (lf 9731956875) (lf 3490127) (lf 7453367392674450538516) (lf 9731956875)) (node (lf 24741897609229) (lf 1080943082922672144) (lf 24741897609229) (lf 24741897609229)) (node (lf 999912930287337614) (lf 1135009369000771642) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17248952557) (lf 1004423675799896124) (lf 17248952557) (lf 17248952557))) (node (node (lf 12282159251) (lf 136352529055779) (lf 9002857874867945439268) (lf 12282159251)) (node (lf 133603213598867) (lf 981868287690801176) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288983) (lf 860288693024784392) (lf 6510288983) (lf 6510288983)) (node (lf 16712114393) (lf 1098993765584724050) (lf 16712114393) (lf 16712114393))) (node (node (lf 85837127663781805736230924) (lf 119859854393384) (lf 9002920932959310135346) (lf 85837127663781805736230924)) (node (lf 16711622809) (lf 8265123215508996046876) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 860288693830090772) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 9002839845076273135624) (lf 2105567) (lf 2105567)))) (node (node (node (lf 9739988966106397196292) (lf 3162411) (lf 8117540246923703418892) (lf 9739988966106397196292)) (node (lf 1368103) (lf 1008926176385433690) (lf 8117513257211776352326) (lf 1368103)) (node (lf 1777861) (lf 1080981565829988396) (lf 1777861) (lf 1777861)) (node (lf 7315742763) (lf 1004423674323501094) (lf 7315742763) (lf 7315742763))) (node (node (lf 79724190736521) (lf 3490139) (lf 990873288056635412) (lf 79724190736521)) (node (lf 3154468903) (lf 8043708236831480463376) (lf 3154468903) (lf 3154468903)) (node (lf 133605092909203) (lf 1008926169741606976) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 990899676537126980) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252200188107194376) (lf 1080953530431176720) (lf 8707809048879858073636) (lf 84628054252200188107194376)) (node (lf 16443187365) (lf 8855446045267516456984) (lf 16443187365) (lf 16443187365)) (node (lf 15101272217) (lf 990866691188293640) (lf 15101272217) (lf 15101272217)) (node (lf 16846315739) (lf 1099008066416705644) (lf 16846315739) (lf 16846315739))) (node (node (lf 6936696433977169445004) (lf 113262784528428) (lf 7969885253729721565240) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 837765192095219752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564941984) (lf 122605479264276) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 9002983960264349253640) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 155653) (lf 8657969217) (lf 6936642381429482881036) (lf 155653)) (node (lf 8117414157133615890572) (lf 123158389325868) (lf 1098979471933440056) (lf 8117414157133615890572)) (node (lf 35738222026781) (lf 1008901980485435432) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 972858889748545556) (lf 876647) (lf 876647))) (node (node (lf 9731907719) (lf 3244337) (lf 6789140490831622602772) (lf 9731907719)) (node (lf 56628003266567) (lf 1117015863829921888) (lf 1098989367538090058) (lf 56628003266567)) (node (lf 1663051) (lf 1135026961187029036) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 882810541734133802) (lf 15906726091) (lf 15906726091))) (node (node (lf 87970662170764) (lf 3473761) (lf 8707809040083765051412) (lf 87970662170764)) (node (lf 131403384971431) (lf 8855401004873196158992) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 1135030259721961536) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389566565) (lf 1098986074036666436) (lf 8389566565) (lf 8389566565))) (node (node (lf 119309428007063) (lf 107212584583192) (lf 8707854084876131860516) (lf 119309428007063)) (node (lf 16443023509) (lf 783712100156768284) (lf 16443023509) (lf 16443023509)) (node (lf 51133398278219) (lf 1098953083654496264) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 630578719991365640) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7453223273088327909388) (lf 1335443)) (node (lf 1269911) (lf 878304194132918326) (lf 9002920938456868274236) (lf 1269911)) (node (lf 138551150198940) (lf 138546787123240) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 1004400584444756004) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3506491) (lf 765693305882492948) (lf 13624254603)) (node (lf 22542605918217) (lf 702640709391581200) (lf 9003002015344788996178) (lf 22542605918217)) (node (lf 14832722117) (lf 1008901980485582894) (lf 14832722117) (lf 14832722117)) (node (lf 139104396091627) (lf 882810542673657912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12013756563) (lf 3285391) (lf 7231889378995314442276) (lf 12013756563)) (node (lf 7583686673) (lf 963853888912687128) (lf 7583686673) (lf 7583686673)) (node (lf 5973254165) (lf 8265123247394833252438) (lf 5973254165) (lf 5973254165)) (node (lf 7986667575) (lf 972888583004946506) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 107212853018652) (lf 9002956955159259398182) (lf 1269787)) (node (lf 135802102669491) (lf 1116978477548273692) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 846753702135431180) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 9002677715489687502856) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10000375941) (lf 3424531) (lf 6936804511016068513804) (lf 10000375941)) (node (lf 4362346521) (lf 1116999922454822970) (lf 7969885260326791331908) (lf 4362346521)) (node (lf 1614019) (lf 837765192095219756) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 1004418176631062564) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720901) (lf 3342661) (lf 8707691946493453205524) (lf 86321394720901)) (node (lf 129204361715851) (lf 1080943082922639376) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 7896134305132256542774) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 882808887433527356) (lf 16175194287) (lf 16175194287))) (node (node (lf 702645114753925252) (lf 3391869) (lf 8117396144929766834212) (lf 702645114753925252)) (node (lf 11289920813158002606098) (lf 6715398552731947221016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441748167) (lf 120959097626716) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515448) (lf 972892981051457618) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8043618171440365453450) (lf 10939105320) (lf 8707836073776157229098) (lf 8043618171440365453450)) (node (lf 66524279136281) (lf 963856087936139292) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 1098983321835044876) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 6936741458422261956616) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 7969876222341210996748) (lf 13355786375)) (node (lf 1351843) (lf 1008919579315667022) (lf 8117540277710028996676) (lf 1351843)) (node (lf 15503843527) (lf 1135009369000722476) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 860290894061338662) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3342673) (lf 8707745989688981749780) (lf 13892706443)) (node (lf 4094009381) (lf 819734301314039824) (lf 4094009381) (lf 4094009381)) (node (lf 53331750412305) (lf 9298167921729048674362) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 1004411581708681284) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253401) (lf 107212047745040) (lf 8707745998485074772004) (lf 1253401)) (node (lf 16443187379) (lf 7896134288639582126104) (lf 16443187379) (lf 16443187379)) (node (lf 66526426882073) (lf 891787499385962504) (lf 66526426882073) (lf 66526426882073)) (node (lf 16711884985) (lf 1062968272133914712) (lf 16711884985) (lf 16711884985))) (node (node (lf 121506572230797) (lf 138551552344104) (lf 9002983983354093436978) (lf 121506572230797)) (node (lf 67623924949035) (lf 95660598984744) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555800657) (lf 846758100181942292) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056383) (lf 8707709954294892953608) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155659) (lf 17249050849) (lf 666609716033650700) (lf 155659)) (node (lf 778273) (lf 138549404860460) (lf 8707836081472738623544) (lf 778273)) (node (lf 68723570860061) (lf 100059853537320) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1004423673115541524) (lf 1892581) (lf 1892581))) (node (node (lf 10268778629) (lf 3227955) (lf 7748371182666264117268) (lf 10268778629)) (node (lf 88859811084653856798556166) (lf 1117024662070427760) (lf 9002983996548232970314) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 1117024657037197356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 1004418177033715754) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3162467) (lf 9002983966861419020308) (lf 3422724115)) (node (lf 1071961176664260750) (lf 9298167898639304491024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852466259) (lf 8043744299713359953998) (lf 7852466259) (lf 7852466259)) (node (lf 16980549875) (lf 945864779774967878) (lf 16980549875) (lf 16980549875))) (node (node (lf 119307280490633) (lf 878304192119652376) (lf 6936804525309719674918) (lf 119307280490633)) (node (lf 1098979476094877844) (lf 981870486713860124) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 104576584825608357357961242) (lf 1004384090159480844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558125) (lf 6124985639985762959368) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 872488965) (lf 3211529) (lf 8117306059743079727116) (lf 872488965)) (node (lf 1237135) (lf 981891933365026870) (lf 1098981670956695612) (lf 1237135)) (node (lf 516151) (lf 981902372551442472) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 846766896274964516) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624369291) (lf 3350935) (lf 6936777493816350752788) (lf 13624369291)) (node (lf 3825541157) (lf 7895909104260166680592) (lf 3825541157) (lf 3825541157)) (node (lf 14832722061) (lf 8265069182209072152622) (lf 14832722061) (lf 14832722061)) (node (lf 16175177957) (lf 909828286174543928) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 3277173) (lf 7969759141945038684196) (lf 1220629)) (node (lf 4362444817) (lf 1116976278524985368) (lf 4362444817) (lf 4362444817)) (node (lf 7852498965) (lf 9150593984532266614870) (lf 7852498965) (lf 7852498965)) (node (lf 16712130743) (lf 1004423676739420234) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 7969822195638356869162) (lf 6107144219)) (node (lf 135801968418983) (lf 8043564128240474112028) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 891817738975625228) (lf 8389369947) (lf 8389369947)) (node (lf 141304224653501) (lf 6936714436824497684488) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13221666949) (lf 3375385) (lf 9002839847275296391180) (lf 13221666949)) (node (lf 6510092321) (lf 119857706909760) (lf 7748542345840383574084) (lf 6510092321)) (node (lf 1613893) (lf 1116988373152940076) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 990896932388569124) (lf 7986798663) (lf 7986798663))) (node (node (lf 702640716170477700) (lf 3293511) (lf 846758099175309332) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 819734300642869264) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 8265105215404137693238) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911023) (lf 122608163618876) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838659603) (lf 3539325) (lf 7305757420083579682852) (lf 5838659603)) (node (lf 16308953267) (lf 9150368770466037219352) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 1004379691844468744) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710125068344) (lf 990907373118521426) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 51129237020685) (lf 107214061027368) (lf 9002839868166017318962) (lf 51129237020685)) (node (lf 66524279021593) (lf 1116978477548437532) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980353181) (lf 738671709124853780) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 6936804508817045258248) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 945832893065330700) (lf 13355901063)) (node (lf 1351717) (lf 981902379597906006) (lf 9003074065242245660740) (lf 1351717)) (node (lf 8486466157489704943750) (lf 123151745286188) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081637) (lf 909832139229970470) (lf 16712081637) (lf 16712081637))) (node (node (lf 1187857) (lf 3408215) (lf 8707754996888236507156) (lf 1187857)) (node (lf 7315365933) (lf 963849490866372624) (lf 7315365933) (lf 7315365933)) (node (lf 1513262256791076880) (lf 1008919572671742016) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443662547) (lf 945863686705791044) (lf 16443662547) (lf 16443662547))) (node (node (lf 48932092846101) (lf 89619861864464) (lf 8707773020082839044132) (lf 48932092846101)) (node (lf 12013838485) (lf 8043744270026546003992) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769369) (lf 122604673957896) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615675) (lf 1099000919121363032) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914654638221) (lf 100066497314860) (lf 846777890384609336) (lf 103914654638221)) (node (lf 103916399583387) (lf 113254932512808) (lf 103916399583387) (lf 103916399583387)) (node (lf 106390194929471084095537184) (lf 891817739512496148) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 945830694042075144) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204357) (lf 1157563659344281824) (lf 8707529812508821061644) (lf 1204357)) (node (lf 778263) (lf 107214061174830) (lf 7748515319844572790844) (lf 778263)) (node (lf 68723570745373) (lf 1080966172666970152) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876131) (lf 1062972117538930708) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3359031) (lf 9002749779680795328532) (lf 2885787659)) (node (lf 127005338427527) (lf 684626310882066448) (lf 1098993765584617552) (lf 127005338427527)) (node (lf 15772278987) (lf 819750793988456494) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 1098983323848310826) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570453523) (lf 3506535) (lf 6789149506826970382372) (lf 5570453523)) (node (lf 4362461229) (lf 6862891440528599253016) (lf 4362461229) (lf 4362461229)) (node (lf 6241804309) (lf 9298122896727891165262) (lf 6241804309) (lf 6241804309)) (node (lf 16980549861) (lf 990900776048754758) (lf 16980549861) (lf 16980549861))) (node (node (lf 119309428072601) (lf 963859940656201752) (lf 8707691956389057855526) (lf 119309428072601)) (node (lf 31339772796967) (lf 783712100156801052) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 860278797688422412) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 7231790284410349322248) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 8707610877302113878028) (lf 2483134469)) (node (lf 1826959) (lf 1135014320695902262) (lf 9002956967253887303740) (lf 1826959)) (node (lf 1564847) (lf 1008926169741606952) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 891802892548751396) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887580933094851559428) (lf 3506497) (lf 7969795161945964691476) (lf 9887580933094851559428)) (node (lf 1400875) (lf 9297861653864642740240) (lf 1400875) (lf 1400875)) (node (lf 15906414733) (lf 9298140893534214635566) (lf 15906414733) (lf 15906414733)) (node (lf 1957999) (lf 1004418177973239864) (lf 1957999) (lf 1957999))) (node (node (lf 10182728842672787832836) (lf 3375481) (lf 9002812838871671652388) (lf 10182728842672787832836)) (node (lf 7583834153) (lf 837753097467297816) (lf 7583834153) (lf 7583834153)) (node (lf 12544308438262711205908) (lf 9150593986731289870426) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16577781943) (lf 1098989372571549770) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 7453331375972059414570) (lf 10537361547)) (node (lf 9076653869361651826838) (lf 9150404801462079504412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 945860934504169484) (lf 6510321693) (lf 6510321693)) (node (lf 139104664395965) (lf 9002749773083725561864) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 846753701128798220) (lf 2617319431)) (node (lf 10805780625) (lf 131952334995520) (lf 945863679390908484) (lf 10805780625)) (node (lf 1630279) (lf 1008906378532012076) (lf 1630279) (lf 1630279)) (node (lf 1958119) (lf 1062939679261450276) (lf 1958119) (lf 1958119))) (node (node (lf 5301723147) (lf 3244363) (lf 8707709960891962720276) (lf 5301723147)) (node (lf 3020251149) (lf 963849490866208784) (lf 3020251149) (lf 3020251149)) (node (lf 113813078204559) (lf 1008908577555349562) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194641) (lf 972882535489667132) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268893319) (lf 3441023) (lf 7969840206738331500580) (lf 10268893319)) (node (lf 102816619585683) (lf 7896044216647034552344) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061472918) (lf 738665112055087112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249018101) (lf 1062972121699680338) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280084) (lf 13086752808) (lf 7969876243231931924530) (lf 85837127663781805736280084)) (node (lf 11511308769138242289688) (lf 8265069172313467502620) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 778331) (lf 860280997248581652) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 7969822176946659196936) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13745036271623) (lf 3211559) (lf 1098955282677628940) (lf 13745036271623)) (node (lf 10773348921001831055364) (lf 1117010368419266646) (lf 972886377069412422) (lf 10773348921001831055364)) (node (lf 1777863) (lf 963883575726948396) (lf 1777863) (lf 1777863)) (node (lf 136355549855972) (lf 972868785353195558) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 44531361882121) (lf 3359067) (lf 9002920916466635718676) (lf 44531361882121)) (node (lf 59926403915789) (lf 1116971880478670864) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 1008923970718318656) (lf 6107619411) (lf 6107619411)) (node (lf 16846315731) (lf 972885278027612228) (lf 16846315731) (lf 16846315731))) (node (node (lf 84628054252200188107210772) (lf 981891930814890000) (lf 1098968476817162276) (lf 84628054252200188107210772)) (node (lf 12685090965) (lf 9298122867041077215256) (lf 12685090965) (lf 12685090965)) (node (lf 16711885015) (lf 972882532000006152) (lf 16711885015) (lf 16711885015)) (node (lf 16980599019) (lf 1098999263142862940) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 10939269164) (lf 7748515317645549535288) (lf 121506572181645)) (node (lf 138001260044443) (lf 131948911886376) (lf 138001260044443) (lf 138001260044443)) (node (lf 1153045214564942040) (lf 909808494965243924) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067577) (lf 9002956938666584981512) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 6789140486433576091660) (lf 1204359)) (node (lf 1319063) (lf 1008913530592428078) (lf 9002893916859104002108) (lf 1319063)) (node (lf 12685107357) (lf 119852807749672) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 860278799299035172) (lf 1892515) (lf 1892515))) (node (node (lf 80396297311661228071944203) (lf 3277113) (lf 8707610881700160389140) (lf 80396297311661228071944203)) (node (lf 1035927981061849222) (lf 7895891089861657165840) (lf 1099008059235991632) (lf 1035927981061849222)) (node (lf 15772246155) (lf 9297996778346138517550) (lf 15772246155) (lf 15772246155)) (node (lf 13429734148749317144620) (lf 972882534818578482) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 3244397) (lf 8707610890496253411364) (lf 12013707411)) (node (lf 3154452497) (lf 83565836828696) (lf 3154452497) (lf 3154452497)) (node (lf 6241853509) (lf 9298140911126400680014) (lf 6241853509) (lf 6241853509)) (node (lf 8121147495) (lf 1098987168514752575) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161576596) (lf 1008913529116033048) (lf 7969876236634862157862) (lf 7969822190145161576596)) (node (lf 93696104730989123407855638) (lf 963856087935975452) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 860288693293219852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 7748299118475156291592) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 8707628891700623392780) (lf 4630814725)) (node (lf 2214830097) (lf 963877535123947578) (lf 9003002003250161090620) (lf 2214830097)) (node (lf 1597507) (lf 1117024657037197352) (lf 1597507) (lf 1597507)) (node (lf 1876133) (lf 1004413778584485924) (lf 1876133) (lf 1876133))) (node (node (lf 9887652997286160605188) (lf 3195205) (lf 6936804515414115024916) (lf 9887652997286160605188)) (node (lf 90068884478223274941366282) (lf 79169132494864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129755929673868) (lf 9150422830154240180278) (lf 129755929673868) (lf 129755929673868)) (node (lf 7449731119) (lf 1062972119954849848) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321931657349) (lf 3539321) (lf 7453313358275015016484) (lf 86321931657349)) (node (lf 11216124835161132335120) (lf 1008889885857513496) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 103367511432038939215151174) (lf 105014501302310) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440393785) (lf 118760074313808) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111123) (lf 1080971123422527516) (lf 9002857878166480322602) (lf 14698111123)) (node (lf 35737953558553) (lf 8855274910680699322396) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 972854491702034444) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345000124) (lf 747672310303211528) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 8707709956493916209164) (lf 4765048839)) (node (lf 303139) (lf 138551552344128) (lf 7969939303522319876164) (lf 303139)) (node (lf 12027664488512300269574) (lf 102258876825644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 1099000915631702052) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3178833) (lf 882786896194338836) (lf 9731956871)) (node (lf 59926403964965) (lf 1116971880478507024) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071978770998050958) (lf 8265069188806141919290) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 140753663541484) (lf 1062954528037240892) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14429642899) (lf 878285499884830736) (lf 882795692287361060) (lf 14429642899)) (node (lf 8929061901273685835922) (lf 1008889885857677336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901719) (lf 1004403881100640264) (lf 8120901719) (lf 8120901719)) (node (lf 16712114361) (lf 1099000918718709842) (lf 16712114361) (lf 16712114361))) (node (node (lf 86322065875085) (lf 123158389325864) (lf 945853783786258482) (lf 86322065875085)) (node (lf 136351858475160) (lf 8855419025868775440412) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827035) (lf 828743701672427540) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 7231970428395444469768) (lf 2105535) (lf 2105535)))) (node (node (node (lf 9740061023700435124228) (lf 3195179) (lf 8707836057283482812428) (lf 9740061023700435124228)) (node (lf 30239724216359) (lf 1080983770423492698) (lf 9002956972751445442630) (lf 30239724216359)) (node (lf 14564237449) (lf 1117010363385823276) (lf 14564237449) (lf 14564237449)) (node (lf 8255266891) (lf 1062954526560845862) (lf 8255266891) (lf 8255266891))) (node (node (lf 88520417976457) (lf 3318163) (lf 1062930883168305172) (lf 88520417976457)) (node (lf 25841409253391) (lf 8265069165716397735952) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 1080983764853276736) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 1004423676336767044) (lf 2007157) (lf 2007157))) (node (node (lf 84122774184073) (lf 1080971122617221136) (lf 9002956954059747770404) (lf 84122774184073)) (node (lf 16443187349) (lf 9150593950447406153752) (lf 16443187349) (lf 16443187349)) (node (lf 136904298930329) (lf 1004423672310235144) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846315707) (lf 5460866824533992112136) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117288054694580748428) (lf 117658683621420) (lf 9002920936257845018680) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 95661806960680) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564909216) (lf 945860935041040404) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 6051198665889813790732) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 286725) (lf 8657838145) (lf 7231790286609372577804) (lf 286725)) (node (lf 270363) (lf 131954482479148) (lf 7969939296925250109496) (lf 270363)) (node (lf 68723839311931) (lf 1080959575597105192) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 1004421474092253204) (lf 942183) (lf 942183))) (node (node (lf 10268778631) (lf 3326257) (lf 6936714443421567451156) (lf 10268778631)) (node (lf 56628540137479) (lf 1117015865977405536) (lf 7969939306820854759498) (lf 56628540137479)) (node (lf 58829979639883) (lf 1080987063388209196) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726059) (lf 1004410480452206634) (lf 15906726059) (lf 15906726059))) (node (node (lf 87970662170760) (lf 3490145) (lf 9002956945263654748180) (lf 87970662170760)) (node (lf 131403384938639) (lf 8265123208911926280208) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206034056095482002) (lf 1117024657037197376) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 1098986069003329604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520954912905) (lf 89620398571544) (lf 9003074047650059616292) (lf 88520954912905)) (node (lf 846777896962130068) (lf 837755296490520604) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 67626072694859) (lf 1099000913752653832) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 7969624018563054534664) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3326211) (lf 738667310071709708) (lf 1597587)) (node (lf 1269903) (lf 107214598045750) (lf 972880879511273532) (lf 1269903)) (node (lf 1564735) (lf 981897974504865832) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 860288694903832612) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3522875) (lf 7969759133148945661972) (lf 11476787339)) (node (lf 3825541159) (lf 702640709660016656) (lf 9003074072938827055186) (lf 3825541159)) (node (lf 15906463941) (lf 1080959575597252654) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 882806688410271800) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 3457393) (lf 7305676355290286866468) (lf 14161240211)) (node (lf 4362444841) (lf 981868287690604568) (lf 4362444841) (lf 4362444841)) (node (lf 7852466197) (lf 9150566962934502342742) (lf 7852466197) (lf 7852466197)) (node (lf 16712130803) (lf 972888576562495562) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 89620667007004) (lf 9002812842170206535722) (lf 1946378259)) (node (lf 101717107859607) (lf 1134992876326191132) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321755) (lf 882810539720867852) (lf 6510321755) (lf 6510321755)) (node (lf 139105067049149) (lf 6125057697579801018376) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11074117765) (lf 3490067) (lf 828739302619283468) (lf 11074117765)) (node (lf 6509830169) (lf 1135014320964337722) (lf 8117459212916736180292) (lf 6509830169)) (node (lf 1630403) (lf 95661806960684) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 972882533879054372) (lf 15369543845) (lf 15369543845))) (node (node (lf 9731940485) (lf 3162439) (lf 9002839851673342902292) (lf 9731940485)) (node (lf 837765199679471754) (lf 1116971880478474256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523139655) (lf 8043708257722201391158) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 1004410481660166204) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 3416479) (lf 8707691955289546227748) (lf 1237015)) (node (lf 11289920815357025861650) (lf 783709902341521432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415315) (lf 129755190755423) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 972892974609006674) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1286173) (lf 4496654376) (lf 9003001993354556440618) (lf 1286173)) (node (lf 35737953443865) (lf 981870486714056732) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980386013) (lf 1098955282677751820) (lf 16980386013) (lf 16980386013)) (node (lf 1056887) (lf 7969759126551875895304) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 8707745985290935238668) (lf 11208351879)) (node (lf 1368227) (lf 1080977173353726030) (lf 8707836088069808390212) (lf 1368227)) (node (lf 13893165191) (lf 113254932676652) (lf 13893165191) (lf 13893165191)) (node (lf 16712081639) (lf 882810541465698342) (lf 16712081639) (lf 16712081639))) (node (node (lf 11745222791) (lf 3391829) (lf 9002893894868871446548) (lf 11745222791)) (node (lf 3020201997) (lf 837748699823554576) (lf 3020201997) (lf 3020201997)) (node (lf 62127843434513) (lf 9298276008120105762874) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 909834883244310596) (lf 7718199347) (lf 7718199347))) (node (node (lf 31338296188949) (lf 878297594512916496) (lf 7969885242734605287460) (lf 31338296188949)) (node (lf 12685041829) (lf 8043708241229526974488) (lf 12685041829) (lf 12685041829)) (node (lf 8120967257) (lf 1004411577682149384) (lf 8120967257) (lf 8120967257)) (node (lf 9445854497302812229816) (lf 1062972122102333528) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719730843) (lf 95668450738220) (lf 9003001997752602951730) (lf 121508719730843)) (node (lf 94905178124558541550665754) (lf 100059182366760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555735073) (lf 882810540257738772) (lf 53332555735073) (lf 53332555735073)) (node (lf 2023663) (lf 7748515291257270468616) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249018097) (lf 7748299120674179547148) (lf 77978150488493595035746308)) (node (lf 221207) (lf 138551552344108) (lf 9002983986652628320312) (lf 221207)) (node (lf 35738221912093) (lf 1080963973643681832) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 1062930883168165908) (lf 1925349) (lf 1925349))) (node (node (lf 10268844169) (lf 3277107) (lf 7969732111551181389844) (lf 10268844169)) (node (lf 88859811120682653817520134) (lf 1135039060579942512) (lf 9003002010946742485066) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 1135039055815114796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 972882534281707562) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3309923) (lf 9003001981259928535060) (lf 5570207763)) (node (lf 1071961176664227982) (lf 9150666003643397701648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5973368853) (lf 8265105228598277226574) (lf 5973368853) (lf 5973368853)) (node (lf 139104933028069) (lf 1004418178912763974) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119309428007061) (lf 89620398735384) (lf 7231952430489609371686) (lf 119309428007061)) (node (lf 1098981675118133396) (lf 1080949679992406044) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608357357895706) (lf 860277698176778252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558077) (lf 6272559592575707807752) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1409359877) (lf 3227913) (lf 8707601870102859120652) (lf 1409359877)) (node (lf 1564823) (lf 1008913531129298998) (lf 7969939299124273365052) (lf 1564823)) (node (lf 516143) (lf 1008923970718318632) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 882810541331480612) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3375425) (lf 7231925398996240449556) (lf 13624500363)) (node (lf 2751766537) (lf 8043483056850111528976) (lf 2751766537) (lf 2751766537)) (node (lf 15906463885) (lf 8265105211006091182126) (lf 15906463885) (lf 15906463885)) (node (lf 16980517101) (lf 1004413779926663224) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944596496403) (lf 3309941) (lf 8707628904894762926116) (lf 15944596496403)) (node (lf 7583834157) (lf 1134990677302902808) (lf 7583834157) (lf 7583834157)) (node (lf 7852302357) (lf 9298167937122211463254) (lf 7852302357) (lf 7852302357)) (node (lf 16577880279) (lf 1062960569982378058) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107127827) (lf 878304192388087836) (lf 8707691958588081111082) (lf 6107127827)) (node (lf 7010591510958326464662) (lf 9297942725255005323292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869853) (lf 891789698409218060) (lf 6241869853) (lf 6241869853)) (node (lf 141304224522429) (lf 738665111048454152) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 7231970430594467725324) (lf 13221798021)) (node (lf 10805813401) (lf 119859854393408) (lf 7969903274725300846660) (lf 10805813401)) (node (lf 1459221259480481796) (lf 1135002771930857516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798631) (lf 990882084351082532) (lf 7986798631) (lf 7986798631))) (node (node (lf 1171471) (lf 3342663) (lf 7748479269057321205780) (lf 1171471)) (node (lf 8633913991695749628042) (lf 837748699420786704) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 8855401025763917086774) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 945860937725395004) (lf 16040714415) (lf 16040714415))) (node (node (lf 5838659591) (lf 3359103) (lf 7453331372673524531236) (lf 5838659591)) (node (lf 12550824083) (lf 819738699360550936) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 666607518017028104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130805) (lf 1004423677276291154) (lf 16712130805) (lf 16712130805))) (node (node (lf 51131384569877) (lf 107214597963816) (lf 9002857882564526833714) (lf 51131384569877)) (node (lf 11511056563710617518104) (lf 1134992876326354972) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1135030266232520860) (lf 1004392886789505044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 974943) (lf 7231952413996934955016) (lf 974943) (lf 974943)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 972854491232206860) (lf 13356032135)) (node (lf 10773096719422698307588) (lf 1008923975214694486) (lf 7748542346939895201862) (lf 10773096719422698307588)) (node (lf 14564253893) (lf 131948912050220) (lf 14564253893) (lf 14564253893)) (node (lf 1974501) (lf 105014501179430) (lf 1974501) (lf 1974501))) (node (node (lf 9346855575561) (lf 3424599) (lf 9002902902068126203924) (lf 9346855575561)) (node (lf 7315234829) (lf 981863889644290064) (lf 7315234829) (lf 7315234829)) (node (lf 1513271052884099088) (lf 1080977167783411776) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16443662515) (lf 945863680263340100) (lf 16443662515) (lf 16443662515))) (node (node (lf 48932092846089) (lf 107212047908880) (lf 945846087204864036) (lf 48932092846089)) (node (lf 16443138213) (lf 8265105198911463276568) (lf 16443138213) (lf 16443138213)) (node (lf 15101272279) (lf 945860934235734024) (lf 15101272279) (lf 15101272279)) (node (lf 8255332443) (lf 1062970471157170268) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506840682637) (lf 107214597963820) (lf 7969840217733447778360) (lf 121506840682637)) (node (lf 138001394393259) (lf 117653515894824) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095471648) (lf 891794096455729172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958079) (lf 972852292208951304) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 9002677717688710758412) (lf 1335429)) (node (lf 778255) (lf 927848737299611694) (lf 7969876248729490063420) (lf 778255)) (node (lf 11658900736126696767532) (lf 1135009369000722472) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1925351) (lf 1098983322371915796) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3424567) (lf 7231871355800711905300) (lf 5033271307)) (node (lf 819750800901554310) (lf 684626311150501904) (lf 1062968266563715152) (lf 819750800901554310)) (node (lf 13893197963) (lf 8264961095818015064110) (lf 13893197963) (lf 13893197963)) (node (lf 62129722712109) (lf 860288695843356722) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 82814444134824463330082835) (lf 3539303) (lf 6936723459416915230756) (lf 82814444134824463330082835)) (node (lf 3154485265) (lf 702645109048705048) (lf 3154485265) (lf 3154485265)) (node (lf 7852417093) (lf 8265123242996786741326) (lf 7852417093) (lf 7852417093)) (node (lf 1135043461982863588) (lf 1004423676470984774) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 119309428007049) (lf 963877532842246168) (lf 846767994779959334) (lf 119309428007049)) (node (lf 65424767508531) (lf 819740897712635932) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510733373595) (lf 1004393985764278284) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 7305577260705321746440) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630618117) (lf 3440907) (lf 6936741460621285212172) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 102265520652346) (lf 8707836083671761879100) (lf 8191210140627507527822)) (node (lf 4362575929) (lf 1080983764853276712) (lf 4362575929) (lf 4362575929)) (node (lf 1941733) (lf 1004411579561197604) (lf 1941733) (lf 1941733))) (node (node (lf 9887652990688889487364) (lf 3522881) (lf 8117369114535909539860) (lf 9887652990688889487364)) (node (lf 32438747504683) (lf 79167790317584) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906611341) (lf 9150593962542034059310) (lf 15906611341) (lf 15906611341)) (node (lf 7584211023) (lf 972882535221231672) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321931657363) (lf 3424633) (lf 6936804524210208047140) (lf 86321931657363)) (node (lf 7583637521) (lf 83567179038744) (lf 7583637521) (lf 7583637521)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1098989367538212938) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 846770193803214890) (lf 12550643867)) (node (lf 9076653868811560468630) (lf 837755296893321244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057693) (lf 945832893937762316) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 6789149491433807593480) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 7748479264659274694668) (lf 4764803079)) (node (lf 15100813465) (lf 131954482479168) (lf 972885277557784644) (lf 15100813465)) (node (lf 56630687948871) (lf 1080963973643681836) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023655) (lf 1062972118612672548) (lf 2023655) (lf 2023655))) (node (node (lf 5301723143) (lf 3359055) (lf 9002857866071852417044) (lf 5301723143)) (node (lf 7315234859) (lf 981863889644126224) (lf 7315234859) (lf 7315234859)) (node (lf 131405532684431) (lf 1080966172667019322) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323242064) (lf 1004421476776607804) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12282175639) (lf 3506559) (lf 8117414159328276348964) (lf 12282175639)) (node (lf 133603213631667) (lf 9297996766251510611992) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1004392885984198664) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283609) (lf 1098993765584617535) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280076) (lf 113262784528424) (lf 9002893911361545863218) (lf 85837127663781805736280076)) (node (lf 12416639129) (lf 8043744272225569259548) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 860285395295158292) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 8117396129536604045320) (lf 2105591) (lf 2105591)))) (node (node (node (lf 22541129293831) (lf 3309863) (lf 7969939272735994298380) (lf 22541129293831)) (node (lf 10773348923200854310916) (lf 1135024766928781398) (lf 1098987168514834502) (lf 10773348923200854310916)) (node (lf 14564253833) (lf 1008919572671741996) (lf 14564253833) (lf 14564253833)) (node (lf 1925227) (lf 1004421475300212774) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 3391835) (lf 945837291111841812) (lf 5435957261)) (node (lf 59927477723149) (lf 1134986279256588304) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361377491) (lf 1080981565829988416) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1004421477313478724) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 1008895936393117712) (lf 7969939285930133831716) (lf 84628054252196339615170568)) (node (lf 16443220153) (lf 8265123213309972791320) (lf 16443220153) (lf 16443220153)) (node (lf 14564384921) (lf 972852292678778888) (lf 14564384921) (lf 14564384921)) (node (lf 16980599003) (lf 1099000919389798492) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 4496818220) (lf 7969876246530466807864) (lf 121508719730837)) (node (lf 7010609527555859234970) (lf 136347495268392) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1013431976714764448) (lf 1004413777510744084) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067569) (lf 8117540244724680163336) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 6936714439023520940044) (lf 1597575)) (node (lf 1319055) (lf 1080971124630487086) (lf 8707755018878469062716) (lf 1319055)) (node (lf 16980091067) (lf 123151745286184) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 860280998322323492) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 3326265) (lf 9002758786880050085908) (lf 9597722763)) (node (lf 8486322024707295297670) (lf 8264825971336519286800) (lf 8117540285406610391122) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 927837185984954414) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314407980) (lf 990896933328093234) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14161191059) (lf 3260781) (lf 9002758795676143108132) (lf 14161191059)) (node (lf 7583686697) (lf 783709901133512728) (lf 7583686697) (lf 7583686697)) (node (lf 7852499033) (lf 8855446074954330406990) (lf 7852499033) (lf 7852499033)) (node (lf 8121147479) (lf 1098987168514957382) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822186296669536392) (lf 1080971123154092056) (lf 972868784883367974) (lf 7969822186296669536392)) (node (lf 93696104730989123407757334) (lf 981870486713892892) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 828739303625916428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 7969660047360073564168) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 9463472261) (lf 3260685) (lf 9002776796880513089548) (lf 9463472261)) (node (lf 4362346525) (lf 981891933633462330) (lf 9003074060844199149628) (lf 4362346525)) (node (lf 565315) (lf 1135039055815114792) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 122606553006116) (lf 16443613413) (lf 16443613413))) (node (node (lf 86321394720907) (lf 3227973) (lf 7231952420594004721684) (lf 86321394720907)) (node (lf 90068884532266470469812234) (lf 927820693310341136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129757137682572) (lf 9297996782744185028662) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194347) (lf 1098983324787834936) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537345173) (lf 3187075) (lf 828752496758816804) (lf 10537345173)) (node (lf 1466419) (lf 1080947480969183256) (lf 1466419) (lf 1466419)) (node (lf 103366625961301253300994070) (lf 107764958093380) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926621122617) (lf 122610042732624) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12550627467) (lf 1116999920441557020) (lf 882798990822244394) (lf 12550627467)) (node (lf 66524816023607) (lf 9150422815860589019164) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977949) (lf 1004421473555382284) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513899808129212) (lf 7969741112153366380552) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9002857861673805905932) (lf 9597689991)) (node (lf 319523) (lf 963883583041880142) (lf 8117513256112264724548) (lf 319523)) (node (lf 12027736546106338197510) (lf 1008908577555300396) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 860280998456541222) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3211601) (lf 7748515297854340235284) (lf 11745239183)) (node (lf 33538124898317) (lf 1134986279256424464) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071978770998018190) (lf 8043744288718243676218) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1990771) (lf 1098983325056270396) (lf 1990771) (lf 1990771))) (node (node (lf 12282159239) (lf 878287698908119056) (lf 7748515306650433257508) (lf 12282159239)) (node (lf 12685090995) (lf 1080947480969347096) (lf 12685090995) (lf 12685090995)) (node (lf 5973401625) (lf 882810539452432392) (lf 5973401625) (lf 5973401625)) (node (lf 136905641107641) (lf 990910678095855704) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386186389) (lf 131952334995496) (lf 1062947375842721842) (lf 103914386186389)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004403881905946644) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7305757404690416893960) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9740061028098481635332) (lf 3244331) (lf 9002983962463372509196) (lf 9740061028098481635332)) (node (lf 25841275035655) (lf 1117012567442522202) (lf 9002983994349209714758) (lf 25841275035655)) (node (lf 1613961) (lf 1135024762163740716) (lf 1613961) (lf 1613961)) (node (lf 7181262891) (lf 1098983323579875366) (lf 7181262891) (lf 7181262891))) (node (node (lf 720655664502898824) (lf 3375457) (lf 1098959680724140052) (lf 720655664502898824)) (node (lf 61026049810471) (lf 9150512881256066826256) (lf 61026049810471) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 1135026961187029056) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131123) (lf 1062957277017636932) (lf 8121131123) (lf 8121131123))) (node (node (lf 119307280507029) (lf 1116999919636250640) (lf 8117540260117842952228) (lf 119307280507029)) (node (lf 12684927125) (lf 9150666008041444212760) (lf 12684927125) (lf 12684927125)) (node (lf 16711884953) (lf 1062924286098661384) (lf 16711884953) (lf 16711884953)) (node (lf 16846250203) (lf 6051162634893771505672) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939732) (lf 117660831105068) (lf 945857082321141816) (lf 8117414157133615939732)) (node (lf 9224227823600260169882) (lf 927837185984806952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 945837291984273428) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 6272559594774731063308) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p37290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c9c7860d04f14f3e132865b269e004414e53cd847e10140d581d4a797146c92f53c98382036c11b53c78ffe175c9e084f511ea23dc4a8894711fe23b49b182090a814f163ff85670b6a2d3c120890b03aa217645c885ca7874f0c55b832f15894f0e196833917e94f060d8877109ea16328b1c08f22bf09540cc508d8ef20fe2844d08d22be422428a91628be3174c2f853bf8ace157461753bd8ad6159c2ae8b6ea7771b0435f8626a77310cc0ab83aea76f09042da93b58ba61ffc9b187432767240c49bc939126d2d3e2e982410b6a17b2590cb4f27662c8c1df8b20a7670f2c1e28c0c969f0f341e183c9169d4ec632d8674a75f018c323c0410121013e323804ea75b439c934850f24c53046887926b0a324a92281c6f90a052d466088b5098c7318c5e68bbf08062e929d5c5df0e6611a42aa53a9a1ae48d428c921ca74f095c2bd819c8a0704a428153a5a0ae401428c904ea74706b427a858aa70f1124348862698c74e1c638840518c54e862ed857b04ae20342fc43fb88620fea9cfc21b044a0662608d39f078e0ef4608539f98460f046614b5196a22cb41dd8b60a73b047c282539b8032007c0485399a7164e3a9cbc01d01214e569ca85110a1245829cad1770a3a457a9c9c5df0bb616029c8c35d00520b040df83fca71f018c14e538d8bba177c27f538b8cc6197c3f8434584c60d129c4c24f03314e1e204840f19b14e16225811f0a0545e63bc83faa123485423e922ea11b45e48468511212145e6295851922f14e0e2258502906723f4419538184aa06829bfc9d713260f1c524537d90121dd49ac86270d021eea924d24924a6131c92d537b84ce196c14c537784a210842e6937687fb10c41fe537988621de41fe5377836e08029bac691015e0b32187c435061d40f681e903705ae417281ec2ed05a640f2960c2eb25814dce36686c90c4d41261308095057d17f640985fca00741240b7816b20054126824816920214dc696d8838a6df03dc07c8f80a6db1fdc3ce536b82b2154a9b4c21b044a066a9b3c26101360afa461c8fd11854d9610d82250341212e47e884a809f013c13c52cd8cca4b32188c6370cb61dd214ac7e50fc20a5418853638ace17b29b0c7fb08754d7e21f862d089d4d7604a931c913f18ac44f535b8c5e19ec130809526120af496d8866a2bb1b548ae53598eea20243f85357888e17842ef846ca6ab096499d48898ea61d8c3f841a381360af2084c93f1111040e084821f0205067e0cf821d0345141e0948506873b10b41ce53538066113c03d9351905a22f29a7c63d04f14d36019844ea697111c03480eb08d94d261d092cc86b300a4969835907654d1e31e8047808e09e29a2c5df25aa4d0e01481b3046d220e4a88882a683240442bc94710ad4cfe0ac81a0a67b15b497447758eea1dcc313533b81be041a13cc26504f10a6e133829aa59b099c96653398c721d7433a44dd8bc203ac26e5337916a241e4848906a66b011408c8028a66710c43c086bf0fe108162ee84310f061fc2101c20304360812998c65100ba1182997c273265b01f4995c869105b2504416530b8d8a1b72412c6290c7a18ec8a191f704ba00f441282770c7a450c31b930aa6430bcc13b482590de2094461863b23ee18f421f9143007a4c82994c0f3016d4c9e3bc87f0a64b2474435532382ea23ac4a8884ca64318a4227531f8f221a8298ec02d01ea02da98dc7b708494c2612e803526114c6633c869ca62f097416c8276a62b093c0ce5313819a07740f48236a623018402f8011260a0fb411b530f889e1a84986c8bf123b24cc48e530583da03f4066487ba60a21ea985c2e924194c2617a8276a60f1cdc0b183b291a32344982c93f1175061e468893f10cd05f60c3817d046d4c0e36d86d90fe14c063198276a5ff1cdc0b18552a5fb090410c85ed10be254447f4849924a212297dc74f0eaa1fc297cc14b0e3e4bde0bc92f58e964bce429890912754bc636186dca5df087c10e830f0fce0ed2976c6870c4e008c16652eb8d8a0c3a974c42d02921c841cf92e78e9622544a889349f134b9c17482e71f114b9e7bf82ef1f654b9605180cca5c7176c2fe47518ea21d843f846a38cb60e9c035829c8d3f1a8c300869ea5c319e435050bda5c2435c1bd90bca5c30e041b990c68f870e041b390ba82371e041fc41198236046411b44dd8d9e1372186c43506191f063e087d50f854b7e0ab83d7033121e62f084dc905320a443c48cd91fa233296bd2d710f5231e49f88d09033206446352dd896a45ca96dc93f10f5232640e88d2800f001c001867b0579227e3c986a0911f056411b488b9052227a410c821111d207640e88c890eb21d44a0888aa5b31a8446892d7927e2462184c435061121f643a894110f921ce49f887290ff2234499887ea5ab05740b08028a5a7057c0ad802882ab05540a98028a5a31ddc0dc859ea59f18dc36e52cd80de0a72965c5dd09261372964c8a112a2250a963c2e905ce0b4481e52c5a3020bbc81552c3a30e0bbc81852c185de0b548dd52bf8ad2159c2ad8b72a57b4af4284851d23e94af68fb8511240d4aee10e8225040109ce12e8272a573099c30c8357053d4ade3ee87d5036e0fea95ad2b5143e0c844be52b586460ce44b352b38fba1f6c958c06700d608da957c50b0a3a440a956c24d0875) (ReplayFast.packedGroup 6 0x512e96983b4a893036426854478f06168a98bc13302e91c8e3b681ab085616dc3fc82410ba623fc48088a110ae245c1f483e703aa075c3cf879d262e025433d86e1021a1a7448c92db0212182c15e83450e461aec486544584aa03faa21c157076550fe3be943ea8830374083543f83760d6c1ff543d91ea2152a1dc1c30b41218642b886090bb21744a6543981c2041aa1bc355075d50d610f822d033550ce0ab83b4a863023c9f1542f80c60a6aa16c6b50db950ae32d829a8b97094c2e585faa853171c2fd542783721682a12c2270201163e3b5858ea847124c2d054218c5e507e17a941da612506e99286a0a833124c26e5417819204129d6c25327595056249941383861e0c2d0541182660752a07c46309be1f9c2aa540d81be0c32a05d34103ad502606f93f6a80f4cdc2f754058356075aa01c85b03ad500640b88baa7ff09642fd53fd90ae213a9fdc85311694fe60d6876b09ea16329fbc6c506194fd6367830ca7cf196c9c753d78ed616329e4c91712254f1e11681a0a783245c48053b78af6095c97153b5819207f29d6c5c90bf54e8e48688fe908f017c03082369047208c42353998c6e19d29c8c21912214d8e36184dea6c3006c048535d8c6e4ec29adc4630aa94d4e3fc934d8b6e17b299ec6c506154c7e0598102a62f1e74315879ea62709ac9c84307886a0c1a988c04526250d662198358a5fb174c97e530f80364c42982c43f261d4c0613393e6a5f31c7c9e352ef8ace4ed2976c26727314ba621f9352a55b159497c4b518ace4eda4acd09b2759255e2ea93a292ab1ffc9b14953878a4ba24a8c26925d9253e315931e928f0f1499e4945864e4f5a4a0c5dd279124fe2ea93c092732c845a8431184ce0c42499c42926c124b617a935a925310fc9a641a38cfe068a493c2e326b9242611092ee91fb00e498048fb8c664c5a3e1c03f26090d061bf87c28577098c1a0426f84ba09ba130c26105750afe13082be857b098415e45ef8ba617ba22dc44108b511862208460873f10b41cf428f84be0a3a145c25f05150a3612f828c8513097c144448f8886123a1cdc42d07350c06217830084eb097413a427184ba09c215cc261057109de12e8276868f098c1a3434384c60d0a45cc429255910ee214843a889f10fc227445d8882117222fc44108bd162e2ea858a8b1f17542c744cf8bb2133a422c8b9108922de45c88b6914f22e4453489b9172226a10cc9090431045e484811690b7242442d48db9212236a456c90911f5214e4848852801f22b40074887915a221a438c8ad10e1210e4568842906b22b441a4893915a224a411c8fd1045238e47e88e2908323f442049259252249a46cc92911b1219649c8864904f24e441348e9927223a2477c93911dd245e4a3894491ef251c47b48e7928e239a486c951121920de4a8883691eb254447a48eb92a223aa46bc95111ad22864a888a0912b254444a4915924a24b2455c92511552276492889c91c324cc47048d592662352442c933110920f6499883c91bf250446f460b927e182a40bc93f102d1f4e4ac87d29227254c3e9491192ae1f4a487c9550fa524364a787d28ca7245c32948659226194a431c9150ca5182e486860a90bf24443054847921e182a10cc863043121164328218906f217c10c4117908e045a413c845022d027641b809c801f209c00748239046003a40fc81f001d206e40d800e902f205c007532184ba18ac99043e788560f9a1f4c42b07d116362ea858c8a7b175c29e45418bae150229fc5d70a7d150e2eb854289a31764268448d88861232248c4430921122e221848a8bdb174c2f645e98ba617a22f5c5d30bd54abe29292aea7b309349ec508d886242322fec5db0bf94e3e133938ea6d7177c9b5538784d24e1a8bcc43122f14dde0649376a73b112c9ce53498cca4d229b3c67f26cd0a5607382948a0f1be428353098c5e4c22998c44126614bae21a92ea823710c408d52d18b8a4b42185c435061513862f084e0858f09a416342cb84d20b2a164c2690591166e2ee859a8947112425144db8bc2136a26cc5e109b1137e2f084de876310cc1d843b588660ed21dbc433076d13fe22584fe87ff10c41ff43f988620fe21fbc43107ed0a76133829c8533099c14c429f84ce0a7a166c269059914062258500852f099c14b45578bbe155a2aac5df0aa9154e2ef8552875f10cc1d743b388660eca1aec26b06b90b3e13482ce8a0b112c282454f8bbe153a2a8c5df0aa117e62ed85f8a7e71b0c96545a38bba168a2cfc5dd0b3d16762ee859c8b4317742d045f78bb617da2fac5db0be917ee2ed85fa88db111c23653d38aee4f4a9f8c641008d4e36225938ca6eb09a49ba52ff8bbe4bfa983c433260d1a8e13386a2a7df041c9f6c06705354fae0ba93e99206214649c8850a7cf196c14e486190c20862478c90911e1225e49c8896a7cb037c9f1c255020d24be461892ea7c31a943558626860f1fc4183823688db01bc332846c8ee709ac3bc877306b94f7e07380e300514f7600c861304f14f6e30d801f05354f662e988070bd94f5e194832b15e5467640385690b6a04cc5a793412799426e84d850d0a4e148c86f509ba136146c28b90e0a1374404297925c8a07112c2815097a12e4674297909aa12f149c2919096a7ab10d406f92eaa7a705649d553d184ca)) (q (ReplayFast.packedGroup 6 0x54161cb8d3d2a0a39faab0c6390a4a14647398e712a871d6c3768716a83b18e4a9e941d1ce554f60b585252a7a3562a9fcd950c720e5caac8e1d0266072c73283771cc654fc739850f0a4a39c473386ed0e2e1cec1ea82b108fe3562a9fc3972a0b18e4a0ec75b0e2e1bb473885192a8534f6ab1839693ef043c0868e711cc21aee218843302521be41ae43979ba2558473e95591c3a54fc1c18e7f0c661aec1cb8d9505ea507235dc3831cfe10c43c38791084a07dc73c43979ba2558473e95512a7e0da473083831cfe1b84aac8e1d0c660dd473184011a7a1f9421887dd084e10cc3f58435016607ccaa384251cbe1e1c3dc82dd0b4a311c4fb8c5d18a62e6c1f283e3072e076442a86bb0e0e31c4498876710e211ec13b803d1ccd1aee319825d0e7e0f0c48682710d765412ab0d5591c3a5584a33956985a2397aab0d5692a7e0da473083831cfe1b84aac8e1d0c6609dc43689152ada1c1c3c3953f070639fc1ba84310fba1fac63884250ece07dc23d95611cf155b6a9f83751cc610cc629956b87862faaab0c5291ccd54fea9f95611cc155a6aac8e1d006a00f46ca84b51ccd55862188433023a0d7437c8e7106e239fc28b850d2ac15076aa89559283a3872aa8c67b2aa2397aa9fd53f1cfa3994aab87e50fba55a41be8e7f0f761e4c6395569aab23874a9f8e7d0c5e3994aab8e63055a09c443392db2ad254fc73e8e652aae556470e8431086a365401a9049188e317472f956d2aa20c94ab5553faa7e3992ab8d5591c3a09dc1378633055a39fc1be8e62aadf000c00282bf10fe0d1aa9fd55708623174a33953eaaaf556470e82f305b2555aab6d5591c3a18bc984955110de21ac420891d017a1034350556baab23874984886b123a18bc34e556988623174aa3953eaab34d1caac5567886e3992aa3c431086a551aaacd55906fe37441c095659cfe558e293852f2ac3550c739555d82d22a5aaaccd951cca5574aac8e63044208a4aaf8dd103f6072c21b8b9aaabf012c9a7555d85ee0b7caab555b98e20ef462c555986f60de473f8dd10a5e013c73355579cfa397ca33c431086a519aaaac18d0ecd554e04a80baaaa310c421a86770cf20b3c0578e6ca0930f8433d9048aa9f20f4435554d84ea552e43795499186113aaa3c0a3058d55162a29384aa8711ec73355419cfa0bd46ca553f87c2397aa9ec47f1ccd54ee376939caa7310cc21a8063052d542e2b2950aaa6f10ac3b6890caa6b2254457553384d2099c18546f789f6155a379c6f70de51e7e3b6879eaa6300e4137552f90264ffaa96c2590bf954ae9d9874caa531a4c25e547b81b251eaa93c0c904a20802a92c031056218cc03f932ba65609d2a91c71f02961ffc12392f5a5ea05d2a90c1c30f06167aa63c7f9298d547e4088766aa3b036c06e8028aa272044a89551b836a06cc044c089010600a2a14c257101a50a2a8cc1ab0eda0f9aa8bc735076d54563fc85a90bdd544e12985f8aa23096497152b38fb24acc187550f8e4a05441cf546d882a0adca36550d8b6e075aa85c14b2a131c7c2a05507a2b20abc7f2550590e2217aa81d2d300520d2c1d95335814609a499a5501848206b42d5940ba81617b2a58c241296153fe1e281490e420e7aa7ec2ef05d24072a7dd04b05ce451a962c70125dd41f696282e905ce41f2a7cc1630aad516e123945aa9ef091c0bc54f58e3e1d1a091c127024608daa79c1b7083a07eaa78c431036e08daa77c5bf0bf5523e07486c3291d53b60db83fca9d706e424c85a0a9d31f543be8781259e189aa73c6cf01d6137aa72c0cb0286080aa5fc151297d538e05194e18d0e0b2aa6fc2cb014e028c08254838842520aa6ec1b722f152c60d587710b560fa4a5881d6a9b7039c148830ea9b300fc06654c18d9e5302a6bc22d076d535634782cca9a71dac3cf54d1a9620752a67c30905824b4a1aac35527bd236646c8904a99316cc12394c8a99b058c2aa54cb82b21552a64c569298f17b49e0879ca98b4f7c18754c3889611242ce54c181d60c3aa5fc725073952f626e937527e952ee24d81c10b4152de24994b6a97306f411b54b78faa1f642d094b5844e21e2a59c85d03ad52c642d88a490c321840ea54af808a4b92a56c85d0f3952ae02280cca87b50f40eb54a982b24d6aa53c1ad0b19529611385a0a7eb03ac9fa54a3816e528642188c4a8035004227549f918a113aa34c25328d1527623184dea8f310c4a3c549b808252664238028a92f118c26c50d1a47243442979216a92b211c0485493a78217b2a48c227020d508e3bb9422a90309042b4813329022d3aa1dc2cb058e1a44a1d548f88ce137aa46c56f09fd522e47b8900a9130a441aa8028a68b03149a2546b835651aaa43c1b3036a00a2a42c1bb046d51ae206946aa90706dc9bc5481a7d205eaa3fc843124551f639787f0a8f71af426754798efa0fec379c6f30fe151de45a9475920e17c2a39c037017551c60d5840503ad1c8e2068722a8df16dc3fc85eea8db06aca35c76d07d151a640985faa8cf1a1c164488f8bbe223aa32c8132759518e48b88b0a8c304f409b8028a8bf0adc1f448db91b624422e5c80d0b9551760dc9422a8b717c49f48178a8b320342e393fea8af0c2418786c9059951560398106a8a721c44625451845a0662a27c2570bf1513621d93fb02f1) (q (ReplayFast.packedGroup 6 0x3afc72c85291c9a07d498d83889d7f55e470f8397072a10c421983831c560f8421b8cba9cfb20a44624db58516181c1a243d58d760f546da8e2f1c823afc72c83711cf93afe1ea8db51c5e1aec28b8e409d670bec15e4e8baa6239326dac36d0d760d8475f8db51bb6146c7594db59d7e0d9c1b686bb1b6a36246f195471ade37526dac51b1b6a3b3caa38d6f1d153afe1b0836706de371476f8ebf2a8e35bc74a4eed90e60a326b7c397086a35ba73ec5191b9535be1698d6e87ab1aec1ea86290c6a18cc3178eed1e0a3bfc1b886ef1bce14542878ef91de61ec4a3a43d58d760f5473e8f511b6a14646c44f51aafe3d4429786bb1eb1560eac082749eb3149428c8f450eb63d627a8c03d0d760e5c28c852b0a5e3d647a586390dde0d9438b8eb30f0e1ed43d882a304ea3b3c7a8886b05e6247435086770cf63994745558185420e5aabfc6bb1bfa55fc6ed83650a2e385aabfc397054655f601e954ca8eb1d6c38b4e978866065c3b283dc9cfb369c1cb82a1086a551c74282d105f62f921ead4750c3e0d8c1b483d51b4e3a947618e651d0a0b647328e851d860e5c21a8d6f85f610dc62343d586e21aec1ea8db50a2e37121eac11d06e21aec6b783d49ccb10c421a8e649adf01146b78f590a1614447b48e7d1ee535be02285230a2e14a47a28e7d1e950f56022803d06d20d8c08e83710d7655f413a8d6f10da227474b957f0a2e14a476783d51e9555fe01e957d04ea21b444e80451eb23b7c2888f7307ab07d40a28165086e0f52abec39705460a946ad4d6f8e7600f421983710d760e5c13a886f10663a5c6b7805500fe059449c4d6f9ade145c6c14e9786c61aec19f8e970a2e3acaabdc2fb1d0955e621884350d0e3992ab8c2f504e54c96992869c91e72114479950aaacf025c2475565862e0cb46535563907620b403e4397872e10cc21a937a9d2f3afc1b88e96aac300f40198d52aa870e1c1c686390f6a550aaacd54b04e521ee43d844eaaa30f141e58c52883710c421984350592106c163553f97ca0c845f55475886210cc08e835ca83b052ca7a8e7fa5e605d273ec18d1cf307d40a24e718a3214bc2958e411cb239343768e6f8c7e1ec438b4e6d80ae01fa735c6ed2709399e02b816900fd399605182ce9cbf025405b4e1d886210d46e8c691015e0b3a6cac8f11221356633f848e9a7b51d444c49f7886610d44a7c66500de0a7a239c1692a49106e30b801b053d0e5e1cb8e672ab2387420d80351b2a12d473e862f2aa234f423988c7123239c43504473872e399caac8e1d083600d46ca84b51cfa55442548e6d006235640018e6f091e131c2398e6a883739bc1cb8e67129e39f425a84a71b2a39b404b841b13ee21bc42080f7016d27de6ca841b13ee55c46e8441baab2387420d82db1cbd253e1cb8e672ab238744a78d95095239b469e8e651ce3106c16e8e5e9ccb18bc13b932525c134f67388e7913ee37443c88d3c929f5544aac8e1d0c5e39c473c89f71ba20bd4984886b123a1a844a78d3d8f2e39921cbce711cf227dc6e883970a5234f2732ce65070639fa738ce6f2af2556470e8e711cce12c425284b31cfa39b46ca862f2aa200d498480971ce7219c437886b118e210448e848f016e139c34e4e71aaf2556470e8e638c6a00f4ab64e6182de01fa69ece7f06fa0e0cab38e6293ef55944fb95591c3a00e4096822f0fca1f741108229283a398473c852b0a42399c739847d1a7a21bc4258135039e07342da85af1cca36541bb84a9033216842fd8b769cc350744fb95591c3a00e41cb95792ac6219c4378109109604d4abe95611ce20ddc1b2875f1cca39842028413068e180c36f953f0e2d558631486431cce558c43788c32ab2387401c844e9ce304b4aac957b1cce146473886bb070e1ed4ab0557baafa558c43788412af212cc23e957b1b2955f6ab1886f108255e473985251cce12cc6ca847f2af735642528e6d1cde555e04b931ca83b556470e8039026650741bb8e652aae55ec73985210a4a39e47339563096621bc6ca84a5108239b404b80baaaf750740b284330ebe0f72a0ec12d2ab2398c0b4816d1ab239cc23e8e670a56146473c8e71283a1aec1c3541d8f6a5072ab1d5792ab2387401c956304ed55e6aac8e1d0862555c20d8e651cbe0b7416d8e7d1b2a55de3db953183f2109269ecd592ab2387469e82af2a6155d60fc84312ae71ed4212556daa9609daab4c40d18b9550644c885302e954162198435192a0f145a34d3daab234f470e4397aab238741cb8d3daad2106eaac8e1d2a8e519caa04397883634f4aac8e1d0c5e39f431a8e67072e54142588e78aa0b556470e862f1cfa18d473381cd096a365269ed5591c3a106c3178e7d0c6a399c1cb812d044208a469e95052ada12d40fe556daab2387420d95638c6a399c31784b11cf954f60fd84b303fd5416aac8e1d0c5e39f431a8e67179e12c43ee82211cf216cc2fd8bc89a7b556470e841b0c5e39f43198e7f072e04b411082290f621ecc0ff8b9a8837556470e8397007209dc43688ab1a7a39fca9e95052a7e106c7328423173554feaac8e1d007209dc435891d2ac639940e78e790f6254faab1c7b32a7f39f4aa886a0aa7b1e1ca82cd3d1cfe556470e8397007209dc436889d10de212c4fb95611cce541473985212a7a39e409a84b32a7d) (ReplayFast.packedGroup 6 0x363c57c4d97846a176c2ef82230bc2343c69584e71606363e04781009b13518c3ce4d838a1636e465ec5df0bba32f26a4c52f0a3234ee6e48db919871bb49c64cbd823e1402283c44b0a0d32ee6d8846d1b2d1e863fc87a098a31e0c0e183fc96a7104c2068b5297f7174c2d9870112aa4ecc3a34bb5883e45e25d4c80b264d27a610d94249263017414648ab85ea23f2454c0970cf239ca449c2f104ed222e3bb859a90eb107c1664417882e0d1a436c0f5017920c604b80b6830b06540c282368e7b06e42d146e5812e19e4247469b8e2a1eea303c0ad015e0ff2301c73729f10f8e04b867925b2123a17fc115068e105c13b428b85fe180c138886725b6042414542ff868655bc410886d04dd0bf62c8939c85170d0c15d8609001a0afa140c43b05121d1a10cc4312aed026610c83d5072e026417e8e991b4e379caa38039021a3a1417f8ef305020f8c17d828a88330d1420bc10910cd0f8e1cb82a3054a3a9474b8d5e85170f8c43382750c0617fc1a2887505150f8e43981091b690a0610c8da707aa3a641cb83951d4a0f8c14083771e090a06aa38e850dc214b477c81f90a5a3be4319839704be10c421a84250f6e3bfc16e867b11fa27a4433860b05022f921f1c3971b4e551cabd42ff9b4e0f5417f8e9887330f8c74242ff8ab2551c7428de7072e08bc1108433086a149c78283771d4a06741ca816d05f62d1217ec09904320f541cb803d0c6a0bf46cd8d89021a0bfc6ce8395054609d4433887302120d14303828f00aa01746a48dad08ee14946dd42ff8a5e0ddc6e242fd88620bfc6eb852b0a5e3a7c17e8ea285ff18d401e839705fe0e6429585290a22147470b8dfd1c0618e4376875b0e2e0ddc3c387b31bb6384415182dd0cf6506c13a439985fe0e5c219843507321464292852f082e3dcc7a58f5f0c721bb43ad871706ee1ecc75d8f6f072a0b7417d8c42882f14bc292810d05fe18d401e843f072e097cac0827510ce55d47b4838d1d2e360c02a8817013612b479a4399872e3824aba8e170542148c70183970732194423a8dec873318d401e843f072e097c370827510ce182c33f84ad1be50bfeaa384311baa14ac2978e911d2a0bf60fc9572834718d401e82768133086404c8ec31b46068caa38e828347378c17f8edd007a18d4ac1886725b60e5c12f82dd05fa3b2417d81a285ff00f431a958310ce55e474192db072e097c16882fb034612bc76442fd8a5612b476c4099843202646d3803d0c6a55b416c82f31b32519c6e1409984320f544188de700723a641c3838f01320bf477f862f05e6560c43392db05fe3a14732860f0c3e1d7438b42ff872e0f8433d826185f6098217ed5791d0a0f841cb8431086a0a8417d8bfa8133379c1cb8431044208a421a878701323bfcabc87b11d0a3be40ff83e1039e1cf204cc0391a7e18bc179958310ce21b443592db021222ac48e80991d0a3d6473241c982d601fa04cc10d072e109c1f0867b04c20afc1a3841708320aec34d82ff05fa026437186e5100a07241cc939090f700341a34831807a18d4ac1886f11861cfe31a803d089d0f4e33d86a0851322dc49e421987aa38bc6c7821905120f4c6e58e2706fa396402285170a4614a47208e471c9a047c0c78e7887a738ac7138e23044208a4096838f07a6071c0ff873f0a4a391a39fc75f0e7e551c70f82e11ca61ec4418473f8e7e1e1ca3a88311ca618b401d83e1095a38e443d936690bf0d1c449885e906318fc38b86ed0a32390239fc10d0e7e394cabc863f0f62387c38b83e10dbe10641a3810911511cfe39f86770cf63b3a39fc62d00764c121e9ce2b0a560f4c726473d85f62ea21f2c2a91aa50f8e17d839687a70e5c2188433086a551c70f83e107a63144622827d17d10f4e17083d30f62394a1e9c43107a62f042088bb687a710c4207841519b50f3e2098c6485130f5471782191c4e0dd41bb8dcb0a5e396210ccd8f0512086421883cf1b9614ac74543cf886207cc21242899c460e5c1ca8e2b072e10cc15384371819086610c8e23072e0e541dc843108660a24715838707120f3c3888e41197a330c28884051c9a07d45da43cf9c56388c2188433070e0e243888cbd1ea20f84abc8e1e85131e1c1448e4108460f3c1c18ebe879f08647118397072a0ee472c838d0c621b842918707008a047c7238931028a222c0b2818d07a60aac6a942898a2e144472c87b51c9908667118397072a08640b283cb2a0a10cc2188cbb2a8e314c15b8e1e84331cec75f80451ce2394c3168e23072e0e5421f8d3b2636396437085170a4614a439f873d1c82391c726811f03ea05140c68d532ac2015415595471c3e19ec03f8397072a097c415883110e60424305889d05120d1432583cf02220d0c1cb82fd084e10cc1f183e5056e24445cb823f04314c6e7298f511c821b9c08a8511068a393444681f5123a4c6c1c18e2b17620f84a3ace1f1cca32fe307861f0e2d2ec62188433197632fc2098bb0a63718b43c387b51c56551c70f867b05c21a827acc6770d413d4672987e50fba08a408f86ed0a0a3d4472685a11c3a387c7ac83830f7d3d662188433070638ac3cb83e1197d3d46376811f0a0a170476fc6390e2d3afe6e585190a5614947208e4d1d7e391a767ce651c3d3afe1dc95429ce31cec75f8e711b953afe1dc8e230862)))) (q (q (ReplayFast.packedGroup 6 0xaa40fd8fb5018a211c98955cd85da1b54adb95cb8f2645d2ad9c36303f556be31e87e10fb21eec1dc915b2b6656bcad643f180660fc2ae3c1c30b4556ee07c9150ab5f56ecad78c3f064e3422ad7d5bb05ae448c30780a305960c1488b86cf05de18ec8a5878d0f22455c256914f2b8e0c9cac795af171d571e6108cef05523eb48a884c708f24532ae2c32d06523082addc32f0d320cac61255b3ab66323cadbcbf9066a31caad9c63b07721e343c895ab17ea31bc199831b15b6312c06f914b2b66040c082807304aa094412c8b3f1746520464355b3816603245d195af847e10ec45a885b0a5e076aad5c6d522a15266a4c8ad1066a2adaa4cc33706722faa1f8c07d07574d4449441eb836e0fea0f0d5c50c720fc431e9147086e1f643f087bb03c20b4c8979597223a0a9cad58c2083c3451c8c384370fb21f843dd87ed0fce31bc6398beb0f2a0e441c482b3063e0a9c8c28fb3188e44749768349075631742068b9b03d6078418353c381be0c221f8c7e10fb21eecae286130c1e4f0c169863d2b5a44bc05194252b2e4474ad595b307e20d3cad783270fde1fb4610894505523ecc01f80fd293156aead6832b2b1e56aa9e1c7e10fb21eecae286130fde1fb431e91872786323c5fa959b18de0ccc18d841315b6312c5d180df29da09440db9597058208dc1fd911d02420d8c15481fb1f660314a4c53c3ab8a1f84ae383352b6e56fcad093c307f60d8cac795baab93241449286d6ab8f31cc338870118e1571631e9158ab870c8462555c1987a0cbc61155bf97d62fe42038be8ab7b037cacac251020d564eac99594ab7740bc8ac909303962e0cadcc25103f556de5fc95b717d206dcad055b7880e2faaadad375097956ce3f083fb036e56c6ad783271a1210545e555af987e104461055adab5a0bb4175902eab5b407c1779158ab2f183c3069596ab570cbcad4cc25082a2e22ad3c6791ba936666cc8920ab4b094407f55a3821a3cd2ad0cbf91706104c5f5559f866631baacec90d126a1d1aacdcc8f18c2101c63755998f26323aacbc3050536006c16555958fc20fe41fd830501560b2aac9c3a125d91a6e3f087d90d3556460d9812aab1f03249e18c21157a0cc45f542ff8dce0bfaa0ec565283953a63f094e8a91309aca4443598c460d62abcc72f2af14b662d392d89d230254748550d806e113a5fdc7f517f521b6016886ca9930904a8653bd8ff2532297cc56125f14bb6a9c92ec932f09044cb4b7da77a2df2982c5ab260955c601a9570ab1b00e413a4ba988622ea2455c25d1155562e31692e0a0930b8482452b381ce4aca9fcc5af27f1255e2d7895692ab174c4aa49478ffe251aabfc2e32afd1bde39786f6aa331034a8c54ef84a653baa75c5c329d551be120946ea8471704a11545d8b86517247ec25d11f922e640388b8ab13010c9a7558781c24d8a968c5dd25a1561610d8227020946de17282d1236d560eac1831506362712ac1c9d3062627d200bc01700324eeaabfc0950cf60af2987c0a300be018c987957ba8ae0b1aabcc6250c464b54014846b0aa955de24b80e509b5533639b94ccaaeb195432b87f097f7159c5fd439d8e420e72ab9c5bf28d12366051809f061913462f788d909a155be40487770ece1fc431c9372aac306e42cf554984a617daaa1c7e70fc21bec9dd5531844a08740fe55158d12128a034c069046d5416a8280f901ee3e1aa82cfef01e641baa7cc24502e9265e2d585ec932b26544cb86269e9715847a554b98ba6175c696549f99d6138c67e4b7da57e2df495f855f1a59250607d81811281522e3638626a8eb16ec24994b70bf6086c10f85a10fc221e2a38c6ef0e2d509605182cca8371f643f087b8928309544a08089271b1774a5c535784b20412993c15503314c6e28785270a4a3c246618ef09a77363428785271a754c160d68f58a5b3156c49f948b0bd53dce12081d49edf092c27295149eb309040eb4f51847e51c206bc0d301ae20e405b4f4b8ffe53d279ac6e106893c1629c8d109d3f19dc33c8e9f1e513bfe47589349df31ffca80475f8bb6177c3af81970b013bce29685211ed93b8629085151e913b760fd85ce9ccf00bc7334e1f8bbe177470f4e598bbe178472c4ed983e652aa767c2cd061932ee2ef85e119753b2605182ca9d7f1d7c7384ebb8b66347274fc5dd0bc202942514e97846a088c0834e959ef63ddc3cb8ee09d230b7c0e880ba9d17131c7154e8382120d0a73cc7870b9d370e0fb85db0bba370a73bc687059939ce1ca8e689ce3063c9c94e658962385246dc8db09a13966734846d1dc9394e2ef85e11cee11b47894e4d9cf611b478b4e418176210ca4f4e398d0e1aca715c05d0ca2117a711c56d1a25387e280938d003a18649ab4e17848e38463ff8e098bda37f69d9874a9be7052c12385630ff24fac2f64ded879a4ab26f1c82b105e206448e845f0bfe1a826edc37d0341375e05984ba9bab18b49824dcb8bba17846e2c0af0d22128a6e1c7b50b9d36d61bb819c9b63006c0664a9b81ea131c54d40d781aa035c40b4dad926e1d2a6d3c7bf06ee1ee26ccc0372a91365e09f85ce9b1f177c2f08d971b3234446c784e51609368e2ed85df0bc22d945b784e316e136763a693b30bd1366e03d80b5107a20ba6c7c2350446363a6ccc2350bbe088c2f084e309d2) (ReplayFast.packedGroup 6 0x69c89c8b830b6a447c48088571ea22fa420f869aa273572c06f86130c1a1fbc3f68251017e0314104869b03c6108411b84d1abbe515a0d3d5cb0d9e2fb45f984e317d6093440289c70166097430986290fc21ad45fc80c9170656842db946f1f7623fc480803911ae215c13993052992219c5f88211034a069c0d484d1099e205c242805308b2168c5f784f9018257d20ecc1d9040e076a88fc4e30b6a17ba183c0df04a202fc0f1841d060e515a81ac2590fb2447c24092e284131fbc3f692d329e208dca2b81b3052200a20bdc2e9258e0b9cacb903482ef05ec10481769f87083c0ea43078fc21fb43ec87e72bca0c1a7ddc5b728de4d040ed4f8d855a0abc7e84ae385420abc7e18f8d0a5e3eea1d1cae307462fd456d831d18954066ad7949917ea567c56d4fb588da4d2c1844d319a722dfc63dc5631a61242616b912083c358447da8c7b03c21f6460386cf0c7a40bcacb961920320a9cad78c0701be5834082930f04aa2424ae04c0f9842303c5958c39100205242b6944c83c358447da8c7b03c2184c30787ef0fda00fcad78c0701f603f431c863b0c7a44e4afe93c3299e5094051823706aa05543388938abfb18f460386cf2b5e183c3ec95fd261e023caffd5ff226319c4898530fab5e0cbc1958c1909c6307c2409510a273184c3f787ed228e452489c82d722424c3c99a852f2109586e3f087ed0fb21f9c97680632a055866a7e9146ac233ed463d95af223e18ec31e8671226256bc60380df0d9e03b4307810704aa584449c95ff12120cbc19595fd2c2f30642718c1eac2318a48a391391f560b5c8909597222a0aa4b0355ffabfe0c9c1e68b5eabff2cac1e58c20abbf01ac14e55c1965630841de8c0e9f4f0acc1538fa6a2635704193832b1a0d40beaff902e9f6b3ed431d863903c20dcc63d87e72b5e301c06f9131011e19c41ee810506ea0d7c10e9610a26331ec7da8c072b5e18ec31c81e106e6184c30780fd007e023c33883dd06ea577c89894cf27860d54a12513185ae565c8989124a89b0914a265125a24a4592b0ac0a12bd1584e8b282ef2041406688e82ef20312b8e571833106320cac55c560da2e60bbc8134fb598f607847da96132c19449616b9124ac2718ec31c86712c26301e603832f06320cac5fe56138fce037c083821d04aa0f741ba835f2c23577c1db82d72b2e4494898d1310a5e420ab07cb610ad2340a653c1c307fd301e6538c21062a301a9a8c06f053502069a88080abcb01acaf2560dab5e31eaae2cfb10552446aad7d5c52b5d582e8c082d722595826144843aac0f01541f8502fa25e0b548175605a30e0b5c89855cf81c6573ab01cfb32c030b5c7d455ff85de0b5c80d55fda2e657cc17783051d92409aa9ac801048a54d2af9d17305ae44aaaeec2452bb310ec144874aab8b0cac198832f1579333e0a58149199d55963908bfaa99f089caee830886ab0d5411694ce86ab1fbc3f687e7046e0d541db4af38e021dac9de4ae3aaca2bcc18a8ae2994f0c9c1898ca6ab5f57144a28ac4a11715b477c4c7b83c2422c63d8bf52bb21f64637833315b619c464695af011e2cfc24088252a2257f2aeccc6f17ea1004199831b15b6312c06f8671191a56bc31c95d898f757cc8458c7aabfb15b464355fb8e4205249c84c7b97ea01cc1dc8c6f06662b6c3388c8d100211e4240808f167e0f7412292ad299a31eaafcc6a3046d01860318061076d57de3ff82470ada17c26d8c0111b6157ce84595f318dd57d60638028abe7422c5fa831b18960ccc56d80df0772078420083770ce23234aecd5d927c62cfaaecc801048a10ec45a8907223e041c64382510ada17b45d185a50b6e5762af8cb3d0ac22ceaaf7c56d0aca31e2af6d2cd090557ae5a08c890ac631f2af4c1e3019921f643e828cabcf21dc4669330abcb0e9c14e55e381be50c2a3bc24d28ed574e2b994caaa6b53fca9a843aa2bb0efc599508ba93218f484586712ba6575c12a95cb01be4572ae9d5992ba6451c36a913eabc30ef41e08beaa23f0964307860d26aa447a845c1e10c7a0ddc1ba863b211545760478106a117577c36a908b22ba14bc8ba55dfa2ca461c2979092abbb0fb40559456abb70fb416655d9a836323aadbc2452b6d575e58e95d5866a2cdaae9c3cb079a2faaae8cc53066a2f9aae7c0a3061157369f585f0ab97572c191833517c9572e5f5831f188d56de2b69476a6474c8c2a155af879231baad5c22d01fd4cde9ec9337117151de403947711715666638833517ed555602b83f0a8731dc49d1511fa8721b427dac37303c10e8e1d1832506462b421d1cc4706722b2a0f0c1e107463ed4176863d226e447c17682d72246183cad680a305960c1488b82a70d9e18e48ad87e10fb21eec61f8c2b0f22455c256914f22a2131c8a6867108ea57043a09154a23f0bb4ad54fb58fb207841d187e10c7a3ed4637911f086e18e43dd95992291447e31c8bf5226e1f6463787e705660f1c1e48fad167e3234aaa83909f6b1f643f095ab0c721eec7da95b69bfb37f42f84fb58c721b54ae543a38c721f843ec87bb0c7a0e8cad74dad8e421d2a423c903017b1c846d640b9817a000c05c43a385da5734647959b0f2631bc5fa86130c221fbc3f087ed08260ccc18d8ba315b6312ca7681b704a2037cacb823707f6447c1d1812106c6)) (q (ReplayFast.packedGroup 6 0x463e17282eb205544e62db8413266d44c6271911f848e2b8a837c2e720dd40d60ae85049fe70d245da4fc182920e7240dc82d10353eee120840928093ee62d0859b037a4e0a7c6c807280e22e2625c7ff18953bb69fd94f88a871c7c2a14c4b848e312a72fd0ab05a242526cec3ff18b934f62de85a098a32e5c2098c5a989753fc2b68d3c987f570c637435586aa301cae58c6f0636312a06ac63701a9307606392d2981f1c841e2874a95c7200cae485f081ab185406a4941824a08da498c72102924bda492c6150c264c9a482c56d0ffe13460bc92f30e8d133e0b183b4890b00f413a44179dda219a1cdc03d2ab1001e33d869d1232248c96d8871000e09ca108c65112610786973950e83530874971418788020fea0bdd5ef2bd5035e11f8413126503560c381e101aa0a840bd81e101aa0abc15681872032035c637831b1896037c9ab8c87100e040c0478105167e0944a408ba2825f23dc45840d7855e0ab419a95cb01be4d5c63688030206023c0828b3704a252045cd40d5830e40640f0825d0d6a0d5436780df03524d5c1748bf3138e2fd45f58bed10060934271810307361004228808f020a12f42618b1d04a212142d28b830bde23fc48088d710ae133c10880d51eb23dcc01a812f01ad0e6e80c818706aa037c0f081a905d22fd4081807326ae2fcc4018beb073610dc082825504a22c74a408b82873740640c3835501be07840d482e917ea1b3c5f6810326ae2fcc27187e7011e041410e8479090219c49138555257d0d5660395cb17e906a60c3901903c2037c1aa81a91842040c03993571872201c0478105165609445c795ff290106a617380df0d9e0414839825903510d5680c80df0d9e061c0f0862917ea2fb4228810504b22fcc271907324b200d4aac430789c62fca104c0351cbe553c1394187a03240d40c341a5835a52cca694187830e301c0f082d105d20b9480c81a504120c1c1cd82ad05420c9c1578d011796134406080fd007e037c36780b30c261fbc3f68905299e515c1aa9195046e060420b49058c261fbc3f087ed0fb2565c97680632c36470c96983d907ae00a46838b5f271a15b477c949e89a33f24acb8fc08737078480c8187180e0694104830705a20b945c7839b184230e440380df0c261fbc3f680c1018e1344a67945706aa08dc0a392d502aa30c459595c10ac65154a2644d1818e030405986130fde1f843f687d9020e4bb403192d3005208dc9c681bb186e52c460a439b84aa03f410e8c070412037c16882e905ca03b431487e701820e6c9e1945707d60edcae084d10dae303c89846d78062015434ad32b00f91346ae09195082f19c41ee439b8c52565c7e4803108a255348e043078d9e0b4417482e5065e0cac0d48c1f1712200c183824101be02cc30987ef0fc21fb406080c7073609eca67945706aa08dc606814702aa4b545918c1b0ac61c94a8085f1183a240c477854109e6168c25695208737470cacb91a0860f183c31487e7043a095407e8b231fe2470c0189597284a0fac8d083df076e477c606839524060dd41bb90fd253a09d409782b98dc2105a104cc0701be1b3c16882e905ca46ecacb919b0542082415c8c39171e0c1c3f087d90f7e48ec2db8c3e860f30ac2569223020e48ac2638479243d0ae60d4922a841303b407e8fe500aa18a422883f1243506a61979616834f51646474187a03240d40c381e1034e0ab405990190c2618443f787ed0fce0c1c6378c87063609344038c4b03521a54200820911722e8c45a85b5120e216c9ec93050ab2320cab78567191906a6637831b055e0a8415680b30c52323c1cd8401117222d442d80c9174610942db94c907be07640d4803904ee1144433886f25b6230c15c844f2356565c8c74307866a0c1c636420981be184c30687ef0fda094405f80c503c6108411b820909a10c1e19a95cb0d9e319c27182a1055a184c06080c71f1a586c8c841a5819240620c3d019206a07840d382af055a02cc80c8187034a31bc643831b049a201c625869508020c1c21d8ba3116a216c2da8f51083e318234ac7e10fb21eec3df86fd0e1e169464685672a5625520d2c3352b9631b434a8401060e2e6c12095cb0d9e319c271880301be02cc30987ef0fda030406385b5290217bcaeb890104aa055442b8237034a3d6234ad5cb0d9e319c27188030fc21f643dd87bf0dfa1c3c2d295990ace36720c3c1e1034e0abc15082ad0166406430987ef0fc2061c6378c87191e0c6c126880718960e6c200843b116a216c1838ba3084a5324982837506ee0d7c0d28c8307fe114406080c72b2e2b8c3e189410ce20d541ee43078c1a0c1a1cdc31b1896201c1268c8f0166184c3f080c91746104c2db843b116622d444b885b1ea25324630820f034a0fec1fe80c7067e565c1cd8fb918ae03f41aa4187855e0a8405986290d6a0cd4ae58c6d18e61b3c4018c6709c603245cd946f048223fc480890511ae215c49286d70d2a31442008fbb29924c1401c8211035209dc26781870921314635a95cb0d9e319c271880328de241449286d701be183c3f08c51081a1e4c62e8ff3020e447c31c91a2a23f1f843f687d92b253fce10d80fd07f60d947f94c51a8de240442b80b329924c140d58c6b18ba3144acb9196834f40640f08bf5206a572c3678bed17d620140598bf3049a) (q (ReplayFast.packedGroup 6 0x2cdc3f38b13169e16d448188ef06022d0c3868883266e0ee41df8b33069a570c9839543028e2cec279950891071c3458986af2bfd0c063ff8b4f1202245c47f88830b6a2cdc3f086b50fce44e4ab783b9077e2cd41a88b3307620ecc13d822506020ad41ff4837830e20dca4f562d843a154a41bc18729324ecc41b962d2cc6592606485cd0d5e130c23f8102ac8f1734b33562d906e4c3cb16955b2c8e59243ff87e10fb2594c312870d2c9e59a2b29d6570292477c4d489a7277559263ff96412c922e8ab23c7ff2c8e2e6ab16d641030e4c3cb26962d2ca6598ab2ec04704f2010c08156538fc21f64b3484012cba594c9dd89a9233a27cab34c3cb0ada1ffc45c9337116a169448396650e1a599e357941aaccb4eec5a789a8acc7061c1aa562d8ada1ffc3f087e718de27e45cd93bb0e1a0d3437d84f32c5a2d3c1dc8903260e23bca858c68ac5b2e6c3f087d9026616d4b16964f8802593a41bc187106e5262b30c1632b855936ac189e6ac870ecc1d8815f053520de0c388372ab65982acdc1b7083a59326cecbfb0e42314c89c8b96906f5904acd87ff048e174c98787e10d6a1f9c41b96352cc60ee41e5963313f231cc62e93bb0b660d344aa930711fe590c6344837ac82566c361856d0ffe091c2e98187261e1f8435a87e72cc60ee41e59633188e27e46338b9b085e4eec06c8b4f069a570c47f83b1028e0894441827b106e0c040d582b51b39598e0c396618ada091c605965f8e0216ccb178954acbb1afc3f083492cb759341fc9659837e0b2aacdc56d048e1f846378c8f079644e49a08bfb1746566c390963518ad595e4f789ed277559561168104aca328345078626a767061c18e4ae1848e2b849d99650aca71c34b275647ac8e314ab28c56d0ffe36b2b27c6af0f75593635f87e107f60ff413583510596008c9dd564b8d5e1ee242ec5b910b91d363a68b410ad23222b24cc572c8f05248ef5645845a041ab21c71f2a6d59060c386d306a958fe2bc9510a7d34fa42f6563d848e2feab1dc1331cfd58e62ac9510ac6f1a043595635836e10741a483faac67099c13583b0ac631a2c764562fa7661d22b16c23b0bda240c480885110ae3f0e7e18174ac571f843ec84230f75239e2b5950b0a6a239c47656298e3e2d42b13c9430f3958962eb93f90ed6244e47b8912ac471c045a855198caa19d2a68d519081a06aca68548b8d96522ab10d4bf1205587e1a883faac3b2e8c2098c8eac371fd43808746ac330f2c637561182c658443015105a20a142c87253ff8b924ffab0bc7ef0fda04640a2534382aa4d0aa7ad2f329f152fe49b94bf0dfa53d2b08c6f9076d582e03992acabff1f843ec840108261eec5a155fd808a0512afad425020557ce2d98b42abdf112c223854eaab75544aad55e1896e040aaebc26b08961be431355cd930e262431355cb9412282c3134a059406281431355c3869a0ecaae0c3bf1b59563e2dd859a830f1b1480c95e3030d52fe39281510fc21f9c4778897297d516e1a69442830f1b1480c81870d9a4c3c3ec95110af219d2a2ac047020547061ab83fa830f1b1480c95b701be4c3cac7945b140e2cfc6438c6f26e60f1c403818718ae05248e091df8ad2091c09993eb169d061e3f086c5190e15a4637818701be51548ef545bab2e563c36290192b6e037c367930f2bae0cd44fc8c6d18ce4dcc12385691006138cae08c532bc20524a2d95cd00e604ccaca8b9aab271f643f395c2830f086c1288ba3233a16d4630933706ae061aac7c6c52032037c9878bf5163a2fccac995972b1e5704ae8558f8d8a2fd43678bed09c615a45f58245100a406406f95e10292516cae6807302662e0c128958f01fd57063ec87e72b82570e38583d90ecd57063f383d9069a0ecc240821d020d56de13482672785568696a8554a97f1504a5f84f32b3f0cfc37d474d8ad6159c59e47498e9a1f1c3a455978d8a1b349878674ab2727144e49372995332a4655554f84ae553aa4cd49917e5470e8e195f2aadf101c3b687010f3955660478102aa9f15ec2fe50358aaa40d42a74c4f814e0b2a605cc4f18160c541898c24981732ac1938c0a989f313c5fc831b18e555368e28ec920f9470e17491c2a38b4714b05553f85d245c2a95c24702922ae2a58c76b035a21763ce885d03a932a63808ca8a89b052ca2651c3a3860b448b94c05980a0c4ca584c05994a0c9c602550188220f2c4995493a9261e7a5a3c3cb2b6d2c7e58f832706262d1a58fcb1f062a2c8aa58c315183d30266048327062632a2604cc09062a308a8e2c2d105d24712a4fcbf718e20c6c626549998920c6c636546f88262e82a03c31b1891501658e831b16614fbea1793eea58f0b447e4502fa58e40ba9fdc4f525294d061238bfb0e021f2c9de45c58b8a509a190cc4f064231ca73fce7f0e8d2b862b687ff0be12b2e2b785fc95734fac2f5431d863a2ae4565832706262b82565cad106362b2a55cc31d156e2ae418a8abc863b4d041948333063a311a9a0d53f065a0c5c5fe4e5f82661c0472f532b86924c1a993c163076d4c3e33780d48f4308ec3fa85b70ada524c3d052e782a2150295fd5cf28ad4a769a085ec9f1f3e2c1688f8ea4b3158c61951df990e201ca4091c1974646ae1289416a3471fe42d985eca3430d241c751978b7617d28cac21b0b3d) (ReplayFast.packedGroup 6 0xc4c18a87490fc252eca1d81db07be13ca0edc583030e0c54189930f0fc222cc45a93bb03b613ca3a4d4fd002e061c0ec83150626565c98787490b9e1e7eacd84f3980a304c38084f28e931afc3f087e70b8626c44d98bc926821c049dd83b9078a13cc5d98bb72b86076c10e94de802f565c00b8c0a83b70d446534017830e076418a930f2b2e1d2411d94fd03b654bc2d287f50f3e096435f94df062616ec51b8a4d29fa076c12c95970d7e537c0e38187261e005c38b93bb04ca00940a28e5e949b1fd411d8a4f02661c04a584a379972304a452c3c529311e7ea3681ab0f3e22941779402916b112c2248a4f2b8e28e20edd30f030e565c0ec83150e92076a459c26904d629346538a368e931afc36084010812105452e8a5b19b62ce431341dba9fa061cacb8c050ada1ffc11d8133169e16d46ce89031202083c428885702e61d240ed41d983b253ea3a4c073263d0766acb818718120764a7e9597030e1d2445983272c922e12459d64917551d260ec94fd28b2565c0c38c0504761abc0c387e10fb21ffc2b688b50796103c21d93371166169449b87b90dfa1d2245ac6af261e1f843ec8a13142a4eec45a8401258122d69878a1514264eec6ce81ab116a326a0ecd597030e07646044bad843a59520ecc1d929fa565c0c38ca32a5e51942d285bb175e2eac5d687f5048a1044a8087010ed63622651d597194a328c6054ca5ab2e30140c34ca383b2565c0c3930f19460f2c208934099471f845098a1519522eac9dd84f303d6326a279c76d08164ef20ecd4fd2b2e061c0ec8ca52a5e54b42ac85a50b76328c6558cb510020f2c2794ca3882a1fd411d81330e021e84a588ca2997354b412c87e106a20ffc1138481020d32966528cb90f430f2ca8441d9ab2e302c0c3823b0ffe15b42db85ed121622dca80890110ae105465487a102660bbc0ec4fbb8b6e51b43cf88a505de216c7dd479f882a51b4964879eaa1315ac4f854fdab2e0c7255cc5690b6a2ae2a1cc5d32872265a97ec5ab035a4bf2a64c44b2a422a02841d08305ae424a94ec5b7253a5322a7cc7ff29f153eeacb8c07030d53e62b682470b6a3bb40998b4f23be0bac480820f10ae074a279c40f026616bc27954998fea5262a4fc2e905ce4052a4cc23b0ad604cc3808836a8b708ec98b53c98ed64f22a0ed41d0dda047c1c7541d843a086c3f087e70df60df4095540585ae448a960c70d0f7540f6960903ca7fb53f4a7d53c58fc21f643dd84b70f793ef617482d1215107ae20e81ea9ddb477c1078d9c83d70d440f54d9d82664f12570c3c515c131ae4c883c5144d319662e8a57064e278262ec32b065e275244cc961066227821cec39d113222544838853126a25540ba852d0e8d30fe1a69642910745c4150919e830f598c3398186834f3ef41579118830f061c0d387d9276d061e0c3949f030e220c2b394989107061ca4c81a72cc6061c9878c3f11060efc0c387e718d64ecc9fe48e782720662441d30f030e069cb318c3f1106239c0c3824d063a4ff43908bfb1dd9239e36086bf030e4c3c3f393b318c9220e9878187187e09343ff87ef0fc21fb43ec87e71106367462e8c6b0e1a50143f087d911cd501699b840126061eea9fecc4306362f9a635c6c10d7e061c9878c6598ca59343134c6593d60c6c4e44c5d8d821afcb288ba70b6a4cdc200840516723192441c187261e1f9c0ab964d07ae4ecc1d9966527760d2448589a9110622dc20288b8987f1b0435f87e713ea27e431393b318a655ac3f389f50d821afc4fc86272766174c35a8c5d2b3630fc639870d2c8d30fe3808c3e98bb1f9c4fa86c10d7e27e431393b318a61c84623842f0ffe174c35a8b9b04822d3c6ce890311fe31cca5f890d116a31a462e877118d613dc2bb936aa7670f5ca2d4fc389ee1bea776d6491815239e2d2964a86030abc7df41a7834e061ca028b36851308fc20989330512586a0d3c187293e0c040d3946511cd30fe3fa8c4718ba314c217876d0e425672473d641030e1f6461f93ff15b5069e0d3830128b24eca45ac41f167113ce11d88b508750c8610e85fa834f0c040d38187261e1f8435a87e706420ee41e59551188e27d44fc8b9b18e610bc9dd81330b721c043fa95c3044a058c634871f2c4a239c63584f318b716ec2cf4321830e5424a7c87d9261e061c18081a70476507419096392a5e16949fe84011f8631cc62d8801087604cc0a48eec86430c842b58fc382663f0aa0ec301030e4c3c3ec964d2a8658e460581330fea08ec3f3941caa871f9c0c3964d04764c3c19087f50ad604cca0ec70113e250744fc8c692cc24eeaa7cc18729f254265cd8b9506362e0aa7cc7d9030e0c040d3831d04b258e4a8483dca7fb04cc36086bf1f8631ccb288c5b1672052463294f927fa4f327e1c7f504763f0aa84c187063a08ec360930f0fce593460593ef0fea1c044f889f927760d341db8133283a058c6344fc38e0227c441b8c5286430c8456f4b398d7e1f841a8965a834f59040c38c6f187e2e8cb0c8adb0ad6069c4f8c133048a104c2dc8933116b22cc45a885110b63f0a441c9f113e64eea41bc1490e4239fa180d641030e4c3c9d98837167e2cf45a08b310e9a0c0444196491685220e59b824d0ffe16cc4aa8901122e55bcacd8b3486031b0c59c80d9167a1ffc4c389892776))))) (q (q (q (ReplayFast.packedGroup 6 0x5462854c149157309040998ab8860f0c1c5f64bc9924e4dc4abf4bbb97762f226accbeb28ee2fca04dc09b1ab13f26287852125492e661f08b989943514c0d14c15977a31ba06ac0d50205208e02e882281ab0354497c673002d035667c80d488e705548af40d59942305406a87870fc21f643f3962b0f76107c00b8355030e011c39d94930d921b3406f95b7257e319423d857f284a189c60186df2b860a740088053003a051423991252c0624bcb02447385a20ba485491af239211cc7e44ca1994233e638880169943305467c80d50fc21f643dd841f06aa037c95f84b31941422684d918312b2426c285917c9f1f55341ee4ca5855e329218fc31f066a284a650c65f218219d260ac68127e21a4c3f087d90d6a1f9c00b8355030e4c3c388963f0d9a1b3c06f95b718ca076c60193c527c64dcc06480c7096a12bc25b85a1083e509495f90c12926570c2ac8575053a550c00e8501182a0cac1939089283a3e3a60acca118422e3c60a8c39233a2caa650c32f164632848988c18a1130abc84450c187b21d94af650bfa17e431c28b90c0aab70f241e18c52aaa30e44aa6c3a1071d550e1b481450766007414e550981be4fba497c6310e0e24bc494454d8a9a168a7f3cfe70a5e14649044fe7a3f2146c8fa4f9d9fce3e547ce85171f493f9e7f3852f0a323fd27f3cfeb0a363f9a36bc2a50dad5406005807aa9fb155c2c054fb808a2d22247c8d1091d53e627a813321ed2ffe18a8bfea9230a94a4854df86fa066aa5fc02504d605141c754a99faa450c15291928d371f843ec87bb0d361c349dd549987ba0d7c993549180aa5242579c30515e5524e3ec87e7283552463178694a8db423c0b491428d2b00c434a541182aa0682040c929006602028aed15d24ce49b42869260a2bb45742858523254d45769558517254144ae135912a9b3b19e4a0f46f98df2367266ac62f04e92f2666a8bc8a0e75834174907305ce58325d9c7e72bde153c27b937296332c645d94da7aab62cda67cc7e10fb2369a66accd5081231b2651d55b22ba2d0241bc3c5106d31aeb07856b19f12ece6518bb2977b50445d184031779266e126824513352f8e6358be299432f245ae8ca1182204cca1dd1030a2e438aa0ecb5f02662f2a7b9c1ad0b563dca67cc56716b931ae67c83cb18d5317e08e81449777317c5dd84031741506e3888766a823103c2028c6098bf103c2028c5ea8072d2437d4c1d81823072104c2db04114236846965922f12cd620784051669339e223844509052c666518245047e2c62672c353283932de65b840708262eea65bcce5080a2f825bdc7e103762dec1ff4be3996e26825dfcbe3080e104c5df4be397c6101467353e595522bda9dec7010ace16cca63534d8b8e130a997d04701e63f42147c05d051d4cb62dc941095cf1fd42b6934c95532aa4555840d15cd4b1e9d586269973200465c4aa9880e104c55452c18b522f1a8dbc24d0be144ae5bd80289bfb1ffc38f85611bf93be60f6825a9cbf15dca544d9d825214126c4c13f271134e62e784b883b30d240ec83fa9a631c841df8caa9a0b18d41cd4d03843617ea64dcfef1936480267ccc6b077e262a65cc7f51a0932de52c83bd146532d62db949298f706dcad983fa975f1c341a6838896f71fbc3f6812112812dc6402843a969b200421d4b4b979233542068d049693047c0a24a4d9a6229345a68b7a949b15b42b28d2a8d172d24526868b16962d362b08b70949b2d245268c7b16992d265d7868b169615845ac832316911a2e2b685650d152ebe5268b4d0ac62eba658c0e109b532ae40095d880e303740384ca980624cba653c8012bb93296018932d04dd328e1268241048e2c5a650c5af19f5326e0b490f896ff0874ad5415f81ba057c0384b4d96fe2d841918b4c96972dec5ae8323169530feaf795a098070874b224bb396ba08ec5e44baf99620c8c67c468b8d1632ba52dc62d07e1239e3f787e10fda1f644734a4d9a72340c1918cb68d1734ac050c32319e9027e050809f046d005ea7e8017011e005c9f28187149a0c5419380170fde1f843f687e7175e0d546048c0514b6040c05993030ace1a2c2bb8c0101921c7c5c28b51081e588c77c86fd1816300c2e0941a949b005c3ec93b714992ebe3ec93b7002d2ce69638fb2949b005c0478a4d27ca0d52345c1872a9a1a2c8e24af38d160b2a526c1870d8a302400b930f2ab2011c0c382550d8a023c35f87e10fde1fb43f3810701ba4c0c06d8c050ffe159caa68577149a2bcc1898a13142a4eec9d98c9501920f0c5d594bf12062d3a579c5670ffe09543f389d313aa4eec9d980c9018e30345c488b5169e0ee4b104a5ba61e5152526cc1b146f0c4c65049b18aee532a473d38b053d22d60aa88e7005122ce2bb933e802f061cacb8b1f2b2e005c1aa479f86922ed40ecc2250765005e00b81872b2e302200bd4fd002e59240ec46c182c6575c1db41d9802e1b040c381d9062a0c4ca7e9597261e1f9cac18b8913aa4eeca2c8c0529f20ee461f89388e9300840a244f3a36e4544169912a83b7086ca484017ab2e302c00b818703b20c5418981db0fb24eb45c441db830e076c205840103b20c5400b83132b2e4c3c3cf89b113662edc59c93ba83b7005c0c381d9062a0c4cacb930f03b61e7c5e48af3178d076e0c3959703b2) (ReplayFast.packedGroup 6 0x14a46bd40659176206430885d90bae145c29185290a5e3d847a68e0b2a8a593478a40539cb603e4b2540018736000403280530c7a02a430885d90bae148c294852f0a2e390c45d8819118e384c22e8dc71e3e38d470c8f0c9c871cfc9af8e491c9e37347218037031a53ec6c840018c7a02a40008f2f11761cfc9af852f0056148c6e68091031a3922797c5170152231c6e380010c22384c0208091031a3c7e29185291ec23d1c17e8f269c2718f4709852f1b993c2e45e88df1e0f1b542754e1381521b54b104d4785ba068a054c0011cb6145cb25873f2c4222ec46288c710e2206431b8f531e1602a47838e128153351c30a86130bb217542e88041023e00a4049848d1e5e02b4054817d01213c2e2ec85d700a6019422e8f189e0f0cc447e4e358c7a38d2000c0ed0c2217642eb85d30a4614bc28b8f072c9613b446e88df103222f49af800108ba18f471a8dcd1c8655147244f0781da18a42ec85d31e0e585c2274f07807a396e31b863d1ca9386601e86110c5238646d782f5034622a4294852f1e163c5417e8dee9c3314a42978f151bde0634a7d4dc78bb2175433c848a9b0b01f441a88e48737371c6c285d90ba60e6c46588e101f213b21cdcdc71b0a0e6c78385d90bae593a6e3c39b08fe3c1a1cdc39b1c32371c2928f6a9b8f0e6c70c803b0bb2175c2e98f370e7e4d7c2278e5b1ef217fc23a84811e3e36149f8845b1b8e232c07a96489e6f17642eb88bb103211d42409650903b025c246439b903a3de41cd8f071eb63cdc8ca88dd0bb2174c27684b501ee371a40ec39b1e0e3d6c79b85d90baa175c33c848b11a6207423f9652ac9f11c4b2751958bb21754463848b091a19e404b8f79096a371a7adc39b1e0e12947ad4f75823e00a27adcf7507363c1c02684450bb2175c2e9965709361264249919514c6343c96a96591ed614247ad84f7258f111422892c6a32b0e6c783804d08f64652b30c3cb1cfd46562fa866d2a9217dc3ea8b492329595e7ba839b1e0e0134b2b96591ed619b4aa48b490a123d6ab2dc56f1a1959661cd847b1e0d595e7ba839b1e0e17642ea85d70ba6349468b849708f601347b585091eb6047cabc939cacab204c2fa565388e259466c2964f9e3e593602b845cac9717642e9873f2c2f585c276439baabe396c31a85d90ba61cfcb1088bd11be13b41988337073558862ec85d32c41592647084ec868b1b9c1a2408381064e02b23c02d00f91b4623886d09d07200c2f7428b85460e54137828b10ce18247414f8d849a3e326f6c24300f237b2336c2570bed199e33686670c4d4ac6958829eac8b1ccc2aa54d587de5352b15c6c525d658ac185564187521fc2afcd5f925d558fe00d80e3053a4baa37ac6f50de21fc2b1cc72f0fe21bd42ab562b81c60b32b10c73f2c2e13aa964d2c907d158663fa876d28d64b243ce561791c222fa75cc6eb0dd21fc275bc76b0b5a1e62458c13b02864f7a42cc80f26151ca675c8eb7046d05c60a481d510b2215c4288897116205c421d82a90f8e0e7a393c7290e4e189a907d207241e145c8fb56118e3e15943a5560f8e565836231935b2c0b08b426f4543829615942a145f1900617c2b01c8090f7157fe23194e6abe302cc0fd45f1849613a42f855ed8d3e51fc05c55eb84fa0e7aaeec72b0aa9576627e85a2a577155461f80c32575198634284a28afb19843f841b5902215f42fc413d827a04dc21a93df046e06d4a3055c9aa6600a49ef8063061d571e6118ac7067230f2ae1c5ad09ea4a92ad9c449088a188430986b3097156ae2e482530af617da306c60d0c2e1acaad0c6830d655676334866f0ee9566e3f087d50db9565e12b857d2ae3204497151d38c6e185c34188890ce933c6064931099a70abca5f410f821e04348e94b87880e2e1a5e1cbc319a610346784cb7971230942068c12969732dc5a54bc78b6a169c5e34bdd8b6a169c5ee554384aa04fca8d81faaa4718b4a8652f98b4e4be2a7dc1f529f532e63ff8cb89a7b1ddc69e54eb8e62570a7e0c3c51f81537639b9610a8931af4a2454bf8c5e55c2a49c8112c7d4ece39893b283d71df40f545c58eee1712267c737099d4d4633293508def057437b54538efe53aa848c42129b9217e131885e96771584a914309975a0ed20bdd5eb02f657c206ac0d50612005c2409492925f010ca3b4309925e0c22368c4a5196119562ad856916750c2606a847f0fc21f64368865526721eec20f954306aa037c84895b506114df653984f514f9424606f92be8d831b0497f5089830208da67ccc3b185e159459446d181aa022ca3b86d099cb159469046d181aa022ca29808f0d021fbc3f687e719f21edc3d884b10caa18dc23c9399096e12ac2e085cd196252fc36880df030e2eb40828c650aaa4df467281450a0255f484882e5211155f64ac909b0a4a142c8834cf98fb21f84abe8cf90f7955f6aa180d5083e11fc1aa80df27864afc9ba84baaad70104b0b50cf8c6a55f2183c30717e9418e28d9062a1234ea486790910a364322867c5170a5e433aaa6c5910df5550e06a87e10fda1f6497683d9002d51de3208278a8a7120406a491b91be246c34f541d8ac633da92cd259165a158459252598ada4962618cb2b0ac630c29b8c55f185d472640195c90bdd45f65f58bf7077e2f9a892cbeb163a0f2c5fb50c18c7a)) (q (ReplayFast.packedGroup 6 0x17d23a4c3391a31151e2ec85d50a8e087410f825704a61554aee87e709be33ac68d8b6717a604cc2b587488a8f55c497187d70fb220342aa960509d5125e03a80010736174c2ea85d91a2e0274a738cb30bae3494a668cd114f2112cabb80ad045a4b540b084df08a6239c2418041186a125613e9096815b59149ad87e70e5e136424a862680eb17642ea85d70ba601d405685471a4a345c26e8cb31146151426c86c3092d228e03a80ad0bb217542e985471a2e175c692809d11b91f4645187d11ddd228e28b88a291bb136426d87e7115708b42ab454780ea151c455847511a7136426d87e1044e168a455c54700ea11d426c80750a8e11d444d85c10a8e02b403a80010736174c45584750d86175c2e98d2b09ba32bc6588325160522ae22584f70aea522c5428701151122a62e0889a9147146c6f4489f8b8234ba44dc4d909b61f84a5245718b3616743f094b48a8f02b41cd85d90bae174c68785471a461c042b8486591524c22431c1c3288d151e05680750ba617642e28bd50bae343c2bb85d70ba61764687855916d204cc2ba85471a41213e2e0859a8eff51d468a40ad8af215bc2ac839b0baa175c2bd80ad1a4e2db43808d290b962f5c09984d3079633ca056c56f00ea0e6c3bf94750bb2175c056477f901a1dfa275c5d90baa13aa3bfc5bd1a0634f22a4c77b0efe189a08bc6c310f101d608b84930bae15242ec80750ba6343c67485590736213c689857b08f62d940938748909f175c2e985d90af2343a3a4c3cb09a515262a48117092617642e9856f0ae315d46904549822e124c03a8559073617642e9856f0aee11ec5b481270a8f134c1e68c28824f14bc2968efa822f045c2b7812689a71f3c10682150f924bd2093c5d50ba6049c69a8a7900ea11241cd87011a6e11d426986af101656743dc44d38ba617542ec8d1729ce32cc24bcd33063232020b9c0e109bd049e2ba81178bae175467985590736045c69385d50ba6175c69287cf042a1f243808d292852172c5b68bd702660f2ca7a874a822f17542e985d70af2349203ac39b0baa175c2e98075022e34942e38d290e0215e469341178bb2175c2e985bb0926343a056cd130e02345203ac0750bb2175c2e984a5095a36a423a84811dc6358407a805709da045c22e40758ade15dc3a48547092e12b41cd86310bb217542eb85d316ee02b4039892913d222ec583809d103201d422e8548815b17542e9874916ee151c24b82250ab20e6c10682150f9202b409385050a5e05cc429893b0aea34d440e8c0f077253ac66840ad8e9215c42a38497015a128c113822509a5151e3a485d90baa174c10e821f0be6345c2a384d389a6027426f481d8f9e083410a87c925ed134e3f384d30aad151e3a485d90baa174c2f98d170a8e087c2a284df0736397c2ba85d50ba617cc69a87011a6e173406a825a892f1d2424b86f90b4a15641cd85d5041a08542e9856f0a5e15dc2ba8b771a6a1c0469b85cd176a2f6c671881d02ea0ee4413c3c5260e334240ec5d50ba6213c42b93cd19f515266d7848101ea359224bc81d0e9215c42248001073617642ea85d10ba612b428b8d411b6e15bc53c8d170ca6125c2a4855725aa01045bf8d7101ea2c1a2a4c54909aa08da40ec39b0a2e0e6c3e8c52f1bfd1d262b8800107361d242ca8591089217642e885d3095616ec2e0849314c6348c29785170e023d4c6a08dff1a42194c3c987611da255d41b486fb0c4d1d262ca85910ae21124000839b0bb217442e984a5095616ec2e084931a7e3bbc7808a631a46146c3c986530e0237a47628d2106d21d8437d95750c4d1a5e00987488ca7195c39786268ae312642b8462990161b722b8c39b0bb217542e984951a2e15c42e384eb9a361c0468e40038bb21754001448d9dea36f40548f2688a320442fa439f9aee149c6a742fd9c16149c7b042178a3e14b4702411791c2232a054c037001e2344227409d8bb217542eb85d31a4a118c68b407791be234a032c01d02890006228863700ca00042ec85d31e0201dc04e88dd1e0d0296179889e813b231c6e384ad1dcd01de0008f011b5218f471880f70bb2174c27688e510e24c22032c001073618dc780863d1c623bec3c885d90ba61b54174891b09d5014e46f84ec8007232c40c88d511761234001844e801f17642ea881c80030e6c30880010c6e18f405488bb118a01944638871001e35fc6aa8dc70a2e35a46b88591095a4e746a588ab1a9d003e45e88df1176231c2ec85d300a6371c27684eb01ea003c6c884ad1c75003e0078077219d003e29785d7117620642ec845d01da231c6e380330a2e231441a8611001e209ca92807f054a02743708e191ba60bf471a80a501463a2204ec8a30bae20642ec845d10e24c8412e8109087e18a43e887cf0f9a084c10a809d03460b7434b83e90c16384c329889b073d02762eb88190bb2117443888c71b8e18a428b843f034609743e887cf0426085410b82dd0d2e02743058817022e218a007c0ed001e209e03c90ce801f175c40c85d908ba09744638dc70c5200cc28b8871106a10fc30887d10f9e084c10a952500fe0a9443281a30d2e182c3708827001e024c6e98e3505fb36dc17e8db29ba737bc6ee8dd92692374a71ac1f52955386646288711a8d384e3708342815318a44948d7f1aaa00f49af406580ca) (q (ReplayFast.packedGroup 6 0x3845838233043e089c2e881710aee4f4ca6692b119a239d413e8c3482e3000437e87cf0baa083410a87c90ba62ddc0b88cd1078a03e426841718dfa180c37c93070772134403c8c348153000c10f80a18ade4b8a04ec09d0926525a04ec003045a1f9c26b85550aea1f9c001822d09ae155c00086ed044e508c76f40758b7252b49964003800615d4231801709bd000e0008003293a01d437684630a8d01d63f384632069000e96587e100060894249854d09b5000e3f3935a800301d404e8001232e000c000809d00ea0e6c3eb87d5014217dc10d821d0b42155423882fc814302742dd8000801f1f643eb960c8007000404e85d90bae000c007881128ea344a007c0750002465c04e40038002027403a839b0bb2175c0018701001e17d497185bd043e4b2c68a400f87361c04000809d0bb2175c406877e8007000404e80750fb2465a000c09d00ea0e6c001800f05fa1174000887908c6175c2e986c31a560bf426e80a1195d0006054800301ca175c2e9845d08c629bc10b844b08ce047c014804b09ae174411993850de204b4000809d08ca15241cd8075001e0bf411385a10b4a140c26e8213041a050c0a08bd916de0e7ca5c8889185e590c1c48cf5078e33342008170873f02a400180e50bae174c22e846314de085c2258467023e00a4022839b00ea027400782fd0e0615ac24640a9800201d404e8003042e112c07080a908ba0e6c23c80f9073d117610b844b00060e6c03a809d001e0bf426e80010ba2175c2e984831136136426d85930fce1fbc10f822d01ca4d6c4548a6f195e34bca45870109fa52e4a4d9593185e4f9c24a8ccc842f0e6c03a809d001e0bf400188d3073601d404e800f05fa000c2b885a50fa204b400085d70ba6111c231846514de152424b873d17b2227c2eb85d314de0834431887919c21f9ca45959f29a1003e10b847f001d085e03a809d0006124c23884d909b61f9c11680e501d24d6c0018445013a00042eb85d314de522c27e8453005102a62eb85d312ee2c0c23184f7093d003e1cd8075013a000c24985d70ba615c4259800f042e14340548d70842f000c03a85d70ba635dc054c4710da203d42a38b02801f36dc2868dbc8007027403a8001073617642eb85d31a1e000c05484a1001e13549d58705044a12cc2d0400f815211c42ec85d3000201d404e85d71a1e298c5328003094217542a48a8909ee189c33b800f1e2235dc22e8f26801f17642e98a6514c600042eb8d0f013a0e6c03a80a90942000c2a48a8909ee189c28f800f073e085c6bd400f8bb2174c0008075013a175c6878a6314ca02a4250839b0a4e147c2a48a8909ee189c33b84710baa003c7958f1508bb015c22e88cb11aa122a007c5d90ba6299453180010bae343c04e839b00ea02a425080030a922a2427b862708e212cc10b8d8b1bde37d400780571192117210bc5d70ba6176468784f9009a514c2e08b491a46056410b4a898b4608942388550950b06f401444a1800202a425480030bb2174c5328a630bae343c04e8075094213dc38284990c4d1c162eb85d30bb2343c9d593d30cd62dfc5b48d2118522bf42b580791aed1286000809d015211c42ec85d314ca298c2eb8d0f00ea153c24c86528153027403a839b01520bf617e85230a3e143477d85911ddd0bf677a85170a523d1c2c88f60815317642e9839b0152348c3808d210ce6347c614833519d9085e2ec85d30e0234843398d1f1852085c1ed9381066e2bf210bc5c30289049e20a8c768153175c2e985d91a1e02740548a6314ca01d400184830cb2000427b84eb0c4d02a62ec85d30736000403a809d0006120c32c85d71a1e298c53285490b36168c11285530e5634843808a891a45000e1cd800100ea027423f85d90ba6299453185d71a1e174423c84d5000615442a787d1044a0874117815d0ca6168c250949a8007175c2e985d91a1e02741cd800100ea11fc53185d1299a332426a8003011a010401f8b6918524f9c10b909707820bf413e8591195a2a2421a8bb31a461c043828d2111123ab475380a91b3d000e1cd8001013a17642e9807508fe13542eb8d0f299a332427b8a6514c62a14112815925aa2da400181270b421284313866b1a422c061e284d289ab17642e98a6514c61ddc2a48d230cd61352001c5d70ba617646878a8502b20e6c03a809d08fe533427c85911512348c38087051a4219acaef85c30bb2174c5b480750736175c5ea81450266425c6f48df51bde000c9984a898b820272542c39b000201d404e847f0bae174c2ec8d0f14ca298c2aa95dd0ca634843808d2309d712642e086a9097113563808d20893f522c26c84df093e08b4b228626892f089c26a85a2813b01d42ec85d50bae174c24b84eb1a4a345c04e85478aa2153c11687e709bd13ae03a85d50bae13ac2a38d271022246a2a3c5d70baa2a142758d290e020e6a275ca85092e01d41cd85471512118c2754a89aae21cacb164a8580ea228a473d3e10db9134e2b584d2892f01d42ea85d7092e239c54288a31a512a162eb88e70baa0e6c24b8075123620443808d269237175c2ea8cf32a222c041998c2c91cf01d424b839b0bb21754109820d0a8e118c2a58ceb11ce13ac68e95711022565ca8f82530bea2d9c1dc8bd30b4a04cc61383d9082605c466348e780ea125c451c80d0b8e) (ReplayFast.packedGroup 6 0x1f2407280a18ab215d42bb8d2116d204cc05040e58ba6000c2ec800f17aa119c5328a630bae343c00080e5042e05644d895dd0fae1f9c33a88e70e2d085e23380030bb217542e98d1714ca298c0078bd501ca152424180730bae343ca668cc900022da40eb82170e5634842b5881c842f17642e98b6917aa175c68785d10aaa0874116822f0266134c690875d25f655ac6ee41d7878230a2072c5d90ba6175c68794cd19924f4c3358b691a4204cc580400f800617642ea85d31a2e170c00740ad82b20096127819a801f000400185d90baa174c68b85d71a1e119c00787cf041a08543e48a6314ca009410b94530c4e1ccc2298469015a155495d83832a6102b6531821714ca514c31393d316d2009437e85590aea1c5c6908423040604b4050d66119d90096a2982170952012406185c525aa1c5c2ba92c6801f003c00080030bb217542e98d170986009466e80a1083a080a050c78303720e0c1b883fa804b175c2e985d90006343c53180010baa345c10b846714ca514c313873303721f342e88213041a1f2405083830402549c1108afd19da02b469187a90eee1fc463b9373004902b620380f71b49028634986fd03fa080ca98824f08021ecc5b48ced1a461e6c4a1894d114222dc1f3843b067e0ee41de83b31991003e00080030bb2174c2338c77001e1a4c25c82e90bae174c2ec8d0f14c6175468b8a6528a6030c06592d50372174405687832a4213e407280a107020dbc1fd40a19c9e028471840e58862032c0618cf103e64f7c62794ec815b17642e98c7726ea011c7278e311c420b8471681f3014314ac6e6400f8ba617640018a630002175468b821708ce2994a298627001e011c2ec85d318ee032c06185d51a2e514c0dc8a6514c6175c6878e55095e509c2ce941309f2337416680291c420a5415b8cac801f000400185d90baa174c68b82170372119c5328a630bae343ca2980c30196189c63b800f095e509c2ce941309f20b34014829519da009618a8cac801f000c78086490bae174c2ec8d0f0e7e11a445d8f191032116a001c0e50006003c07281d7004a02b400187d90faa000437e87cd042608343e485d70ba6119ca5b849328ba1eac43c80a117b21c5c697821f045a39ac3ac819d19ea02745b74281901e202c38b40e583ae009405680030fb21f5400087cf0bae174c2ac8757296e124ca2e87ab09b221e40508717043e03942a2954517b216046968d2f270611dc00a892507720a2467a41d7a8ea00960018025101a075c39d80ad0002119c38b40258006075c14085d50ba6175c69283b90fb21f5c2318e5f004a2ddc37c88268503075c00187d90fae000437e87cf0baa083410a87c90bae174c1408d2508c6003c72f84df0ab22ddc07084d101f22c1a140c0010c72000c40681d70e7602b438b800083af000c0eb85d50bae174c69288111a4d075e0eb80030fb200042ea85d31a6a1d5cb0741d7800615bc007417184b217da056c0030fb21f5c00086fd0dde1bb405681d7102220341cf855902e21f5c3e785d5041a1f242eb8d2919e6349c24682810bae175467983b9092a122a1cfc00303ae203440880ad00021bbc3eb86fd0f9a175410687c90bae0e7c6948cf31a4e117433685a5091a11941dc8495877e510c665448d8baa175c2008413080e2f5c95b8cde88cb1e74a318b4c88bb175c2ea8d2719e634a400086fd0f9e08343e4848b0e8a24f445b89330826101c5eb81eb19bd0e7e00180010dda1f643eb817083af02b400086ed00061f643eb85d50bae174c692817188c60092056c0010dda000c3ec87d50926028626c849710f1009645584de8007000c05681d70b9605c400180a1015a075c1cf80010dfa11943f0845d0bf6086c12b848d2986167c3769383004a18e4a45448d8f9e175410682150f92175c245963b16d9122e2ea85d719e60f2c5b644678c720002232c0ad08ba17d42fd821f08ea137a22ec1d70b8e02b21cfc5d50bae15642b592e30bea095c2de8b6c873724dcb0d42fd877e0a220ebc0ad275a02b40018171015a51d405080ad000617542eb8d2919e61e849db8b6c82e317542eb947517ad02b6050873b000600042ea85d70ba63494056817103ae2f6410b87170c8618fc24984b8842f1bac376956083af175c2e98d2f0ba216e46a281d70d863ae476f41d78bae174c2ea8d250f9a084c1068d2b1a5e1bf424994150ae23384376840d0e2e075c3218dd682e3000431c817083af52cc9b641718b4a028439d8001015a000c2eb85d31a5e175469286fd0e2e1bb424994190b86218c6578bd919c21034b0c82b718f102b62ea85d30bae000c69280010b8217542e985d71a4a1ddc2498fb90dda15c2054c1c30f060fea050c0a10bae000c2e980ad17b252e400087111a5e02a400180a12972174c2eb80ad17b200043888d2f0b7229c43858a6f0e26522c2ea8d250dfa1f34109820d0f921e744a5885b0926075c43c80e101ee2c0a056c0a10ba6000c2eb94b914de29c42ea8d2500021c4c385948b14de29c4249945d09b211942a440a9882a31e2050c003014251d448d40a18baa175c2bc94751a4d027620980748007000c10f822d013a02a405085d50ba634d4395857526b502a604e8003045a00042ea85d3015229ec53c84630c7205c42ac80ac82e3174c2ea8003013a02a423180eb1966)))) (q (q (ReplayFast.packedGroup 6 0x1e4c35d8e9d0c5a0bdc2e28f251c3a3a3c1e992d7209117162978e0306fe3b5417b80370f26569a2dec10904be1b84086860b102e0a1c79a459f8bbe51f22b8c0df2355153606f93570a8f204ca9784b70db91516319889289ef02cc7a844eb9492275c1e48a6889af01047ba44d5885a052442243e587ca0e5a269c731069a0eda268c77d2c3d12fe30693988943037c9e1830d046e1b34aef449f8dfa1ef21a1c6e107c20d0a232c62f08c9125e7f390be868b04541a2449589761984261448f9946369a246d4a10171122e285852320f1119e8fb92070a32430a232c03505ea219222ec6170c1e19d20e0c1c12489116e30d86130ce9114e30e86150ce9105e97f92cc87cf53349a884ce87ab10d440986c50fe10f46219815b12820e7e39683b2873320040a594f52c210af63fd87f507a10a5614a87ef0fba10d436e8354852b10c41108229086a0a5420094671d0a0e641698d6f188e311475283e1080a3a645ca83632be20f5214ac2951abe3b0ca3383991d0a0e5c1178221086610d415e82d505a20f547178e9906fe0dcc6f381991d4a05a41ca8b44857b10d4a338399072e0a546af82a917c90a56a3383991d0a0e5c21a95891c5e0a841688be484a7094c88592670a324a82129d1050a4a143c9304213848a092454f41d78426075c77e42139e821fb411a87db0bb6177c11182130952129c6e08f7108f63d8c08286dd01ee1b54582855b1615084e79682131ee211c478b8f41098e1fb43ed85db0bbe178436e86d507ce3442109c4b508e23c5c7a084c7046a176c2ef82230bc23704082847f08f635f47b180f50425075e0eb8e5104a63ddc1c28cc31c1a14647a7420d84be208a0ebc2951dfa11c478b82951dfa08347a084a91e5a075c2ef85e1098e31d410682951dfa12a47968f41098e0af42ed85e1073e0f9e68f847b0ab63d8a1cfcf41073e1b547b8439f852a3bf425a820c857b0a5477e820d096a1fb43ed86dc852b18d401e81d72ad908361068d7d057a0a5477e42bd841a11fc6be429584a63ddc6618f4f0a1612047b142538a5e145c7068cbd1e9d085ea51892884272bf42ad8af8841b370401a81d7055e03cc1098f2d012e02dc10695628427372c74982090c6a18bc77e84a71ee1049e17d8126841b177c2f0805500ae39320ebc213041a085c0eb8d7d04a63bf431a87ed046a177c2f094e3061e0abc2368f1700ae0fc407c8f4083af075c23c8f1683af094c77e81d704621fa41738dc11e820ba47b884af1e5a131c39f88bb1032231c7158e7b27ce026c7498687284a0b9476d83eb06ee0eca129c20d096a084a0ebc1d7042f0b447494215891e1cfa0ebc1d704270b9c6e041d783ae0ba425a8f7083af3bf40eb852f1eed075e0eb8f770fda08d41118e0d041a1a1c1738dc1014607cca71942529560c3c1ef83eb096a3a8477e810727ce1cfc1c988bb0212384a106c2e91ee1075e1728eda838349fc28b9278824f025409386010bfe21f415e412784e6049c433860525b60af2093c41704e503962d6893e813b16bca53408391ee23b203ac4350d9a1fc2007c3831b69000e120940a8003176400080030baa01d400785d72cb5000603a8559001e000c00086fd0f9e176410682150f92175c2dd856f0af215ec6748d1316ca0f2c14a8e7f0e8e2f44096893d04a655cc0dc81ff116e34442008b7080eb003c00180010dfa1f342ec85d5042608343e485d700ea343467580830b4a049c68e80e52ae2346c2e48bd30826027442e846516ce04b41dc8159274d049e2e3800e81cb095c5b38253013a2f4a041c5d9000617540078ceb0bee17d412c88130e922bea03ac0010c72003c0e08083000600043e685d9042608343e485d700ea0394674812717a107062df9548824f345437e85b9013a104c5b295971a264ecc23283bf1989039600086e90dda1bac0078553044a316a03ac00f00ea020e40685bd0be901d6000800f0e2e20448cb400f800600042ec85d50bae174c68b8d0f14c62994007808308d611e423a807516d20394050814126d103962ec85d300060004233800f0bae343c041846908ea01d45b4815901ca154c5318a650ca6175468b8549024d03962eb85d30bb2000c687800108ce020c234847114ca298c2ea8d170dda189c07284eb0e2d03962eb85d30bb2000c687800108ce003c041846908ea11e403a8b690baa345c5328a630a9217443ae88b3185233b411092fb0d920c6c65640758bb2174c5ea86fd0f9a084c10687c901ca01d43888d22824f12642d14075824e01d2072c5d90ba634842eb8d0f0dfa1f3c10682150f9204cc14a856b0772075c7028cc906e24c1a050c1c11509020e2e980030bb2003c5ea85d71a1e000437e87cf041a08543e480830dda1ba430189b10a9e33245b48575073d020e2e980030bb2003c5ea846714ca298c2eb8d0f0baa345c00080e50142085c0ac89b10aa257743eb871708a64f4c3ef84f90c4e170424c86a92976168425f87bf00520ddc04195e8842f17642e985d71a1e53346648bd50dfa1f3c10682150f922da410b839f83ae348414ac1330ad639fa10bc5d30bb2175c68794cd19922da40eb8bd52bba057409982170eba377210bc04d028902862eb85d30bb2343c37e87cf041a08543e480a081cb174c00185d9001e2f542eb8d0f00021bf43e7820d042a) (q (ReplayFast.packedGroup 6 0xa8417d86d5000d002e01c8e9d0d763d140058f5f00b6380c1b8805880b7002c7af80391d3a1aec28a8f4480b3144c7b4400b80723a7435d8f4500b23da40058ed506d2146c701400b80160a54259800b052a36ec02d80591ed200e474e86bb1e8a002c14a87930c56146c701836d1c8e12946ce8f2480b300e474e800b052a12cc1b78dbb1c8e12c42528f6500b23c9202dc4b11ec900e601c8e470016013c14a4039886210d401c8e8f28ce3744aa38f651e4a36ec02cc4651e7900e601c8ed500b20e5c218843507c20bec622405985e60b647b294671d1d00e61cb822f0466088411480591c8e00e41ba8729072a0a8c0858f6500b60bd416e8dbb2a8e3a3a085c0591c8e0e5c1108229045e08cc01c83750e520a8c1ca805b28ce0b44747405b88662f9a01cc00b052a08647b280390886049a01cc05b1b76016472382191eca519c74782db012a002c14a8e0300720e5c08583771ed223f431988670b7a19fc093421980b636ec02c8e471c0600e41cb8431086a4c2417a862f10ce08647478dd105920b1c79286770126110c08585bd06ee3da210cc0591c8e016c6dd839705f624b2093c4a71e49016e701805900b6042c1bb8f6900160a5429684b31ebd042e7238397045e08cc110822908661ca41ca82a317cd016eaa38e8f00b20b44723405980160a5411782330fba088411484330fd60e041bf83730e5206743b3848f00b236ecaa38e8f05ae12d47b2405985aa3a3ca3382ef1ec9002e11782330fba088411484330fd601647b2800b28ce3a3c085812700b60e041b98729033a1d9c16a848e80b7016c74e81271c06042c05980591eca519c7478431044208a476a81fb05be072c5cc412780b23d9400594671d1e0dfc76a822f0466088411483791ade1ca2085c0591eca002c9f88dba80171134005810b024e0e0c04c41279c8e01647b294671d1e0b6c731410b8016391c02d8e9d007a18d402c8f65086210d476a821905e2049c13b886f1082042c7478687059e024c05b80f71e79042e178827710ce042496d809507c20afc17f93670c123d1479283470dda164408585048433391c02d8e9d1daa01647b2800b007a11341cb822f0466088411484351b760264a718e8f07c20b64145837d0e51049e7af8e47001600f431a87e504520bc413b85110a5621bc7a28e03108254ec74885a11c3a3a3a005ce4700b63da410c800b1daa0e241c7803d0a8a21bc42082f100b23d942188435024e3a3c34382cf012602ec05b81c701e61a5c0c58d74824f00f42a285291ebe219c96d82f100b63a7402c8f6507c24d9c2558f248017016c74e8f69007a18d402c8f65072e08bc11982210452519c74782db04ee219c084852f1c060dd4394839505463cd400581268433391c02c8f651b76097c76a82190a523d7a12fc0591eca10d4a718e8f00b63a7401e82d911f60f8443392db26ce12bc792405b8d763d1402d85171ed101661418f6900b23a7402dc6bb06e23d1428c8e0280b30a0c7b480591d1e016c440882104be391c1c08ed507c20e5c1178233044208a41c2837b1c061ca408683950575097e02d92db10ce01646a38e8e80b7016474782831ed2016c723825f07023b5212fc67b072e0b841f0826080b7016474782dd0c5a00f413b886b123a016c059844d04da02641418f6907a60b741c18ed507c21e5c17f93671ebe3d1479285912a75016e6dd805b1c8e00dc316954b2611059e82492db10ce4c2202dcdbb006e016474782831ed2016c1c08ed503960e14701405b85c60e5caa9883925b60becabf405980b200dcaa38dba80b3016476a84350862374479282831ed218b402d95471b76059c1c28e4682cf025c17b86792612507c433886f118e210424880bb0b061034a9d82ff1e89016e02c8ed5086a10c46e88f251c06551c3168dbb05ee025c0e58e4080b310d42188dd105063da4349844d2a8e01642e287b5098101661418f69086a10c46e88f25072e551c6dd83431c060a142008d43045e08cc21382210452071c0fe87b506ee1ca41ca85d100b20bd41c08e4680b30e540868097006e19e4316843f04be02ec41c883f10860424463860b102e212444e892305761244372876f0dc6016c02c827f026a562c0d886bd02ce0af49c84285886a10c46e883431c060434aa38dbb08020a0c7b48693089a0e5c26087b50b8a17d414382850ba117d621a84311ba23c9404b80370c5a10fc1cb825f280117462d28431086610d46498c99192a17243b68c97049a531a2e2c43108490d0e14183831ed10a0e316843f072e097c6a18431084e10d428b8f450d763a7437085c51c8e00f41418e8f1ba2551c7928dbb0cf2025c232930905ea507c433886f0f121e34463860b10821b94328864f0c9602dc06988da85070a0c76a85c51c8e00f42978e030a2e3d1435d8e9d0c5a0e5c33d82dd04ee219c96d810906863cd40068eb286870e5c1178233044208a41ca83750e510a0e2e28e47007a145c7a286bb1d3a1b8437e862d0d2610fc1cb825f0fca10c43ee843508021e4c17993210f76219c4358109123a562c7928e1d1d1e19ec1f083430c160a0c64e45c58a2e3d1435d8e9d0a5e380c2948f5f0dfa1a4c1cb822f0fca08cc3ee822104520dfc3dd8ed50b8a36ecaa381f51d1e0de41f08729072a2ec22e2c52f1c06145c7a2837f1daa) (ReplayFast.packedGroup 6 0x48dc25b905894c7111422592bd24152966222844b21c24404288910894af293452c8a5714bb0ab4153911a94af296452b8964890b18d42424a5992ca278c3398c6494af4f6c529c3270349293e39683b0949b56246734a4b87b24ec243fc11507c20d1c43f936691a3131ca8688d10dc925969ee896493f710dc42749659496111c2248e6322d6459c8b884c713f621ec46482b513d625941928a069497061c2228449249e111c922925709b2131c4fd4a49806218bc992827294730b9c68248119022513a180d5c505420c0227bc4f7109d289e35c86b714d221ec5104a15888a1124225924f0a2e4a1a1d5c3ab00fd27e63ef87d50ecd2756404941a851f194414749b3842239f439f4999888a112c84d92691323443428c92a292ef28d43018a76929b1114224894d12661abc4b7c5cd0971253601184450032112406684bd0d5e24ce1968a0e913f008c22280190892139415a8a6b0d5e12e444f84bc85c70b8c39148e7885a10bc50848db8eee008c22285cd0192125246acfed25d24952464c447089232c244fc5cd0199170635785c0913b1564abe484f834a28544ea831313f1208e2e4881c8b83111422484b88ae705642b942b5888e112441141a58b82253452e81a5109e0ad452b887b1492184c3108447089227e421286b30d32082e90f9223098e48aa0d2c84f0b82253452e82b514ae1fdc43d8a490d6e17644d986130c421114224844b10c6293c0d6876b0b6227e4359869929a6252c4a1885b097a02cc7ac81a514a6082c11d890d1322227cacb8a58909f25342e08a5d109e26ca15ac5c1129a29744d982b5109f10544fc42b5929a22742e089b30a9a294c1209409056a297406f8449089619cc52c943113222b9c47f88a1109e51ac52788631471213e1208ae71202245c2db87f9088a112484580b311911536362854c8f57235447389c08b83213c4a689b30f56294c2d582410b8221ec52486930d5e295c35b84e323911eaea2c889c8b832274a2c89330166294c4a689b30b6a090443d8a49088a112425c85c1149e1eac98288571202255452c867314ae138c74147ab913a037c46d89f9129a26cc21a8445088e10042048a3901aa0c3c13d87ab020e076c9f1848304463fcc4c88751144e251c52c47ab81aa009c00f861b0032023c9ee829d028a3fccaa8834904561eacb208386929b15c444e44c1888a112406485cd098125061d4829c8ae7111c22585730aa124f64cc8863131924ce2228449097924b6517860314e124964b4860312e5246e3ff95f70bd225742b0888112e5225e44b94fe91fb23f45438803151923f63fe87ff150523ee5478a4714d62a0454889a3146a1adc3fe842b036217640698771048657ea473c8e7151523de27284e914cd23b64d68603136d239e2d58a8091b7008c31087e10ef23b3a445c4490896222a46ac8d50b6216dc53d48d5937616a44dc48d38b7216cc4dd48c9aa52534a459c1590aa122ae2ba88a98e5657ba44fc44708961c8438f8a270c06292a44ec9f912de0ca44ea4893a8ca008c22280190892033425d45bf8b7e2082440c447089605642bb8550909f293c3bbc44908961ddc427487d8b86208243dc6cf088e112407584e090cf089410e81fe90cb1114225883890bb111c22486c309c120e694f92650a2e4aa2413c44508964a7c93285192211208e36184d8904306e4a61481da8ca56ca3f7cbb50ef20dc43de47eb849e04fc0ff47dd8d2612e23e8c349073d1f3e3b593f90fea1c0447a9626836706cc09d81fe8f9b1c7c1e5950b1dfe1d1a3e4d1250c291ed68c791548f374b34a6046c18d822b0a3c6cc89192244e45d24789849e53c23bfcb9b06662a9a3b7c40727791d667f994bc8eaf18fc3714749a4ae4a6429790f88e8b277c4e5832313a51c3e34086830fe117462e883548e0b15b40a483c529ed1b061968c1e8ba3406400b828a88d311a439b86c0866f174419b833515311bbe18194851ced1baea5e846c8dc74dcc313868706191b46194832d18451aee57a8ac7064e2b7233fc34908490a0637682808b27164c2cc84ba8beb17d4595464fa90e094411b8105017e4b4a21fca4d065610fa325c5910b9d192634086872819190e193832f187118768aa82e720b1185658e8bf317d62e0c5fb8bf90ada44e2305cb5f283a3402300c2c50d925032094c12925fd17de8b091770a32423a2facaa106662d7a2e8ca9516460ce459545c58e121c3c31345bda27e0ba4901458391b253622a2c5452b8d04f6127813d033915162a28337066a2bd22a2cb0f0666341a248d0d10922432429190d689231494293921c89170f5c966443fa4b233e2213c5670ab630ca20bd1f50a1a47e21cac3952216148c88843958a4a14bc955436f891641dc28b907e86db247434f4343861e4bac987963685e31a1c17842ff95e2158457642fb94aa0cdc4b6415d888e11a40ae855309f6189a15fc3e110f60afa178ce770592029c18742db896e07fa15ed0cf0e7e0cac65042bb91b2572214ac2ad219d0a2e06f830e822f038408b42878d5e1b72142c46d09050a0e32d827684ff1a1ca12427782ae577a136c40105ca56b2130c737264d097e0b78e6c8433015410c422f882e11b210cc2ab1cc1049e322827882170a749bd80670619016e2c8850480b315743a540398b620692003c2dd0c5e))) (q (ReplayFast.packedGroup 6 0x146c28c924895f71114550d0ff0a2e437201cc6230c2600e444985c70b761c5c53f8afb154229d2449d52f11252bee01c9465001e009c00c8573028a15bc4cc4af5888a111c877851721b12a8601c9465137e0ad4534881309ea2a845738133276e2682573c4470892112c87990f7098e43aa550c03928ca204c013801915cd2a26297906b03ea43ca513c57302891fde28b907480732a242e38b031522282c20a8aa1034a28842178a890b8e2a442dd8a7f0ed617543fb8b030b4a2a3451386130c421114223844914161acc34c84bd29a602cc4a58943007222b4486823b27f21c644d095d314e92a86546832f14152a262228449097656cc2e5c0230032172ca2c80cc950b188c30986210c36572c18a884e94f3005c26c40e1888e112407049978ffe265a29dc44708961c7c29d4a6f8892112c48695370ed62ec252cc6230c26188430d844708961c7c39089950c06262a50cc9370e8527e61e49138925b111c225871f0e4224b23fbc7f70fea2a322ebc5d70baa29b24f1d465151d24f6a9795b2924b0f2c65348ed8892112c49e48a990261b72445c447089628a43018a5e9023111c2258924901b218c523466d888e112c0a5814912ed17e63ff800f088e112c3a38f4b0a771c844bb4521888e112c508860314311146223844b13b2180c4e74257888e112c38f872111d906d69ec884e83530f2c427400f835215640078a5911522d9a0d4c559088e112c0078551043a06a4af787d70bf229ba007c55903521144336881104ae14840da8a8b11a620345418b71001e1fdc10d853b298629ea406c6730cd906d612b85590352114433688110a4226ec0da84450896222c53d84f50b5e497c29187112549003e2ac81a908a219b4408825716e214844dd81b50892112c4698afb0fee0f6c29d8a7b2986166c11289f9001e2a8428592308a77095c2ac81a908a219b44088bb30a4226ec0da8447089613d4b12853b24f519b622881a90ab219b412b8b0b0369095e2ad81b58a4226dc22881a90ab2188c30984490896278c53882570bf2213c0da87f30faa203411f8a750b3629dc38b8a6d082616e43808fc92961278e29089b708a206a4222844b169a16d44f18a7924be148c952838507060dc45a2923094f314844db85b513c62d3422881a9088a142c286926b070a0e0c1b88b452431278e0d4844508962a12290c45103521564222844b1042278ca89852114da29c42d38a79150b4abc871850f24bd29e609f84508a4304fc2ac81a92a262084222844b0ab64abc53d84f521be148492f49e388a2278c09f855b0352188c30984450896157444e8a8727421c5a4f1c451169a56ac53844518352156431186130c42186c57a8451132a29c44f1951317a1278e57a8451136e188430d86130c4626540d48027088a0064225814502664abc871850921bd11460d4855913c6114458249e397b21564542845a835306a42ac89e315122c3c5418a7916de25e2587cb6d0ab62c3a544c1a916da2c1458749e383522db458789e30ce62a245ecc99d0aca2a1a544c5610ac626824f1c6730ab229e4544884f0666278a544c1a916da2c3c4bc856112fd278e0d48b6d161e27742b089e2950b553c54241a983521564acb8a8883532db458781a9016616945ec8b030b76171c53f884f152206b411f93f9082650f25eccb6d0aba2c3a5ebc9bb1ea229025b6c559115257bc3f387d7035212dc36e845a961f213c5b68bd715ea2c3a5ebcbd714ee2f642e38a7097b32db457a4bd796da2f5c57a8a7097af26dc20987fb0c42186c309862316da265412285a50ab2009c222801908960514099909b296216ec5364bd18ad629d25b6c55913b2339c047833312e5105e20b85230a164822270c6e710fd06a60d4855909c2156c5a68a5916cf15a45b34b4d8ace29d257ac5e30c46184c310861b160a15a44ca44e1909e06a4339855b0ab222a44ec833514e5038607084e083532f4457a8b4d0ab22a240d48b6d14e906a62ac86230c26188430d8447089615ac0d4899497a315645e88a7114df22a452c8a6f150d2f462ae8a870ce62a0c4ee8335109d2ece214842f034a28725d8ca7b10c629025bbc32512f12dc635b86b914ca21ec50e4b6f8672213a57acb4d0aba2bd42ac8a88950b1114223952d15092db622385590896154452c8445088e120c5d6939a96cf159c4d04a89a9262a225a6d54f088a186c22484bd2b2e4e62580c339064a2c0253cc445088e29e25a2c401109e104c53b871107b60e22587c5c914e12c2e2ae8a86960b156c2af899c960717244df4b01834a286257dc413109d2bd62af89a095cf4edc0a24aa1888a111c22592150a72484254fc2b5151d2a262228447150b4e6c2414a79811e120a537c56b1339298e2078a0494b3111c22588b2835357bc2a887d70351295e16882e720750dbe52b836f14de298c1be8827888a112c52c88270a2a14ac92e4a6f86de29344b28445089629e44cc8865272a0dd41728445089648bc288921686df2934222844b14de0dbc8b091770a2e460a1b7c96505ce29bc53c8ce7004e111400c844b1332062c0a281f506de419253cca57088a112c9074a6f94ae29bc53c8a85070647ba542ca4d22860b944b24a7994ae112c537844508cd29be1bb8a6f149a45544b287b505da12dc8c04a6f92ca0b944b282e905ce) (q (ReplayFast.packedGroup 6 0x29ec51785f10106039221dc3e900721db421d89ff08164ef4126884e89ab111c22586030bae00e41f487f50eda188c30980030e2e10ac224870109aa29c44968a7b01ca13d4456928b24fa24442668b7114ca0ad454144d587d200e438084470896180c1c987f50eda10ec53681b113fe102c9de879d049a250c0d288a128be148221dc5d707d200e497c843b0816280221dd2f90e3e1c043fa876d277a1e74125824d128625d40d295371192286c35e8a6087d306ac0018039088e112c4e083e90c0629dc4118a8b25f221f454043e9807210ac00181ab138213dc51a83e9151616fc540843b07be56ac2e49465127a23ec4c0443b8baa14ec00784470892112c43d82b514462a3c26a87fd122223c42f888dd14ed0fa61f480030356270427b80390a7610ac2e987ff08762a042d392f914ee170447f890d0b9629ac43d85c68b971af451181a50806283a1f4c0030356270443e83e88877000c0d5887d13810fa60018a350356270401c85cb15162a041f487fd13c50fa621d8a2309aa06c42ea84f70a7610ac00787d31222229c47883e90be20adc53b856f12c910ee29d887b034a29ac1df86b9115e10ec12295ab13451ae62ea84f70856243435b89e28b97000c54085d5146a06ac4e084f7007214ec21587ff0b4e4be453b85c111fe242c48685c7116e06941df88b88b8f135451145c192aa091c44089a289ef112422587690ee21cf454041ab909e00e400185c103562a2c120800f0ffe171c2f6890b116e101445c83c913c9135635e86b9153e29aa0d5c0390006170426a81ab1002213a26ac44908961da43b8958f150106ae01c842b000617042e3853b088e112422581ab14d621ec15a947514462a3c46e85d715021ae427b8a76835700e400185c10b8e14ec2e58a8f112616ec54081ab144606942a68933130106ae2ec81ab0856111c22586bd01b21f4c48888ad127e29dc3018573146a268c11d84d48b971b4c22d45c78892112c2d285af0b6a2a042e38a8a8b8316e42e045c7a986166c10d87d50bf51706311861300061c5c01c85c1088a1034380844b2752071c1ef84248b831db401c87f5081a1c043ce894b10b604b49e6884e80071ddc00144f7922624fa198d0610fee41b2001c00305c7111422485c70b9612ea001c03905c60cc453d8003140113064a6897480071ffc007844508921abc27b8975097a130425c80b3137216940d58409000513de19681a5062e286a198c2e300720cc449686af0ee2175440583df0856111422484b9097a16942e680b3109e20045eb8855285a2432198c6af088a11244b785a700724be43ff82b50ee21754215800f088e112c1988257136a26dc30189ad09ee06944d586bd121a23fc4aa82471102260a27bc7ff10210cc62d3800f0072265c48088570d5e111422484f685c700e42238449089623f41718a8314fa4be42d38a730c0628c419885c1034a287c35e88dd14cd170600783bf266e100c5034331888e112c97c8a730c0628c439087710ba6169c215800f089250e448689bd11fe255412588dd11b625f2171c2e3109e0cbc50042e391fa10ac01c8447089617543b882e3125a2dc448888ad0b82211c517860314e213d404e8330908f175447e8b71007224b448888f1121a213400785f114e20cc4440899d078a0524a2d43319376188c30986210c36236c4bc8331140917c627a92e68b8321ec4648b7714390b8e47e8039001e0b8c2e088c90be21adc35c8a1725f2169c0d2888b10230efc42393d88be323f417185c10be2138c46487710baa10ac01c800f0b4e17a447f890d11b6095c120800f0bd2240442b844508922b8c34984f789ee12f22f8c8c9085600e400792f911161c84a1c88db136917063b885d5085600e4223844908964be42d3897310221c842e0890d11fe246c27188dd12e1170635b86b912e221ec4b342e383621dc4215824b09d24b6401c85d51602003c2f8890b11fe092c223844b05c6256c48687190aae051c42280d101a617024adc6b70d721706445887b0a410b8e00785f111fe1c8448686b70d720b8c19c81a485c7111c224844b11ba285a01cc039150a288201cc039151a188c30986210c36069419795ca807300e4543895b001e10f4224844b0da617044318777148a2a443fc897f0b8626fc1208b4f081a06ac47f8cb5253a2284171946a92ff00e454385c10eee2a443fc844b0892218c522800f088a20844df8241081a1f7465a45c1909e1704548897f00722a1c53f85a7001e11142248a0b0fba2bea2e0c5c112ff29fc4bf85cd137e213c01c8a870b4e06b453a890110ae1abc01c8a87088a112425e8a0b0166103c7ac4a7580722a1c534c00f036926862638af492ff00e45438a7f056a29a400786230c26112c38b8a910b9e2c0c4bf89a109ca29d427a92911466160409f8ae696072a4401c8a870b4e003c2228449019212f43498a0b109e2bee3fc841127b24f04a694a33888a112c92a852f25292686223844b0c0628cc01c8a870b4e0ad4534897f09ca2bec4d0929500722a1c15a8a6912fe1394222844b21ee14bc92a49a180722a1c519800f025a04fc4d08be32a552bee15a8a6900722a1c7b78901122e242c272824b01a61dac3fc85a70ba611142248afb03ea12f434987990a2e04fc92589a10b12135257dc2b514d21114223844915f6) (ReplayFast.packedGroup 6 0x148605a84c9085620841f086230c261c5c01c8447089616cc94092a5098e174c26ac5e909ea2982264c445089212ec0648520885702d400180390e02172c52340b58842000c01c85a50b9202d438085170a5e291c54581b7083a10ac4d1824f027e2b9c0fd8a6b01921da2215c53b001e111c22582470cda2554481885111de05d42a083c512ed02d62e4842107c2188c30987170072003c223844908961324951927d098e135405a85810a6e23744458a6b14ca10ac4c940b5807604b4223844b24fa131c00792a3038e184c3108445089205942e38ff5032e125c2ea9079097a025c07b80b51076237c35986d309dd175622581f913f648d22e3c447089649f402b85c720f212dc953862d01f24ba22e3c0970b8303d46cd44d58842111c31186130e2e112c264927d1eae003c95181c70b8617242d283e1088a112488381f520f212f404b80370d2613540b2818d1fea03d402b8d9a8993170c2e4842107c2188c30987170072146426485d709ea1752264c5c90b4a11142238449098e3c7487781f503ee12f49108693036a2a044278411140106d626480010b0e13d40da853b151629dc3ff93a30b8106d6000800f0fea3adc4a58943120e24340da892c884310842e385c30b8e10841f086230c261c5c01c8445088e112c35c870115021724545873d2486131c53588c90ed30ad44c084e9151d1cf638085a5088e1124225851b09ea29dc46e843b134229aa35cc6230c261c5c222844b24c610842e38449088e49242eb84f5007217242eac5d5056a17a22eac0390baa17a6535888b14be299421588811325175622384490896232446e89730baa29c22ebc4470892112c53085c911920ad446e8a7b12ea1756274937c8b8f10841f086230c261c5c22284470892112c41085c70b9649ac92492630b0a29842e9c2b52b65172e0db80390e021074a938521903a2604ad9889f151510861f086230c261c5c01c8445088e112422584210a42171c2e58701138253242d7925f248e13d42638a7711ba29aa2e5c445089649ac9318585137216e4a6445c78c46184c38b8003007211145238a3f0e0216b493545218c46184c38b80030072111422384490896218c44d8a4714761c0492444218c46184c38b80030072003c013844500321124225842124c649743808a471382218c2e7857b028a268c09990de8843188c30987170006111422384490896108492485210b9e218c51d8a410b7f232415a858f92d613a45214521801e111431186130e2e10849348449088e49240018039004e00642dd84f70b1e13d44dc857b028a1484476458f801e11149348623004e184c310861b003226dc2bd8145132a148609990e689ef111c224844b0a6e23742b9888b14d626d4452899288430f8431186130e2e000c01c80270032111c224844b0e02146c52388631502173c27a8a7711ba15cc535814513410f8631186130e2e000c01c8027088a0064224844b0842493492987010a26146c52383e121b6218c54084f514ee10ec51385ce8877111c2258603146a003c2e4813f1516268c2e082470cda0f149f544218c46184c38b8449089610ec210928b0a220f842e186230c261c5c225844908424a2c28883e10876172431186130e2e1124210843b08964a2c28883e10a3243d40fb922503ea111c9388f33001e4a3422284bd0d2613540c789fb23f913560008039088e112422585810c06237426a87f50a4224b453d84f714c9148601c87f50a42262c51682471d6e4f044aa452180721fd400080030e4210ac4c988ed09ef132c9e48eb688571c8421544d5801e2a2c4d18a350ffe091c41b44218876188c30987170072003c223844908961c043818529142a145c29783e124de43cc2e48421027e2a2ca8689a30b0222ec29b86030b82206451a89032662225a21dc6230c261c5c007802700321124225843b09ee14a450a85170a5e0f8426a90f289ef10ec31186130e2e003c01380190892112c945928d0a2214641f090f509ab081c2e7443b8c46184c38b80030072009c00c84490896218c52389af0e0216e4947928b0b76146452090f5048205144408a3d0e3e4bba210c4490896145c54443e98902040a1f0c4450892112c92892890a2e4a3a1aec7ff0bd10b3e22284490896492c28b9282840f15ec0a241b1836e10843f541ab888e112c51e86031449020e06a86dc8007000c0418823010600e41f487f50356003c12b884f080e06c44c183cb048a5824b0d41b18006188c30987170362003c2bd899883630fa4427840700721c04311861300061c5c1ef802700320514212800f0af648e2041c083035600e41f489bb0e02234c3fa876d036226a420593bd0f3a081c96441b1835600e41f489bb01ca06944d582b71351020e1f481b110420b3c53d85ad01050b3e0d8882100720fa4311861300061c5c1ef802700461884222844908961c042d980e5182213540d2835d059e479c8e383e1247a07cc25d442b878a58f20d8c5a50b8600e41f48083109e03963b6824d0edd020e1f480390e02020c26a876d0c46184c00187170856111c4968a7b145e17540d8843b0b1e13dc54182b514ca039426684c924ed03963fa876d0856243407244f7925a1fd40078b71121e24dc440961b078a267221dc7f511ea03964a1956f109d020e26a83e90072003c21d8a71125a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c3ff814f02a214f449b8207036a0162103c00f004600642258a4d252245dc26380cd042a025c83b41b5890200e4225884f079206d47f68033075506d600f841f0c42131c0da896912e20d2443d908c836b007c223844909d206d415a84db1462089c7f941b5909e007c3c381b483831bf401c87ff001e23bc38f8541028e14f429b893711d202d400f8787088a111c224844b24ba14cc2c0812d1466131c3a583b90902066410f84db109e25c40dac94d11ed0536007890300721c7c3ff8a18816b0b8c00fc14d016a007c0e08a8a816b05340da89c1003e2a2c10380b50c46184c38b8027088a00642b989a3028a04cc5508ae6836b007c0a68823151505360a680390e0202d431186130e2e003c0da414d829a00e438087f5003e081c2ec80b50c46184c38b8003088e11242258a41176624b44318a7b1d6e49dc4a18a6f099a4a120a6c449088a05342d287dc835f1124225897510c625aa0a6c0390e0202d431186130e2e003c0a681af036b07042b79298835f00e438087f5003e081c2ec8003001e11242258a41176624b44318a7b0ed61e744a48943126e29bcb0d86bd143a06941e489dc829b053400f86230c26188430d884f082228120a6c6230c261c5c01c8701064a15bc2bd81b4803f02d431186130e2e00e400784470896178c3ff814d077e16cc1ae8901122e007c301820d0f9606bc3ce879907ae1604192420d801e00e405a83bf0b660d744818937029a1ffc3a141af888e112c301800300721c643e5871f0f3a1e6451e83250692510c2c0401f801e00e405a83bf0b660d7448189370006007c0d78a24803f003c01c80b5077e16cc1ae8903126e007c0d7c721059e586a00fc44b0892218c0078039016a0efc2d9835d1202245c0a687ff145a1dac3ce801f034a10444f7401f8c46184c38b814d00721ffc1df800f016a16cc1ae8901122e3adc3b588ff11ae240c47489071216081c2ec801f087a186c223844b11ce0a7c50886bd01b251eca2489110912121c38c871f0e361c7451588810aae262c0a38247108a16240d785310a6a4694316803b04190efe0a68039001e02d422584490006291c4318a810b4e0d7448189370bf2188c3098717088e0b3c51a860327f629da167c3bf109d053601c87ff0bc6081c2ec80b50006003c22284470892112c38087030dfe291c29d88631502169c1ae8903120e23bc1678487029a28d421685f114ee0f8428b85872482133448843e1889611240018a4710c6081c05a86230c261c5c01c92931466173c21d8ae6829b112c2248a4710c62a04007843d088e180c1a48a7709ea49cc2a091dd08ae053442f4325801e259452682f32305081e10380b50c46184c38b80030072003c222844908960c9492d92952532144428c929b15420f843fa842b14762994431835d14c2173c48081f5122e12f43498eb68857111c224844b09b6136446e8227045a1f842c085a3031a063c210cd890b9d0f8622384490896291c535886311ba2a0427a8a76864b00e43808a6b10f6232415a8a2313020c9454742078072070441184f68383081c0dac0b5000600e401380190892112c0da8701148e29dc4d1886310462a040a294f9138106d605a86230c261c5c01384450032112c92d92950a321444550929b0b92051205ac6230c261c5c01c83e1084202d40da842f085613242dd81c1098e13dc1038003007213544dc8a8108b623b226ac6230c2600e4310861b09ea29dc4db899508b71e844274207aa9e116a0e0c519001e009c2228019088e112c0e0820721dd1326210842b0a3210bc0da80b507c2188c3098717000600e40138019088e112422585cf10c626bc52085bf1476131c8778145110258a451e442b885e06d405a83e10c46184c38b8003088e1124225927d098e10ac2e78863148228ec15a8cb10b1d10ae01c842b0842111c21786230c261c5c225927d07c2131c00792a3016a06d427b857b0896009c00c8145220e00ec2f180390fea111c93e84c71eae169400185bb09aa1dac264858d11ea250c75b8f0b26bd13564dc813311d913263fa8001088e11240d6876b136a260c12b89b709b2542c35a8d948857111c21786230c261c5c225927d07c2131c0da80b5000600e42248a471382218c2e78a81035a10aa217c0b500721c044e0844b0892000c5238863150206b40da85cf084214bc28b83e10c46184c38b800f004e111400c84470856131c5738207038110ae4e08001088e112427b8a6b14ee21ec65884db09b2288c4c080cf0fb210bc11e93b7134619b447941b5816a10841f086230c261c5c01c8023088a111c224844b036a131c21584d509921c0428b852f14d6440c25d8cb12955132605a84210c46184c38b842b09aa112c26492a489ab000c224844b0f56234c40644c9884202d41f086230c261c5c0da84c70856000c01c84490896132451d886309a91326223844914f110ae31186130e2e003c01384450032112c21584c90a2221941038c108993003c013801908964a94951852b040e441a215c6230c261c5c00780270032112c29485170a5e21941039102836b111c22581b50a52145c93d41b5888e112c21540b5816a20740da442ba4fa144494041b5816a1324215882107c2188c3098717007211142238449089614845d98a7b097216b4ae18693254a29c40da88dd09a9) (ReplayFast.packedGroup 6 0x50148ac414fa03e0b54891414d85a20b9c81b4147958e2b042b08ac281c318d436b40d987f60fdc3478ec881a7584477f854281a3426c4ac889d1321033e001877d0f02199a04ec5230a1a497a02cc51f0a3a142493140278b5e16e42da8d368047415491481cd21990066120823f047a2bc2007c3370be9000e4278003001e0cd44e4400f98ba000e02c80230006003c00c80d1004e0364518897d019e0274a498a73133e2a0c0a8824702f2213444a950f04fa287c0d28327140d009e06880ed004e4e6c00780030afe0ca44b2402781b2009c001800f19ce15fc2bc80cf01a200640118a731506267c3928151066653dc0d2884d143e2254af54027800601643398a308033000c0398ce70afe01cc06880d301b2267c0078ce7000615e45418247019e016466788c90046009c222801908961d6c3b28fe7092e05d40a2885111b6240c8d18a8e81a703644cf807912f903460698002816b01e47ce405980060f64223844b0c0603645398059133e052c4f0884f016a008c00185791506201c19991df12fa26f41289417000608b406f93db007102d600780030e760dba02cc0030ce6000c007857f18ca2592011c059000619cc001800f004615fc4b288990006008c2bf80b5001e29349ed8a5c816b003c001857f14a62592011c02312ba2dbc4cf4059909e000c04e867300b10276001808f0afe339a02cc023130a0cd44cf4023800602d4a498023013a213a011c0b501b22324011816508960e4c02c884f26fe09141e389e108a227444ee84e325b246744ed92d11349016600780b501b223240b280d1034a0f1c9bf89e113ba279435b805881a302d4068800307724f6c601803881b319cc00140d1816a0594001884f078e524c464937f13ba0344069c67313c1034600786b709c6120488f8965149a54fa067c8ab000502761de809c816b02d44b089c9019e0cb40d240cf862e273205ac003078e069433983a28047213c1de8023013b0f1c4e74023909e09141e38023013a000c1dc83490fa2051c396879f089610a42248863001e276c4b089e50ff61dac05a89dd25fa16a44d2841d27ba27241c484110dfa531a05ad4930005027642783c7065a2722011c84f078e0ef4011887b013a034c4eb409d909e0ef41e389cf02ca213c1de83c7004621ec1dc800326fe258433980030e5a1e7c4f289e10d6e000c007949313ba016689886991391008e067802310ba273406c89d6804701641dc800300464ad404e8a1f0fa20d2406c8225149e299c07087e115e60ffa04ec323065e27aa02cca1101a203644b488c9145100e639683b4803f1fe42f64003807201640d4844b0892000c431814d00b2027412380390ffe02d4007801f04ae06bc704401f8006007c848833f00b2027401c800f029e000c00f87792c6a4ddc4f78969065a213a0a7c2470ffe1c840a4839c8007053402c809d048e00e43ff8165016a007c001800f088e112c4d7814f0eee173451f85a712aa240c4288937036205d409688270b02108c29b88670356155c39087d70fbe127c3a341b180b206a401c414f80b2000c0a4814b0355053601c8059109e0f2c01c809d0ffe01640b280b5001e111c2258b4f120624dc8ef9481028e01cc67385810aae1c643a5409d909e02d40da80b50299016602c80b5013a053600f884f1192236c4dd823f007224b400786230c26188430d89dd0792298c655409d813a00e43ff800f00b2007c46488db13062d3c4818937048202d43bb81af004e00640a28a59088a111c22592ef0e96426c2c0860317c5027600f8059013a213c047888100721ffc46488db0eee02d400781af27b2240c49b95c1029a28ac0ed8ff2829b02d400f877700b2232446d81af109e093401c871f25de00e438f80b5003e1ddc02c88c911b606bc3ff800f14d2240c0a689370e96213c1e489da829b13d401c87030e3e02d400f877700b2232446d81af011e03b4007844b120623fc47788e9126e23d429e85410e96051c107814f0772458c2c5812d0a664ba47f684c709d5027602c801f1192236c0768777016a000c01c800f088a112c52089af147e263404e8a3b0ffe2d3c440808f120623fc51e88ef11ea1c7c29e895716a21164263870311a9016600f8777016a000c01c8445089601642e681b1148228fc4b5898d013a1ffc2d3824b1102497c4aa8a3d12061c7c0a6852f027e440a0d8c01f00b21734011862129060b2c0d281b112ba0cb44c441b18362007a02cc01f0eee02d402c81af835e169c2da89b8835f26ec2d78a7a80b300e402c81af016a213c0dac979066627720d7c00f0ffe25545a7824b12bd01660da8059003e1ddc00184f5035e213c1968a00836b06d4103409d803e1ddc0018a3f131a13d44408a3c80b3240442b88ff11ea240c00f8777016a000c01c8059148226bc51f898d0ffe06b404e88810b161f2c51e814d038214bc7b9884f081e27ca02cc059040f257400f8787109e0ce44a6899e80b301640dac88112e6213c19989d8829b24dc01c800f0e85016647f88f5120624dc477801f0eee02d401c800f0e3e15040a88059133a26ec53d8a2f013a1f143a1801f0ef2006437e841f07ae0d243cf83890fae51dc3dd4059803e1ddc3c3800300b206bc42784c1067229f202cc14d1206003c47780390e3e150410788ff11ea162c2c6867d0382)) (q (ReplayFast.packedGroup 6 0x108c7638ee91c663a6c74386e705b1108e238847b1e523cfc2638f1285bf1454288820100fe139c0f982df08e2108c6fd8df7098e37c2211c47f0462088c026847b1bb6051216fc5150a22009c35781f30f6601fc27385a50fb6176c11585dd1d8e37ac77587ef1776138c5ee4201804e07cc3d9807f0fc608ac6e584af094e0ff47438ec71bd636ac1b882df03a22e6474d41f3804e16943f187db0bbe17742f087b903e6198425380210a0208047ae85111e1108062898200804f01fc2ed85dd004e108c2d385ad17c1108e2ee85db004e2f7c2d98bda83e701fc21181f30c36139e27385af0c4107ce79c851303e518862ed85dd0bc22f4c2da8d168c37131c30d85130a1214447908f6d08de3c220f9cf23197a07ca30dc5c30a3e14a40f98cbd1e923c3c2378ef08b873d7470f8f2089cf176c2ee85e117aa169c5e9442388463cec65e8f4303e714b40f944238a263d0a0f9c5c303e506a6284851109ce381a03fc1a90846330c03f8ee11c0e1424700407f835201fc21183770c2708c4111875b272612040cc4423884606a42e1852d0a5611ec78445c39c3614a4273c47b1bd5108e0d48ef31c3607ce28f8e06835306a403f87db0bb6177c3f481f306fe108c1ba813f0706170c3b38b7d09cd170e2d285db0bbe17742f0847b0b0219cc33885c3092917d63b38b7c89cf36fc1738e4a840314a477841a980fe176c0d482010b5a108c64542018352176c2ee8c80835301fc2ee842305c101fe2ee807f03520804170c5b30b4e3212100c22b0b4a01fc0d495270bba16cc2d385f9065a33fa0d4c1a90402139c1708ecc89cf176c2ef85dd18f213d464042e180fe080430d84110b5a176c2ee8cfa840306a42d28223045607fc65e8f3a835301fc2d28223045607fc65e82012a4e184c2738ed30352176c2ee8c811a6e104467d41a98bb617842d68d2319160b8479184c71e1e06a425a8ef10a3a11d42fa41a98b4a06a2170cdcb095e3a341708f5489cf08ac2d2952700fe184c2ed85df0bba17842738d1709ea343a273c07f04561694a9382230402030c309861b0bb617742d685090a26144458384e71a66188c31084c70c4e12d477b84751dc9189e2d284b908e211ec78946238b4a17742f084af094619cc65f8e948c433b2c7748797096a3cc230dc5db0bbe177469784f51a6d184e2d385dd0bc217e42728eba8bf316cc584407f8456169411181ff197a08043f187db0f7e12d43de83850bf201fc30985111ded184e2d28223045607fc3f187db0f7a176c2ef875b027e160216cc2d910fd01fe65e85db0bbe3bc47a48e450c6a00f42278ebf08ea1d6c24088c51d6a3c3c2c08d73106a015c0b282b100fd17e6284851d1de117d679485851e9117c62b38b4e8bd3091469845d98fce1f6436586c70b961d9a2ebcb53162a101c58b45d58d4e1ab41f245d38026006c0558091032242222e6c03f2929172e389870b07c9172612288011261171e2e386730b922dac2b08b648b93158c71145c79a1e2da43398ce483db07b497245c584d6099c4f693b9130d16c62b2944c81af16c406b45c38976130c24e86b28b7f05540cd458d8ef613f4ab041b98b8606e42c6455f8c6e1aca036c655167a157c63c406980da01a22d4c6710cd60f920e1c1c30f06548428183fa8b1f02bc34882ca8b1b09449da458b84964ef22c4c3ff046e0c0c9f641ad849e08940fd80bf018a0552097c0c92b71035e0d693d7025e035a2c3c2e91a0915fea9084ad10c5007e48688ff003d0a3eaf3828e8afb196c13386390eaa4bec75c868f07c9072601781c88af719742be413d8ad613d43e64003800604f22bcc0030dc515ce001864e8a93000c3ab4543800617122a0c0032989135e00184d68a7b000c2a4453b8006194a050c003014114d600195c88a67000c9a245318006521a290c0030e4d13de00188b089d7000ca2544db8006567226ac00328211336001954288e7000c23944c9800644aa260c0030d35127e0018c1c8913000c45a44878006522a044c0030111116e001951a88b3000ca8e44578006540a228c00328c1112e00193348893000c9b94447800653a2222c003291110f600193e08877000c9dd442f80064c4a188c003062110b600193588857000c3ba442980064b4a0aac00302a900a6001802887cb000c31343bf877e4b0a1f0c003086a23649a194d88577000c04582bb02090f5617382e920cd0efe17382e921010e761ce8890875718b4974439d91c613ba11ec23d0979027628f809c86df18b446842cf8c4a0b3a1aec3d90fa10d6640391b6867356041f24213849a084a19bc5db07a90c960de95d88647028ca6a4001800237e218fc00305f206949ef40bd878202f218bc41d18f50bee3ff8eec85c71fe47dd42cf8e620d6215ac6af26990a7e1de953484af2004ae0423fa7ea3ed211ec4c30b86128a10ac7ff255908364058286840f266c5288247131d070606489a6836b07040da8a55034a0be418f41c1834a0be43a241b5863606920d8d583034906be0a587f9079a1c7c48294f70f2a4fa20d5c2ab223506960d281ab04ce09a4adb933d12f625b41978962835706bc0d589d2835f06ac0d2833913be099c134933c835706941338269267a0694adb81ab12f60ccc52a41ab834a56dc19a82fa835311c425c41a59426279c19389ca82a3) (q (ReplayFast.packedGroup 6 0x840eb82d91b2612dc72b83ab089e03b445d8817012638d2098c0bb077208c42ed85df044604b40cc85808177009c05d8345026211ec7194131868a0b7c3b28381004e02ec6c98d57068a0b7c01081d70bb6088c11585dd1ce211d471b8057084e18b43188e571cba0ddc3d88edc81770d1416f85c1017604c43b28e710c6a11d412e8057084f4e4c0b2850705b303d4974425d9be214bc28c8f2119863c3a098c38105be0d1405d81311a923632098ccbd1d7e36e428b8dc881770d1416f80bb0eca11ec7388dea81770e041a282df0b8202ec2138dab0042075c2558ee9012e110c018825d1dd603d423a87651dca4e4c02b816509ce01ec098881a817702ec23d8daa817702ec23d8f02817700c42ed85df26120bd4437884b10820b640e380bb001a04d40b287650b010b6623d802103ae176c2ee8e7905b1189e6e58e87124e3baa16cd30910d6247431782d928423a1c33c8dcb1dd117061c0802103ae35342e08d630c4712946b584271b0211946b645c18b82188a0d1c8c510e20b9c0d14623868a0b7c6a8818f0eca4e4a2e0c52f0a32361c6618d7287030d141c082df0042075c2598eeb0eca39c4283cdfb0a323cec661852f1e850e061c084231ad6009c71e802103ae12cc21181f31dd1108e01084ad03ad0e061a2802103ae12cc01384750702358c7198ee500ae03e465282e908463c0a1c0c34508ea009c1c08d571ace18d401e84c7089e433c15ec8c5117a21c446f81a3057a0ca42774381804e0b7c1a28e9701f21d9423a85590042075c2ed85df0bc207cc71b8057098e2be457e8aff096e1c7c3ff874b1cae24ec1d58907048e17b21bec2470e3e38421a2c34506fa3bdc79f80271c9600840eb83811b7e141c2528f288a0f00840eb846509623d9a1c0c37d0b823bda1becd79004e392c226848308aa394c15290ce868b0b7c1a2837d1b0e1d7411885db0bbe088ca6f8b7c86fb0df42938d5086fb32f42868d72868b0b7c1c08507004e00840eb87e304621f6c2ed85df044617745be819b027e0dd41be83450b9e397415287bb0d5e1ac49d88e808a0f1bf416f83810042075c3f187db0bb6177428383750c4604fc2e787bb09621abc35884830cb219d2311c2df070218862ed85df16f9141e1c082310bb6177c11185068b87184433a450783362df21c0c381004e141c3ae8e5c8a0f00840eb850706fa142425284b309623d0c79c8dc908ca3dea283c3db0042075c283816b0a1e4c6c2598d3b0042075c25984a5046a088c2f0875d0b863ce47a181011535141e3ae8e1a8703009c01081d70a0e143429384a50966186c1c08d8d1bf637dc2328e64870300841c081d68c37391465e8dce8b83008425981d68a134c6c2838f091c36142c65e8f5c8a0f4c6c291850d1bd632f47784381997a12c479d8f551e4611946dc42df844608c416f812d033208d4118822304560e04754847b0e5212142878eb4890b1f6c2ed85df0fd2330c2fa43818a323ad4661852f1d810b7e0138e291aba00c411a82310bb6177c111822b1bbe0b7c39483810b02059423d8ea908ea3aac24282af1cd912164168869055e12121c0cddf197a3ad43ad847b07023b0216fccbd1d6a009c71482df0a163aa216fc02103ae129425884b31d5e3af46d084651d610a162728c18804f009c142823104460b7c284955f033208c43f4850706ce0ecc49c45078bbe176c2c08b7d1eda381c2ee838b0a0e146c7a445098ce618f411a8223008e040480c4385802a4d3a16fc027050a3b0416f847b1d520e142978dde870b32f428b8eb48703145c75442df804e0a1411a82310fb6176c2ef822304561fa43b381a116fa1ca2013c50919860a141c286131c0e3d2401385191ded009e14283850c26009c7038d7907023b5c1118231033200840eb8235045612cca9e8dbf02023cfc0e582de8a13191401081d7050a08c42ed85df044608ac2ee855903422df41c283810e22173c02381fa89cf00840eb84ab1dd2025c2e08eea884f008425881d6850b0de401081d70462088c1b084e7050a11ec0cd84b10c7a1fb411887db0fd21b741ee93b1076d0a1631e804704460de42738361046a03fc142939307ae109a280c6a70db90a1611885df04461fa42f0819b07ba0a141db44278fda08d421344e7844608d49a380ff07b21fb4213d3cf061e0c72211c021096e075a1a2c5db0bbe4efc2138c3a85bf03d454942dd9d5208c43f483b31d364f9c739834485b30b741e9420185d20abc5244027846a08c4111822b004d07ce15790ce839b14e499841a981ea085a03fc0f90d29009e3948d7902d2381a010c1f3004e16943f187db00421efc03f85150a1206a423d83831c0d06a603f85110a2a1f8c01387db0b4a00843df81f3070637aa03fc7e3004e1f6c2d280210f7e07cc661807f1de214ac0d4407f83e6330c013807f0fc61f6c2d280210f7e06a61c18e0080ff07cc03f84e719863b8423e8d731e7606a46dc84a91e46131c2378f0e835308d42ed82230bba02cc0e680f502022ac42d38aae804301fc27381f3198600840d48ef1094e3c8c79d84c708e23c3a0d4c02703e61ecc66180211da601fc2d287db045614ac70087ef0bb617745dd85a70b6a2f1c5cf84031771008601386a903e61ecc03f84e70fc608ac28a85090a22080416f802103520e1408e83fb059a) (ReplayFast.packedGroup 6 0x44fc15091908c270a9c15691188beb1a34251459d8a7a1682067c431019e040224dc49b0b39001e8dc922722aa466400392368bc306fc0dd80288b0f0abc2c345df82d20acc04045dd805a4ca20adc15b02550f0e97884af022d078613e83c303c1176e10f94508ba710cc0ab80ba8b9b04e40a0831e8b83095406f80ba8b130f5c6c4457da70e1a1c25e457b80d6019c05d41a9806606a2093c043024d15ce2b9857b220e14a486f457b8a22144c8734573a876443a29cc6c310f21374627450f8cb64f9c36d844707ca1cc4080450981d64d8a283c56b262d139e2b687ff181e4bcc38244a1815602ea188c63706225682242c485094205bc0b5908489433eac0b68f8a890b51b47d8402180421622034c02100d111960109494889700842e64443804215f2216c0210af5109e01085d287c300841f0442380421bba210c0210e1d0f460108788800700840014381804215ca1b8c0210ea106160108184868b00842504075804201d217ac02107a10bce010963885bf0084afc409f8042027a16ec0210de90af60108eb884eb00848e9417d804205f212fc0212ae909760108ba8846f008437942358042112a091c021024508c6010947884570084988422380424e2a10cc02125d907d6010888883af008421641cd80424bea0d1c0212605063601093328233008408c410180421fc205dc021046d0296052856926e10296592855b165100f626380571b0a13ba002c00d000a02da013c02104ce1e8c3d486a927160f92010c0bb007a008405280370c6a068c2274021843202940108d8d1b0602ec6df4021843204040528027084611e40108df71be2131c0c690cf057a1cfa0c6c219004e56246e74021804e08c40c68021007b07341114021804e08c40c6818b0042075c2ee85db03ea12dc2e78787197a029401e850b219e0ab475a403d814a00f411542318042075c2ee85db03ea12dc2e78787014a02ec0e68223007a08c4115cf671d3e08ac6ea4231814a11342ed85df16fa1c44284422b85d23d9a111c219014a186c2858e4a84330294292852f0a3202ec7b68cc31e910736ac480268203040405d8f3e82cf018ca15413188263e32080c0a5089a14242858cc31e75029605280270202120477b41018a12009c11885db0bbe088c2f08cc3014a3bc40808dab08463ba4098821908f23b940e685590a72067477584c71a1e059c2b38d12839b02940e64219814a009c3af8ef70262062c98d8dea8263029409881cd81763bda098c5db0bbe2df405281011b56009c01081d70bb6177c2ee8711096e173c78181f91d8e562403682f31c6504060598cc3014a3bc401382310bb6177c3f480bb1dee04046f584791dca04c45be837103160b741d9889127ce23340e68e688263029477b802103ae330c778802708f23b9429c8dc31d8e1d7475481310ce6363c77541678042075c2ed85dd0e22365a098c02103ae370c3f185df045604c45ac83710e220fec5ba840716a904c62ed85df0ad233d41e38c2e8203029405d931b1ded02ee2408026814b11fc013c02103ae029405d8d63004e12cc6a640bb814a04046bc80bb077208c411181a10fb6176c2ef87e90bea02940808d791986142c6b94027814a009c010862303ad040601380bb055a029423d8d63219e009a052c0bb004e0ac486781671dd6009c05d82b1219e059c0808f090c6604c401081d701ea029425b8daa82631a5436b80571cb1029605d80270562433c0b3803102023c24319827510d624744378841106604c401081d71e0608642118ee90cf211d40528ee51d8e015c7368e6703f21a540b28deb0d2e03b471a42199e0636ac31384bc82cf11ec098c0bb004e0ac401081d70262433c77b84b30962129411a41318fd202ec1dc87db02021d9c118822303421882080c0bb004e0ac408082190262433c77b4131826202ec1dc802103ae08c42ed85df0bba1ec43ad85cf1b121602098c02701760ac40808131043200840eb8dc30bb617740b3842303ea173c3c380310bb6177c23a875b0b0205948678ec71e063ba47728eeb0cf20bcc26380571bc639b20b3c02701760ac40808131043200840eb8dc306e212f46e590cf1d0e3b1c7818dab02ce3a6a10cc02103ae12c425284b308f608d2098c101004e00840eb8131096612c42528219046b3d9c7948dbf08ca3cfa10cc0bb0772184a098c0bb004e0ac4867810101760ee43098ef6820304042ac802701760ee41188223034200840eb8cc3056200c42ed85df219e04c42598471096201b411a821904be32ec17a8f1a846b02ec01382b1006220b44348cd51c2a143c7aa41319de2143c6f54101817605bc05d83b90462088c2ac81a10042075c2ee85db0fd2177c5be89d50b9e07d411a86730202003a013c0bb0772009c11885db0bbe088c6ab81310342392c0b7825d0c362df42858e3308e219cc71b8e3f0a72368a12ec0270262392c05d83b90462088c0d084850a1e3912098c0271aae02ec1dc802103ae08d411882230bc204c412e812d02d2066416f846f0966129471b8d93020238f454d8e3e85bf38cc3ad852f1cb9097609880270c361d6c23d8e5d0a2e38ca098c0271aae02ec1dc802103ae08c42ed85dd08ea38dc22080570262373c30d939308f605947198e3f0a2e39741b88e2504c6045412e862d1cae1ec4210425d8066)))) (q (q (ReplayFast.packedGroup 6 0x143c22383e5034608c439881db036e0334008829c873b093c44743438606028c13f8435036200fc031802903760fec090842301fa03341e8809085b701c405286c501c21a1c17382e503620b6c9ea962b25d6530481982c1044e0a8431b86db04620f9432b8659040a198421e8abf065a306216dc071014a038417282e70db61b1421a86370d0e06c432d83e5057a417c16e905705b6433c82784b10a26416a16dc2e705ca1b6c31b86870362196c1f282dd20ae08dc8208115057a417c82a86d306520abc7c193e70a1e11e41c99375087a0e7479a420b8362082a052c0712b5e037c17382e503620b6c1a1830f261e005c22494930e124f14a18810307d22eb4819848108f2577415080a485b703843438071086a06c418286370cb61acc0eb8674858f028c13f830501be10d40d8803f01fa0aec0dd842308520484aef91790c1909b600b875d2789082e1a1830f0d62005c22487092789075e29081d683e705541e841c98f520af20d6c5e515f905362f28d1e81c30b44172814d00e210d407086c528124fdc99e88d9044e087c03384b52362064c0f98fc4832706c4a6c844b08a20b6a070c63705ca053403881b12b5e1924a0693c3002e0366b1b865f0a864f12038c0e1035a082c18e8c070206076c0e483ab05a60bb47d9912f22e6163c05182c722da045c06c8193098e45a4136911d055201c21d5c31d180e19cc00b81c90dba204c602820b03b6040c60480ed01c206b47d6915922a20b5c891858f01460b1c08b80d903260b8c238847504da452c8aa91170ada01541d541c9863a082c603810301c2538c0e483fd05a63ea488982a90c450ff618e8c070416040c0e480e11f5a445c15484cc83930c74105810329c613cca15935100ce0ff2038cfb3223a015407681b122e6300c0ed80d90d6e4594024847108f645a403891811d1600a4467811d106a072484946b786ca0fc43189186851b0154019807d105620d443988c5051a17fc494420b81c21adc18e808f05da11e4240820b180e2c7c07d86732a5a3024602856d23020ff48b846b781c20c7435f820a8d370b4c176912e8c471abc0648c0b082256a2266c0e10d5e032425b8c0b0d6e54bc8ab85b718090ff6a7180e1180e4d8c257819305c60b4c89384c722510b8e8a784c72299053e0a782d305d6406a105c47901c2301cac3819304160b4c175901b204e408c2c782b7898e4092105c0e122a2407c8a682d5098e448c2c7914e8327188c1fe40e18326082c17482e5063a301c0768673002e3024070858f29c6488c08b8fe52456541c36e83fd1026131c602921f08e211d490d92370c6a15b404040e18da603b417482d105ca46ec2798fc500620abc15b918900aa01f4415881901c246c423891b3095e3a2c8da42b781da4d448d984af007a46d2105c2e905a20b940b3831d0d72538c10582a12335064e0c981030639064e17282e7029a0ba482e819320660a84105831c84db0e844a741938cb606c4a7086870c6e006c05582c907ca4ae43be83fa8307060c0c980ba835b0b8c15b858f04da06b48a7831d0d361334603811722a2040c60183fd29c658c426386dd229a19cc3eb847526a230249c083b516410b8e15b858f04da06b48a7831d0d36301c23c8117229a454426383fc835b09b434d82b7063a082c174858f099a301c08b810318060ff4a7196311d92488c36e922b0c2e131c33987d71016204c90f81ad1816301423a86b727020b8a105c2e705d2163c6038479022e0ff421e94e3041510f68299051098e41521fecbff18310ade21e826d22460c7460382d5203e1a6c26681b10ce619a460486bf1806076c35e8bfd056e304c22383fc8d7f301c3398c0901fa023c24085fd163e15948aa46bd87962c7ca1891630272011422c46b9980e19cc60480fd011e12042fe8b1f237215962b68c04887b0b4413682e92376053434d84b5219e46c2136cc070ce60c7416982e504da1334604843d05ca0b4c136831d099a10dc7d481db056606b435b95a908124de4609443d980e19a4a17808f22262c7c15383c508f2059c2409127222644b42b2828e84db133421b81b104da5384a338687014e0b2418e8c07087a1ae43bc86ab0a42068a21ec31d180e09b434382c929c202ac05384cd002e10dc0d886b910160974118865708791ae6605841523561a665d583130d6d09b617684cd05ca09b435c9631063a1a643398c068d730a9c159911d02ce3eca34cc4cd086e06b460386292b51133634c82e505a60bb41759121228e538c80e41ad835a13340d8843304a21ae406280bf08520ebc35e8107010a0e0235ec34b08b11ae612881b1175a040cac28105075e021404581fb01b6187608e8028899b094422dc65b27dd06b612881b1127204fc0d69389033a116c23e84cd016603ec04c80ba87d30fa430e46b797120c545c242e398122c7c49c83cb2c862ff41a482e318251ad631e965c8d371a6415682a70566445c0b38fac8d3344dc16882e905ce46a48f894e320891a5629e85f48cdb06c433680cc8cfb54fc94b466d82aa4c52333c7310ba91976290865581aa075a329c22104660412058c459016200a22cdc53d0b35193e3eb87e70db916863f285a08c6718ccac646458c5e18cc8884627818200a20f0c72103c1188e1938313193d140635f85008c43450c15091928c37) (ReplayFast.packedGroup 6 0x3eb48a89159229600cc9af82d70daa22f489188df09de0b1c241915500de00a408f850b22a50b1e262847505c62d24131426d85da3ecc8b2826d090646040378029023e142c8bd426d85da11d48b481b7064e0cac15995b11796451c2048363176a335a0dbc05700660fc403e85ff0c6220ac8c388190eb6118429b858081b356bc03880df00a6192406c830d086a06c431b865b036e38e211ac03d21260bb4843406b814601aca554211a2da12b48c241ff89ba539c2568475230a14748c041939556105457b40d983624c3c00b868101b1053e029803d00e20be40d8803f04220b4c176814f0d8a236429a801d03264cf49ea92eb25ca089c10f811522e6447423c916901220724228916d095a07fa08ac6a70229064e36288d9007e14d421a81b10326037ca0480fd011e1534091847929ce098c11a91730dba45a48b684810fae131c8c08c3f0b8d08d636288d9007e14d421a81b1084610a49f341938d8a23640d88193225e0c0c07041938d8a064a0a7c053007e01c40d8814f2b9e08d20e4c4c70391053e10882ed00a600fc01e8071086a06c4031826d01be03f423c94e7029e028c163802922e645a4091826322da131c15b832f0656306215bcc2b064e33ba136c05300e206c40a780a306060c14070414f84220bb4169803d029e44ba108c053007e00f403881b122a208448ac82d72246028c13686c50dba14d423f847909021f5c409801d2296539c8aa8c3f05b64f54a6c809108a20ada16dc48122aa11e4051803f0d8a14d421a81b106064f9c070842901fa023c9c685c71b8a0b8a136c053007a08448ac82d72246028c01f8071036209b411ad5af01be03f404292bf061e00a40dd87e104690ade292908684db014c01e821122b20b5c89180a322a21b5401f8071086a06c40318303060a00a423c848127ce0384a73914d22aa533421480fd271a048c6e2915305c63c12131c0a30d224dd42bf84a2842300f48a8805300e210d417c81b10c6e11e48a684af229e0b8c0e49117029e1b140c986492812143c13f419391b2018c21a81b101c2089c10f819283933a2c46788cb105223841088329065613ba0a7c63700a600fc03881b10cb60c4403193e70686406406f8649281a15e435980c104da0b3a029c03d2b5a18dc029807101be041412a810326ae053c3438435036211fc23c848129ce1ed413182eb204e408c0e486c527aa4f9c28794cd26ea0adc2e341c98c6e037c34381b10d66072406a830e84c7539c31b80df0d0e10d40d891512296098c36293d527ce143ca66937505c6171a131c6370d0e06c435981c9061e174436685430a46456a0e4c435060a196c0dbc1d7276106b6ad4840f08222e4a029c03d00a60bac81395ad0c6e053c3438071086a06c40db902108fe11c423d8f7f2046539c81580f9035a1b1436d866907ca0af416e90310a1a40a20d6d02b204e18dc25386b3204a12c445184c7035a40b20dbc03d00a60bacad68637029e1a1c0388435036256bc36286db0cd20f9415e82dd2062145c814405d886a0172052cac908222af202ec63f0a9207243594053807a407c8a880f7014a445cad6807105f2014c7d6805505520a34b23914b105611c42538819229a0b8c7154053807a56b40a7868700e2029408a9151222e530417c8479229a01743288945042221dc4668052822b18dc0d886c525d61b6c1d5962a814b00f40528fad05b600f48a8901f005a03ccad6814f00e24534a738057022a01f441588351032231c46280530c0a17fca86914b094e453c171956680a74534230845f0a6e014c1714115807a453402b8441203e00b407995ad029e1a1c31b81b10cb60f940388305086a0cac15991370d4606dc11b82dd05e644cc8a9805304c604548a782e3012e13bc470881e85b700f4ad6814f00e20c14181847108ea452c8aa82db10f21474255915685b700f4ad6814f0d0e18dc0d8865b07ca01c418284352b5e070e23a86db05ba08ba0dbc6370ec61b6c9d840a588f24f9c240803d203e454407b807129ce053cad694cd00a60b8c55f832715d5014e057866126ea12ac0e1403d80e206c417282d105d20b9c052905d237606dc06f803d23360c3c150930f00a6112211ac4c907f5014e06f80a32af6014c90d847f03b61342029d19b01da0be431a83e92c0e3f9201ec071036e03b417482e505a202948dd82e720ba014c90d922b08fe3f94a839355006212a426e9223096648ec238847b243e48dc263803d0bca02061978cec80a708d4a838fe5245618d418280df01da0204262887909be11d491b84ad0e7e48ec45e85e500a5020607680812aaa487a040c0a308ea48dc03780ed0362031c040802902d6435408f822e846b0c1406f80a3086a00fc03180fd0a6a08d409190d50a3248ca0dbc2e905ca0b4405291bb05ce417403882db298248ac21e921b009211fc25492e51fca488c25980f9036d10f68cd82a105f218d41f48fe500aa0ff607c83f087d311e44d9921e85b706c40518303060a0384a838fe5245603e4867921b00924b9425484b309ba488c0dbd23b245611c423d921f246e552426381ac81c300fc03194d90122093c1f0406b814608ac0f4806b0469029603881b101c21a1c05286c505b609fc31b86db036e4bac1d5c227046219a41f241b78db618dc051827f0d8a1a1c21a81b10cb6)) (q (ReplayFast.packedGroup 6 0xf92302c52f20fd17e61c194028b17092c2c587cb17f50cc67ce80f901e60cc22f2c4fb0b01169e2d385f88bbf091c54c45c7a87e0ffc3c083e4885b10d4216934a82a305447d1816d1ff116668018f7d02da3e1a2a4c2c507c9150e29e8fc28a3b16446e245198a3214bc83c450da00e405c28b900e89e71ebc08044db899a0bbc0f244cda0063e02264c1f10be6096a256d4e71b8911061f681e3084910f632584bc884707e42c1432585ba04aa188c32305f206940fc84ad0b9e1094192831087d31cd439883e487ab3ef484143ad8d1a04021d5d10b05d2423a1a1c56b2c350c4616183e485ff4834174914285db0f54b0942eb85f206941f582c30b960e32172d49f1ffa0bbc84942dba08e0b9c89f41f385f2069418182c103e50b5e178830a85ab1a1c1f242d3a09a0b9c8a442c794ae40ac16a912c830b10d41868185056f0fb40558e76851b0b741f242798f4a1eb4080426d8d9211240f582cc84230354b1b420b844208cc08341ef88421acc0c4c0d5036d05fe2c784bc822b2f2c2048cd6814b093c0fd408182fe062405d403d807a020431e965d0639020601e934f0096562405281ef041656bc33992eb045a045410880810bb624e41da82358fae4c2a108c0a5007a07bc10595af022a4bac113933d009e0d84acd83fb2b69082e0d880df061e4c3c22482790026010ca2b89e909a107be9a3803c827704ec22c41e9a31a3f348f891ed23d6015407c8a5a83cb43147ec816b241907664f495b883af0c3c2a0822d014e50dc166419383d24152038c77900e1029601e827b072e029431e93cf0cb609e402780470022004c14d95af032607bc0eb81d92079075e31e81b103ca075c398857883df00f432d863d04f2004414d804b0026011c027827b072e0dec0e481d703de082a0ebc1b103ca068c9fb84471ced064e01e863d008e075c81e865b04f2004414d804f279e0294ad7819303b3566c98587d703b256d20c9c03d014a56bc0eb863d04f2012c023804f06f607fc0c9820b84160bbc86a921b0a5e48fa105d005209e14bc82f41ff8362202c26d87ba83af00f432d863d04f2012c9e780a504f60e5c0d895af0db21b6c0a681d707160af42ea41d7836200f431e80a52b5e1b6432d86db04f200440258013008e013c13d839706f607240eb81a30842111c1f28e7705ba4e9416a90a1237a14bc8d841ef85da0bac83390810a5e40520f4c0f701e63f8a0f2c1b1044e087c27b81fa83af56bc16982eb0326097473b8fff207e14bc81c41c98cc62502040c08105da0bac82541b783ae1aca0a8c16f02d2442a0a7cfc702d2429a0a6c27b072e08dc1d6814788420f92052c6b50079020682282ef23e101c638888090f75014e14e8531085202ea024c01d0a6900f602980710362020436288d9014a4f540a38049096a033436e885928ca11c423d87d7187e036401e4147814a05340528071022a0202052c07100a6020405284b502a20c0c02486c511b206c436e885908e211ec3eb8813187e00f406c943116f900f601e918105da455206cc0d9065a0ca460f8c230ac2306a06cc6bb028e0c9c17f40a58102036403881510606196c33780530d8a2364369814f007a10d4acd81b7014a3eb48ac914b22a203e4019935f117a237c27784f1098a0724171847508da4b348aa81630bca455c0f781e5017502960db807101b20544181865b007a0bb48b9814f1f6603e48b2808100e21b1436e880b2b3619bc0a8805311b210d406481ff014a072415984b9228e07bc0f282de836f020403886c501b21b74405959b02a2196c337805311b21b4c0a7803d036e52ac06682350056064c7d691592296454407c935f117a237c27784c503920b8c23a82b683931a4425182630b3207220c9c1ad064e0ca40c941b7810201c436280d90dba204c40587d72b36054432d866f00a62364369814f007a06c407680c71806076c0db8fad22b2452c8a8803326be22f446f84ef098a072417184b900de11d423680290aa6077627c85ce83931a449ba82632bae0fea0dbc07101b205441819431029e076c02980810d8a1b74409880b2b3619cc01e82ed035a45947d99173064e0acc8a381ff07ba0e841fd9375178645b4263916908ea31ac8c04151807a1a6c0a840d980a6020403886c511b2053c21a81b10cb61b6c2ea8237057a03641c78045295607a40ee857b027600a206cc6c52812076c118827e810301c4029808101b212a401e82f9036e445c8a79151039211c48a641b7896a0be4176911d22da4b740e4847122d1036604080d9029b053c01e807105f205341768fad2296445c02a82a92b76296a0a6d1651f664474154828d01f245ca06cc05300e20204ad780df0415020603895af029e014c01e935501b212d425484b309ba11c423d808105da45448ab915505c61b540a64081a2e645b48c291692302131c2f280811a3d036603895af01be50c40a780ed007a036432d826d046a06dc7d6915122b2452c019935f05ae1b5431688bd2246177c46f913709de4ce410882b78a4a4552108c4750eca0b8c1ee91a126e906de01e82ed22ca06dc2929180836f01c401e805305da03b40a78fb303fe45cc06f943126aa032423a9169036e0c9c19582b71796131c0e7821084db036403895af01be50c40a7935503b6014c06080c9018e03b401e81b104da) (q (ReplayFast.packedGroup 6 0x57437b4315862a0cbc61843159646158c60d410d807a100433e810d0b4a4cdc60c84e318410c4606f8435002e17441ee940d07520c8c22087030201008608f95b7086a019401e94090d8a0c8c0fa80210c6e19240d183e907b9008608f843500ca1b1401e9409064607d49ea86a30cb6028c2a695b7268e031c064930b07ba202c1bb835f06ea536c212844100520f7c16180210eea03f433783e50bca13ec1888b7d021a0eac3b78ff9055e460217fc7810efa16a2175c0852881047e08f8c0684c7192c31983a507fd047e08f820da9c6019401e81b106be083208fd59b023e019401e8673002e036c36e835f0cb650bc9f7880b03b609443a540db963e00f400b88a90dba0d7c60287f30fae091c06d411f80ca0ee401e84010646551cb1881f511521b746028c09163e202c9a08c0a81b72c7c60483dd077200f4a4c83b70306582c6014099a7c6037406d84890bb5019604c95e30192019431b8099023e5034a048210823f026403286490c6e00f40518e77023e107c359411f807a01940518e7707d60c8c04c86490c6e037c21a81b1268e10049ea854d0d8a1b6c25b86730cd2068c13d850f0dea15e438c853b07d212d4a47806f0dd20b7449c84af0d5e120c2bf8559071a04b408f832704c60abc7e78fd30a223f5a131d141227a451435c858519d5047e58c811f19562cb45c88c4118661bcc61d411f983e2c8c60689471845019617f8099036200f4032803f01fa11e4042847f0902539c08f940d27864c3c00b86cd0892564c14e411f81be10d40d88323014600a409182630972047c32d829d05ea008422e9424823f037c0d8830f299e17443f387d9261e11242d194930ece1c242e7406583b602640d8803d00ca50343f0930f08920fb438d40658182031c6018099086a06c49a3803d05d6196c57980650ef2110c18a8483023e57f462f801d073e0a7218ad2cd00de1cb422b411f864612ccb01877080cb03041758af30cb600f4063809926aa0bfc0d8845d059a0fac18a806529b64c1c014843f023e160432d86750c7618e49a380b3090619f411794190dfe1b548ae406580ca0a7218ac03d01820bfc22e82cd07d60bac32d86750c724d1c1c642eb807a0c8c063809901be06c418792bf0fce4c3c22483eb0bf200f404c80df257e0c3c36682ff0ba24d1c17542ff813200f49ea866905fe004401f82b905390bfe01e80992616202c2129409064619a49ea934705fe03f4010938e85ff19bc33481b1281200f4985880b084a0b0c1f283eb0fae19cc2a693d50572300c966893905fe17e41c642ff8dda155c2c08b7d05fd014e32d857b00a50ae69858c030fae202c3bb418383060c9c51b418398020c5460d40998362031c0608099030604e4044c0890ef5060e04c8c07036200f41b4818329c6083606486af084a18dc33482b90c96021439f4183980e19cc58f8099007a0da46038401002e302436e88a90fae202c6028c0b0cd2590c49c93408133301c06080c9018e1ad40d880b3007a1e1c12a815508e6067407d80890eae11fc04c8183037608342124787980e19cc60386b5036202cc00b87870db612d404c86690baa0af411b838c8f0f005c58f8c07018e1ad40d8803d0dba566c405878707aa021432f4787980e1ad400b803d01921b7440584250cde3b241f5861f0e2e0e320a8c59905de0542239c0c7018211ca3bdc45927c512260a084888ef30c8c0518af306e1079624282e902a207923bbc67f07651d5e38d963116f50f5639e875702d20f523bac35f06ea04aa3b8c2eb084918fe3f387d90ecd04a609493068c6710c4080818d0c7d0ae6063864b0cbd04361d5876f255646048f18633021a0ae23b7c2e9230614b48bf476da9c20adca3380db01751afe35f907a8ed741bc8b847698b6e4b023afc4210d6505e66808b1902f221444819353179514ce05f853285931a3c164475b897a130c24c85ce8eaf1d5c8d782d1228d1d5e17489088ea300fcb0a844a8633533421f43138d621aa41f441a5834a0c6418989de8cbf03040648029084a06ec32f42c987de0b223a5c3ff08491d1e0dc87848e8b0044b0a857a8e87005c40a810085fb1c8417e473f83b60ffa39ecb3905d25802279c7a709e51cd640587270f4a0862399c03d205e3b641ea4729843e173496f47278d8a0be40d284350e4b1a9440586ab0f4a1c761f481008d831b04193832915e1088e21a830b061a019c111471b81aa10921f6c35107fd008614982f9034a10d41f582c107da10a4010404980360122389c43502021cdc21644658d8a10d401e83dd12724ff49e88043299e0c3c9ea821f08c91c3e21283eb0dcd1c161da835f076d1b2e365832706522bda37fc03d08021bfc1938cfd1796341c5af908b1a011bfe01e84010dfe190a381c3d9074e205412c80ba8dff2cac61b8b8f211630f237ac2f9034a10d4080830f07d2198c14e46f38b6e37ca377c6c505f2069421a880f0a420402142c2851579190e3218c1e8dcf0f5ca21422384460a72371c0bd12051b5e36586c1154a44e455e46cb984a0cb456446c78baa53ac14e46bf85ce45fa35ec4d729f9096e12d83dd074e02ea35cd13f2276131c89e452b8a5615ca35bc5730a5e304234dc5e50ba9198609580288cbf0d3c1ff465186be0ffa325c6830c7f1df41f2404980220122311c59f0e66) (ReplayFast.packedGroup 6 0x98c3418784829f00f401080ad0db20c7446c843502ba054425b96551df23b6425a86c1268e1b6c31b81b1090a0b443398669090608342b68069029e46b2034c435056e1a1c191806907ca1bd42cf934a815b008405695ae81c3078c0cc8283061d02fe11686a3061d02b63398021063a1b1407080ad0dba202c01086cb041a05bc01e83770e020efa056c0e1017e02b40ca8021063a10d401e825f00420c7436280ad0dba202c23a8509017e19bc334847b2a9e03840cb855907724bac99e8021041a0c7405f81b1007a1ca40c1801980421b2c360816d064e0ca45728aab003255920b6c0210d961b0401e84010b161b5a056c0e100420c7421a816f017e06c401e81e5205e41f4aa780d902da0c0c10a826d03f202b40ef839c84db0084985831c83f31f5c40589b10e1e4b320b6c1590d8a4bac10f80e302da0dd40cd416d88f202340b68c3e83cb0384010831d086a02fc01e86690cde07e40f2825f8e8a08d61eb930083cb1b1410f824f27ee4b9400886dd260207240f241f98d8a236476c81b125d64cf4a60821f045a066c23f94d9084605e2070c20d00420c74362816f017e00f407093fd03f21204aa784750aee3e2436086dd20e6539c159880b01f20a143658ac108721c7c2d992c4843302acaed41f982de00f401080bf063a03849fe820d20fa07e43a083bf2a9e036410a8383033d085623c94cd27cd083601086d10d7507e601e8021017e05bc18e80e120fa06c4975821f045a038c07381a1033a11e426b88b32a9e0362070c6c50362236476c81a503c64fdc975865b01c209dc0cc938903da004498086dd0fae0796405870e83c712042ed41a58cda00fc0cf416f817e008401e95af2b120dcc1bf83670bb60c7436292eb279e510c0b6c7d70db9036e166962b0cb658fa05fc021203219cc06d803d017e05b40b78377077e0dd4172847b0a5e0bb20b7c0db017e00840b684811f12047c80c86c502a24ff415986dd20e6204c40580f9034905b605f811f00424064362815101b600f483e816d27fa0f741ba82e502d63e2423c86dd299a204c06c416d817e047c01090190d8a054406d893902de05b4a6d8f890c8e0b9205fc11f00424064362815101b600f420083732b120dfc05f84750dba1424409880b0d821b2c0f183290d760f349a041e380421b040d2832d03c60a147c282ef1fe1078e07980f9208e05a480641a580421b2c360803d08021aec55e83cb2681062600b86dc81b7036c010810d8ce6406206dc021021a120400b9347007a100418e901902a2036c1dc83dd06be1b743eb881310161b0436581e303121cf40d291c283c7535c97540db807a008400b831d11b23b6421a815120320434240934707aa1b74409880b1df2110495980db06064c0405d81630b01036e0109019002e043436e880b0d96204c36087d7063a00f4240934702a21004975822d076a24e406d85bd034b03e49a086ba830707e40bcc8d9019612e42a08691094616349c3410d82f2005c9a38021007a0c7480c815107ba10d446c94db02ba060c0e4810d031310d4191830302020cdc4058ef908820b7a0c1c021203200f418e817906be0f74975822d046a0eda0bcc017268e008401e811f086a236476c815d03ca05420aec7c30ea105460a8832d06522c8a0a8c02115320c9c54a411f80420c72086c73d238a05ac3994105887a130a07fc5bb1b8902fe01e83732b120dfc05f40db9f560ba47ec40bf82a2136a044c53d0b46152c08040538ca21092010c03d00a60694010863700ca301c21a86490a421acc3d687a504be07ba032c63727621742010c05300420194044958908f2524c240808f175a41f4aee817880cb014c010845d017e095404780ff01be019205fc053002e0084044958908f2120483e80bf01be0c3c9ab865b06324e3a05fc053180d0226010810280a7008401e8053086a037cadb93d50d8a022431b864902060414287873504a21092044c05310b20084aac80530a9a008433781032cba119423c848120fa53345be40538ce60084aac802100a6040c31b965d090254b404482c7163e159460440898042040c0398bad0ca618dc01e826905921db434381a304720fa429d8b1f1812301449c82150305014e33980212ab2014a032c255004200f407f8c4f205e0dcc1bf85da80a7005c0108103175a1b74ac481670fae036c1da893927f9008601080532bc6301a029c0212bc60834010825500ca00f4029843501be502416f844110164c2a029c673002e18a4064803d084a10c403283751816005c4548c05181206c401082550772100406380c101120554acd801d0376197c05d858f01f616fc2ac847b0aee12e40c185a50e3e588c99b86988043014c31b8021023e192401e86b30f5a10d43d2825f273256dc0c44053807a019408f8053021a008405f80d502b905e60bc83270656182a0bcc3150c85057621a940d064607d205fc01708ba503446c887480a756dc06f843504a202fc0f180c500a60c3c9e1930f04d90436010811f00ca00f4212835f06221d8c1ec810d281a4f0c3f082190e7d043601e8065023e008418883d90eca1d4c21283df06ea0d7c1bb80c1018e56dc21a83b9268e0c8c16181f5261e1b3c2248305292605740868327065633046848d0119ee2d7c0a4856302f201cc180410d8c860c54086415daaf2))))) (q (q (q (ReplayFast.packedGroup 6 0x98e1e483cd166d05b6298816c84bf2fac58e83bd17cd08e615882a31f7d08d65d28d31172d063630b861f0e720632106cc8b18da31545d082fd191107e66458b3d19121e845d041f798da31c459b934118e507ce0bd8c6d18d231c41be8b3683db0fec160844480ef448c8a8914d00ee453a0a1cfdf1fc63f8403b8fc48277050c09d41e5845216820f1d4650b01077e1c781d78a0603420d2c433085200a405d8125076d068e20e82050b9d0666212818586921b9a066c42507fe09ac06641838e8e1092067c521019d033602980cc82fb0ed41b083b682df10941a483fe82db1784212409b8946165c2614077898e13bc03b809a829f095408fc5c127dd039e2b68e16815b055401481190339020604080ad176e102c5e740e18d1e040206dc4c70dca01dc27740d986920eda066c2550912457a056c40308222f02041c5d71635020620784150812336a03ac2bd046e0e3a034c6a50d5610ac38e40219016020a00cc021003256ba01ec6971db1006605686d90db618dc0d8803d023e0064334837500d24fdc99e8227045a039c9808727029a0ecc3ef83ff09ee1092034c0ad023e10d401e82b70032033403a80690b9a05f203ac11f003210d42e6808080d3008433980cd2a9e02b436c86db023e10d40d886370cd21a1c1f2803d046e0544b1f94d50b3e036406d86c100ea00641bf806909061daca8284b1009a1afc0a785e703e603820a8c3e92885038605686db023e10d436c8021036218dc334868707ca0b74339820d007a100406d80e12a4234c457785ab1555053e16b92eb0582087c26a40cd8032047c05686d9004203340248646819b02b4343803d056e19a400c811f00d21b6436d8637036203342ac847b029e054439383e90c664dd421281f70975054613d81510ce6083401e801906fe04b408f843500d224e498082db26de15ec070823902bb0524aa094fe829f00642ac8151015a1b6c08f84350db200840d886370cd20f9415e8673041a00f41bf812d00d2100416b92eb0c9618cc10f859f0e320fa4492893905a60b6c9b78aed16761b042fd87b70e021b2a066c151007a00840d880ad023e01d436d84350db218dc334868707ca0b7415b8673041a00641bf80690802120c258804d2caa1b042b682472a0a1afc066827b128e0384a6d8727059e126c2d340e180422aec1938ae4819b1a1c0d882d703ae0c043198939157a1c6465540758c6e19a434383e5086a1b6436d807500de0c0c0e186f507de52f203ac43505ae4bac325859f0859006608f807500324fdc99e80e726020f5c028c22d043e176c240819c803319a403a811f086a01a405686d90db618dc0d8803d056e1a1c1f2823705ba03341b980bf0256053c00c847b030a014418f4019823e01d401e80ad056e033436d84350db200840d886370cd21a1c1f282dd046e02fc095814f06e60ee4339820d2a9e01a40cd80e1049e11c445980d907ae036c20f8018829f10d40468191063e0b7a070c669086a1b6436d86370906014418f8541029e01bc0e480e0819b02b436d811f086a1b640d886370cd21a1c1f282bd046e01d41c6892f269e176c9d9801126024baa03ac11f086a01a40568637004206c401e807508fe19cc334847b08e2054402780cd02da0f74343872707d253340d184b10a7a59545be86c12a0a169c35f4075823e10d403480ad0db21b6c31b81b1007a19cc334815100ea4fdc99e8227045a039c980814d0e4e05740b6848100a20c7c2e3812b084a0b7434d9573291905b608f93f7043e19cc106806900420b1c2fe856d0d8105760d8811f27ee039c99e80ad0cd208b401e83730d8d01d63398669023e10d403480ad0db21b6c31b8021036200f415b868707ca08dc15e82dd00ea05742408051071a02fc1ee877529b60c7c01482df015e132425d415d80ea02b436d811f086a1b6401081b10c6e19a434383e5057a08dc339815d009202440098e770c660fa41ee838c82bb01d40d880ad0c6e19a434383e502a219cc08f843500d21b6436d8483019a02fc1ee84d30752070c070c6332979033624282e7011316642664075815a1b6c08f84350db206c431b86690d0e0f9416e82bd007a19cc1b9934f002639dc31983e91272125a034c0ad0db600f408f80690cae196c03a4069807a008405686370db61b6408f80cd0112236476c806901c24fdc99e81e301ce08d2070c03d004202b431b86db0db2047c066808900d219cc240820d11b23b642ac81b10d0e39dc1f286330e6203841dc86af083a0062070c32303c6038437a801103d9033646c84b728d217ec066821f0d4e00449fb83230de90226034803d023e10d423a86690ce602b436c86db0c6e06c404493f7045a05b4210815d07c905b60d8811f007a02b431b86db0db201a421a86730cd2022499e93f701ce199c98040898d0e0c8c1f2859f0b0101d6044807482bb0bcc2c0414f8cd21b6431b857903864baa044c323267901a605686d90db600840d8803d063a10d446c8ed900d2069405f8669011200fc04396150052175411b8324811319a436c88d91db2069405f84b5086a18dc0d8819b0906087c2bc93f725d6187c0e184af0a7101a605680210db20c7446c84b5086a00f425b96550db618dc0d88ef902ba053c339866909060f7403486af27ea4fdc99e823f095e089c38981c30112) (ReplayFast.packedGroup 6 0x51943d08b82818f00640038b1d0ce62fdc072805317d60f2c12282e517f219a45f9861504a203249f7810300e6120423c9565255a464c14791fa8163188c080405380a602c432d80c68163014c08b80b104ce0084066411784b2153422d40b180a619cc13d839704ce0ee4003801907ba185412882eb0162037cade808b070102c6a158053827619cc029800700320f5c5f38bf9000e00645fb8beb00a60ee4aa78bf3049a5592034c433101601a436e40538276014a010c43301aa202c33480690041014e0038019019a2fe41ec8bf70fea2c745f5805304b2204c5658bef0e021e8409e8b8329de2fc2029c019000e0ee406683d90c2a09441758bf30cd219bc5fc8b1d138a2fac5fb80c900a6040c3ef959b011602c2072c007050902b60568b3c819b19cc1ee40ad966e2d0c89c8b1280a7006400383b90ada44e45c180c9062e03945f44007800e02b4029865b04ee033204fc277029d014e0568053000e045c136867302ca006406e82830726171412a95592862014460182eb013e011430e83ae81bb050c7d582a92229014e056800700a6196c35180cd84f60e5c12a81db023d031e12a95092861014e00383d7000e014c9a3955880a703349ea80ad0672300c00382552ab2027cacd81db05d619bcaa786730032008406380c900a61b743f981b1005204e40cd85590aee083413e80dc80a758c402981b1005210ec09c8353071e04ae376812a81bb314c6238c7103c231a2066c669000e02b49f180dd27aa040ca7183391806095404f81db0db61b6431b86af018e1a9c064815f019a10940d8844682bf06c41f28029027201d208bd347269e2dfc08b414385420abc1568fb6822f012c8af40ad811e001a055c7df0c4501de05580ac802f184c30d40078276061c00381030a8e19a43378007020603240ed86b50ce6006417e81a5002e11ec25484b30b3a01dc17080d99fee0abc8bf407783f231b200bc0772b36005c33980070d6a040c06080c705fa00640d2815f04c619a433780c903b60364a0482910052050c08b812f097206bc24181bd8b02173c27c8602835f11d423681dd045d050ea048c0303b6006420082b9084a0b0c3ba83e509fa0b6c0fb82e103f1036603b80170ce6001c35a8103018e0bf400c81a502be19bc06481db285600749a884832b361b7406c85810c060514140955081b3098c200842506920ffc2c784b90b4a0b6a03bc0170ce6001c35a810305fa00640d2815f04c619a433780c903b610cc36980ed0db6175425b84af07861cc415e82dd03861674319860304fe1094aa89409025a06bc03b8b4b01b20b1a03bc077055e050a0d7c26303e60364158415f8cd2040c06380c11806134c180847502be1754014864f06960eda0d2c9f5141a282450189f9038104be9ba91c1270d001e0038017025e059c2a685712b36037ca0480630cb6099c23f84330cde022c23c9587034a03f424f82bb017606f46e28d38834b099c5d69585097a130c9ba80af1b8a4e1c0f682cf005216443ba412f800e059c2b880df0a9a5024031865b04ce11fc00b86370db619241f486330dea09fc9ba853d0b9e12ea06ccc6305be0e641734007ab1211fc0398017010a022c2408479299a081c327800701fa03ec06081b10349001e33980192a5a05ec52e86210c9e4f5400b8bad2b0a12f438283b701b24dd41b18007025e06ba103c6db002e022c042866f040e03f407d8501018206c41f481a4840f1b6c2409589003219cca96801708f253340bd8a5d0cd219bc0398bad09a614042ea95cb2b9a081c4fe8cb9255906be0bd8b191696318c13e8b3718e606bc6344235846a322216dc1f7266e07e2158d337280d0a1e16d8b36822f045ca5e8607088a0fea11acc6d167a16c463c40b1975a561426980d9076e0f944a8834b0d0a02c2062ca5d0c41005e3398017018a54bca9688a909025782062c673018a006459b8c5318e231b44a382a909cd061e00c8186818b19cc062880b002e0a1a09dc6af0041031609d8019060a0314339952d0ab2153400c82b10636302c5ca87a1166104ee0d9813b018a2c6400c8673060a0ba49ea827b056208d416d894718a108d61589337046a0becaf943119faa0abc8a142e9836604ec33980c5003209f618d8c0b189a27e45ca41b38ce60bf209dc673018a0064174827c818b519433983dd0366006418283110cde597420081b104a200643a683150b0211d42408103020e031422c86f70e2e04ea18ac8252cba1882188c25105d615c414b413b836204ec1c841b3803206cc182c3c707762cca0d9c0190ce60c6c0d9952d0a9a15646268b310bd2310a0d9c673060a09f417e81b104a24cdc2d281b32356539422c4305a8ca1074339827d003215c418d8c0b189a039462242fd80321d3213ec019167a322462a829f04f609f49ea8c4885df2e942098c9085db10141e742e9a8de322a173cb9d082631fa172c8010ff6324216fcb3516250b6e5a1841316250b4e0a5824723be04cc3e3932285a33eb47318fdc859314bc28d9214858f1da463942b198e22d045d289f119210aae1ee94cd02f50a8e1518c890aba31e2151c5670ab631f2142c0190ab215b4a968bf284db0e5c13682ab0546354a141d55b18e20eec62c426d872e356c1528e2683734c1c995860306d210940dc86f884c7098c63883c71681)) (q (ReplayFast.packedGroup 6 0x3c001815b06c6061c1aa901929ce12f408e940c82b7003c0c3847900060f741aa85d12032539ca0683a1097a022cac280d5015e056c29a414586da223208ed37501523712066c0cd00060d52066c47f08f20244042800f0006539c06640d5897a147426140cd81be4d5c21a85d1030e0724a0684bd09864dd46e284f3102a0812062c6190b85018628892a2801f003c00186370cd6061c048865306aa06c432481b680bb061c1ec93e720320a2c1aa4043a4ae398c8b84041890e137a013c449061d003e497800f00ba000c02180610ba20d54a9c8063271e18640138389072204743b98041085d0186001860d271e1742021c00f03620174048800300862ebc35886a906260f94184829306a9010e00184be801f0244001800f28b212fa007c05d0122003c00185d106aa06c4a9c8043271e198c06a860c8087000c3248293175a53ac1f286b1102a010c212932b0b01010e02184770371017623c83dd0866024400780030ba20d540c381b100c60ea41d3847d0c92037c149940d00ba4d5c0669551008256141c080c51fe60182066c18706ea09e471c87430c22060a062c0c5097602bc35e40c5837a0512030c6971ced010e9ff8580801f000c030847f02fa24e4007892f0c6e54649cc865b05162eb49d586190032033434581711cde16ec27f8416801f000c9cc865b0c6e546400a800f008605ea007c17d1272000c9cc865b08fe018400791f722860314867400f8006003c2b5854482fb000c9cc865b0cae18dca8c8061076a08b45d6822e82f707cc1d1406180060f749cc86570cb601845d695170e0a05f41b28363042d018600183dd0c6e4e6432d843302f605fc32b847f2a3201841d180bf2a2e0d940eb422f861e0e8a00ac015272d08769a88665047d085eaa885d081ab035413c418387de060a048c003203101869d78051008202440af836300c1084600c8e62841b08740fd406b883601aa013c6b1004d04f6400813c840f06c42bc41fd803232920fbc007042107cea99854083c3006419e413b80320cea072c0e50275047e3be811e83bf09049a941d982ae16220e1c7ff0be106ee0d885d4806700cc10b4199886a0d120c4c5af0f9d05fe23494cc82f71a0413a4179ac66115a095c1b1098101de26e9350800701dc23f86690ce6120400186d90c6e1b6c0d885d50a02001c0d883dd08660fa41a682dd057a0184048804101a101de003866900061b6436d892f0362175418e843500920af411b809100820e3202fd3070526575a001c6730006202c0c4405180264d82001c20700a211e4240864f00be532c043808d2b1211fc33786690ce6001c0d886c50a1223642c1815500521144298800300ee05e4095838e82f30d940ef40778d8a001c0d88583049e0f8446c864f084605e403b933c82f30c0c0bc405180a2081a071c2ef18e101ce1738c6880a301cc327805f010e02340d8805127ee4cf4071807783c24f9a028c435010e023423f866f0cd2566c00381b100a2077401484bd26ea4e1c0dd835b07f501463628481010e023423f866f0cd2566c0d8807725d6150409c805080ef10d40d893e7060601dc10d812f825e12f203bc0770ba5043e0f093b30a9101ce103864f00be553c23f866f0cd2566c039818b0322043c0ec933c821f0d7c1bb81b103ee53ccada4073810e120433481b103864f9c13b80030331017e0038073007e024402f8063015b4bac18e4073840e05fc087801908fe11e424086730c9e566c0398007066e4c2c99e93f70fe64ebc9f38227043e53340fd817b163207b430a80ad098616940f9878d06664ab456a41f9a286398c8fb41ed84c644920bfc47f02fe043c23f84790cde19a4acd80070d8a14240248091002607b430f82cd06a2026c1fd41ed836207b2087d58908f21204339807303f240bc0878375040e0ee4200864f2b360cdc362930b27ee02fc15583dd0fe6089c10f855502de07f42d281f3266e08d2087c10f040f001c18e410fab1207e4817847f08f21204339864f2b36001c19b86c5267a4fdc02493af27ce08b404894cd021e0ecc00a836b270603420fcc47f08f207e41bb835f02fe19bc334864f2b36142425e93871b8a553426141f988fe05fc23f8479090219bc33486730c9e566c00383370d8a012404880412b6a56240d882c307d60f941c686ed0a9e2df483e810f27ce123c066412b82561c5a0fbc4c3087a1bec3ad83e483db15f41f241e187ae115a0eec0a7084d07661eb93e683874bac2e68050819b1884066410f87261b7c1a6838d0dda2df423382530bee0a54156862f23aa4384087841904e1070691692130a5e433204dc09b097906be1578fee834b1454295926283373f44157913e82eb11d4117415fac6613aa0a7c2dd0aa5049609280ba82770e5c1548d5a823f0d441fc4117906251fc98c40e5854e0e5a063c0c7196e104c2028c16818f2e4c5c38b8881570fcc1c7409985ba166a029c0ab26d5008660886b7279615ca003c0070032014c4e2802104aa023c04c4021800e00643399125000e00640728be7138a008406340e58032001c58e867317ee03940298beb048a05242e482571a6201cc49d89350802214c44a81751f8204b419f8387268e07642838b82818f001c00c80c70a9a15c433987c8819b47dc6829142818f19cc003801917d62c745fc8bf7018e) (q (ReplayFast.packedGroup 6 0x24e435381a281af13945f640cd835a1852051c559007d027e9d583e50a76053a041c2ad05663eba037c6c503e501ae31681a88097175c0418b63080a2d5a014cbbf0051010e0259476807f01bc035809f007e010c0ad409f80d600fc0ad85fd044200fc2fe821f00d6120c40986692caa1b6400384ab037621e416e817501590226141917c80df00fc3399493203101ae01f805f203201a69aa835480bf204c0904053a70e08c49ba40438962595201fc00b00864f8c80c8673007e002c9b2805300be4e0412a815703320d5202fd01900a700fc0058043000e4fdc18e403f801600fc80c82690086067ca229381008a028c0aa404d9fe62fa201fc04d0016067c021800700be00fc00c805280bf09a402280a32a8e0554115405397e62fdc5f78ab70ac25412026c0070016067c021933f0442093ca57804d0cde19a413486870db61b641f282dd00a501360ac940f0c9e15549b5847101a9010e10f93c6807f002c0cf955f01d2002c0729365007e196c04f810d007e010c32d800b26ca039404f9018808700fc32d80e5009a010c00c82a2809b013401f806f0036004413380190c9e30fc151404d807e002c32d936501ca027c80c803f28564c04005865b04ee068410f8267033e19bc362830d00d2017c026864f021d01a6362865b04ce1b6c103814d0e62510a02fc00b26ca039401f865b013e09dc0d0821f033e50ac362830d00d619bc980824f04ce566c097864f00d21c3a01fc00b033e557c0a1403993862fcc4e38b8317f22fa439181de801700e402f800b011203340c1803f0c7e05ec0449018819b022480c808900724e6432c86372a324d7402f801902e607b42419201009e035c18340898ce600e4003805f001600643348089009e4fc4241950508aa2adc54b8ad915ba0f343ff8fd501a60aa456a80432325022602f801901d207b40938fd480bf017c00c8039000e1d3431b81f7041600fc0bd405f83664062021c63701f606dc08c403980be00640448039009e11c407489c5203203b40218161060e3fbc8b8927500ae07f2021cbf50c76013ca8c81c90246033201cc08900be0064241845500724d1caaf81032a0a2a5c56c8adb097a130c64d82471006169427185ed15a6240c231849311de2b5456b814b09ea14fa01cc4830112017c00c81f901d227145f98b1d01fa010c0818c0300a200e4a75835d00de4d442d494bd02e20c1c0228c9a808703a45fa8ab709d2010a07ec01900be04a2044c05f0032001c3398089009e11c40e680e917e62adc272950517da1b0c09240e9862203a407e41cd83da4802074c2b30621022633786690ce6001c2418129268e4d3caaf802b2a0a2adc54b8add193602241e684bd1faa03a415482f926a2464a094c1ed03f104860c386dc81d33f5490691f7179218b42278033235a22ec0069375270e04241ef83510dbe0d1c8e540cd9fde45c494b9491233d017e17e805f0ce219cc036d65d2031017e02f801900d9024626f80e92855017e17e866b0032017c04881d680bf0bf439589d50ce219ac238846b03de099c4fb80fb02420464983812900be1b2437c853d039a1264a2984bd2bfa03320f7c01903af075c0a1c0dd02863e9a0f3d36f265d075e5f98569163900fe0c1863f04d200fa06bc0d7295100fe343803e839318ec9d8410b8cb6042a0dbc6c503621b6c14686c50db61a0c34384210e6e088a0d5c01b038a15ea0d1c3e90761060e31c874f0eaa1c443af40cd819a4c02048c0910241058e375935080ef01dc23641618bb205ca093c007156e03e4900412589521362091cbf3060e13a40b98ab681af08e406b4121a59a577caee4119a5fe4b342a785510cc6577a07ec2ad1f6103ee1f3829726a20a640b0964481af06ac7d84029805233642068d0a8193058c30180bb0b261412062c4c3097a16542fa40c189ea035a048c57529990216731916f0a2e45d201fc6370cd606da014cbbf1799009e2728c66802b0894106400f83e2079c05d4003800607240da800f000600fc00a8091010a031401487550eba1d3c00780fb0cd619c400185cb0e221c2c0f78183024a048417a93e7004e0464062800f090255c423f8127019212e42128757034500a60488085001e03ec062866b0ce24d1c01f80c1019200a408c812102460e3c1c687530ec61954212816d05fe171c08086fb089258c2062c00f000600fc062801581fa0052062c00f0006072422980c501f6075c31c93b1004e0d520ebc00f0006072407d8453090211fc01f8091010a030401481190246034207dc22701f6112a0e4c43506a906f60038355030e0a2a0d2c4c51c55049601f8626824304840924115977a045460a41278716049c1c340ad815a4062010c0210ae614b40d241b98d121a340fa845c802f47cc89f80171a09060e34483ac82fb061c0bdd40d06a9056e45184be823b10cc38e40ffa45241c40e590fa80bb1e6ca73405182b6097a007c48108fe003a00ac051002a0172045c79703a257b202ec1870a6a0e8a007c18708f202440b98bad010a022c00181b5003201740078355281a0a2c26184bd01fe4f9c1498215023a19d403681ed1049047639694eb023a05e20b8c72d007205e4300935082b70c1462983c1166d03361c8867f071902ae34794d501560b3202ec00300ba033208ec49d0b51033623f8479019a) (ReplayFast.packedGroup 6 0x7649cf868302dd053e079955c80cf001c0a0831d030e0c2c186865b00ce0a720a0c135239a0064343864104ca51dc02180130716538473b94d504322ed435986ef011205440f64135826a4fc40928103026a013c00d413582823f2c8f4837906e642ec8e793472086053c8eb847b02aa4792017c02f026905560e582f7005e05ac8f0813581ea21b441f883b109220b4a808134829f0de485d8373239e4d1c82181cb23d20bdc0a08fcb0c5a24a4462884310da47820a3c62d01f905060018021032e42ec8f2847f0a4a475a092c12508fe006a09ec1bd063904e64059018826f001c23d801a81ff406407f8078825b01cc00180790d0e57d2029c44f1252014a095d5f70ada58ba08fc1372b21037e06f8106819f033c5cd800717460cd45c1410780e6000c083411d80e6000c08140fb84d2055416682cb063e0f42067c0190efe2e0a066cc6709c631ba065c4c509d902d6380813c813f5874637408faad231ca043c073000e2cfc6438c8d168e31ba042c14f034d01ce047807280f3001c0be407384aa01ca03bc0770b6a16cc5d34077991616e45d040758236047c1f24073800e4cec1aa404b8426012a037c21300de090c578406f8426012c5ae4053806e3df2025c24b0bbd006e086801a80531abc80c401d86160e8a00dd019030e006c33486db03760af421a831c80371abc00d801d02464f9c1af81b100060234043816d0302008433486db0db206ec065946703ba0b74330401d80360074010c18b0005007600d812307ba02349f3892f00de1a9c1c7834f2c560c7200dc01b036219a436d86d9003a15dc01481410639007636c866900360f5c0108483259a0072010c01b0c6e19a436d86d907ae06c40ca818f00a600840258073083a0332039c1b100e608cc056407380ea1ce40a3404b831e0dcc02540218362006c1eb86690db61b640ca818f00a618dcaa7807300ee10940c6863307ca1bc418e94cf01f6008203bc6d90db619a431b831d086a4cf403a815e80e706c400d83d70cd21b6c36c8195031e014c1b98361063a4bac16b8227088e0fea029c63704f605ec9e7829d02160e5c1f2857b056e01d2013c02718d9012e9f881190159006e36c86db0cd206c400d835f009600a413083dc80971b6436d86690c6e06c402583dd0d4e0fa431981630039012e00d86d90db619a431b81b109060f7435383e90c66078c212401b8db21b6c33486370362006c014804b08ea1a9c0bf83dc809706c433486db0db2006c01481bb29ba0f72014c63704f657940bd839707ca027c23a82f2803b04ac18e401b803619a40dd83dd02e6134a00dc6d90db619a431b81b104f60e5c0bd83e505ba006c0ba92cd26a201dc10e811d297a0fd4029401b8906078c24186370cd206c436d86d902f60f9413d83970772006c28483dd07520474319801d06f200a446c94aa805304b40d886370a7a120c2ac823705ba1a5c34a8e770032021401480c7019e05da014c029019e0b4456982af05c500a609c804b005201e4039401d836214f416e807527e2006405a833102722b5c5538adf03122b5200dc27b072e19a40d8937b05360ea408e801b003a523c0338db10c6614f40e281ab092a17cc12d417b84f60e5c34384210752042a0b9c22d0159017e0b9805e8107020c0cd41778ab22a545528ac913e22af20b9c14d02a105c602580790271058610f822d0b9a067207dc4ab01f6173a0afc26905a90536135814c82b7158c1694073850e01cc0bb871f109a214c475893b2a160d0c27a8c84816b2fdc5a080b515b903fe343855e8047008c07f4159a27e398c8f940dd81ba48120abcfdb1f9e145c7e94139a7ca2aa457484051569026630c81e50131008e09c8022825f169c0974125811e000a042c0850249053e15482a11f5d050e1578d0482830c3c2e694348273073c0e8900c825f2c342d68b0682574d2c1874129801200ca08cc227043e07ea04ec7f51bd90186025856b0051016604e805900c214a408c406180b2018493440b18fae02c204ec839013a49ac28592a481631f7c3f380b0824f34148eb4125a42646fc8e8924b09c24952091c3d700050466289925c821f11449c440fd81d21a7207dc53d0b450396286851920c641a2070c01b1ced03768f9851723fd033e0c980f701f23e0a053c80b02561b7202fc3e92865002e005800700be04e40a0806f80de0c7202fc00b0bb6001c056403d814e1282005c00b00be00f431b86d91026001c0d886a7019e033616b831c807b00f4005805f0c6e1b6449c8433102606c435786a701ca04741f4823706921e141da85bb064100f633986690016017c31b86d91026001c0d894650d5e1a9c0dd80cd084a10c42238351057a047401e81e700321aec5538adf152e2294566403da7e200f41c6405f80be002e339800a81471814808400b801600640f6400b800e032c05186d90db619a400586ad0d4e06c41789467088e02c42c040cd800e032c1788231044e06fc97594e081974cf418e40a38146001c0f3801915ba2a5c56c84c30b4a039c38f872115aa133c56640c3aa8e0384a1240a38146001c9a380dd0c9e0334090880b080200645f98ab717ee2fac30a824b1a62032c061815f17cd03369a380dd000e00640f48beb0242202c0668bf9080e2fa495b834f01960c7418f80ac81d34c3422740e58362)))) (q (q (ReplayFast.packedGroup 6 0x2561bc837b004200343c99347012a0064315900721b643741f192e1098e248486c88412aae11e47ca4097a15e00cc8514095a68e0dec1bc8021001a1e4c00c80950dc211fc05c802101be19e431586a11242210480680970bba3e6a06fc62b25c2248448f88e3122a1c1c06f8f7d0daa03e427884ef0ace131c808846f2011037e970892111c621041f19557098e3e5c07b86d508de13c42b38f9e81730dec1bc80210032003404a847f0dc24d1c3c9862b20163e6401680f301be1c1c87886d50d3e246449081091066210447185dd0172001427880091e6a159c0e187ff00fa1b8c03d40df9256247434f86d521e102569a3837b06f200840068793003218ac1b09001216219e435089211082025c23f8f91263a42ca019c7930c5619ec1e9891925b6042437082be801b4d1c1bd837906e600cc0068481092100ce23f800d86f20dcc006804f219100361b98379200a003485080951f260dec01080190c5603cc019400d86f60de401083731f26003400c9005005a03cc06f93752195037e31580e0801b0de41b983df001a43247c99005005a0dec010801901e618ac06f90d3094a432c070c1170daa433206fc37906e60dec010836101521a4c2d287910f820dcc1bc85a504063e4c80290cd01ea040c55a85af161100361b98379200a3e4c1bd802106c242b43708de11bca0064315852900a622ec462810910860d1c0068111000a044ca3980ef01e2218206dc0df27dd028631280a080df054c08f404b80de178c0254065800e0192064c433019102ee1288532816f0f140ae40a18c320282045c2f7011502b658e8073156d019631b94671c721a1c13480650cd6197203fc47b00c500d65928b27165e2c440608b228063530433294e6804300840568fa500620acc86380bb212a0aa401a909e806302b47d280190062439c03f91110c5a036c80b80f3016d036e0568fa5026e02ee00c80310286439a03fc03121ce01fc84a80191a0a01fc84a82af017501fe9f8803100fe02b4049c103003501fe0568fa527e2405c07990c70566006401080ff156e04b403989e91fe60142018c0e1012602b47d2847121de015c87f80f9009e4254018807f00fa17fc415881901b50386049847121de43fc0568fa50c76008488880f90daa038484a94551589038602b864500fd036e22f84c70249024e0568fa5009e0abc84a4021815a3e9409391110126439c07081272222006409a9017015a3e94079809321ce18b401080b782520fc2010c093015a3e9487382a90566427c863865b06e6435c09a9017024e444431680ad1f4a03cc01680190da6014c07e80331176231445f8609001a04244218887123a02e434f840d08260d1c0f0802105f20e8414c4093815a3e9409a901701e600b400c812722221b4c06d9095055e1914669886f10d62104442813b05f2080410480b70cee42ac04982ca81b711c487f80ad1f4a43bc02b8135202e03cc0168019024e444436980db21ea1294887808b028201f441788e1107a2474278886d0b6e1a7a0a0c2b3217904d609a8137a68e425209ac0ad1f4a0abc00c81270c8a00c4139886b123a44443698135263243d209ac1350952439a09ac0ad1f4a049c2c39110824f049c0568fa50566431c097c13700c5049e0568fa5000e006455b80f921fd049625390f481c3161c84a40bb815a3e92058c37103ea00fa056c0ad2b124252056c47f0422439a050c72f0a850266983814d099d019eac4800a80c71b6c36c8637000e06c4339866900321abc03180670036013c23f8471299a12c425384b50376595404c80b080cf018c33486db0db218dc0d8806680c7001c031803f00064f9c05681610639018e35780190cd2001c33980430db61b6431b81b10036013c050847f08e21a9c25884a7096a06ec04c82dd00c602c61519505025e036455b40a1aa9e0f72033c03f0006140402f40638162153a02ad30101c2042a021c435072e09ec09e40358c7a292c9e74021804202848ec40218042462c0318fcb00aa010c89a82a50062478401a91d700ce01f4415882d103221a474591db094e12a48f494bf2085019e03180671f950286010918b00c63f2c02a8043226a0a948f0847123ae18d41fe4063806a11fc8eb40358042462c02191350542433a010c019008644d40109043006a018c7e582af014221bc13740a18042410c0318fcb01e6010c89a82af1066028403591d88143028423891d68143008482180631f96010c89a82af147101ae02b964680c7018c23f91d70032049a031c4790006196c13b816705f211fc8eb80630042410c1338043226a3a8c15691cd024a06448f4952311764b6cabf91a7060602ec8ec808d23c2539c050836f1b8a476a010c019008644d40358fcb08fe475c24091e5024e0ab48e680210a4a42ea093c0431a0a44d2035c019008644d4157806b23b2015c09a91e9096a049a09ac043226a0abc00c862f00ce32a2035c043226a0abc00c8471024d010e021804f23ad010e0359347208656247e5804323d204d48e680f30566296a035d5891f964d1c821804323d200248f0804f23ae0064035406781f24782021c04327e2410a021c01900ce04d48e6892f00863f2c85d8169203201cc1598b1c80cf24bc0c38067000e05043208135239a09947518fcb01e62b4421b91cf06fe0d04392814f02a2) (q (ReplayFast.packedGroup 6 0xccc5f940378772061c00c8037007600f456c8ab902962b5439b8ad1233a00545678adf04ba406201ec007007604cc11d8165006e071c1dc801907b21d340208ab90b6a17ac107890110ae075401e80e30f92027c19a965f18e500f601d83b9000e00dc0208ab9041e08ec2da8133003205941ec874d0bd6240442b81d508020d540de829300f2019401e80430f81010600c804117e5010e2d28037003200ec0b283d90e9a048c099823b07722ae42f5820f1202215c98f81d2807b0d540da81c707721bf4386871507ca0b0c631812b177500ee01b8019007601cc00c8007167e2cdc19a80ac80770f5c54b40378772006401b803d007609042da8043152e2b3456888070bde240c1ed893715ba159c6d640438032001c03995d5167d00f600c83b9006e00f456c80070083321c19a8c6c807b006455c8149159a001c62b833518a500ee56c8073167900de0568bf321522f9a017c639005e0f92002c47508f60014240800a806700ccad24027804e2b4201ac0430079003e021800e8067010c05d403180860b72017c043057900b602182368047010c080401f8102007a010c333066a2b7c0038c8e803f033c176808e803b010c05840158b6e04c2004d3870062163a002c6c329ce0242000c37906f60dcc004847108ea1244004847106f6008c1b980050cb211d431e958900020d841bc8265008e07fc26184bd002a02a403a938709a207ac10d85fd0b9d005626181ff0ce61b4c01681c7002a00941ee8393003e0074010803b0a4a028c1ca935f1ff603d417b848c804349a493690691fd60bdc010401d8a4e14bc8ea9065003a499cad182f7028900b600380c701a210f4aa7806102e23fec2978fe8804718f403640098c7a011c004402182d600ba004c04f004200cc1bc837b06e6000400280090ce60ee4011803509860de41bd83730002001401681c7014e10f201ac56f0065008e01681c7004607fc082402d81ca072c16493a88047130c0ff81330ab2001caa785bb038e00d40118b8116c22dcc0608b788047008c5ad8b5916c64fe438f839b11f1008e011871f06662a72011c28906662a8a010c033000a0024339800707720084a3282b5098616ecaa7856f00462e4401a8b89171a2e4c05a8b8a8047008c5e683331565008e0118a9315562ad455680b5155d008e1998bc5179e027458b402184ca0de41bd836106e6001431e80210012008c05281ff0cd2130c25e843d0b9e126429e83e50c9e1bea011c03304ca0de41bd836106e6001431e80090ce607fc3348581098612f401185cf02324d8c1ee8603006e187c01684a2806f0e1402d4023893202841f2400980460022019d58909050076933879324d10026004863d27624304ac48005097a4dd4081801c80130084002837306c212f400483f6804756240114021804200b6009934e8043089c31e9589000a008430c861f0136137c361867500471d942414021800a130c25e8597044e18f413280411b8a545401083d7061a042c09e4021ab1218f41148005098612f42cb822704ca0104a8a80c503ea026c24181b906e637141b0811b07ba0e14113821b038a03240f1401f8e92149c292925a801b1d94031400180020016027800c800300141bc837b0002013c1ca90e480030004002837908f64394006c6b5003500061bc800506f611d431e837306c2000422686b500364d1c80a4001889a120405980930902008431880b300a622f446f88c1122a231441a88bb1032000422687651f4642e486a8e0f21da43f407a86e100ae01ac16c800d27620aa484e400d82ca1d942ac83b90da613bc27884cb0bc6091c26185810b4a14dc230864d01ce1c1c3c7878b003d00161bd8379004218ac00c800d0f2600140118037005a03a434f402d8daa1b4c1bd83790042001400687930172008c28b8037089a4d1c00c862b0d2618f46ea844f0cf622ec4608819122a1c1c39d86752762196487b90a5213243a40d280d4804702541bc934706f6008400c800d06c2400400280331ffe02bc348844d0f2618ac34980e50a46035480880230d3e248446189291efa11dca7382ca80470de49a386d5201900160028379268e008c808900706f6008404a84a50a3e404a011c379000a4d1c23d9006800b008c23d8379004612047ca84750ab202e41bd8021001a1e4c00c836121b2015c857862b21ba037c002870680134dd42c780a90959001607a802d0daa1a7c48c892112460424419884111c6002403e800509e20aa479a87ff12a5008eac4837900463e541bc800d012a3e6c07b86d5094a022c7d0402381724d1c1bd8379004200343c980190c561a4c1b0802321c2437407a809701be1c1c84d856b0ace002406a88e50195002607a802d106a210c03d80092639037e06f892a804702549a3837b06f20084006879300321a4c1b984a504061f0408180e1004603cc55a40e181ea2b7a05cc60900320dec1bc80210c5600343c98361268e1b8480086a11242210404a80b9215e129485b90b30a3e074485a886d08fa3e4205cc60900320dec1bc80210c5600343c98361268e1b848008d990d4102561bc934706f600840068793003218ac04a80b9201643c4a8688bf01bf247436a869e817302541bc837b004200343c99347003218acac58921118602e424080528173562c49088c30042148c315950d2021) (ReplayFast.packedGroup 5 0x2c090813910260024013803b049a003455b8adf15ba0f242b3965e80134064005866f0242204c09c810d063a061c00c94e700ba52f49fa84dd2bfe11e423a8009007e0d5c00080bf001e0a8c00881eb00ee03643e44011a0320c7426e93f50cde00249d9805c801f03ac409803d001e4ada006c0190666035a005d019001a006c005400d80fe4062005c6db005240640c380630ab24b3c086800503620064353847b00a619a424081bb005e002c018802d001a009c00a8013019e004400b809903c5005e0c381eb00a9004602f827700de4c040858011006900560f693b30111004e00c803b22722fe400c805b0041003680c848108f6156408680050032553c9d681ed019e055c07c8ad115be27c454b4005a0320c740028013001a2162009d019063a004c02b930a8027004c002901900321f5409c8813002a00ac5f9401580264064409804b0272001400a85590772006400b8333004200ecb2f8adc802f012c6388c732cbe31b2009c0150ab200141dc9019003201ac09081391026004c00b8c7118e62b44636824b2cbd005e2ac80190666008401d8add049a597a009c019002a00141dc8577002500560c3831d000a02fc1dc90190032018c090959b0272204c00b801f17d62fe45f98015019e00ac09f802480570ee45fc8beb002a033c5fb8b1d00ca0f7200fc017000a000480c8063003e048440980190e9a005c0028001010a4064031864f030e0c7405f802b09161552015c0192032018c0908813000a000400b82a3003f06bc8b84017800a000c1eb8019000a0ee480c80630242204c3278187063a02fc23c85550026012400093010546220a009cbeb156e2fdc5f98bef049237f2002d019063a061c00c806b10b20014009804908fe007c0449301002d007e0098003011a4064334866f00d60c743278187009212040d893b302c205e41f282c527ed004e002901900d6048440981392b36193c18e88590da6006401f80830ab22fac5fb8bf306b2240c49b825717ce004c0f68042802706140ec8038800b40640358121102604e4327831d10b21b4c0d880192b1218f4023934f009e557c9a380670022004c015865b279e001403681ed0dce061413b810f06ce51c400f81c080db006490181e723e62b4456f8ad9028e005433b823d019d01ae02b901880cb2d1cb1a95be8087010cb1a87c880c3019403c40578ce606c402b405ba27200ea02bc6db00c61ab4353818700321204097847b00ae19a40dd802f006200b402d815103da037202dc089279e056202bc03f08f6002a029c063025e0012023d589007d010eadf8d58807b4fcc2e74035849e00d407d403b95b2))) (q (ReplayFast.packedGroup 4 0x15640de827b18de2fd464688010012315c05e829f016e240c0e793d88013001400380190016010403981ed0002156400183552b7a033c6379139191e3234008811d0166076c0de80790606041c0d88293002a002499b908b0c1e1a442d2859d190500360028007001600640088355037a00341498013010e036c00ac019000e086c128809f1fe60452009c011001a0014005801900e607b400085590026356400c8beb000a001c005807300060d54ade81db019e1f24202804c8027003c0c38005000e0d54008800d29b6002c0208247003201cc0f681bd00f20c0c00180ed03620cd46fe8c690066033c08e9347006e020a008c00500e6001c00c8b37163a0cd459f400d800a001c0058041037a09ec00c800d001e312cae8400f80325662006c01918ae2b84646400b800a01cc001800700d100060028073000601e40d8818700020074347800b05fe5092005c11d00090006002800700e6000c01f81bd0cb64ce4000835500f20c0c0c383dd26aa0ea40058815004600340558f8f11b20b04ad28424801b061c00281bd00e6000c01f83dd0752001c1aa865b26724d540058815004611740e48079023a56f4a1280450f062d242e78058801700140038073000600fc1ee845d00f200260398003023a076c7f99424800b406400c8005021a) (q (ReplayFast.packedGroup 3 0x1c005804100e6000c1aa8c032b7a033c8ce91df17d20d74028400d800a001c1aa807300060064006935518d9003600c800900020014039800300f2061c08e8c03001a01441ae872d0ec2030a006c005023a00645f58009000201cc001800d268e1d94041400d803200140398003000e0d54ade80cf00220334a7395ff08aa056c634400980220014003835500e600640f6800b008200340048803001e004c06694e72bfe11540698c6880270014003800b0082002400881bd04f6003c4a3801900e6000c1aa800d2b7a076c19a8be7060e1d643e44009803200140398003000e0d54ade80cf0016010400882470002) (ReplayFast.packedGroup 2 0x3200140038073037a01e4030835500060c0c0008559002200240058041001a31bc5fa83c7001e3184aca919d019d003e00c800f2b7a033a007c007003244e4647841f00e10036008800d066a006400080090aea2fbc0a58805000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37290 : (runProg 6 (evenMask 217) (s37290,get4 s37290 0) p37290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h84 h86 h88 h90 h96 h100 h102 h104 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3271 63),Z6888,(R u1 Z3 1)⟩,⟨Z721,(R Z4296 u86 86),(R Z7668 u104 104),Z721⟩,⟨Z1500,(R Z5216 u84 84),Z1500,Z1500⟩,⟨(R u49 Z2510 49),Z6148,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3522,Z7036,(R Z167 u36 36)⟩,⟨Z926,Z4708,Z7793,Z926⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5408 u86 86),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u113 Z2727 113),Z6292,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3759,Z7158,(R Z401 u104 104)⟩,⟨Z1155,Z4889,Z1155,Z1155⟩,⟨(R Z2131 u106 106),(R Z5747 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u42 Z2977 42),Z6563,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨Z599,Z4048,Z7285,Z599⟩,⟨(R u90 Z1332 90),Z5056,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2291 u106 106),Z6024,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3165 127),Z6719,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3324,Z6907,(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z4364,Z7704,(R u79 Z745 79)⟩,⟨Z1536,(R (R Z5265 u84 84) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2535 113),Z6175,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,Z7071,(R u65 Z225 65)⟩,⟨(R u24 Z971 24),Z4748,Z7835,(R u24 Z971 24)⟩,⟨Z1917,(R Z5458 u96 96),Z1917,Z1917⟩,⟨(R Z2778 u38 38),Z6436,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3816,Z7190,(R u65 Z446 65)⟩,⟨(R u24 Z1190 24),(R Z4924 u84 84),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u42 Z2149 42),Z5833,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3025 63),Z6600,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z616,Z4116,(R Z7381 u104 104),Z616⟩,⟨Z1369,(R Z5084 u86 86),Z1369,Z1369⟩,⟨Z2345,Z6056,Z2345,Z2345⟩,⟨Z3203,Z6744,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3378,Z6960,(R u65 Z63 65)⟩,⟨(R u15 Z762 15),Z4500,(R Z7734 u104 104),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5312 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2574 113),Z6210,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3637,Z7112,(R u102 Z277 102)⟩,⟨Z1063,(R Z4778 u84 84),Z1063,Z1063⟩,⟨(R u102 Z1975 102),(R Z5605 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2837 127),Z6492,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u90 Z499 90),Z3868,Z7232,(R u90 Z499 90)⟩,⟨(R Z1256 u26 26),(R Z4950 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2212,Z5931,Z2212,Z2212⟩,⟨Z3087,(R Z6640 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z659 79),Z4188,Z7451,(R u79 Z659 79)⟩,⟨Z1402,Z5137,Z1402,Z1402⟩,⟨(R u102 Z2382 102),Z6088,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3228,Z6777,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R Z6994 u104 104),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4632,Z7757,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),(R Z5360 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6242,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3691,Z7132,(R u79 Z335 79)⟩,⟨Z1085,(R Z4802 u96 96),Z1085,Z1085⟩,⟨Z2029,Z5694,Z2029,Z2029⟩,⟨(R u49 Z2921 49),Z6532,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3984 u84 84),Z7252,(R u79 Z556 79)⟩,⟨(R u90 Z1316 90),(R Z5010 u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2248,Z5991,Z2248,Z2248⟩,⟨(R u116 Z3114 116),Z6675,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z704,(R Z4244 u84 84),(R Z7617 u104 104),Z704⟩,⟨Z1452,Z5189,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6125,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z6831,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3291 127),Z6892,(R u1 Z8 1)⟩,⟨(R u15 Z727 15),(R Z4306 u86 86),Z7677,(R u15 Z727 15)⟩,⟨Z1508,(R Z5220 u84 84),Z1508,Z1508⟩,⟨(R u49 Z2518 49),Z6154,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z178,Z3553,Z7043,Z178⟩,⟨Z938,Z4718,Z7804,Z938⟩,⟨Z1886,(R Z5413 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6319,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3763,Z7163,(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1176 u88 88),Z4897,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2137 42),(R Z5751 u96 96),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z2992,Z6568,Z2992,Z2992⟩⟩,⟨⟨Z604,(R Z4060 u86 86),Z7296,Z604⟩,⟨(R u90 Z1336 90),(R (R Z5062 u84 84) u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2313,Z6030,Z2313,Z2313⟩,⟨Z3182,Z6729,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z6911,(R u65 Z34 65)⟩,⟨(R u79 Z749 79),Z4440,(R Z7714 u104 104),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5288 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6188,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z233 65),Z3598,Z7080,(R u65 Z233 65)⟩,⟨(R u24 Z976 24),Z4756,Z7845,(R u24 Z976 24)⟩,⟨(R u102 Z1957 102),(R Z5462 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2787 102),Z6456,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z452 65),Z3830,Z7194,(R u65 Z452 65)⟩,⟨(R u24 Z1194 24),(R Z4933 u84 84),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u42 Z2153 42),Z5856,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3049 127),Z6612,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4128 u86 86),Z7423,(R u15 Z620 15)⟩,⟨Z1376,Z5090,Z1376,Z1376⟩,⟨Z2351,Z6063,Z2351,Z2351⟩,⟨Z3214,Z6749,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,Z6977,(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R Z4524 u96 96),Z7740,(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5323 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,Z6215,Z2594,Z2594⟩⟩,⟨⟨(R u102 Z288 102),Z3644,Z7118,(R u102 Z288 102)⟩,⟨(R Z1071 u86 86),(R Z4783 u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1980,Z5628,Z1980,Z1980⟩,⟨(R u127 Z2847 127),Z6502,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z518 15),Z3876,Z7237,(R u15 Z518 15)⟩,⟨(R u90 Z1262 90),Z4960,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2224,Z5954,Z2224,Z2224⟩,⟨(R Z3095 u52 52),Z6656,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z683,(R (R Z4192 u84 84) u86 86),Z7488,Z683⟩,⟨Z1412,(R Z5144 u96 96),Z1412,Z1412⟩,⟨(R u102 Z2389 102),Z6100,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),Z6791,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,Z7000,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4644,Z7762,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1799 100),(R (R Z5367 u86 86) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6256,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3710,(R Z7138 u104 104),(R u79 Z344 79)⟩,⟨(R u24 Z1089 24),Z4848,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2050,(R Z5726 u96 96),Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z6540,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z579,Z4000,Z7263,Z579⟩,⟨(R u90 Z1320 90),Z5032,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u42 Z2255 42),Z5999,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3124,Z6686,Z3124,Z3124⟩⟩,⟨⟨Z708,(R Z4255 u86 86),Z7632,Z708⟩,⟨Z1471,(R (R Z5196 u84 84) u86 86),Z1471,Z1471⟩,⟨Z2475,Z6131,Z2475,Z2475⟩,⟨(R u127 Z3258 127),Z6843,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3296 127),Z6896,(R u65 Z19 65)⟩,⟨(R u15 Z732 15),Z4320,Z7688,(R u15 Z732 15)⟩,⟨Z1515,(R Z5245 u84 84),Z1515,Z1515⟩,⟨(R u113 Z2527 113),Z6162,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3560,Z7049,(R Z188 u84 84)⟩,⟨Z960,Z4732,(R Z7818 u104 104),Z960⟩,⟨(R Z1896 u38 38),(R Z5417 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6334,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3774,Z7172,(R u1 Z420 1)⟩,⟨Z1181,(R Z4904 u84 84),Z1181,Z1181⟩,⟨(R u42 Z2141 42),Z5825,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u90 Z3004 90),Z6583,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z608,(R Z4080 u96 96),(R Z7336 u104 104),Z608⟩,⟨(R u90 Z1340 90),(R Z5071 u84 84),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2326,Z6035,Z2326,Z2326⟩,⟨Z3194,Z6735,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3355,Z6916,(R u1 Z38 1)⟩,⟨(R u79 Z753 79),Z4460,Z7719,(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5300 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6195,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3615,Z7099,Z244⟩,⟨Z984,Z4764,Z984,Z984⟩,⟨(R u102 Z1967 102),Z5497,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2796 102),(R Z6468 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u42 Z466 42),Z3849,Z7201,(R u42 Z466 42)⟩,⟨(R u24 Z1198 24),(R Z4937 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u42 Z2157 42),Z5860,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3057 127),Z6624,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4146 u96 96),Z7434,(R u15 Z634 15)⟩,⟨Z1389,Z5115,Z1389,Z1389⟩,⟨Z2358,Z6068,Z2358,Z2358⟩,⟨Z3220,Z6759,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z87,Z3434,Z6983,Z87⟩,⟨(R u79 Z786 79),(R Z4538 u96 96),Z7744,(R u79 Z786 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5340 u86 86),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2610 49),Z6220,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3661,Z7123,(R u15 Z308 15)⟩,⟨(R u24 Z1077 24),(R (R Z4788 u86 86) u96 96),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2002,Z5643,Z2002,Z2002⟩,⟨Z2855,Z6511,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z531 15),Z3881,(R Z7241 u104 104),(R u15 Z531 15)⟩,⟨(R u90 Z1268 90),Z4989,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2237,Z5960,Z2237,Z2237⟩,⟨(R u116 Z3105 116),Z6666,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z691,(R Z4208 u84 84),(R Z7590 u104 104),Z691⟩,⟨(R Z1416 u26 26),Z5166,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2401,Z6106,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z6822 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z139,Z3496,(R Z7018 u104 104),Z139⟩,⟨(R Z886 u26 26),Z4680,Z7775,(R Z886 u26 26)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5371 u86 86) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6270,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩⟩,⟨⟨Z364,Z3722,(R Z7145 u104 104),Z364⟩,⟨Z1093,(R Z4855 u96 96),Z1093,Z1093⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5731 u96 96),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2952 113),Z6548,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z586,Z4020,(R Z7273 u104 104),Z586⟩,⟨(R u90 Z1324 90),Z5044,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2274,Z6007,Z2274,Z2274⟩,⟨(R u63 Z3140 63),Z6696,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z713,(R Z4266 u86 86),Z7641,Z713⟩,⟨Z1490,(R (R Z5203 u84 84) u86 86),Z1490,Z1490⟩,⟨Z2479,Z6136,Z2479,Z2479⟩,⟨(R u127 Z3263 127),(R Z6867 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z6901,(R u65 Z23 65)⟩,⟨(R u15 Z741 15),Z4348,Z7693,(R u15 Z741 15)⟩,⟨(R Z1525 u26 26),(R (R Z5260 u84 84) u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2531 113),Z6167,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3578,(R Z7061 u104 104),(R u1 Z211 1)⟩,⟨(R Z965 u84 84),(R Z4740 u96 96),(R Z7826 u104 104),(R Z965 u84 84)⟩,⟨(R u102 Z1905 102),Z5442,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2768,Z6410,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z434 65),Z3810,(R Z7181 u104 104),(R u65 Z434 65)⟩,⟨(R u24 Z1186 24),Z4917,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u42 Z2145 42),Z5829,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3018,Z6595,Z3018,Z3018⟩⟩,⟨⟨Z612,Z4104,Z7348,Z612⟩,⟨Z1355,(R Z5076 u86 86),Z1355,Z1355⟩,⟨Z2339,Z6042,Z2339,Z2339⟩,⟨Z3198,Z6740,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,Z6936,(R u1 Z43 1)⟩,⟨Z758,(R Z4472 u96 96),Z7726,Z758⟩,⟨(R u24 Z1623 24),(R Z5307 u84 84),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6202,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3620,Z7105,(R Z271 u38 38)⟩,⟨Z1044,(R Z4769 u84 84),Z1044,Z1044⟩,⟨(R (R u102 Z1971 102) u104 104),Z5505,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u63 Z2815 63),Z6476,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u90 Z488 90),Z3861,Z7228,(R u90 Z488 90)⟩,⟨(R u24 Z1202 24),(R Z4944 u86 86),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2191,Z5869,Z2191,Z2191⟩,⟨Z3068,Z6628,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),Z4172,Z7439,(R u79 Z648 79)⟩,⟨Z1394,Z5133,Z1394,Z1394⟩,⟨(R u42 Z2367 42),Z6080,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3224,Z6768,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z6987,(R u1 Z100 1)⟩,⟨(R u79 Z793 79),(R Z4548 u96 96),(R Z7752 u104 104),(R u79 Z793 79)⟩,⟨Z1783,(R Z5350 u86 86),Z1783,Z1783⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6230,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3684,Z7128,(R u15 Z320 15)⟩,⟨Z1081,(R Z4795 u86 86),Z1081,Z1081⟩,⟨(R Z2024 u104 104),(R Z5661 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 Z2886 116),Z6518,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u79 Z545 79),Z3886,Z7246,(R u79 Z545 79)⟩,⟨Z1277,(R Z5006 u96 96),Z1277,Z1277⟩,⟨Z2242,Z5966,Z2242,Z2242⟩,⟨Z3110,Z6670,Z3110,Z3110⟩⟩,⟨⟨Z696,(R Z4232 u84 84),Z7604,Z696⟩,⟨(R u90 Z1424 90),Z5179,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6119,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z6827,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z158,Z3506,Z7026,Z158⟩,⟨(R (R Z913 u84 84) u86 86),Z4694,Z7782,(R (R Z913 u84 84) u86 86)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5404 u86 86),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u49 Z2706 49),Z6278,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3737,(R Z7153 u104 104),(R u24 Z372 24)⟩,⟨Z1129,Z4877,Z1129,Z1129⟩,⟨Z2122,(R Z5741 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6554,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z590,Z4036,Z7279,Z590⟩,⟨(R u90 Z1328 90),Z5049,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u100 Z2285 100),Z6012,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3154 127),Z6711,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z717,(R (R Z4272 u86 86) u96 96),Z7651,Z717⟩,⟨Z1495,(R (R Z5207 u84 84) u86 86),Z1495,Z1495⟩,⟨Z2503,(R Z6143 u104 104),Z2503,Z2503⟩,⟨(R u63 Z3267 63),Z6876,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3272 63),Z6889,(R u1 Z4 1)⟩,⟨Z722,(R Z4298 u86 86),(R Z7671 u104 104),Z722⟩,⟨Z1502,(R Z5217 u84 84),Z1502,Z1502⟩,⟨(R u49 Z2511 49),Z6150,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z172,Z3536,Z7038,Z172⟩,⟨Z935,Z4712,(R Z7797 u104 104),Z935⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5409 u86 86),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2731 113),Z6306,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3760,Z7159,(R (R Z402 u88 88) u104 104)⟩,⟨Z1167,Z4890,Z1167,Z1167⟩,⟨(R Z2133 u106 106),(R Z5748 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u42 Z2979 42),Z6564,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z600,Z4052,Z7286,Z600⟩,⟨(R u90 Z1333 90),(R (R Z5057 u84 84) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,Z6026,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z6720,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,Z6908,(R u65 Z30 65)⟩,⟨(R u79 Z746 79),Z4368,Z7710,(R u79 Z746 79)⟩,⟨(R u90 Z1545 90),(R (R Z5266 u84 84) u96 96),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2537 113),Z6182,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3593,Z7072,(R u65 Z226 65)⟩,⟨Z972,Z4750,Z7836,Z972⟩,⟨Z1923,(R Z5459 u96 96),Z1923,Z1923⟩,⟨(R Z2779 u38 38),Z6446,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z447 65),Z3817,Z7191,(R u65 Z447 65)⟩,⟨(R u24 Z1191 24),(R (R Z4926 u84 84) u96 96),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u42 Z2150 42),Z5834,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3036 63),Z6608,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z617,Z4120,(R Z7382 u104 104),Z617⟩,⟨Z1370,(R Z5085 u86 86),Z1370,Z1370⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨Z3208,Z6746,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,Z6970,(R u65 Z64 65)⟩,⟨(R u15 Z763 15),Z4504,Z7735,(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5314 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2575 113),Z6211,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3639,Z7113,(R u102 Z282 102)⟩,⟨Z1064,(R Z4780 u84 84),Z1064,Z1064⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5606 u96 96),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6494,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u90 Z502 90),Z3873,Z7233,(R u90 Z502 90)⟩,⟨(R Z1257 u26 26),(R Z4951 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2214,Z5935,Z2214,Z2214⟩,⟨(R Z3092 u52 52),(R Z6652 u104 104),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4189 u84 84) u86 86),(R Z7472 u104 104),(R u79 Z660 79)⟩,⟨Z1403,(R Z5140 u96 96),Z1403,Z1403⟩,⟨(R u102 Z2383 102),Z6094,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3229,Z6778,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z6995,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4634,Z7758,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1796 100),(R Z5361 u86 86),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2635 113),Z6246,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3694,Z7133,(R u79 Z340 79)⟩,⟨Z1086,Z4810,Z1086,Z1086⟩,⟨Z2038,Z5698,Z2038,Z2038⟩,⟨(R u49 Z2927 49),Z6535,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z557 79),(R Z3986 u86 86),Z7253,(R u79 Z557 79)⟩,⟨(R u90 Z1317 90),(R Z5011 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2249,Z5992,Z2249,Z2249⟩,⟨(R u116 Z3115 116),Z6676,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z705,(R Z4248 u84 84),Z7625,Z705⟩,⟨Z1464,Z5192,Z1464,Z1464⟩,⟨Z2454,Z6126,Z2454,Z2454⟩,⟨(R u127 Z3255 127),(R Z6832 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3292 127),Z6893,(R u1 Z9 1)⟩,⟨(R u15 Z729 15),(R Z4308 u86 86),Z7678,(R u15 Z729 15)⟩,⟨Z1509,(R Z5221 u84 84),Z1509,Z1509⟩,⟨(R u49 Z2524 49),Z6155,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3555,(R Z7046 u104 104),(R u100 Z180 100)⟩,⟨Z939,Z4720,Z7807,Z939⟩,⟨(R Z1892 u38 38),(R Z5414 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6326,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z406,Z3764,Z7165,Z406⟩,⟨(R Z1177 u88 88),Z4898,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2138 42),(R Z5752 u96 96),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u90 Z2995 90),Z6571,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z605,Z4072,Z7331,Z605⟩,⟨(R u90 Z1337 90),(R Z5067 u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2317,Z6031,Z2317,Z2317⟩,⟨Z3184,Z6731,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z35,Z3351,Z6912,Z35⟩,⟨(R u79 Z750 79),Z4448,(R Z7716 u104 104),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5289 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z6190,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3602,Z7081,(R u65 Z237 65)⟩,⟨Z978,(R Z4757 u96 96),Z7848,Z978⟩,⟨(R u102 Z1958 102),(R Z5463 u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2790,Z6460,Z2790,Z2790⟩⟩,⟨⟨Z455,Z3845,(R Z7195 u104 104),Z455⟩,⟨(R u24 Z1195 24),(R Z4934 u84 84),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u42 Z2154 42),Z5857,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3050 127),Z6615,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4132,Z7424,(R u15 Z621 15)⟩,⟨Z1381,(R Z5091 u96 96),Z1381,Z1381⟩,⟨Z2352,Z6064,Z2352,Z2352⟩,⟨Z3215,Z6752,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,Z6980,(R u65 Z69 65)⟩,⟨(R u15 Z767 15),(R Z4532 u96 96),(R Z7741 u104 104),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5324 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2607 49),Z6216,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3645,Z7120,(R u102 Z291 102)⟩,⟨(R Z1072 u86 86),(R Z4784 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1983,Z5638,Z1983,Z1983⟩,⟨(R u127 Z2849 127),Z6504,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z519 15),Z3878,Z7238,(R u15 Z519 15)⟩,⟨(R u90 Z1264 90),Z4962,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,Z5955,Z2229,Z2229⟩,⟨(R Z3096 u52 52),Z6658,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z688,(R Z4194 u84 84),Z7573,Z688⟩,⟨Z1413,(R Z5145 u96 96),Z1413,Z1413⟩,⟨Z2390,Z6102,Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z6817,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7010,(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4648,Z7765,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1800 100),(R (R Z5368 u86 86) u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6258,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩⟩,⟨⟨(R u79 Z346 79),Z3716,Z7139,(R u79 Z346 79)⟩,⟨(R u24 Z1090 24),(R Z4851 u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5727 u96 96),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R Z6544 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z580,Z4004,Z7267,Z580⟩,⟨(R u90 Z1321 90),Z5034,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2258 42),Z6000,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3127 63),Z6687,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z710,(R Z4256 u86 86),Z7633,Z710⟩,⟨Z1478,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1478,Z1478⟩,⟨Z2476,Z6132,Z2476,Z2476⟩,⟨(R u127 Z3259 127),Z6847,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3298 127),Z6897,(R u65 Z20 65)⟩,⟨(R u15 Z734 15),(R Z4326 u96 96),(R Z7690 u104 104),(R u15 Z734 15)⟩,⟨Z1516,(R (R Z5247 u84 84) u96 96),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6163,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z194,Z3561,Z7051,Z194⟩,⟨Z961,Z4733,(R Z7819 u104 104),Z961⟩,⟨(R u102 Z1899 102),Z5431,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,Z6336,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z423 1),Z3787,Z7173,(R u1 Z423 1)⟩,⟨(R u24 Z1183 24),(R Z4905 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u42 Z2142 42),Z5826,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u90 Z3006 90),Z6584,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z609,Z4092,Z7338,Z609⟩,⟨Z1341,(R Z5072 u84 84),Z1341,Z1341⟩,⟨Z2328,Z6036,Z2328,Z2328⟩,⟨Z3195,Z6737,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3357,Z6921,(R u1 Z39 1)⟩,⟨(R u79 Z754 79),Z4464,Z7721,(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5301 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6196,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z247,Z3616,(R Z7100 u104 104),Z247⟩,⟨(R u24 Z987 24),Z4766,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1968 102),Z5499,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2801 u86 86),Z6470,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u42 Z472 42),Z3854,Z7216,(R u42 Z472 42)⟩,⟨(R u24 Z1199 24),(R Z4939 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u42 Z2158 42),Z5863,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3061 127),Z6625,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4148 u96 96),Z7435,(R u79 Z645 79)⟩,⟨Z1390,(R Z5116 u96 96),Z1390,Z1390⟩,⟨(R u42 Z2360 42),Z6071,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3221,Z6762,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z88,Z3437,Z6984,Z88⟩,⟨(R u79 Z788 79),(R Z4540 u96 96),Z7747,(R u79 Z788 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z5341 u86 86) u96 96),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2619 u52 52),Z6226,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u15 Z309 15),Z3663,Z7124,(R u15 Z309 15)⟩,⟨(R u24 Z1078 24),(R Z4791 u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2015,(R Z5655 u96 96),Z2015,Z2015⟩,⟨Z2859,Z6512,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z539 79),Z3882,Z7242,(R u79 Z539 79)⟩,⟨(R u90 Z1271 90),(R Z4991 u96 96),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2238,Z5962,Z2238,Z2238⟩,⟨(R u116 Z3106 116),Z6667,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z693,(R (R Z4210 u84 84) u96 96),Z7591,Z693⟩,⟨(R Z1418 u26 26),Z5167,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6107,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6823,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z141,Z3498,(R Z7020 u104 104),Z141⟩,⟨Z887,Z4684,(R Z7776 u104 104),Z887⟩,⟨(R u100 Z1848 100),(R (R Z5372 u86 86) u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 (R u100 Z2690 100) 116),Z6274,(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩⟩,⟨⟨(R u24 Z365 24),Z3724,Z7146,(R u24 Z365 24)⟩,⟨Z1094,(R Z4856 u96 96),Z1094,Z1094⟩,⟨Z2083,(R Z5738 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2953 113),Z6550,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z587,Z4028,(R Z7276 u104 104),Z587⟩,⟨(R u90 Z1325 90),Z5045,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2275,Z6008,Z2275,Z2275⟩,⟨(R u127 Z3151 127),Z6698,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z714,(R Z4268 u86 86),(R Z7645 u104 104),Z714⟩,⟨Z1491,(R (R Z5204 u84 84) u86 86),Z1491,Z1491⟩,⟨Z2493,Z6138,Z2493,Z2493⟩,⟨Z3264,(R Z6868 u104 104),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z6902,(R u65 Z24 65)⟩,⟨(R u79 Z742 79),Z4352,Z7695,(R u79 Z742 79)⟩,⟨(R Z1526 u26 26),(R (R Z5262 u84 84) u96 96),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2532 113),Z6168,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3579,Z7063,(R u1 Z213 1)⟩,⟨(R Z966 u84 84),Z4743,(R Z7829 u104 104),(R Z966 u84 84)⟩,⟨(R u102 Z1906 102),(R Z5443 u96 96),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2775,Z6412,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3811,Z7183,(R u65 Z437 65)⟩,⟨(R u24 Z1187 24),Z4920,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u42 Z2146 42),Z5830,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3019 63),Z6596,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z613,Z4106,Z7351,Z613⟩,⟨Z1362,(R (R Z5077 u86 86) u96 96),Z1362,Z1362⟩,⟨Z2342,Z6050,Z2342,Z2342⟩,⟨Z3199,(R Z6741 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z6941,(R u1 Z44 1)⟩,⟨(R u15 Z759 15),Z4484,Z7728,(R u15 Z759 15)⟩,⟨Z1629,(R Z5308 u84 84),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6203,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3632,Z7106,(R Z272 u38 38)⟩,⟨Z1045,(R Z4771 u84 84),Z1045,Z1045⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5587 u96 96),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u63 Z2824 63),Z6478,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3863,Z7229,(R u90 Z491 90)⟩,⟨(R u24 Z1205 24),(R Z4946 u86 86),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2197,Z5887,Z2197,Z2197⟩,⟨Z3071,(R Z6632 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),Z4176,Z7442,(R u79 Z656 79)⟩,⟨Z1399,Z5134,Z1399,Z1399⟩,⟨(R u102 Z2376 102),Z6082,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3225,Z6769,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,Z6988,(R u1 Z102 1)⟩,⟨(R Z810 u96 96),(R Z4550 u96 96),(R Z7753 u104 104),(R Z810 u96 96)⟩,⟨(R Z1786 u36 36),(R Z5351 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6231,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3686,Z7129,(R u79 Z328 79)⟩,⟨Z1082,(R Z4796 u86 86),Z1082,Z1082⟩,⟨(R Z2025 u104 104),(R Z5662 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u116 Z2896 116),Z6520,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u79 Z550 79),Z3966,Z7247,(R u79 Z550 79)⟩,⟨Z1280,(R Z5007 u96 96),Z1280,Z1280⟩,⟨(R u42 Z2243 42),Z5982,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u116 Z3111 116),Z6671,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z697,(R Z4236 u84 84),Z7611,Z697⟩,⟨(R u90 Z1436 90),Z5183,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6122,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z6828,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3517,Z7027,(R Z163 u36 36)⟩,⟨Z917,Z4696,Z7783,Z917⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5405 u86 86),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u49 Z2707 49),Z6280,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z380,Z3739,(R Z7154 u104 104),Z380⟩,⟨(R u24 Z1130 24),Z4878,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2125,(R Z5743 u96 96),Z2125,Z2125⟩,⟨Z2961,Z6555,Z2961,Z2961⟩⟩,⟨⟨Z591,Z4038,Z7281,Z591⟩,⟨(R u90 Z1329 90),Z5051,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u100 Z2286 100),Z6015,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u127 Z3162 127),Z6712,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z718,(R Z4284 u86 86),Z7655,Z718⟩,⟨Z1496,(R Z5210 u84 84),Z1496,Z1496⟩,⟨(R Z2504 u104 104),(R Z6144 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),Z6877,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3273 63),Z6890,(R u1 Z5 1)⟩,⟨Z723,(R Z4300 u86 86),(R Z7672 u104 104),Z723⟩,⟨Z1503,(R Z5218 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6151,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3547,Z7041,(R u100 Z174 100)⟩,⟨Z936,Z4714,(R Z7802 u104 104),Z936⟩,⟨Z1871,(R Z5411 u86 86),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6310,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3761,Z7161,(R (R Z403 u88 88) u104 104)⟩,⟨Z1168,Z4891,Z1168,Z1168⟩,⟨(R Z2134 u106 106),(R Z5749 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2982 42),Z6566,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z601,(R Z4056 u84 84),Z7288,Z601⟩,⟨(R u90 Z1334 90),(R Z5058 u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2300,Z6027,Z2300,Z2300⟩,⟨Z3175,(R Z6724 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z6909,(R u65 Z31 65)⟩,⟨(R u79 Z747 79),Z4424,Z7711,(R u79 Z747 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5267 u84 84) u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2538 113),Z6184,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3595,(R Z7075 u104 104),(R u65 Z227 65)⟩,⟨Z973,(R Z4751 u84 84),Z7839,Z973⟩,⟨(R u102 Z1955 102),(R Z5460 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2781,Z6454,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z449 65),Z3823,Z7192,(R u65 Z449 65)⟩,⟨(R u24 Z1192 24),(R Z4931 u84 84),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u42 Z2151 42),Z5853,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3037 63),Z6610,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R Z4124 u84 84),Z7387,Z618⟩,⟨Z1371,(R Z5086 u86 86),Z1371,Z1371⟩,⟨Z2348,Z6059,Z2348,Z2348⟩,⟨Z3212,Z6747,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3405,Z6971,(R u65 Z66 65)⟩,⟨(R u15 Z764 15),Z4508,Z7736,(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2576 113),Z6212,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z284,Z3641,Z7116,Z284⟩,⟨Z1065,(R Z4781 u84 84),Z1065,Z1065⟩,⟨Z1977,Z5626,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6495,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z507 u106 106),Z3874,Z7234,(R Z507 u106 106)⟩,⟨(R Z1259 u26 26),Z4953,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2217,Z5939,Z2217,Z2217⟩,⟨(R Z3093 u52 52),Z6654,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z669,(R (R Z4190 u84 84) u86 86),Z7481,Z669⟩,⟨Z1404,(R Z5142 u96 96),Z1404,Z1404⟩,⟨Z2384,Z6098,Z2384,Z2384⟩,⟨(R u63 Z3232 63),Z6782,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,Z6996,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4636,Z7759,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u100 Z1797 100),(R Z5362 u86 86),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2636 113),Z6250,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3696,Z7135,(R u79 Z341 79)⟩,⟨(R u24 Z1087 24),(R Z4827 u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2039,Z5704,Z2039,Z2039⟩,⟨(R u49 Z2930 49),Z6536,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z565,(R Z3988 u86 86),Z7255,Z565⟩,⟨(R u90 Z1318 90),Z5030,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2252,Z5995,Z2252,Z2252⟩,⟨(R u116 Z3117 116),Z6682,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z706,(R Z4252 u84 84),Z7626,Z706⟩,⟨Z1465,(R (R Z5193 u84 84) u86 86),Z1465,Z1465⟩,⟨Z2465,Z6127,Z2465,Z2465⟩,⟨(R u127 Z3256 127),Z6837,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3293 127),(R Z6894 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z730 15),(R Z4310 u86 86),Z7680,(R u15 Z730 15)⟩,⟨Z1510,(R (R Z5236 u84 84) u96 96),Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6156,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3557,Z7047,(R u100 Z182 100)⟩,⟨Z940,Z4724,Z7811,Z940⟩,⟨(R Z1893 u38 38),(R Z5415 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6328,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,Z7166,(R u1 Z414 1)⟩,⟨(R Z1179 u88 88),Z4900,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2139 42),Z5823,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u90 Z2998 90),Z6579,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z606,Z4076,Z7332,Z606⟩,⟨(R u90 Z1338 90),(R Z5068 u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2318,Z6032,Z2318,Z2318⟩,⟨Z3188,Z6732,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3352,Z6913,(R u1 Z36 1)⟩,⟨(R u79 Z751 79),Z4452,(R Z7717 u104 104),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5298 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z6191,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3613,Z7096,(R u65 Z238 65)⟩,⟨(R u24 Z981 24),Z4762,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1959 102),Z5484,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2791 102),Z6463,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z459,Z3847,Z7197,Z459⟩,⟨(R u24 Z1196 24),(R Z4935 u84 84),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u42 Z2155 42),Z5858,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3051 127),Z6616,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4140,Z7429,(R u15 Z622 15)⟩,⟨Z1382,Z5097,Z1382,Z1382⟩,⟨(R u42 Z2354 42),Z6066,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3218,Z6753,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3432,Z6981,(R u65 Z70 65)⟩,⟨(R u15 Z768 15),(R Z4534 u96 96),Z7742,(R u15 Z768 15)⟩,⟨Z1712,(R Z5325 u86 86),Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6218,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3649,(R Z7121 u104 104),(R Z294 u86 86)⟩,⟨(R Z1074 u86 86),(R Z4786 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1989,Z5639,Z1989,Z1989⟩,⟨(R u127 Z2850 127),(R Z6508 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z525 15),Z3879,Z7239,(R u15 Z525 15)⟩,⟨(R u90 Z1265 90),Z4964,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,Z5956,Z2230,Z2230⟩,⟨(R Z3097 u52 52),Z6659,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z689,(R Z4196 u84 84),Z7577,Z689⟩,⟨Z1414,(R Z5146 u96 96),Z1414,Z1414⟩,⟨(R u102 Z2394 102),Z6103,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),Z6818,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R Z7016 u104 104),(R u65 Z129 65)⟩,⟨Z864,Z4676,Z7768,Z864⟩,⟨Z1817,(R (R Z5369 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u116 Z2684 116),Z6262,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨Z353,Z3718,Z7143,Z353⟩,⟨(R u24 Z1091 24),(R Z4853 u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5728 u96 96),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),Z6546,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z581,(R Z4006 u96 96),Z7270,Z581⟩,⟨(R u90 Z1322 90),Z5042,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2261,(R Z6004 u104 104),Z2261,Z2261⟩,⟨(R u63 Z3128 63),Z6688,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z711,(R Z4262 u86 86),(R Z7636 u104 104),Z711⟩,⟨Z1481,(R (R Z5200 u84 84) u86 86),Z1481,Z1481⟩,⟨Z2477,Z6134,Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R Z6863 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3316 u96 96),Z6899,(R u65 Z21 65)⟩,⟨(R u15 Z737 15),(R Z4328 u96 96),Z7691,(R u15 Z737 15)⟩,⟨Z1520,(R Z5255 u84 84),Z1520,Z1520⟩,⟨(R u113 Z2529 113),Z6164,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3572,Z7052,(R u1 Z200 1)⟩,⟨Z962,(R Z4734 u84 84),(R Z7822 u104 104),Z962⟩,⟨(R u102 Z1900 102),(R Z5432 u96 96),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2755,Z6346,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z426 1),Z3791,Z7176,(R u1 Z426 1)⟩,⟨(R u24 Z1184 24),Z4909,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u42 Z2143 42),Z5827,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u90 Z3009 90),Z6587,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z610,Z4098,Z7341,Z610⟩,⟨Z1343,(R Z5073 u86 86),Z1343,Z1343⟩,⟨Z2329,Z6038,Z2329,Z2329⟩,⟨Z3196,Z6738,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z6930,(R u1 Z41 1)⟩,⟨(R u79 Z755 79),Z4468,Z7722,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5303 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6199,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3618,Z7102,(R Z269 u38 38)⟩,⟨Z1023,Z4767,Z1023,Z1023⟩,⟨(R u102 Z1969 102),Z5502,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2806,Z6472,Z2806,Z2806⟩⟩,⟨⟨(R Z480 u26 26),Z3858,Z7226,(R Z480 u26 26)⟩,⟨(R u24 Z1200 24),(R Z4940 u86 86),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2159 42),Z5864,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3062 127),Z6626,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4160,Z7436,(R u79 Z646 79)⟩,⟨Z1392,Z5125,Z1392,Z1392⟩,⟨(R u42 Z2361 42),Z6078,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3222,Z6763,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,(R Z6985 u104 104),(R u1 Z91 1)⟩,⟨(R u79 Z789 79),(R Z4542 u96 96),(R Z7748 u104 104),(R u79 Z789 79)⟩,⟨Z1765,(R Z5348 u86 86),Z1765,Z1765⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6227,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3665,Z7126,(R u15 Z315 15)⟩,⟨(R u24 Z1079 24),(R Z4793 u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2016,(R Z5659 u96 96),Z2016,Z2016⟩,⟨(R u24 Z2875 24),Z6514,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z543 79),Z3883,Z7243,(R u79 Z543 79)⟩,⟨Z1273,Z4996,Z1273,Z1273⟩,⟨Z2240,Z5963,Z2240,Z2240⟩,⟨(R u116 Z3108 116),Z6668,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z694,(R (R Z4212 u84 84) u96 96),Z7592,Z694⟩,⟨(R Z1420 u26 26),Z5168,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6110,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),Z6824,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z146,Z3500,(R Z7021 u104 104),Z146⟩,⟨(R Z888 u26 26),Z4688,(R Z7777 u104 104),(R Z888 u26 26)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5391 u86 86),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 (R Z2695 u84 84) 116),Z6275,(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩⟩,⟨⟨Z366,Z3733,Z7151,Z366⟩,⟨Z1095,(R Z4857 u96 96),Z1095,Z1095⟩,⟨(R u42 Z2084 42),(R Z5739 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2955 113),Z6551,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z588,Z4032,(R Z7277 u104 104),Z588⟩,⟨(R u90 Z1326 90),Z5046,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u100 Z2276 100),Z6010,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3152 127),Z6699,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,(R (R Z4270 u86 86) u96 96),Z7646,Z715⟩,⟨Z1493,(R (R Z5205 u84 84) u86 86),Z1493,Z1493⟩,⟨(R Z2501 u104 104),Z6139,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3265 63),Z6873,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,Z6905,(R u65 Z25 65)⟩,⟨(R u79 Z743 79),Z4356,Z7696,(R u79 Z743 79)⟩,⟨(R u90 Z1532 90),(R (R Z5263 u84 84) u96 96),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2533 113),Z6170,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z218,Z3585,Z7066,Z218⟩,⟨(R Z967 u84 84),Z4745,(R Z7832 u104 104),(R Z967 u84 84)⟩,⟨(R u102 Z1907 102),Z5453,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2776 u38 38),Z6430,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3813,Z7186,(R u65 Z440 65)⟩,⟨(R u24 Z1188 24),(R (R Z4921 u84 84) u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u42 Z2147 42),Z5831,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3023 63),Z6597,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z614,Z4108,Z7357,Z614⟩,⟨Z1364,(R Z5082 u86 86),Z1364,Z1364⟩,⟨Z2343,Z6054,Z2343,Z2343⟩,⟨Z3200,Z6742,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z6944,(R u1 Z45 1)⟩,⟨(R u15 Z760 15),Z4492,Z7729,(R u15 Z760 15)⟩,⟨Z1659,(R Z5310 u84 84),Z1659,Z1659⟩,⟨(R u116 (R u113 Z2571 113) 116),Z6204,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3633,Z7107,(R Z273 u38 38)⟩,⟨Z1046,(R (R Z4773 u84 84) u96 96),Z1046,Z1046⟩,⟨(R (R u102 Z1973 102) u104 104),Z5596,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u63 Z2826 63),Z6488,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z496,Z3864,Z7230,Z496⟩,⟨(R u24 Z1206 24),(R Z4948 u86 86),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2210,Z5891,Z2210,Z2210⟩,⟨Z3075,(R Z6634 u104 104),Z3075,Z3075⟩⟩,⟨⟨(R u79 Z657 79),Z4180,Z7443,(R u79 Z657 79)⟩,⟨Z1400,Z5135,Z1400,Z1400⟩,⟨Z2377,Z6083,Z2377,Z2377⟩,⟨Z3226,(R Z6772 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z6990,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4552 u96 96),Z7754,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1787 u36 36),(R (R Z5352 u86 86) u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z6232,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3689,(R Z7130 u104 104),(R u79 Z331 79)⟩,⟨Z1083,(R Z4797 u86 86),Z1083,Z1083⟩,⟨(R Z2027 u104 104),Z5683,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6526,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z551 79),Z3976,(R Z7250 u104 104),(R u79 Z551 79)⟩,⟨Z1287,(R Z5008 u96 96),Z1287,Z1287⟩,⟨(R u42 Z2245 42),Z5984,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u116 Z3112 116),Z6672,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z702,(R Z4240 u84 84),(R Z7612 u104 104),Z702⟩,⟨(R (R Z1445 u84 84) u96 96),Z5184,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6123,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z6829,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3519,Z7029,(R Z164 u36 36)⟩,⟨Z922,Z4700,Z7786,Z922⟩,⟨(R u100 Z1859 100),(R Z5406 u86 86),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2717 49),Z6286,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z390,Z3756,(R Z7156 u104 104),Z390⟩,⟨Z1141,Z4879,Z1141,Z1141⟩,⟨Z2128,(R Z5744 u96 96),Z2128,Z2128⟩,⟨Z2965,Z6556,Z2965,Z2965⟩⟩,⟨⟨Z593,Z4040,Z7282,Z593⟩,⟨(R u90 Z1330 90),Z5052,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2287,Z6016,Z2287,Z2287⟩,⟨(R u127 Z3163 127),Z6713,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z719,(R Z4290 u86 86),Z7666,Z719⟩,⟨Z1497,(R (R Z5211 u84 84) u96 96),Z1497,Z1497⟩,⟨(R Z2505 u104 104),Z6146,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),Z6884,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3274 63),Z6891,(R u1 Z6 1)⟩,⟨(R u15 Z726 15),(R Z4304 u86 86),Z7673,(R u15 Z726 15)⟩,⟨Z1504,(R Z5219 u84 84),Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z6152,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3551,Z7042,(R u100 Z176 100)⟩,⟨Z937,Z4716,Z7803,Z937⟩,⟨Z1885,(R Z5412 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2733 113),Z6312,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3762,Z7162,(R (R Z404 u88 88) u104 104)⟩,⟨Z1174,Z4894,Z1174,Z1174⟩,⟨Z2135,(R Z5750 u96 96),Z2135,Z2135⟩,⟨(R Z2987 u26 26),Z6567,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z602,(R Z4058 u86 86),Z7292,Z602⟩,⟨(R u90 Z1335 90),(R Z5061 u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2312,Z6028,Z2312,Z2312⟩,⟨Z3177,Z6726,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R Z6910 u104 104),(R u65 Z32 65)⟩,⟨(R u79 Z748 79),(R Z4428 u96 96),(R Z7713 u104 104),(R u79 Z748 79)⟩,⟨Z1553,(R Z5287 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2540 113),Z6186,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3596,Z7077,(R u65 Z232 65)⟩,⟨(R u24 Z975 24),(R Z4752 u86 86),Z7842,(R u24 Z975 24)⟩,⟨(R u102 Z1956 102),(R Z5461 u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2782 102),Z6455,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3829,Z7193,(R u65 Z450 65)⟩,⟨(R u24 Z1193 24),(R Z4932 u84 84),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u42 Z2152 42),Z5855,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3045 127),Z6611,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4126 u86 86),Z7422,(R u15 Z619 15)⟩,⟨Z1375,(R Z5087 u86 86),Z1375,Z1375⟩,⟨(R u42 Z2349 42),Z6062,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3213,Z6748,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3408,(R Z6975 u104 104),(R u65 Z67 65)⟩,⟨(R u15 Z765 15),Z4512,Z7737,(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5316 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2577 113),Z6214,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3642,Z7117,(R u102 Z286 102)⟩,⟨(R Z1070 u86 86),(R Z4782 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1978,Z5627,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6496,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z512,Z3875,Z7236,Z512⟩,⟨(R Z1260 u26 26),(R Z4955 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2218,Z5947,Z2218,Z2218⟩,⟨Z3094,Z6655,Z3094,Z3094⟩⟩,⟨⟨Z671,(R (R Z4191 u84 84) u86 86),Z7485,Z671⟩,⟨Z1411,(R Z5143 u96 96),Z1411,Z1411⟩,⟨(R u102 Z2388 102),Z6099,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3233 63),Z6788,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z6999,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4640,Z7761,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1798 100),(R (R Z5365 u86 86) u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u116 Z2678 116),Z6254,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3708,Z7136,(R u79 Z343 79)⟩,⟨(R u24 Z1088 24),(R Z4838 u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2040,Z5707,Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6539,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z577,Z3992,Z7260,Z577⟩,⟨(R u90 Z1319 90),Z5031,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u42 Z2254 42),Z5996,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3120,Z6684,Z3120,Z3120⟩⟩,⟨⟨Z707,(R Z4254 u86 86),Z7629,Z707⟩,⟨Z1470,(R (R Z5195 u84 84) u86 86),Z1470,Z1470⟩,⟨Z2469,Z6130,Z2469,Z2469⟩,⟨(R u127 Z3257 127),Z6842,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3295 127),Z6895,(R u1 Z18 1)⟩,⟨(R u15 Z731 15),(R Z4312 u86 86),Z7681,(R u15 Z731 15)⟩,⟨Z1514,(R Z5244 u84 84),Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z6161,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3559,Z7048,(R u100 Z185 100)⟩,⟨Z941,Z4728,Z7814,Z941⟩,⟨(R Z1894 u38 38),(R Z5416 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6330,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3773,Z7169,(R u1 Z415 1)⟩,⟨(R Z1180 u88 88),Z4901,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u42 Z2140 42),Z5824,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3002,Z6580,Z3002,Z3002⟩⟩,⟨⟨Z607,(R Z4078 u96 96),Z7333,Z607⟩,⟨(R u90 Z1339 90),(R Z5070 u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2319,Z6034,Z2319,Z2319⟩,⟨Z3190,Z6733,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3353,Z6915,(R u1 Z37 1)⟩,⟨(R u79 Z752 79),Z4456,Z7718,(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5299 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),Z6194,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3614,Z7097,(R u65 Z239 65)⟩,⟨(R u24 Z982 24),Z4763,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 Z1960 102),Z5495,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2793 102),Z6464,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z460,Z3848,Z7200,Z460⟩,⟨(R u24 Z1197 24),(R Z4936 u84 84),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u42 Z2156 42),Z5859,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3056 127),Z6623,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4144,Z7432,(R u15 Z631 15)⟩,⟨Z1388,Z5101,Z1388,Z1388⟩,⟨(R u42 Z2355 42),Z6067,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3219,(R Z6757 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,Z6982,(R u65 Z71 65)⟩,⟨(R u79 Z785 79),(R Z4536 u96 96),Z7743,(R u79 Z785 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5326 u86 86),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),Z6219,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z300,Z3651,Z7122,Z300⟩,⟨Z1075,(R Z4787 u86 86),Z1075,Z1075⟩,⟨Z2001,Z5640,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6510,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z530 15),Z3880,Z7240,(R u15 Z530 15)⟩,⟨(R u90 Z1267 90),(R Z4980 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2236,Z5959,Z2236,Z2236⟩,⟨(R u116 Z3099 116),Z6660,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z690,(R Z4204 u84 84),Z7587,Z690⟩,⟨(R Z1415 u26 26),(R Z5147 u96 96),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2397 u106 106),Z6104,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3242 63),Z6819,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7017 u104 104),(R u65 Z130 65)⟩,⟨(R Z885 u26 26),Z4678,Z7770,(R Z885 u26 26)⟩,⟨(R u100 Z1846 100),(R (R Z5370 u86 86) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z6266 u104 104),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩⟩,⟨⟨Z354,Z3719,Z7144,Z354⟩,⟨(R u24 Z1092 24),(R Z4854 u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5729 u96 96),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2947 113),Z6547,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z585,(R Z4008 u96 96),(R Z7272 u104 104),Z585⟩,⟨(R u90 Z1323 90),Z5043,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u100 Z2273 100),Z6006,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u63 Z3136 63),Z6694,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z712,(R Z4264 u86 86),Z7638,Z712⟩,⟨Z1482,(R (R Z5202 u84 84) u86 86),Z1482,Z1482⟩,⟨Z2478,Z6135,Z2478,Z2478⟩,⟨(R u127 Z3261 127),(R Z6864 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z6900,(R u65 Z22 65)⟩,⟨(R u15 Z739 15),Z4340,Z7692,(R u15 Z739 15)⟩,⟨(R Z1522 u26 26),(R Z5257 u84 84),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2530 113),Z6166,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3575,Z7058,(R u1 Z201 1)⟩,⟨(R Z964 u84 84),(R Z4735 u86 86),(R Z7825 u104 104),(R Z964 u84 84)⟩,⟨(R u102 Z1901 102),Z5439,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2757,Z6402,Z2757,Z2757⟩⟩,⟨⟨Z429,Z3792,Z7177,Z429⟩,⟨(R u24 Z1185 24),(R Z4910 u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u42 Z2144 42),Z5828,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3012 u106 106),Z6588,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z611,Z4100,(R Z7346 u104 104),Z611⟩,⟨Z1345,(R Z5075 u86 86),Z1345,Z1345⟩,⟨Z2330,Z6040,Z2330,Z2330⟩,⟨Z3197,Z6739,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3365,Z6935,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),(R Z4470 u96 96),Z7725,(R u79 Z757 79)⟩,⟨(R u24 Z1617 24),(R Z5304 u84 84),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6200,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3619,Z7103,(R Z270 u38 38)⟩,⟨Z1025,(R (R Z4768 u84 84) u86 86),Z1025,Z1025⟩,⟨(R u102 Z1970 102),Z5504,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2814 63),Z6474,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z486,Z3860,Z7227,Z486⟩,⟨(R u24 Z1201 24),(R (R Z4941 u86 86) u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2189,Z5865,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6627,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,(R Z7437 u104 104),(R u79 Z647 79)⟩,⟨Z1393,(R Z5127 u96 96),Z1393,Z1393⟩,⟨Z2364,Z6079,Z2364,Z2364⟩,⟨Z3223,Z6767,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,Z6986,(R u1 Z92 1)⟩,⟨(R u79 Z791 79),(R Z4544 u96 96),(R Z7749 u104 104),(R u79 Z791 79)⟩,⟨Z1782,(R Z5349 u86 86),Z1782,Z1782⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6228,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3680,Z7127,(R u15 Z318 15)⟩,⟨(R u24 Z1080 24),(R Z4794 u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2022,(R Z5660 u96 96),Z2022,Z2022⟩,⟨(R Z2880 u52 52),Z6516,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u79 Z544 79),Z3885,Z7244,(R u79 Z544 79)⟩,⟨Z1274,Z5001,Z1274,Z1274⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨Z3109,Z6669,Z3109,Z3109⟩⟩,⟨⟨Z695,(R Z4224 u84 84),Z7596,Z695⟩,⟨(R u90 Z1423 90),Z5178,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6118,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),Z6825,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z147,Z3505,Z7022,Z147⟩,⟨(R Z889 u26 26),Z4692,(R Z7781 u104 104),(R Z889 u26 26)⟩,⟨(R u100 Z1853 100),(R Z5393 u86 86),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2700,Z6276,Z2700,Z2700⟩⟩,⟨⟨(R u24 Z369 24),Z3735,(R Z7152 u104 104),(R u24 Z369 24)⟩,⟨Z1096,(R Z4858 u96 96),Z1096,Z1096⟩,⟨Z2121,(R Z5740 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6552,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z589,Z4034,Z7278,Z589⟩,⟨(R u90 Z1327 90),Z5047,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u100 Z2277 100),Z6011,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u127 Z3153 127),Z6700,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z716,(R (R Z4271 u86 86) u96 96),Z7647,Z716⟩,⟨Z1494,(R (R Z5206 u84 84) u86 86),Z1494,Z1494⟩,⟨(R Z2502 u104 104),Z6140,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3266 63),Z6874,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,Z6906,(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4360,Z7703,(R u79 Z744 79)⟩,⟨(R u90 Z1533 90),(R (R Z5264 u84 84) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2534 113),Z6174,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3587,Z7067,(R u65 Z221 65)⟩,⟨Z969,Z4747,Z7833,Z969⟩,⟨Z1911,(R Z5456 u96 96),Z1911,Z1911⟩,⟨(R Z2777 u38 38),Z6434,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3814,Z7187,(R u65 Z441 65)⟩,⟨(R u24 Z1189 24),(R Z4922 u84 84),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u42 Z2148 42),Z5832,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3024 63),Z6599,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z615,Z4112,(R Z7378 u104 104),Z615⟩,⟨Z1366,(R Z5083 u86 86),Z1366,Z1366⟩,⟨Z2344,Z6055,Z2344,Z2344⟩,⟨Z3201,Z6743,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3376,Z6945,(R u65 Z62 65)⟩,⟨(R u15 Z761 15),Z4496,Z7732,(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5311 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6208 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z275,Z3635,Z7108,Z275⟩,⟨Z1048,(R Z4776 u84 84),Z1048,Z1048⟩,⟨(R (R u102 Z1974 102) u104 104),Z5597,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2834 127),Z6490,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u90 Z497 90),Z3866,(R Z7231 u104 104),(R u90 Z497 90)⟩,⟨Z1235,(R Z4949 u86 86),Z1235,Z1235⟩,⟨Z2211,Z5915,Z2211,Z2211⟩,⟨Z3084,(R Z6636 u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z658 79),Z4184,(R Z7446 u104 104),(R u79 Z658 79)⟩,⟨Z1401,Z5136,Z1401,Z1401⟩,⟨Z2378,Z6084,Z2378,Z2378⟩,⟨Z3227,Z6774,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z6991,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4628,Z7755,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5359 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),Z6234,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3690,Z7131,(R u79 Z334 79)⟩,⟨Z1084,(R Z4798 u86 86),Z1084,Z1084⟩,⟨(R Z2028 u104 104),Z5693,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2912,Z6530,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z555 79),Z3980,Z7251,(R u79 Z555 79)⟩,⟨(R u90 Z1315 90),(R Z5009 u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u42 Z2246 42),Z5990,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3113,Z6674,Z3113,Z3113⟩⟩,⟨⟨Z703,(R Z4242 u84 84),(R Z7616 u104 104),Z703⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6124,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z6830,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3521,Z7030,(R Z165 u36 36)⟩,⟨Z923,Z4704,Z7790,Z923⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5407 u86 86),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u49 Z2719 49),Z6290,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3758,(R Z7157 u104 104),(R Z400 u88 88)⟩,⟨Z1142,Z4881,Z1142,Z1142⟩,⟨(R Z2130 u106 106),(R Z5746 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u42 Z2968 42),Z6562,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z595,Z4044,Z7283,Z595⟩,⟨(R u90 Z1331 90),Z5054,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u100 Z2288 100),Z6023,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u127 Z3164 127),Z6714,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z720,(R Z4292 u86 86),(R Z7667 u104 104),Z720⟩,⟨Z1499,(R Z5214 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2509 49),Z6147,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z6886,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37290 ok37290)
