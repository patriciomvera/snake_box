import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s24878 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277173) (lf 90117) (lf 90117)) (node (lf 1315106069256880132) (lf 1080983764853276696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62127843434513) (lf 12819136548) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 990873288056635412) (lf 16175194347) (lf 16175194347))) (node (node (lf 92368171745412) (lf 981874339434151964) (lf 92368171745412) (lf 92368171745412)) (node (lf 11142112669538808283150) (lf 9150512894450206359592) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211661586583) (lf 122607492759602) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 103366038880306) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570207763) (lf 963883580894396494) (lf 5570207763) (lf 5570207763)) (node (lf 138001394393259) (lf 8855301948771138011194) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218709) (lf 6272559592575707807752) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105473) (lf 1044938474891575356) (lf 2105473) (lf 2105473))) (node (node (lf 86322065875085) (lf 9298113855443775946768) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486173319) (lf 8855446081551400173658) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638241477) (lf 108861046964236) (lf 15638241477) (lf 15638241477)) (lf 3162419))) (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 981879287236476956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410819158163) (lf 105014367191076) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175186152) (lf 107763145932836) (lf 16175186152) (lf 16175186152))) (node (node (lf 15944059559941) (lf 105564660326464) (lf 15944059559941) (lf 15944059559941)) (node (lf 12550824083) (lf 1008901985586118702) (lf 12550824083) (lf 12550824083)) (node (lf 794709) (lf 1044942872669577284) (lf 794709) (lf 794709)) (node (lf 16980599019) (lf 120959433146436) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981046451145187346) (lf 1117010368419266646) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12685107357) (lf 9298113881832055013440) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 107761266884616) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 9003056050843736145988) (lf 17248952513) (lf 17248952513))) (node (node (lf 86441664369572614215221262) (lf 963856087935844376) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 663621) (lf 1004392885984198664) (lf 663621) (lf 663621)) (node (lf 16040911015) (lf 990868890010124300) (lf 16040911015) (lf 16040911015)) (lf 3506497))) (node (node (node (lf 13221568645) (lf 954852740864573456) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 8043708243428550230044) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327135158341) (lf 891817740988891178) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 1044925280752042020) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11610988677) (lf 954858789453594670) (lf 11610988677) (lf 11610988677)) (node (lf 2007189) (lf 1080977171810222158) (lf 2007189) (lf 2007189)) (node (lf 104576584825608357357895706) (lf 122609103142986) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 884816) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175943) (lf 981863889643962384) (lf 3691175943) (lf 3691175943)) (node (lf 516155) (lf 8855401038958056620110) (lf 516155) (lf 516155)) (node (lf 942183) (lf 7453331357280361742344) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 1318945) (lf 131952938975256) (lf 1318945) (lf 1318945)) (node (lf 15772278987) (lf 1044909887320743944) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388457) (lf 7231889370199221420052) (lf 132506789388457) (lf 132506789388457)) (lf 3277139))) (node (node (node (lf 11208351879) (lf 117658683621400) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 9298275991627431346204) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704470319301) (lf 778320) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549861) (lf 7748542329347709157414) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187857) (lf 864793393975787578) (lf 1187857) (lf 1187857)) (node (lf 2039991) (lf 1117015864433901664) (lf 2039991) (lf 2039991)) (node (lf 51133398294557) (lf 1044956066809110620) (lf 51133398294557) (lf 51133398294557)) (node (lf 115457138689183988937637950) (lf 1044932977064804402) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 1008900884195442704) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 8265123246295321624660) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1044909887320621064) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 15101075617) (lf 1008919572671741976) (lf 15101075617) (lf 15101075617)) (node (lf 1695823) (lf 1004406080929234964) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 7231925398996240449556) (lf 15772246187) (lf 15772246187)) (lf 3260771)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1117015860944044056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62128917192721) (lf 1004410480049553444) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943823) (lf 8117513229723985657876) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 94569275613224) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 8265105207707556298792) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 105015977574460) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 127555295051826) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 1080977171206242382) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029082) (lf 8265105217603160948794) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 8117233999950018412552) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 891820483728162884) (lf 8658034753) (lf 8658034753))) (node (node (lf 103914654638221) (lf 8265123208911926280208) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575395639430) (lf 9298239996915272777818) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1099005867796758692) (lf 127552744914956) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3359031))) (node (node (node (lf 872488965) (lf 95668450910254) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 1135001674567352348) (lf 57727112241161) (lf 57727112241161)) (node (lf 8929206034056162730178) (lf 12819152934) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 115459727441956) (lf 1990771) (lf 1990771))) (node (node (lf 1206980094170578948) (lf 123156846370912) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1466533) (lf 1008908582655885370) (lf 1466533) (lf 1466533)) (node (lf 696345) (lf 909835989198389318) (lf 696345) (lf 696345)) (node (lf 16846315707) (lf 111063962566726) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108525670547) (lf 1080983768276009050) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 9150593972437638709312) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471084095471648) (lf 127552476479496) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3260675) (lf 1098989367538319434) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 1134992876326060056) (lf 1564833) (lf 1564833)) (node (lf 565257) (lf 860290892048072712) (lf 565257) (lf 565257)) (node (lf 9076870068535266164902) (lf 945832894810177548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 1080953530431176720) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 8265096193911231774748) (lf 58827831894059) (lf 58827831894059)) (node (lf 7852499029) (lf 1099000916034355242) (lf 7852499029) (lf 7852499029)) (node (lf 13724936103172250681444) (lf 97867675353126) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 1080959579020197934) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 1080980470345105492) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 122609640030288) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067049149) (lf 127558113624156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12282159239) (lf 774704907478597648) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 8855419053356566134862) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 8560136001704948105224) (lf 1892581) (lf 1892581)) (lf 3227925)) (node (node (lf 6509830173) (lf 864793387331960856) (lf 6509830173) (lf 6509830173)) (node (lf 129207314800843) (lf 1004393985764278284) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 8560054943508725055508) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440987))) (node (node (node (lf 13356032135) (lf 131952334995480) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 1135001675372658728) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 14765514844) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1044926379995037734) (lf 2023543) (lf 2023543))) (node (node (lf 10035389081661512728584) (lf 981886984287633466) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 2040001) (lf 1135043457082949752) (lf 2040001) (lf 2040001)) (node (lf 68725987057693) (lf 127550597431391) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105567) (lf 882808886426894396) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 9297996761853464100880) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 990866692060708872) (lf 1876069) (lf 1876069)) (lf 3326245)) (node (node (lf 319523) (lf 963886874261880856) (lf 319523) (lf 319523)) (node (lf 131405532717255) (lf 1004413777510744084) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 8560090972305744085012) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244397)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 7084306414808068325404) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50033618214931) (lf 105014366961700) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 91270471270436) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 963862690173468712) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 8855419032465845207080) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 1099000917242314812) (lf 8120885333) (lf 8120885333)) (node (lf 16712114409) (lf 12617121852) (lf 16712114409) (lf 16712114409))) (node (node (lf 12013756563) (lf 1008922875703066708) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026781) (lf 9298239979323086733370) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344028) (lf 90169080578056) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 17249050873) (lf 8560199085085080240196) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 9150593946049359642640) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047012421) (lf 9298276029010826690656) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 846753701128798220) (lf 7047274535) (lf 7047274535)) (lf 3391803))) (node (node (node (lf 2483134469) (lf 734172510832263184) (lf 2483134469) (lf 2483134469)) (node (lf 11342766245) (lf 8855274910680699322396) (lf 11342766245) (lf 11342766245)) (node (lf 8929206034056095482002) (lf 1004413778718703654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 134151425392676) (lf 8255332403) (lf 8255332403))) (node (node (lf 11610988683) (lf 136352529481848) (lf 11610988683) (lf 11610988683)) (node (lf 16443220147) (lf 954868685662224448) (lf 16443220147) (lf 16443220147)) (node (lf 8120967193) (lf 1004418178912763974) (lf 8120967193) (lf 8120967193)) (node (lf 9298289549712696230074) (lf 127556637229126) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14295474325) (lf 1117015865977405536) (lf 14295474325) (lf 14295474325)) (node (lf 139101174472877) (lf 7896161339924160348238) (lf 139101174472877) (lf 139101174472877)) (node (lf 1153045214564941984) (lf 7231925392399170682888) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 9003056064037875679324) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 963862685005709336) (lf 1564827) (lf 1564827)) (node (lf 7047094281) (lf 1004411577682149384) (lf 7047094281) (lf 7047094281)) (node (lf 66527500754985) (lf 1044912086612508684) (lf 66527500754985) (lf 66527500754985)) (lf 3162443))) (node (node (node (lf 2617319431) (lf 92369915805720) (lf 2617319431) (lf 2617319431)) (node (lf 96218878664843) (lf 8265123215508996046876) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852433429) (lf 13154902084) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250566740) (lf 127554489745446) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956871) (lf 864791194952532022) (lf 9731956871) (lf 9731956871)) (node (lf 11437512784544503578646) (lf 1008923975818674262) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 12818677840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 134155988795496) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1677893641) (lf 9297861653864642740240) (lf 1677893641) (lf 1677893641)) (node (lf 1441187619047702560) (lf 9150593980134220103758) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1876131) (lf 7453367386077380771848) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 4362346513) (lf 963875879145439256) (lf 4362346513) (lf 4362346513)) (node (lf 14832722061) (lf 1044912086343999500) (lf 14832722061) (lf 14832722061)) (node (lf 1925227) (lf 108861583835156) (lf 1925227) (lf 1925227)) (lf 3318163))) (node (node (node (lf 1677860873) (lf 756694358065217564) (lf 1677860873) (lf 1677860873)) (node (lf 103365704237220) (lf 8855274917277769089064) (lf 103365704237220) (lf 103365704237220)) (node (lf 990909030104334484) (lf 16376127604) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 111062083518506) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 1135009371618508858) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 8855392014166615818286) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (node (lf 2056415) (lf 8560199080687033729084) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 8043708236831480463376) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 8265123247394833252438) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 6567707499954620760076) (lf 7047258149) (lf 7047258149)) (lf 3506473)) (node (node (lf 1368227) (lf 1117009263874179096) (lf 1368227) (lf 1368227)) (node (lf 999912930287337614) (lf 990873288258060308) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1639378441399517284) (lf 882786896194338836) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 783720903631814684) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410953392339) (lf 1004423674189283364) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242064) (lf 747687703466000420) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476885643) (lf 1134999476013858856) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 9150666016837537234984) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510272537) (lf 122608700489796) (lf 6510272537) (lf 6510272537)) (node (lf 8389615707) (lf 134153036005436) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 1008923975214694486) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 8855365002464456196160) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 747672310303211528) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 1098986069003206724) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615890572) (lf 94568469200920) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5436399625) (lf 666607518017028104) (lf 5436399625) (lf 5436399625)) (node (lf 16577798375) (lf 882782500026875916) (lf 16577798375) (lf 16577798375)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 819744752043212816) (lf 4630814725) (lf 4630814725)) (node (lf 15637749927) (lf 8265006121918684200988) (lf 15637749927) (lf 15637749927)) (node (lf 7852433491) (lf 1099000915765919782) (lf 7852433491) (lf 7852433491)) (node (lf 16443662547) (lf 891802891542118436) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537279629) (lf 819750800632234030) (lf 10537279629) (lf 10537279629)) (node (lf 1548437) (lf 1135012670757371968) (lf 1548437) (lf 1548437)) (node (lf 67626206978123) (lf 1044957722384859206) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 127556905664586) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1677910035) (lf 1135043456478969976) (lf 1677910035) (lf 1677910035)) (node (lf 16980091037) (lf 9150539936938691559502) (lf 16980091037) (lf 16980091037)) (node (lf 876645) (lf 801715507710803976) (lf 876645) (lf 876645)) (lf 3260685)) (node (node (lf 1826967) (lf 113261241024536) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 122604673957896) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803303) (lf 7305649324896429572116) (lf 136905372803303) (lf 136905372803303)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 100066497314840) (lf 9597689991) (lf 9597689991)) (node (lf 129204227498123) (lf 8855446047466539712540) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327135043605) (lf 14966898758) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 846767994779959334) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 1008906383028650038) (lf 13892706443) (lf 13892706443)) (node (lf 16577388711) (lf 1008926174841929818) (lf 16577388711) (lf 16577388711)) (node (lf 53332555817045) (lf 1044957723190165586) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204125884) (lf 8560136024794692288562) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 3959644179) (lf 8855193839290336739344) (lf 3959644179) (lf 3959644179)) (node (lf 1441222253865320480) (lf 9298276019115222040654) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1892515) (lf 882780301003620360) (lf 1892515) (lf 1892515)) (lf 3359007)) (node (node (lf 12953329821) (lf 1135012667535654936) (lf 12953329821) (lf 12953329821)) (node (lf 13557596300) (lf 1004393986301149204) (lf 13557596300) (lf 13557596300)) (node (lf 16040943819) (lf 120956211920916) (lf 16040943819) (lf 16040943819)) (lf 3490145))) (node (node (node (lf 92918464454789) (lf 837759151358033948) (lf 92918464454789) (lf 92918464454789)) (node (lf 103365704188044) (lf 9298023796645367906344) (lf 103365704188044) (lf 103365704188044)) (node (lf 5839151175) (lf 1004411580500721714) (lf 5839151175) (lf 5839151175)) (node (lf 16712130743) (lf 846770193803214890) (lf 16712130743) (lf 16712130743))) (node (node (lf 87970662154376) (lf 1008911880586788928) (lf 87970662154376) (lf 87970662154376)) (node (lf 94905178124558541550665754) (lf 8265105215404137693238) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 8117197971152999383048) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 103361341423676) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 9298086833846011674640) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 8855446079352376918102) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 91268860657676) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 1315073083908046852) (lf 1080981565829988376) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 7583965263) (lf 1099000914557960212) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 882786898073387028) (lf 7584210991) (lf 7584210991)) (lf 3506545))))) (node (node (node (node (node (lf 155653) (lf 3309941) (lf 155653) (lf 155653)) (node (lf 11611218085) (lf 1117012562409111576) (lf 11611218085) (lf 11611218085)) (node (lf 7584096337) (lf 1004400584444756004) (lf 7584096337) (lf 7584096337)) (node (lf 16175194343) (lf 1044916484390387732) (lf 16175194343) (lf 16175194343))) (node (node (lf 92368641532038) (lf 1008895937198424092) (lf 92368641532038) (lf 92368641532038)) (node (lf 11142328850567594852366) (lf 8265096200508301541416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553951430) (lf 1099000916571226162) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 107764085456946) (lf 2039929) (lf 2039929))) (node (node (lf 5570453523) (lf 981897979403911246) (lf 5570453523) (lf 5570453523)) (node (lf 138001260044443) (lf 9150449853951027707962) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890928797) (lf 81372987424776) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067569) (lf 9003056046445689634876) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572230805) (lf 8043744265628499492880) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035945575865442498) (lf 9150593986731289870426) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15638241445) (lf 111060070252556) (lf 15638241445) (lf 15638241445)) (lf 3227955))) (node (node (node (lf 1597587) (lf 89619861889040) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1008900885000749084) (lf 1384489) (lf 1384489)) (node (lf 133604958691475) (lf 122606553235492) (lf 133604958691475) (lf 133604958691475)) (node (lf 17181843694) (lf 108862657576996) (lf 17181843694) (lf 17181843694))) (node (node (lf 9887580933094851559428) (lf 113261241720910) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16308986035) (lf 927841590339813430) (lf 16308986035) (lf 16308986035)) (node (lf 8120967253) (lf 1044957722250641476) (lf 8120967253) (lf 8120967253)) (node (lf 16980599003) (lf 127556503011396) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981044251920580612) (lf 1135024764781297750) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980091067) (lf 8265105220901695832128) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 108860778528776) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 1098986069003436100) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 981870486713761816) (lf 1319067) (lf 1319067)) (node (lf 7047094341) (lf 1004393985495842824) (lf 7047094341) (lf 7047094341)) (node (lf 16577781959) (lf 76973062357004) (lf 16577781959) (lf 16577781959)) (lf 3522881))) (node (node (node (lf 10000375941) (lf 963859940119330832) (lf 10000375941) (lf 10000375941)) (node (lf 15637749897) (lf 8265069172313467502620) (lf 15637749897) (lf 15637749897)) (node (lf 46734814781461) (lf 1004411579963850794) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 93469628776486) (lf 2007157) (lf 2007157))) (node (node (lf 11611119757) (lf 963865988708352046) (lf 11611119757) (lf 11611119757)) (node (lf 16443220117) (lf 1117005968829251662) (lf 16443220117) (lf 16443220117)) (node (lf 121510733439179) (lf 1044946171204460618) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 16375513168) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 1008885487810838544) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 9150548944137946316878) (lf 516151) (lf 516151)) (node (lf 942187) (lf 846751502105542664) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 2214830105) (lf 136350985551896) (lf 2214830105) (lf 2214830105)) (node (lf 13893197963) (lf 1044957718224109576) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 7453250299084138692628) (lf 136905372803241) (lf 136905372803241)) (lf 3293523))) (node (node (node (lf 13355835527) (lf 117660831105048) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1008900885806055464) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 1826896) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 8117477210822571278374) (lf 16980549845) (lf 16980549845))) (node (node (lf 44531361882121) (lf 927843788759089210) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953510057) (lf 1135030262943416416) (lf 12953510057) (lf 12953510057)) (node (lf 68725718605853) (lf 1044957723861254236) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 97863783284786) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 1080958478233501712) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 8855419056655101018196) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 74774039101448) (lf 1990819) (lf 1990819)) (lf 3227941)) (node (node (lf 1008911880453062800) (lf 1080977167783411736) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535523139655) (lf 882786897200971796) (lf 44535523139655) (lf 44535523139655)) (node (lf 1126030764498567338) (lf 7305712375291212873748) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1135030259721961496) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 891817740586237988) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 8560280123490093989908) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 819747502097350696) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 8855401018067335692328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798001593970114710) (lf 1004418178241675324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130793) (lf 134152364916786) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161191059) (lf 1135020366734786638) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150619963546) (lf 8265123232001670463546) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353237) (lf 8559955857719852957704) (lf 16980353237) (lf 16980353237)) (node (lf 8657969249) (lf 8560181070686570725444) (lf 8657969249) (lf 8657969249))) (node (node (lf 121508719763613) (lf 9150566924451595370512) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486466157489704943750) (lf 9298276025712291807322) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 9396125708) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 102265520676922) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 9297942725255005323292) (lf 57727112224777) (lf 57727112224777)) (node (lf 8043744303020015894674) (lf 1004406082137194534) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 120957285662756) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094371930116) (lf 123158389948512) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1466517) (lf 1080966176693944378) (lf 1466517) (lf 1466517)) (node (lf 8120868889) (lf 1004413780866187334) (lf 8120868889) (lf 8120868889)) (node (lf 16846250203) (lf 13288210502) (lf 16846250203) (lf 16846250203))) (node (node (lf 14295408787) (lf 1135026963804553306) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 9298167925027583557696) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474209) (lf 9127690248) (lf 141302345474209) (lf 141302345474209)) (node (lf 3285391) (lf 120953527566416) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 94569274605592) (lf 1826977) (lf 1826977)) (node (lf 7046995977) (lf 882780300131205128) (lf 7046995977) (lf 7046995977)) (node (lf 1908841) (lf 8560280119092047478796) (lf 1908841) (lf 1908841)) (lf 3260741))) (node (node (node (lf 13221798021) (lf 1116982327450206224) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 8855392004271011168284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6241820693) (lf 12819251250) (lf 6241820693) (lf 6241820693)) (node (lf 13724936103172250681428) (lf 103365233573926) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 5301739535) (lf 1116988376039227438) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 1117009267364134996) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 122610311200848) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 14764834908) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 6862891436130552741904) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 9150566958536455831630) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 846751503984590856) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 2214797329) (lf 1116994970222805016) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 12818939916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117020816129425576) (lf 97866467393556) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3490139))) (node (node (node (lf 7305658333200028598407) (lf 136350381572120) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103915460059277) (lf 7822203205952626606120) (lf 103915460059277) (lf 103915460059277)) (node (lf 134705007206549) (lf 15570821224) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121147479) (lf 97867943788586) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724190736521) (lf 1008908582051905594) (lf 79724190736521) (lf 79724190736521)) (node (lf 2039977) (lf 7822284274044454305838) (lf 2039977) (lf 2039977)) (node (lf 68725718556701) (lf 127558314983528) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 8560172059089269456956) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 9298023783451228373008) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9003001974662858768392) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 352291) (lf 981901273039798296) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 122605479264276) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 846758099175309332) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260781)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 8855193845887406506012) (lf 127005338443943) (lf 127005338443943)) (node (lf 102157552558725185994768402) (lf 122606553006116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 6567788577942053109796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476770955) (lf 981877088682983464) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9150566937645734903848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167513) (lf 891820484734795844) (lf 5839167513) (lf 5839167513)) (node (lf 17249018089) (lf 120958896275516) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161240211) (lf 1008922877850550356) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311931) (lf 9298276008120105762874) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 738665111048454152) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 990899676335702084) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615939732) (lf 9298167898639304491024) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294601) (lf 9298276037806919712880) (lf 4765294601) (lf 4765294601)) (node (lf 7986798631) (lf 8560136003903971360780) (lf 7986798631) (lf 7986798631)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 756694357259911184) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 9150422815860589019164) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 1004418176765280294) (lf 1744981) (lf 1744981)) (node (lf 7718199347) (lf 846766895268331556) (lf 7718199347) (lf 7718199347))) (node (node (lf 95117487743109) (lf 138550008840227) (lf 95117487743109) (lf 95117487743109)) (node (lf 12013838485) (lf 1008911881190768704) (lf 12013838485) (lf 12013838485)) (node (lf 991257) (lf 1004423676470984774) (lf 991257) (lf 991257)) (node (lf 2072701) (lf 13288439878) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 1135030262339436640) (lf 14295408773) (lf 14295408773)) (node (lf 139101174472861) (lf 8043735292514105196622) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564941984) (lf 801715505831755784) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 1098999263142969436) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 1008898681950502936) (lf 1826971) (lf 1826971)) (node (lf 860169) (lf 909801897895477256) (lf 860169) (lf 860169)) (node (lf 8121098345) (lf 9003056020057410568204) (lf 8121098345) (lf 8121098345)) (lf 3244363))) (node (node (node (lf 2617368583) (lf 11544059928) (lf 2617368583) (lf 2617368583)) (node (lf 129204361732267) (lf 8855419025868775440412) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045637) (lf 13154115652) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114419) (lf 11140956198) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745239183) (lf 927841589735833654) (lf 11745239183) (lf 11745239183)) (node (lf 11437512784544503480342) (lf 1080981569856733270) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956933029609626) (lf 14966161488) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 16375513196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1269787) (lf 774711504548462608) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320508) (lf 9298167932724164952142) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1925351) (lf 882780299124572168) (lf 1925351) (lf 1925351)) (lf 3473693)) (node (node (lf 6509830161) (lf 981890277923356696) (lf 6509830161) (lf 6509830161)) (node (lf 14832672909) (lf 1044957718492545036) (lf 14832672909) (lf 14832672909)) (node (lf 7315742795) (lf 111060607123476) (lf 7315742795) (lf 7315742795)) (lf 3375457))) (node (node (node (lf 2751602697) (lf 94568940011548) (lf 2751602697) (lf 2751602697)) (node (lf 95119165653132) (lf 9297996775047603634216) (lf 95119165653132) (lf 95119165653132)) (node (lf 1098999269653364884) (lf 16375513183) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 11409162282) (lf 16712130803) (lf 16712130803))) (node (node (lf 79724123619464) (lf 927847087293972544) (lf 79724123619464) (lf 79724123619464)) (node (lf 33539064487979) (lf 9150539919346505515054) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 6936606350433440595976) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 945859281344397372) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 8265069165716397735952) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369674949) (lf 8855419057754612645974) (lf 15369674949) (lf 15369674949)) (node (lf 7852630117) (lf 666609716033650700) (lf 7852630117) (lf 7852630117)) (lf 3162411)) (node (node (lf 1400995) (lf 1135023662652096536) (lf 1400995) (lf 1400995)) (node (lf 1071978770998050958) (lf 1004423673115541524) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1639378441600868452) (lf 7748515297854340235284) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447522) (lf 864785696924631068) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 133605092925651) (lf 1044940127917113380) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323209296) (lf 93469494558756) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624500363) (lf 95669055676462) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 9298239969427482083368) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 991319) (lf 945863680263340100) (lf 991319) (lf 991319)) (node (lf 8389615675) (lf 108864805060676) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944596496389) (lf 1008923977362178134) (lf 15944596496389) (lf 15944596496389)) (node (lf 106115557187757) (lf 8265096213702441074752) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 93467615510536) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 8560280149878373056580) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 837755296490422296) (lf 778273) (lf 778273)) (node (lf 860231) (lf 1004384089891045384) (lf 860231) (lf 860231)) (node (lf 15638257863) (lf 8117459182130410602508) (lf 15638257863) (lf 15638257863)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 837759150552727568) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 8855301932278463594524) (lf 128104447402121) (lf 128104447402121)) (node (lf 5704933397) (lf 12819185706) (lf 5704933397) (lf 5704933397)) (node (lf 16577880275) (lf 1044925280483409956) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611021453) (lf 837765199141748782) (lf 11611021453) (lf 11611021453)) (node (lf 2007229) (lf 954876382243618894) (lf 2007229) (lf 2007229)) (node (lf 51133398212635) (lf 108864469827654) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366077) (lf 14093533264) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910023) (lf 94567663861776) (lf 1677910023) (lf 1677910023)) (node (lf 139100905906333) (lf 9298113889528636407886) (lf 139100905906333) (lf 139100905906333)) (node (lf 942181) (lf 9002812823478508863496) (lf 942181) (lf 942181)) (lf 3293453)) (node (node (lf 1564815) (lf 116559775957016) (lf 1564815) (lf 1564815)) (node (lf 12175328513094792527882) (lf 1004418174752014344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132506789404841) (lf 738671708118220820) (lf 132506789404841) (lf 132506789404841)) (lf 3490127))) (node (node (node (lf 10134560903) (lf 105564055535640) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 9150593952646429409308) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785989) (lf 13557555274) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980582645) (lf 7453367402570055188518) (lf 16980582645) (lf 16980582645))) (node (node (lf 11745222791) (lf 1080963977066709046) (lf 11745222791) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 1080983768879988826) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 122609640243282) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056863) (lf 882803388868755506) (lf 1056863) (lf 1056863))) (node (node (lf 6107389979) (lf 9150341744470226436112) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 8043744303011894837332) (lf 17248559293) (lf 17248559293)) (node (lf 1990891) (lf 9002893888271801679880) (lf 1990891) (lf 1990891)) (lf 3473695)) (node (node (lf 15100813469) (lf 954876376337989656) (lf 15100813469) (lf 15100813469)) (node (lf 14765605004) (lf 12819005460) (lf 14765605004) (lf 14765605004)) (node (lf 16040943787) (lf 127553281785876) (lf 16040943787) (lf 16040943787)) (lf 3514795))) (node (node (node (lf 756683911430455428) (lf 864780749122306076) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1433647) (lf 7896134297435675148328) (lf 1433647) (lf 1433647)) (node (lf 7986667591) (lf 122607492530226) (lf 7986667591) (lf 7986667591)) (node (lf 16577880279) (lf 8560172049193664806954) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 1080969474624847936) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550600218) (lf 8265123229802647207990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 8559919828922833928200) (lf 14832853149) (lf 14832853149)) (node (lf 1958111) (lf 1098981670956695612) (lf 1958111) (lf 1958111))) (node (node (lf 85835946946058649289785356) (lf 8043735258429244735504) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 5839118407) (lf 9150593984532266614870) (lf 5839118407) (lf 5839118407)) (node (lf 7852564517) (lf 93467883945996) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 1315106069458231330) (lf 1117010363385823256) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5436465169) (lf 1004393987374891044) (lf 5436465169) (lf 5436465169)) (node (lf 7449960495) (lf 909808493958610964) (lf 7449960495) (lf 7449960495)) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3342709) (lf 286725) (lf 286725)) (node (lf 11611185285) (lf 1135026961187029016) (lf 11611185285) (lf 11611185285)) (node (lf 6510223377) (lf 860290893927120932) (lf 6510223377) (lf 6510223377)) (node (lf 16175194319) (lf 81371108868116) (lf 16175194319) (lf 16175194319))) (node (node (lf 92368641532036) (lf 1080953531236483100) (lf 92368641532036) (lf 92368641532036)) (node (lf 11142328850567594819598) (lf 8855392010868080934952) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999917328870719638) (lf 1004411581171810364) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131113) (lf 11946033202) (lf 8121131113) (lf 8121131113))) (node (node (lf 10134659219) (lf 1008919577168183374) (lf 10134659219) (lf 10134659219)) (node (lf 7010609527555859234970) (lf 8855392020763685584954) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 6567707497755597504520) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 1098981670956924988) (lf 8658067553) (lf 8658067553))) (node (node (lf 121508719730843) (lf 8265105194513416765456) (lf 121508719730843) (lf 121508719730843)) (node (lf 963883583311200390) (lf 9298167939321234718810) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547845) (lf 9395896332) (lf 16443547845) (lf 16443547845)) (lf 3277107))) (node (node (node (lf 7158066364012550996100) (lf 92369916026920) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 1080958479038808092) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361377491) (lf 1098983323445657636) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541480) (lf 111061680865316) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1206973497100812292) (lf 117659288232022) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273685835922) (lf 1008906383632629814) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510256153) (lf 1098986074036666436) (lf 6510256153) (lf 6510256153)) (node (lf 16980598971) (lf 13154222148) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046450943836164) (lf 1008926174237950042) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 103916399599773) (lf 8265123235300205346880) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843297) (lf 9127460872) (lf 1843297) (lf 1843297)) (node (lf 9482761497348356702400) (lf 1044943972181082182) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1319063) (lf 1008892084880637976) (lf 1319063) (lf 1319063)) (node (lf 5436383241) (lf 12818907144) (lf 5436383241) (lf 5436383241)) (node (lf 16577781927) (lf 1098955282677628940) (lf 16577781927) (lf 16577781927)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 981874338628845584) (lf 11074117765) (lf 11074117765)) (node (lf 1044928033423917192) (lf 8855364982673246896156) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135158293) (lf 122606955659306) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 6936741474914936373286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6346382602072256233604) (lf 981880387217866798) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16443023509) (lf 981901278542774356) (lf 16443023509) (lf 16443023509)) (node (lf 138003542139091) (lf 1044957722653294666) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 120960372670546) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159251) (lf 1080943082922508304) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 9298122896727891165262) (lf 516143) (lf 516143)) (node (lf 876611) (lf 7748479262460251439112) (lf 876611) (lf 876611)) (lf 3522833)) (node (node (lf 2214830097) (lf 138550008840216) (lf 2214830097) (lf 2214830097)) (node (lf 15772377291) (lf 74774039224328) (lf 15772377291) (lf 15772377291)) (node (lf 1117024664621465828) (lf 765693305882492948) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3342675))) (node (node (node (lf 11208417415) (lf 123156241842200) (lf 11208417415) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 1080958479844114472) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704470319253) (lf 14094426194) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 909818391442309158) (lf 16443547861) (lf 16443547861))) (node (node (lf 10035172900632860393480) (lf 954865386523361338) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711606441) (lf 1117024660526923888) (lf 16711606441) (lf 16711606441)) (node (lf 68725987057749) (lf 1098999268176199772) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105591) (lf 1044932977333436466) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 1135001673762045968) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 9298140914424935563348) (lf 680003) (lf 680003)) (node (lf 1597603) (lf 1098953083654373384) (lf 1597603) (lf 1597603)) (lf 3260709)) (node (node (lf 1335331) (lf 1117005965339246616) (lf 1335331) (lf 1335331)) (node (lf 100949364644900102929465358) (lf 1004410478975811604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930667) (lf 801722102901522452) (lf 68727060930667) (lf 68727060930667)) (lf 3342691)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 774711505353768988) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033618231379) (lf 1004411579561197604) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911055) (lf 1044916484659019796) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 837761900606865448) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260774) (lf 9150548923247225389096) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6510272597) (lf 1044957721713770556) (lf 6510272597) (lf 6510272597)) (node (lf 141303956283625) (lf 107764756545596) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 963886881576763476) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 9298140900131284402234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 666607518889443336) (lf 14832803997) (lf 14832803997)) (node (lf 8657969217) (lf 891820485607211076) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506572181645) (lf 9298140877041540218896) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436399685) (lf 9150666047623862812768) (lf 5436399685) (lf 5436399685)) (node (lf 7449944167) (lf 7453286323483111211020) (lf 7449944167) (lf 7449944167)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 105564055560256) (lf 2483101701) (lf 2483101701)) (node (lf 1333122667058085896) (lf 7822257242551085383708) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 8929188018558074372242) (lf 1004410480183771174) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 127554355527716) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940491) (lf 131952939393136) (lf 9731940491) (lf 9731940491)) (node (lf 2007219) (lf 1135009372222488634) (lf 2007219) (lf 2007219)) (node (lf 991329) (lf 108864469598278) (lf 991329) (lf 991329)) (node (lf 16846250171) (lf 115462009143366) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312389) (lf 1080987066810892384) (lf 10537312389) (lf 10537312389)) (node (lf 16980123837) (lf 9298239982621621616704) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 134149546344456) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293443) (lf 1099005860212703312) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 927833887449874456) (lf 1269911) (lf 1269911)) (node (lf 860241) (lf 891817738707189768) (lf 860241) (lf 860241)) (node (lf 66528037642343) (lf 990868891083964428) (lf 66528037642343) (lf 66528037642343)) (lf 3293509))) (node (node (node (lf 7231862348606289805445) (lf 1134996725959720976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736881380117200906) (lf 9298113862040845713436) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7852433477) (lf 12819333180) (lf 7852433477) (lf 7852433477)) (node (lf 13724918087124272316500) (lf 11140726822) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 1135002774548742190) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 1135023665873649748) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 127556167467088) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224522429) (lf 134155183489116) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429905047) (lf 7084252365015470014480) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 9298140911126400680014) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 9002857859474782650376) (lf 1990885) (lf 1990885)) (lf 3293461)) (node (node (lf 4362346521) (lf 1135009369000722456) (lf 4362346521) (lf 4362346521)) (node (lf 14832722117) (lf 1004411577950584844) (lf 14832722117) (lf 14832722117)) (node (lf 1117024664621465768) (lf 103364025614356) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3539291))) (node (node (node (lf 1122313) (lf 136352529055768) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 9150368779262130241576) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470204565) (lf 1564780) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147447) (lf 103365502009386) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 1080966176089964602) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711688361) (lf 7822347324439237607470) (lf 16711688361) (lf 16711688361)) (node (lf 12839492374438441861204) (lf 1099005867393450088) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056439) (lf 891816085681651772) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 7822347307946563190800) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 9150666041026793046100) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 9003056017858387312648) (lf 7852597349) (lf 7852597349)) (lf 3424553)) (node (node (lf 417827) (lf 1008922871206674456) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 945837291984273428) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639371844329750628) (lf 8560136008302017871892) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3309933)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 9150341751067296202780) (lf 100617059360903) (lf 100617059360903)) (node (lf 102158438002440724053245970) (lf 945860936114782244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 6936723459416915230756) (lf 1974385) (lf 1974385))) (node (node (lf 13624254603) (lf 1008898686447255592) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 8855446054063609479208) (lf 1466419) (lf 1466419)) (node (lf 794711) (lf 1004411581708681284) (lf 794711) (lf 794711)) (node (lf 1153058410315284712) (lf 127555966140476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161436819) (lf 1080980469741125716) (lf 14161436819) (lf 14161436819)) (node (lf 68723570860061) (lf 8043708263219759530048) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 91268592222216) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 1044942872669454404) (lf 17249050849) (lf 17249050849))) (node (node (lf 8117414157133615939724) (lf 9150666003643397701648) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 663623) (lf 120959097626716) (lf 663623) (lf 663623)) (node (lf 6912794663) (lf 882782498147827724) (lf 6912794663) (lf 6912794663)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 94568939913232) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 9297996768450533867548) (lf 128104447402149) (lf 128104447402149)) (node (lf 6241820755) (lf 1004423674323501094) (lf 6241820755) (lf 6241820755)) (node (lf 16577896691) (lf 8560172045895129923620) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940485) (lf 138550009159804) (lf 9731940485) (lf 9731940485)) (node (lf 16443138197) (lf 1080969475228827712) (lf 16443138197) (lf 16443138197)) (node (lf 1794139) (lf 1044943978019749958) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 134153707094086) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 954848892909928580) (lf 1117024659922944112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 8265096221399022469198) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668512) (lf 8117369107938839773192) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178765) (lf 1099005860212736104) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 1080956277062172696) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1004413776705437704) (lf 1663051) (lf 1663051)) (node (lf 7584161833) (lf 1098955282677858316) (lf 7584161833) (lf 7584161833)) (lf 3293515))) (node (node (node (lf 2617434119) (lf 13087637528) (lf 2617434119) (lf 2617434119)) (node (lf 102815948431499) (lf 9150566931048665137180) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995510293) (lf 14966882372) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549875) (lf 134151559610406) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 963870386754863158) (lf 13892722831) (lf 13892722831)) (node (lf 12282388647) (lf 1117010366875762774) (lf 12282388647) (lf 12282388647)) (node (lf 9224371956382669815962) (lf 134155384815696) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 846774591849726002) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3959660571) (lf 7600815242275805528080) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 9150666037728258162766) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 8117450172732132589576) (lf 1990887) (lf 1990887)) (lf 3490077)) (node (node (lf 6510092321) (lf 1008911876090232856) (lf 6510092321) (lf 6510092321)) (node (lf 14765605060) (lf 860277698713649172) (lf 14765605060) (lf 14765605060)) (node (lf 7315742763) (lf 9932767252) (lf 7315742763) (lf 7315742763)) (lf 3408225))) (node (node (node (lf 2751668233) (lf 783715955829489692) (lf 2751668233) (lf 2751668233)) (node (lf 103365704237196) (lf 8855301938875533361192) (lf 103365704237196) (lf 103365704237196)) (node (lf 1098995421161226388) (lf 16376389748) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 120957688315946) (lf 16712130791) (lf 16712130791))) (node (node (lf 87970662170764) (lf 963875884313002048) (lf 87970662170764) (lf 87970662170764)) (node (lf 32439015923739) (lf 8265105211006091182126) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853205) (lf 7231754255613330292744) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 990895278289190972) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 8855364976076177129488) (lf 51129237020685) (lf 51129237020685)) (node (lf 14295801989) (lf 9150566962934502342742) (lf 14295801989) (lf 14295801989)) (node (lf 7315693637) (lf 90169349013516) (lf 7315693637) (lf 7315693637)) (lf 3244331)) (node (node (lf 1466531) (lf 981902372551442456) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 1044916484390510612) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 8117450179329202356244) (lf 1957999) (lf 1957999)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 927836091707932700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211795902611) (lf 1044925280483532836) (lf 118211795902611) (lf 118211795902611)) (node (lf 140753663541480) (lf 97867541135396) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1155085) (lf 100067102187574) (lf 1155085) (lf 1155085)) (node (lf 11289920815357025861650) (lf 9298275998224501112872) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 712729) (lf 1004418178778546244) (lf 712729) (lf 712729)) (node (lf 8255135803) (lf 13153992772) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 1080981569252753494) (lf 46731190542357) (lf 46731190542357)) (node (lf 139101174472891) (lf 8855392024062220468288) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 97865662087176) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 990899677409542212) (lf 17249018049) (lf 17249018049))) (node (node (lf 778267) (lf 864776894657298456) (lf 778267) (lf 778267)) (node (lf 581641) (lf 860277697908342792) (lf 581641) (lf 581641)) (node (lf 15638257831) (lf 9002920912068589207564) (lf 15638257831) (lf 15638257831)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 864780748316999696) (lf 10000343173) (lf 10000343173)) (node (lf 11342749833) (lf 9150449837458353291292) (lf 11342749833) (lf 11342749833)) (node (lf 51132995625029) (lf 14966669354) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 90167201890340) (lf 16846315731) (lf 16846315731))) (node (node (lf 95118293049477) (lf 864786796906020910) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351829) (lf 981897980007891022) (lf 1351829) (lf 1351829)) (node (lf 104576584825608357357961290) (lf 122608834936902) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 14764703824) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691192343) (lf 954842291477086224) (lf 3691192343) (lf 3691192343)) (node (lf 9298023808194401632412) (lf 8043744299713359953998) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 827459) (lf 7231970428395444469768) (lf 827459) (lf 827459)) (lf 3326221)) (node (node (lf 1826959) (lf 117659287601176) (lf 1826959) (lf 1826959)) (node (lf 12175328519691862294538) (lf 1004423672310235144) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 136904835915945) (lf 91269397528596) (lf 136904835915945) (lf 136904835915945)) (lf 3539279))) (node (node (node (lf 11208302727) (lf 113260637044760) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 9298167905236374257692) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206611) (lf 14966931530) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114405) (lf 8560172046994641551398) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892706439) (lf 1116992774085738550) (lf 13892706439) (lf 13892706439)) (node (lf 1581239) (lf 1135026964408533082) (lf 1581239) (lf 1581239)) (node (lf 53332555816989) (lf 1098993770618060882) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007711) (lf 8560172053591711318066) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 837764098355052560) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231151776) (lf 8265105231896812109908) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1925315) (lf 891787498379329544) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 12953329809) (lf 963883575726948376) (lf 12953329809) (lf 12953329809)) (node (lf 120959836651660) (lf 14966489108) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846250187) (lf 9932996628) (lf 16846250187) (lf 16846250187)) (lf 3162467))) (node (node (node (lf 79174032212100) (lf 927831143905607708) (lf 79174032212100) (lf 79174032212100)) (node (lf 25841409253391) (lf 8265069178910537269288) (lf 25841409253391) (lf 25841409253391)) (node (lf 5839052823) (lf 1004418177570586674) (lf 5839052823) (lf 5839052823)) (node (lf 16577781975) (lf 909820588586516522) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 1116998271643877440) (lf 1543675923) (lf 1543675923)) (node (lf 138001394393267) (lf 7822284280641524072506) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766813) (lf 630578721870413832) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958079) (lf 945859283089244220) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280084) (lf 8265096187314162008080) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 9298167937122211463254) (lf 127008023109831) (lf 127008023109831)) (node (lf 6778560549) (lf 103363488743436) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 10773348921001831055364) (lf 1135024762163740696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 62128917192783) (lf 860280998322323492) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 8117477200926966628372) (lf 7449927727) (lf 7449927727)) (lf 3178869))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 15369347237) (lf 1080987063388209176) (lf 15369347237) (lf 15369347237)) (node (lf 7583965201) (lf 882810541331480612) (lf 7583965201) (lf 7583965201)) (node (lf 16175194287) (lf 1098959680724140052) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 9150539916047970631720) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 1004413780195098684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515496) (lf 115460666966066) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 1008919579315667022) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029098) (lf 9298113878533520130106) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 6936642379230459625480) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 7453376426261984362564) (lf 8658067521) (lf 8658067521))) (node (node (lf 88521223348365) (lf 9150548910053085855760) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177349128326) (lf 9150666044325327929434) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369543845) (lf 120955675049996) (lf 15369543845) (lf 15369543845)) (lf 3326259))) (node (node (node (lf 1089541) (lf 11544059971) (lf 1089541) (lf 1089541)) (node (lf 57727112241189) (lf 1116987276057837596) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 1099000915631702052) (lf 133605092909203) (lf 133605092909203)) (node (lf 17181843688) (lf 11006509092) (lf 17181843688) (lf 17181843688))) (node (node (lf 1206980094371930122) (lf 119858311487578) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1548467) (lf 864793394579767354) (lf 1548467) (lf 1548467)) (node (lf 991317) (lf 1099000917779185732) (lf 991317) (lf 991317)) (node (lf 16846315739) (lf 134153572876356) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187332) (lf 1008926176385433690) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 139100906021037) (lf 8855446067257749012544) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321745) (lf 120955406614536) (lf 6510321745) (lf 6510321745)) (node (lf 3162371) (lf 990900776921169990) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1116978477548142616) (lf 1319055) (lf 1319055)) (node (lf 860229) (lf 9127583752) (lf 860229) (lf 860229)) (node (lf 15503777959) (lf 8560235083095773691916) (lf 15503777959) (lf 15503777959)) (lf 3178821))) (node (node (node (lf 13221601413) (lf 1008895936393117712) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488267) (lf 8043735265026314502172) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241820741) (lf 122606955888682) (lf 6241820741) (lf 6241820741)) (node (lf 112434676557187077582389332) (lf 7453250308979743342630) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1171471) (lf 1008901984982138926) (lf 1171471) (lf 1171471)) (node (lf 1098981675118133396) (lf 1008922876307046484) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003542139083) (lf 1099000918181838922) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 134154512400466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 1116971880478343184) (lf 14429642899) (lf 14429642899)) (node (lf 1581247) (lf 8265123242996786741326) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 8117414143935113560072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 4362346525) (lf 954858784151683096) (lf 4362346525) (lf 4362346525)) (node (lf 14698504331) (lf 860277698176778252) (lf 14698504331) (lf 14698504331)) (node (lf 9150666052579048063144) (lf 8117333085738890510356) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391835))) (node (node (node (lf 13355901063) (lf 123158389325848) (lf 13355901063) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 1116987276863143976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206597) (lf 14966997074) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298276040563618513108) (lf 9002920926362240368678) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035389081661512728588) (lf 963872585778118714) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1581225) (lf 1135039059036438640) (lf 1581225) (lf 1581225)) (node (lf 53332555767837) (lf 1099000919389798492) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105583) (lf 7305793462074738245692) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 7084387473004291375120) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 8855446078252865290324) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 945830695786921992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861)) (node (node (lf 303139) (lf 1135020364117164056) (lf 303139) (lf 303139)) (node (lf 100949364644900102929432590) (lf 1004411578487455764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930661) (lf 8117369114535909539860) (lf 68727060930661) (lf 68727060930661)) (lf 3178861)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 56628540137479) (lf 6862945485923151052828) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026216531) (lf 1004413778584485924) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 9003056024455457079316) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885902347) (lf 864783498371137576) (lf 2885902347) (lf 2885902347)) (node (lf 1071961176664260750) (lf 8265123222106065813544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 712789) (lf 122608163848252) (lf 712789) (lf 712789)) (node (lf 17249018101) (lf 108864268189756) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161207443) (lf 981901277938794580) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 9298167921729048674362) (lf 1548349) (lf 1548349)) (node (lf 16980353181) (lf 9002677715489687502856) (lf 16980353181) (lf 16980353181)) (node (lf 8657838145) (lf 909834882237677636) (lf 8657838145) (lf 8657838145))) (node (node (lf 6936696433977169445004) (lf 8855446040869469945872) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581701) (lf 9298240000213807661152) (lf 581701) (lf 581701)) (node (lf 7047274567) (lf 7748434228663000907788) (lf 7047274567) (lf 7047274567)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 89619861536784) (lf 1409392645) (lf 1409392645)) (node (lf 1333122667058069512) (lf 8264979100320919928860) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8929206032956583854226) (lf 1004411579695415334) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896947) (lf 11006738468) (lf 7986896947) (lf 7986896947))) (node (node (lf 95118293049483) (lf 136350985904248) (lf 95118293049483) (lf 95118293049483)) (node (lf 12685041813) (lf 927847087897952320) (lf 12685041813) (lf 12685041813)) (node (lf 794649) (lf 122608834707526) (lf 794649) (lf 794649)) (node (lf 16846119099) (lf 120959567364166) (lf 16846119099) (lf 16846119099))) (node (node (lf 117108525670533) (lf 1117015863829921888) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557073053) (lf 9298276011418640646208) (lf 106115557073053) (lf 106115557073053)) (node (lf 123709958095008) (lf 6936777487219280986120) (lf 123709958095008) (lf 123709958095008)) (node (lf 3318163) (lf 134148204101712) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 954855485616750616) (lf 1269903) (lf 1269903)) (node (lf 663561) (lf 891787499385962504) (lf 663561) (lf 663561)) (node (lf 8121032807) (lf 9003001976861882023948) (lf 8121032807) (lf 8121032807)) (lf 3342661))) (node (node (node (lf 1105927) (lf 89620666875928) (lf 1105927) (lf 1105927)) (node (lf 102816082665643) (lf 8265105201110486532124) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704818709) (lf 12617244732) (lf 5704818709) (lf 5704818709)) (node (lf 13724936101522781798484) (lf 120957419880486) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 837769597188259894) (lf 9731956875) (lf 9731956875)) (node (lf 65424633159703) (lf 981902378054402134) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 127558314950736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 15570141288) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13745439023113) (lf 8264843985735028801552) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 8855446074954330406990) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 7305793433487435923464) (lf 1876163) (lf 1876163)) (lf 3326229)) (node (node (lf 6509830169) (lf 954868679756480536) (lf 6509830169) (lf 6509830169)) (node (lf 13624713357) (lf 122604942393356) (lf 13624713357) (lf 13624713357)) (node (lf 1117024664621449384) (lf 107762072190996) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3293533))) (node (node (node (lf 22541666230281) (lf 138549404860440) (lf 22541666230281) (lf 22541666230281)) (node (lf 846771849111306380) (lf 7084387486198430908456) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653364932) (lf 1826924) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798647) (lf 107763548586026) (lf 7986798647) (lf 7986798647))) (node (node (lf 720655664502898824) (lf 1116994973108994106) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136352328237224) (lf 8265096203806836424750) (lf 136352328237224) (lf 136352328237224)) (node (lf 123709890978005) (lf 134155384815724) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056431) (lf 909830484191166524) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 7896134284241535614992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 9298239993616737894484) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 81373255860236) (lf 7047258181) (lf 7047258181)) (lf 3457321)) (node (node (lf 1351843) (lf 1080980466318344216) (lf 1351843) (lf 1351843)) (node (lf 1071978770998051014) (lf 1004418175557320724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1639378441600868458) (lf 7453367392674450538516) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 9297915703657241051164) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 1004418176631062564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695761) (lf 7453232293481722200100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 1080956280485314600) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 9150593959243499175976) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967255) (lf 1004413780731969604) (lf 8120967255) (lf 8120967255)) (node (lf 2056315) (lf 12617351228) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 1117009268907638868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311901) (lf 8265069192104676802624) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 7231871349203642138632) (lf 778331) (lf 778331)) (node (lf 17249050817) (lf 107759387934788) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414155484147122316) (lf 9298239956233342550032) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047094343) (lf 127558314950719) (lf 7047094343) (lf 7047094343)) (node (lf 16040927463) (lf 8560172032700990390284) (lf 16040927463) (lf 16040927463)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 783715955024183312) (lf 4630683653) (lf 4630683653)) (node (lf 11342766217) (lf 7822284264148849655836) (lf 11342766217) (lf 11342766217)) (node (lf 5704933445) (lf 1044957720237375526) (lf 5704933445) (lf 5704933445)) (node (lf 16846332147) (lf 882795694166409252) (lf 16846332147) (lf 16846332147))) (node (node (lf 95118293082253) (lf 138550008840259) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548453) (lf 1116998272247857216) (lf 1548453) (lf 1548453)) (node (lf 51133398278219) (lf 1044943972181205062) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 13556645962) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1237015) (lf 1135039058432458864) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 8855392031758801862734) (lf 16980091053) (lf 16980091053)) (node (lf 843877) (lf 8560090965708674318344) (lf 843877) (lf 843877)) (lf 3244301)) (node (node (lf 1564823) (lf 1116985074618007576) (lf 1564823) (lf 1564823)) (node (lf 58829979639883) (lf 105012487913480) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032745) (lf 90169885884436) (lf 8121032745) (lf 8121032745)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 95668450738200) (lf 4765048839) (lf 4765048839)) (node (lf 129205167038635) (lf 9298140883638609985564) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045589) (lf 13289119814) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662549) (lf 7453286337776762372134) (lf 16443662549) (lf 16443662549))) (node (node (lf 11745222795) (lf 981884785264377910) (lf 11745222795) (lf 11745222795)) (node (lf 12282290327) (lf 1135024765385277526) (lf 12282290327) (lf 12282290327)) (node (lf 1810525) (lf 1044950569250971730) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 7748479285549995622450) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 6107144219) (lf 8264898028930557345808) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 9298239990318203011150) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547)) (lf 3522845)) (node (node (lf 10805813393) (lf 1116998268757737496) (lf 10805813393) (lf 10805813393)) (node (lf 120959836651660) (lf 1004392886789505044) (lf 120959836651660) (lf 120959836651660)) (node (lf 7181262891) (lf 115458653700116) (lf 7181262891) (lf 7181262891)) (lf 3473761))) (node (node (node (lf 92918464454791) (lf 819744752848519196) (lf 92918464454791) (lf 92918464454791)) (node (lf 846771849111306380) (lf 9150449844055423057960) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098999269653250196) (lf 1004406082942500914) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130775) (lf 127554758180906) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970662170760) (lf 981890282822516800) (lf 87970662170760) (lf 87970662170760)) (node (lf 67623924949035) (lf 8265123225404600696878) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766869) (lf 630578719991365640) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 1044938474622943292) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569877) (lf 9150512881256066826256) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026937276495052932) (lf 9298140915524447191126) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693605) (lf 738667310071709708) (lf 7315693605) (lf 7315693605)) (lf 3260715)) (node (node (lf 1351717) (lf 1008923970718318616) (lf 1351717) (lf 1351717)) (node (lf 6510223439) (lf 1044957719029415956) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 8560172037099036901396) (lf 7584211023) (lf 7584211023)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 8486322021408760414342) (lf 963864888726962204) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 133605361361107) (lf 1044957720103157796) (lf 133605361361107) (lf 133605361361107)) (node (lf 140753663541480) (lf 103365099356196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 15944059559947) (lf 102266125443130) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550856883) (lf 927837192293302318) (lf 12550856883) (lf 12550856883)) (node (lf 8120885273) (lf 990899676537126980) (lf 8120885273) (lf 8120885273)) (node (lf 16980599027) (lf 115461874925636) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182728842672787832836) (lf 1117010366271782998) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685107373) (lf 9150539929242110165056) (lf 12685107373) (lf 12685107373)) (node (lf 1827035) (lf 103363220307976) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 1044942872938086468) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 954848888546885656) (lf 778263) (lf 778263)) (node (lf 7047012361) (lf 738665112055087112) (lf 7047012361) (lf 7047012361)) (node (lf 16040911047) (lf 945832893065330700) (lf 16040911047) (lf 16040911047)) (lf 3473729))) (node (node (node (lf 11074084997) (lf 927831143100301328) (lf 11074084997) (lf 11074084997)) (node (lf 15637749925) (lf 9298023790048298139676) (lf 15637749925) (lf 15637749925)) (node (lf 64327672045651) (lf 1004406082405629994) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 1098968476817162276) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246853) (lf 927837191689322542) (lf 10537246853) (lf 10537246853)) (node (lf 2007205) (lf 1008919577772163150) (lf 2007205) (lf 2007205)) (node (lf 104576584825608357357961242) (lf 1099000917913403462) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 15570108496) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838675991) (lf 963849490866044944) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 8265105228598277226574) (lf 532543) (lf 532543)) (node (lf 876647) (lf 7305757404690416893960) (lf 876647) (lf 876647)) (lf 3375377)) (node (node (lf 8191210140627507527822) (lf 123156845821976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14698537163) (lf 1044940126038065160) (lf 14698537163) (lf 14698537163)) (node (lf 136905372803301) (lf 93468420816916) (lf 136905372803301) (lf 136905372803301)) (lf 3162451))) (node (node (node (lf 13355786375) (lf 116561319460888) (lf 13355786375) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 9298239962830412316700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330785941) (lf 1564752) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114389) (lf 882796793678037030) (lf 16712114389) (lf 16712114389))) (node (node (lf 13892968591) (lf 1135007172595253302) (lf 13892968591) (lf 13892968591)) (node (lf 1499305) (lf 1080987067414872160) (lf 1499305) (lf 1499305)) (node (lf 68725718605909) (lf 1099000918718709842) (lf 68725718605909) (lf 68725718605909)) (node (lf 974943) (lf 8117477217419641045042) (lf 974943) (lf 974943))) (node (node (lf 10537361547) (lf 927836090902626320) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 9150548947436481200212) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 8560181037701221892104) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 15100813457) (lf 981897974504865816) (lf 15100813457) (lf 15100813457)) (node (lf 14765555852) (lf 1004400583371014164) (lf 14765555852) (lf 14765555852)) (node (lf 16846250155) (lf 134150351650836) (lf 16846250155) (lf 16846250155)) (lf 3228003))) (node (node (node (lf 756683911430455428) (lf 963877533110681628) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 61026049810471) (lf 8855364989270316662824) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 1044957721042681906) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 990885382684540970) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422724115) (lf 1135012670153392192) (lf 3422724115) (lf 3422724115)) (node (lf 103916399583387) (lf 8265006138411358617658) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305045) (lf 9002641686692668473352) (lf 15101305045) (lf 15101305045)) (node (lf 9445859000902036996286) (lf 8560280145480326545468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280076) (lf 8855391997673941401616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 9298239994716249522262) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443580645) (lf 107761535320076) (lf 16443580645) (lf 16443580645)) (lf 3506479)) (node (node (lf 10773348921001831055364) (lf 1008926169741606936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750412305) (lf 1004396186398179364) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 8560199058696801173524) (lf 7449731119) (lf 7449731119)) (lf 3228021))))))
set_option maxRecDepth 524288 in
private def p24878 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f7e3ef85468fbb1f742a3475f8fca151a3aec7e30a8d06863ae81a08eb71d6c0d047598ebe0682398c7590341002639880088e5b1cb400447298e520022393c72700110be61a082f885f70d0417d44bf8a2e12fa1f3c51b07cd0ef61b183bc87730d8c1dc441786ca105a704c44f1c1134261a48d0886ef0d9c1bb4fef83e23fba7fac1f31fed3fa61a48fe89fdb0db47fa4fb58b4e3ed27e2c1d31f893e563878f949faf175c7eb4fc983ba3f227dcc63f1f713dae1af8f6a9fc715dc100453183b614c27c8c3411f21189e1a68626820f0d24083428d869a0a32149c34d0525097e0f9825e84c707cc131426183e60982266c51f09990f2e1b583ca87e3148c1f843ef8a460fba1fac52307e90b6e1a582da88530db4214430d86920c32183c349060d0c161a48304843f07c410f421b83e2086a110c1f1044109960f9826488630db4218442b86da10aa10cc1f104310e261b483888917148424544898a421222243c521090d0a960fa82a484cf07cc133438786d20e1a1c1c36907050e161b48384885f0db421744838a42120a242c5210909135628f84d489a3147c26844cf8a3e133a269c51f09a514be28e852e8a5b147429645338a3a14ca1c5c36907153d961b68fec8acb07cc7f1401b8aca006a199c1d9066520362908f648bdf07c42f740db8516036c069807a8edb20343b6478b901a1e2a805c6070c3d40263d68802a00f1d34401438b80d2169c1c5500581b6035c0124d879bb23a4c0b98d86885b0db42165003869a034c31350018a9208227ffc1c706223ff60aa817c8eaf1e943ab4d098d4a0c1a12ec25d060d0dde020837699f716742e544918956128c24889f699f3180c300856699e7352467d81731a1533c66798cf902ee05e46784cf99a1205cc67c4cf39a0e33cc0ba8d469fa7161c7e94ffb8dca1bb4367442d8c7e10b27fcc7130da1275e7538ddf08863b1a216c1150859272e4eb831113953fde1b585e10acd006e2ab801b043d0c261a483088ef71754044854704961f943cb877a9e733d0479c840d16f53fd6085842e9fe716947f74ff1983210d460b4fef80ba087a7f6c51f0a4210a22d2c5a50b421bfa14dc1ed05353fae1b6810b08593fa635283089f1b1c4c7c64fe786da10b27f2c14901013e761b4859b070d3d6e0f8859d04351df606483430bf21c2c2048f9d0c363d6c3be462f81920a122c9c5930c5e0b342a382110e661f92185c34906153f8e2f0809b04c93f860eb80b701e90a461a682909fbf183c30585669fbb07ac044824c9fb71c0c361472f86c6175c3978fd69fb300cc7ea4fd783d602441264fd58aea0dc23d6c7d10f591d363e8874c8e9f1e5c3a74fd3809608227e8c5530aaa1ac27a3c5a71e8d0fce28e80d507e53f3e39185329f9b1c8c0f0835c9f9717e41a280c905053f2606980f486670ccc7e3c71706b90d5638383549f8b145438584090a513f0e0ee835c9eaf15cc7ab4fc19eb21d827dfc0f90e8d3e8e0ef8fa28a6b1c8c29a4fbd8d161a4c37f4fbb82a2114409147818c5a114407f864f0f6a0a7207cc8110f0103ce07c81a701e514d628e81e10a693ee608a843085a30d0c1684fb78b0608227cac33f1f293ed616a8f469f67160c7d8c2691f5f01141044fad867e1c2c7cb8f9d1f571e647d4c81d0ef93e9e0d481bb01e11d4640b87508d3f1a8434f85669f4b07747d1c0d301ed3e867138e4d044a3492104c1ef041108760f8821c9e8f07c47a344fd8d4613f436a4f9f8bf2186a7cec5f9041a0a1236cc52301be1b627cdc0d301e53e663d087d98fb61f627cbc3431f2b07541ac4f93808604140124f918d3a056c17c4f8f86921ab47c6c6010dfd14c628e85030a61196628f83490d5e1bfa0ccc6590da5065e0cb81a303313df62a38f7d0be13e2e22c80ff024907fe2b881fe9f13181c3114f878e261b3a7c2c7e90ec53e0e35c85f09f0300a407180a49eff151c7bec7e710221f727bdc6b908ae193a100c1e7006208027bcc6171eef174c2f64f7583ce08027b9c5d50bd906060628181030e06fa7b8c7a90fd3201c3f44f6f8d76193a395c72b1002193a7b6c015001a01f27b5c579006e11641b84f69888a04040924f678af608027b2c681029a121a7b1c1250f631d943a5c7f10e951a3605487b110221cd2344c6890d1a1bfa7b0c6050c45189e3038290810b024c0624083810a002c04145f38a3a14d22f7c59d04720b5c032821e8a7317cc29c85ee8c43188437386269ebf174c2f841078d5a0c1a082c107020a06fa3dac78110221ff236cc61107e50a3e1a6828e8daf1b5c37186d88ed7148c1f947338e661daa3b9c7b50ee53d76370861b10363d6e40e87f29eab20443d84005800a000c7aa4f5990221dca7a9c5d51ea53d5e35d85f08f831cac3e04f5585e618b414e47858e561e127a9c7e70be11cbe1dd872f0ef13d463d887b590221f9a145c34d05151cbe39787b48f070d9c1bb47758f06201c3ba4f4f8fae1d063fb87409e9b051c0a580249e9705240a2802486bb0d1c1ae4f49819203a27a3c069043d3d1628f83bf07e5204e3c7881d10250d5e19f83569e8701dc03c80249e831294251848d13f507f60f381fc9e7f1bac371816106113cf674b86171d293cee0308065037d3ce679c84a309222dc279ccb83091a2dd2704c437088e382279bc1d506a9) (q (ReplayFast.packedGroup 6 0xb4a00dc0d3003643647d24fc989d205fa00dc2dd05ce3f2404981f301a6077486a835d0dc61b9c148801b1f4a00ec02e8fef004a154c87b826502ca43e61508308a1ef02ec7e450d585ce3f2404980d306320ca483482650aa6435287ac7f50ea53e4e04981f31f2543ce27184e116d5433620190cc948b100c1fb8a44a1e304f433682d2a1df127c2558b5ca1db43a450490eb893627da874c49d09662dea873cae1096626fa872c4af095a12844f84a29a1ca2b7426e8a28a1cb136c2748a20822712bc08949b1892a26c2871c14d0915438626d89a8822712b424a89fa821f044c08781bea1bf010404050dd8832120a86dc00d002a020286cc28f0516183c17382dd1fdd435e1968fc6a1ab3fbc7d24b55869205840df497792ee0fec2038b5492ef26541fc8976a1a7058c1e284d2a1931b8c311412f8a1a04bc0948024a133098c3049098a18f142486490c6a1a30fe45a850cf817203ca866c3f716a9432681e90c8a197184406f83f4a193432428490cb1322100c4ca50cb880e10145c6479185f61e443cd50c98e263d8428490c7a18e2b841fb8ac2a18f0cec061820304f1173e0e88fcb0e1a3ea43cc83588b9b17342a485ce9e9f3d3c073475b8eb6039a862c03b0189430e20c8486a167184485950c1851606d416d50bf8bbe099285ec03d00f904a60ae8129032142ee09f81a0a1730534244478d8f1a1b8285bd00505210f1e1e384190dda134285ac36d06d6133a859c0df05210f1e20c84cf090e0f1c7a645658db2159480850b1877e1b8c37390af89a642b60d7876aa1571d5c0bf47238e4613fc29950a98eae1b0a853c04301890946128828ea14b06bc26950a38b4e01a41c4501181be4042850c73d0f5d427e37986d4a13b00f47dd8024a13706bc07b50998bc21daa810c46d0f0534660ea90209a27358468982271a31425e1ab817f1f871d543d047298196039a284c7150a1104ee3908fc2827304ec09c829b0f0a1ca283dc15520f542560ae815f004941ee18a907a9f8f07747e3475b8e821d6a7c6c5b500e63e32849c6e50dda1b52848c5f10fdf1cf43f7508f8e2a1a9436a508d8e0e0c4c82e508b8cf61bfa844c5ff07c907660ec90878e420d72141c5ff0505421602f807ca1071a8c27986d4a1030c5c1aa47d5838a3e7c18a87d49f3f13a438285288fa71f5c3fa87410fa63ea406485f91f3e18bc11480e8a0ff1bbc185507d82aa41ee34d82faa0f316143c150778e3e3f3a83ac70720e70d5c36290718fe21e6a837c7131ec110862108024a087058c821412f817e04bc0c8506d876a0f92835c7150a0a4062834c28b0522182c13240b380f202cc0795067819a0f9a832c6af09a91f5634d8155068213a438281c90a2a1f4c3ea878f0ea21fc417d82f902fa05fc36286c30ef602242ea862d01fe17b43f38f5901f21f74125829b0cde17f43f050638812408280fc5f7203d418606583e7073e186a82fc0c920bb0d5c81380e6a0b7034407b505987960f623abc7571031415e0ef80d501ed415611280e49fc3034c7f0505380ba0872284c1db0a1214ca828c5050a653f3e0ed8fcea09f166c1f7504d88321332825c07301d141260d780f0a08f055c27190458d321302821c3bf09a541062bb8fe3207f3e142f8503d8172075c814503b817203d281cc7f90c3540de1df903582da1abc2695033823a05f2818c6f5091140be05d80f4a05b071c815c70d06ad40a606a80f4a04f1d0c3d0502581a60a3a811c1751bb5404e0699012a0431c3c1ab8f990a51407e06583e4a03b1fd430d47a58e1e1e9280dc0bb07bd1fee3d187faa033077c29950178a5240563ec87f8a027181c14750118c220a3a807c5ff050940362c0859b0b953e360748f8d0c353fde34c84be9fe73f147a780e89fab08a47164fcf8a0e14ca7ddc05900b606fa3aec72d0eb93e5e0d087e29f1b1d143fd4f8b8c0a0fd27c1c7e50a8d3dee302861c9ecf032c0744f499c4215e47184f398882373a79bc60705191dee36185730d890606021818083d707ac3bd482189223ce22c9c1e90b25207e0f88ff28f0307b43c0481d80563eea40dc5731ef5205e2b98f8284bb0d3412e46a18d423e32397c0910e5d18be1a2862e902b14747e74355867e0d52408c35f1fa9201e3908622900300d47b347f78af63dd20ffc1e703fd1f6e3878f968fa300dc7c541998e2206620fcc1e703f10d6619f835885070d14141424d83d60932125c1eb04951f2e0e88f488a53145429442d386860b4a108c1e904210a161a2828485030d1414043bb86c60eea0fdc1e703f50a760f6829c8f4b0cfc79b4353867e0d4a1a8c33f06a10dc61af8370882b0d9420a441386ca104a260c51709810f9628d83e4897b145c25e47598f4a1d623d1c7a50f451e563d287948f1b1e943c647458f4a1d120d0c7db03411d563ed87548f771f6c3dd47978fb61f2a3a1c7db0e8500263cb80088ed31e5c3b4473d8f2e1cf23c3c7970f0d1cb63e8872c8f9f1f443e7473b8fa21cea3e1c7d10f851fd63fb87f48edf1fdc3b747f1902e20523e3c8170f8d1e4640b87908fc320743f04731903a1cc23dcc81d0f711e3e40e878e8f1320743c447e58fe220023d9c8070f651cde40387368fbb20443ee472790221c9a3dfc8110f7d1b8641086e08fc7207c37047e190361b822a3c7e10a8d) (ReplayFast.packedGroup 6 0x401c327519b8de21ba48ccc6d505761b3a8cbc1ab0366147c50184dd09b2269c4f883390262064a502c51d0a3e268c0d581b309b613644f981310322030c4e249a39346465c4ff84e91409465e26e84e314153dbe7b787ae850703341415195a30633628c9c9f906b1405638584091f8a405430d5191967e0fe45bc518f87ee2d028c6c51d0a42147c2918b7116e60ff459e501d8df61ba431249f9a03a1e7a4eec6fb0dd21894291852113ba14744fb89f907fa333a8c5d0710d854626341851d0a4212c4874518780ba02028c2c10b08614606290851f2301460e31c8f64a303042c215517f86da3ee25e6c2c905352f265e6838b179145f602f8384a2f72934523c4db148d4386357816d0615272618b8315139141ce383869920e532b62e98575195918c6318869b05393fa61918fe89347268c87089a4a2f311841bb4fbf81fe18b40918fbf053941260d19048930f1c6c80c4947930e251a8a0c56d228145de17882648f871d343e1812322e3127c20a516b8b92172c3028fbca2c7167410f5149824a1ce63a587388bdb1edc7aa87690fce07f42f682230c2a17227bfcf7f22913da60b98f68a2af05cc7b18f74a2870cec13c50e384e609e418f8266a12f022c052508d8116174c1dd5001983605cc401874d1ed1087e16a821e9ee345c42a34f6f8e9e048a66ec6610da1334634090e284ab09540b483049843040c14e8c211ee9333601a82f301fe09343bb8f590f0a1d8414e853b1ee930a62be8370984b0a743e883150c9d308607c8760982b420439887989823071c84b4c078206301a605c0391ee9301e3198416980b001c14e4bfd8baa17c25e3c7a3101d2c365e38c06946b2c3458784dd14692f563f287ea978f0e84608475f853a1e1c3af4aad8e120d62046c3171559014e0f4808d00a600225dbc10b0269110e0e8908c854b110c15482a5055a3092152c4430552301c5db8bc717fa0a945ea9139182a33346108c1b19a12ff6610855b18162ff42ea9139182a11043158c2917aa0abc60286bb0c9e1ffc3f48f56985344e460a84410c5630a4401864f0d7633461538c04999b30a44014ca984d2449a5dbc443176e15e41548c06976f110c15682a91849110e221857d0af62eda221cc5105562f6c2218683227232a422c8f6b0f561f94326862b18c932a61568c70888744e4654844308b20ab466e4bbf80722efa656c3711ee217b2654c34b068e0bbc01c8223177d32961a5834705dd31060dd81a901e930a63d68f6a983711143158f6e98170d241a6916e977f07f48a18766976f0ab465248178baa205a119cbbf176e30a48ab8c0b183645ac62f82330baa0e5c6204233976e185c11985711975306e1198bb70ae230a48ab8c1b195a32a430b85d3197707ec65acf850bd9306e5db839718bd302e5db82331852088c115911317492efe6148bb722ae32ec1cb8cd0976f2edc6354b9da26e07f23bac2f30ee908ce1198b9d046230a25cecbb7183630a48ab8c0b072e3042136cf55077508ce1198bb71852455c889826d1836302c1cf8b9c84db0d241a68c290696086c2a98219002a099c1368c3a975b1de439d912c84db30a48898bb722ae09b465a8bbf07323332136c26d185240041a6834b0692086c2a98219002a099c15b827484db30a48009163176e1bf4375826d0c3e312c62883d30dd61bcc36a834918be31b46268c690c2e0bcc35f8b1084672edc6149157175a08cc60d839118152eb65d68c28a2eb1ae48a84f5b8d7e45425dbcc2906960d3411c8f5a975b455c5d68c2922ae0e4c1d28cac975b2eb41c68bb6a0030d2c1a6821900160d2c1a690010435454e1a4834b069a09848a9825e846708cc88942a586920d2c08482a4a2e71eac31691718fca19328b1c34906960d3410c821b002e458a8b7c09304cd45b604480a4a2d70d241a691698bc2026c13351678ffa206a8b2c5d70775458e2aa82a4a2c303fc8ac915fa00e20728aec4b116e145662b69158932312645c14987893e12c44c24947930e251c24c8990a2b7146c06681a0a24b03fc89251598c5a45028abc34b069a45562d380690441454e2a98015044145462bb8f751f0a3d7a8a7c0390afa0dc43d7914d8ed23dd28a5cfc302f944fe045913ea293185c2f6514780be0e228a2c0910bae0ef28a1c7ad06e1450634284510c9944fe3b3873b015144f634182eea277063c1e98192a2730d241a581150c7e0a922f5c7e90bd544de89580a48eeb0004001824d0eea0a7289ac6bb15d1449e1a4834d224d44ce02591318b0e1e0a897c123200e1932896c08901513f762ea8fdca2571cdc3b1512180924482894c5810f05449e049825ea24b048c3d881fea24700d409187b103f944862c29020a23f3dd4326911d8fca1d9288dc0490f0544662c28376a22f18b432651158b020dda889c34b069a017410c51118bf218621a0c3410d361f82887c7890f31417638681d120b944360f981f10519442e38c85c30c3d442634d86c484a300948028250a20f1c7c80c51058dca1222881c5f9080e186a880c1df21ff1c7c2f950fd834e1daa87dc1ad09a942260669088a1ef02e40eb8194a1b3033c0688024a1ab1c6c86a50518e2a4142813d02706b120560aa869b05f11c160f088148cff19fc16d45298e0a136c29450d583b614ca394c1d307fe1ca27d2c6710286))) (q (ReplayFast.packedGroup 6 0x103e5ee846b0562277402981f7013a1bec374861f04e6103c6338f6f17bd103e0f38571081e468462c440f8baa163c63183650a42147c30b8f7f15a6103c56d47ef971213745c7446b8562277461e42b185620edc3f7803100a615c40f38c5d18de3f8c2e9808b17862eec219846908d62f625efc3a7075a32623f7c2b1076e1fbc0298bdf006631525efc02908d22f7c5d0917d073630325efc02722611fbe63782b1076e2f7c62e899100922f0c89887ee9323264462a4bdf98ba0ac41db84690866014c62a8cad0c2e318a5ecc3630ec21d9c3d68371193a329c59c862b0fb92ed63f38f5521191fbe029856b0df61ba4609861d1ef21fbc5da87e71eaa42341f1917d18192eee28e851f0ece1d8c39d87e9015217c40b886b30a211fbe045856b1ef21fbc7c04bb58ad614742908bb517762ee404585d30c2e3de43f387ed1eaa1cec84683bd212e0ffc5b3840d16f12f4e657917d17712f0e22f9180973716442c78bfb07163032158c2b1076d1d6629085230b22163c5ec838b17cd0ede0298beb072e2f9c8be83b117350ac61588759076e2f0c5e980530dd21bdc34a8b979ede2e5c25b83b307362eec8be8cb097a71d6415883b717863dbc02986850a3a148428f8cdf096e12b424d8b709787014c1d9839b176a45f46554bbd8a42148c2c8858f18620e2c6554b398a42148c2c8858f185a0e2c64a43b78eb20ac402986e90dee1a544c88c97194e1a1459c8c2d076e2e5e28e85210a3e2dd45c1849914050ede2c881e90d0a11242b68363096e32743ca83b70c523dc259cc5210a460e2c1cd8c9493cb12ec25c8f9693230e9c0294947807a08dc8c347c98a42148c61c838b197d0ede28e85210a460edc5a88b43093227923cac5210a3e46123acc0530e6f0ecc1cd8bbd22fa32ca1c2c5210a4616442c78c35071632ca158c2b117ba028c2c2911a8563014c1c28bf317d2022c21987590f7e0afc5eb8571006208043b3873b0f5a02a41b8817917ca2f8423082b117de1cdc5ef47598ec2080415f8bd6840315c41004737896e301a1c2c46d014702741ee405380a6323465140538146014c1c286fb0dd2119c230846d19c633645fb8151178645f465c84790e6e0f3c662861d199e12dc8c647378146014c2308cd9070a11b45fb8151178645f465c847908ce338c28e8521035606cc5e9819102ea18c62578a4e8823104428e852116be12645b444118a3a148425890ee8147014c6468ca30b0a44f40298c8d194616141c2815106ee2f0a029c0a300a6328c67686f10dd21474290841107a61cda208c49d0709028e1c2849d19da014c651841117a618c437b86e90d2a26440518cc50de2147429083cd0e6f338c6678ceb0d9e149c35c8b7c814745f465c83850146338c39b8cd908f21d641f18cce8eb31484291918916851cde1c285210a46116c66783e31672127c59840a3811645f465c836100820d9c290851f096e33647dc8f6f18fe2fdc0f680ff005e05d409287470e921c9c39b804f00ae028c61b80e1046e01ea318c6e90dee1a545e18bd3070a06f428e85210356333c07880e3128d1046676841108a22fda208cced1ede10e466c405399da014c219841080a7014c01b803917ee0af460f405399da15e41b887ab0fca014c315864d19da014c31883850c5615e41b887a70f7e04048b8463199da15e41b887af0ed2302c5fb4053932233b42bc83710f561f943d380f90f5e0e145cb85210a26147c66c836d1f7231fc316805317ee460422f864d19c633b43168385093e12c428e85210c9e138c0988a4e80a718b43a7857906be1f4407f864f0c9a070c0ab8631053a0a6c27184bf062a04f43e487cd0f161e543ac90f100a641f24c8c3850dd2147429086f70a3e1a548ae899116e9457628e85210a3e127c8ae519b8c5a193a346c68d0779104622c844108222fda8cac5d3096e0ee28bec5210a4645f2395c72b0f5532368cd8c8ca27b446c5fb4f6f88c64602646c38f197127ae28e851f149a2d9426e8b6a93bb147c29189db813617841e54821806e3dbc7b5448d802a03121c2c385104246544ee8385091a103437d86e9199e18744ed448d8a3a147c4ff848d13d520861c286e90dee467c34a8bf7104210468c08cd8870b32344ee85210a46469c1b3846908ce116c1e983cd17ee33b489e8cd917a633ac66291a906ca104423c802f0116174c2b98cb907160e0c1c28c370b16013c0f4875ca34f277424a91a6a353148428f840f0c5a33647dc8c7ea34f469c37b86e90d2a277428e849b1411302e15e8c0b183d469e6518c8d13ba117466c84791972466e290852307520e1402f8bc293cb147429189e493b7147429189ed13b60ff44f7482193ba1474290851f1042466a8d2c2b90da1467e67689dd0dd2147437b869508a2466e4f8849713d927964f0849713c944f628e851f13fe277437486f70d2a467a646cc8d19c6147428f919b134606ac0d9913d0582064a89ec2bb191941c683886c0991b44f45fb8ced19c6147428f919b134604c415c9181191a336435e843f13e544f66768ce30a3a147c8cd89a302e206ac0d9811908ae064c15382b7065631fc60f80ff0c5a00d42bd811f0e8e1d2c3a680f90eca200c14d81fd0c9a0b24111913ca347148428f917ea343148428f852307060e142a980150795467e24b8a02a33b) (q (ReplayFast.packedGroup 6 0x46d60d184d0a36712cc2548b6ca36313fc29651af828e10ba8d6c1ad05b546ae09e82d09fcf134c26681671fcd46a601c8370962f0fe458b51a7894a12c4565515d8cca457256ac49d15a9467e17590e6a32f0fe42018abea1cf439c4e184ad137d46362018960a30b005c03e50e7895e439a2f5c5eb0ec5460e0d285f2a2f7101c1fc895e8f8f1f1c3cd512b806245b489581fca2f312c457251778dce17ca7cccf9919cd3f2659380691f9145c60b28f4293d3126c25389e8a2bb0dcc2c4515b80b6122a8abc9b5150a44f62528a94a2631074012512582da0c32593c06904392c6658c83f7164d42e606b90b8a1a71c240e690d2a2270b9c2e650638dde1b9c8314c35986a2da2887cdf7187a383a879c66d027a3e5a877cadf21d712bc4e050e980ba016c16d448d801612324a9c6e70dea1a5249dc95300ea24ea869d0f1221e0d5a864c1df0be542e6049828aa0fb06d40774f999f321e92831c5010d9d418628586ce8157043c21840a781560004053505f80be3e72821c2e90b9940be069828a85130a24309500183ae063a7f8c05f070d3f6631680ff05393f263088c669f730aa418440a9824a001c0544f1981fe28124b2cf19075635924aec94912ba0c544b24f9f83460c2266ec6ef0dce3372619c407186532ee2bb8cba984318cc6104251a21a09427c5c6ef21912f762b98bdc9f0300c48ab4f7f8ae640027bcc03522493dc60e48fc8903f074482f4493a226207a248c4910925307e0e98c1e9ed300c40fe4f63806a07f27a7c02f1ed13d062ba8f5e9e4b15ac7bc4f15868a456a785c4dd21e53c260e990629ac3072c1a84d5d8b0a45e240ac315102933b627d90d299d7071c840472383c21c8a673c1c91f3d338e27d904284bb1ab412e4cd986be3f62400c1e71001090601f8240999f03547c54cc785ce0cf2662c1a3035e03d265cccb9198a23c41888886998b0c4c18b88789973238447f831510f532b6008801319f1092e04485d50495328e834825e993b1a0485c4c998b2e166437f42d18cda0b42120c2411f6d325e0b184d0991b076c297497192e210141fd8b4692e326241fb8970969f010403e498f8dea1bbc3208cf892eb1a9c0b1842509f613424b9c97512e60fec2038b4e92e725d44b983f9131d17662ec83ca92eb101420183f712e931fe121808298cf167c1c34c5d80c606fa624c1d701a206fa61ec45308b2382a61ccc5d187231241cf8c3c9873317461c8d53072e355a62ecc671892317461e4c679872353a62ecc4907623c2262cc2e105d6086a61ecc3d1e2931261d283ab07263c9261ec3b107323c2a61ccc391ac20e446ae4c3987460e346af4c37846608945d248638a4603540df486190c2218c2b34c358d0643a4875491f923e12644974b7b8a2a14645bd44939e8228247a0849316f530ce2fb80cb0f421e7c3a187bb0fea41840744c318c12159a617c4f1077e42c429981a3034e134c616c6ef0ed5307e06484091e9e3f1260cc0cb080217dc1f34c1381260992603c6e70dde1b3a5fbc7110d292fce0ef80f497df03545e6c1dd205d2f262fb9014977b1bec3748622973707240be4b97839205fa59cccc713ba3122502c62d0535280e1cd84108f93040407f8c7c8eb300d47b181fc8e8f45ec5244541847a0202208c41107662e8a29bc00b0f0510468be8c58876f1114326438581f207b43ee829d0ba245da158d11d03f9087e5fb821f0b1e16443a387c90d0a1bdc2d586e90d2a301c15883b713e211a41c242b1843e163c2c887470f921a1437b85ab0dd21a5460382b1070a116c4f843858a3e280c28e8a09070a465c50242b185620d9c10f858f0b221d1c3e48685180e14dc2a0864d10061d342c586fb0de21bdc5f98641020220743ac812317462e6c01781ef0b0e08f45e485671f620f3c2f142b1843e163c2c887470f921a1460385370a821934401874d23460aa45f98b9b02021d6210fc58f0b22162c1588151179a2e8c8be8c2f046e017410f42b18b22163c37b85ab0dd21d1c34a8c0708221f2434282b1076e2f241d38b3908d20f3c1c28b9717792f362c785910e8e1f243428c070a6e150432687fd01f2162c0a88ba322fa30bc63c8bef01fe2f323a3c58f0b221d1c5f9918308c22fda3acc03502451d1e5fb840b180e163c2c885370a82162c0dc81b3057e0b0415682bb17361d6408b80350202304c09187470e9603e43b281fd04562e8c8be8c2f18f22f345f74c13806a0d9c37d81bd02a22e8c8be8041185e32140f8823700ba414c8ab80251792024c1474c0b858211c2603c58f0b2210cc60587c92306301c5f984371671302e2c785910b5610e4224845117e60e145e183b6980f10cc2c785910b56460c5f9843b086a0ac41c283d317912fde1d38b3897e714842918c33071632c25d1c5210a462ec41c58ba2979314842918bc897df08dc7f74b9b8a42148c5cd4be98126098a5f0cb3309ca2d325efc05d21bd1fbe6778ce70d7e3242235c7ef14bd103e5c783f716ad0ac61db846b081e0ac44ee80530df61ba428e82bd17fe2f7c60c83a718123dbc60b8ff117c2309c236861d1826185c2938b6697c315ac342862b102e2f545ee4bdf879a0e9c6044bdd8d72191a51ac2f3146911ae029846b05612f6617986bd1469103e1588053081e11aa5ddc40d166911ae8d0839b1979) (ReplayFast.packedGroup 6 0x5bc7dd4493a4821d7437786e70da20c8c06986fb21b641a424982e1193a2b2c8318112a4c7498c226844f1bbd4a46116876d0f394a3e008801901014a3602f90dea517017c6335289894a21a2943c59f07d23fc2930c05d04393ce60d684d093af498479c89d6a5034a0474a5285a50a377c2298dcea50b115c22a8ea6a507389c75f82271c994a0670f82271c9549fe196813aa34b1bbc37382c1234949f6177927b85c21bbc37386f524f20b6c15386d0a4f349d417749cb8b42086a4d3c9cb134d405e38590170c31495692a8a748513168414452778b2e160c2e45275855a0b6a92bd2571d9d477e37786e7056e477a92bcd2b045638ba91fd23f15651fee3fd902aa48716dc2da8b6c8ff71fec921516581224592555caab15691d7692b80f280af015c3ae527383e607bc138526fa4de0bba938c869123a1264496526f85aa0b1a936c3d30d9d49ae2bd8ed2a4d315d42b78e40a4cf15c42bb857d1e3d08762d0821ca4cb149c2764f499e9215ec2be8ea6a4c73a9c2288dcea4bf010c22f8bb69fab3944694925f1a2139467288fd51c21394611582251ca149864eb844508b23a7a92fc22b044e345292ec7e524b718ac3275257a0c202d492b878324b12d7e5af8e9d24ba34825afcb5f24ba0e346914b5f96be349292bd25b24ad49761cc83a51d35496e2c09259a4b20ebc1d08d20a4b334941d48e9ca4af1bbc3739251008e41841e987830cc21b3a92aca710622284a929cea3229e38b2928d2511a4a3afc1d58e9ca4a349441d183b11a41494669483a51d45493e16d82ee99bb1bbc37386d119ba195467c4b6986222da2546ca8d093612b45444e3b85de0a9c8df4d139c76344a925d24b095a493625789b6a49726cc2598a96a493196c5fb4e69874a342a71dce3b045208ac70c4e3b9c760894734524185d641848358a08a463174c73851998c7e48c2848c57703f902962ea808921220292830c6ef0dce198c8304b5f87263aaa1c8c39124823a8c1c68eb087233a7475583911d7d2c3e5878b5e986b1bbc373919893f31c344fc902c96d305546084b5f96be30d2555caab14492c660ea81cd10c92c5e58c8403162d2cae59584b3095a2192504d0e516d227b42538a08a48f1c341ac52458912044a921c70d0c313ce679c8dd6a4830e5c1d18e9aa47f48fc5114aab86222aaa91fc31115512c3e5af81cd038e2692517cb0f06260c5c5174b0f961e0c4452e523d81760f62137c09d04dd12fe34c815709c612fa868c0bb17e54336127831f04e12e3686690d117192c4e05d827894672c4c189831714652c4e5308311162525ae4a5896aa4331bf437d85db04ce486404b81be89ef13dc367523b866e09e291cc1f3246f07bc137421180ae08428f6c31f04f140ce09891ec92cf13ac819494d89fe0f6a4a5c94b129a0c544b34813902641ea91ad1cb0225252e1898317129548ce0e681c312990c2e18f830aa46304542174f2b87a63caa917c03b00f948b61fb8978a457174c7be4b6989662da265dc5d51975471e37786f5238d48a620183f913c1489e1019225866a09e28b8c16922e140a60ef9028a44708dc16d521981324862595c92f095e21aa57fc70906ad28e651c8aff062a2caa910c6630da5487e06a83f0a43b0344035521b8dde09ac18492189dd710742434b5f83aa07240e7899c93f727ec1d383b31a7927ee77583a91a9127a64f4849d096612a45af49e993d227c424789faa433176c1335217993a044a876c58123cd03be0eb80b701dd41f62cf8382965b069483e46138a92184a580c45d085d28ee5968a3b062a2c02089c11321d9472e8ea91caa3a306948e84c3593aa070c51c44918922439461a521583e607bc1395213817603ca908c2750612099a309c54b0c2525564ab83f712a9483e0318386a41b176c1314a8d952e1254546520b813206fa84dc1a321352da625784a916d148260068262a40f007409a5205835e0c32901c4f5099946ee2d591baa34f06948d3481390264422900c13705b54306022808499a307cc0f881f52181182e37a814d0c1633441b48fdf03e207d416d460b8c16183c37a836d23a63f7c0f882daa3ff127456851fd80fa01041ec51fb8b2e17228fcc40512bd47de2128640a3eb032454f51f3834a121a8e8c1b501ed04a605c850d01e603d46628129032200f486c51a7836a03d2570c41b090d1d5e27587568947128c4e191a715c1128e25191d1158d180e30185caa3e317641ec51ef82c20c8414f8308a3db14340cb50638cc6418a8f5c5db17d147a637786e706721b428f3c5970b8930c63068c30a3cb0a8c18451e389562b92565d1e3138612a456551e38966129c4dd51e182c23fa28efc2bf0da1477637786f50836195c3204fb9856e3ee28edc0430269476620d91d7890e120c0a58386a3ab0db41b48482a3a707d41b6863f0acd474625191a71375215642988550acd22c645788b10acd22ae45488ab0acd473e01d8080a39b12bc563502f83e607c481751cb9e9a1222251c4ab094626fa4afc3f712bd46be24491af0905472604b8262a38f13540d6848a8eaf1b0c3ab817ca38b0ed484451c382021d628e0c317144546fe0a682da83c3078482851bd8656076285cd0b920d146ee03682449f4b017c1f8478d868619c43c68fa4a077075c81d51b9895e2b7a8dbc4f10a59)))) (q (q (ReplayFast.packedGroup 6 0x19e628b92cf0cf212a450046798a2e101c254894088530db495083f50ed610a4217837d078200842b3452b884e141457b83ad17a231cc28b85130dce1bac38d852b0e3e1a8433c810f07ea1dac203842b06fa2d8c2e28ce095ef31cc28b81a70a5e049c2f9871f0e2a13fc35080d5151f19e42038b63170e19145c446a18a36145c95e8b328cf325ec4c586451319109e5e88c730a36145c28c851516e22d1c96c837f06fa11fc33c81bb01aa03641f58989080e2e04547842707b2030456c44278a2a145c492851916e20db42898025084e1074085856716c211243508bf107b214440618ad8951f145428b89250a322dc41b68a8f22621e0a547c5170a2a0dd4024804116c22e6403889fe8cf3146c28b8515168e4b7c3b5851916e24b6423f837d06fe24941b683ad17a231cc28983c10786159c20d863d084e2d840128ce125c64b945c187190b861bfc33c8a8f069a08cc57d820d15ed4b9628b85150a322dc420d84a716c14b8e28a8517170217242038989016a4b8a670cce1079a113465052e38a2a145c4928f4301e54b7e28b85150a322dc4492851b168e0db45e892dea5c312a44ff52d98a2a145c492851b168e14645b8836d17a24b641fa92df9862106c96ec9ff25b712a45b052d98a2a145c492851b168e14645b88bd1036a42fc24486f50cf60fbc963c3c10acd2fb638c8f6097c72f8c64d845917d92f8e2208be299af10cc66b8441088a4b1a245c3ef07e21bd40da848a97c711145f152d7a15a146428a84f916f926161f7921f0c0a26142038b78a14b0fbc1f886ef214942b626684cf0dde42b2832c16d20c94b5627a8910a5a7146428a89190a362cfc28b8b7112361bbc618841f24054b466178b44a1231da484852bd8a36145c95e51c7a38e0fba967c97b080e2d8a353c6a70d56159a966c6050ed54b2e65b838d19414b2606a83f499c333842298457258f328488d8bf4a58b4b0c9608f4d026a122c084859b0c82159a961c011004204d2903c00d240d4b062cc867b0acd4afe3898622a57b2d2c3228b4ca57701242318782a5731dac06a807ca56f011406252ad872e324a60ec0470f052e662288b9897e311445f84541807e15025e8cc7318a616045e883ad19d12f462c385810ad2152428b8515075a30741d78395178232dc7f8837317a20f341df8ce10d7211245b28b6119871c542964bd199864ab43db8f550ed21f9c5e88ce10d723d7a5e8c3d31fc62f4295ac71925154ace00b8134a563025401252af81260092629c3a118a54ab628d85170ba60ee259ec3f51679056638f852c811f3d64047824d02b21c9a14dc6330535456e287915a877b174c1de52ab89d20c5c7844679869619e437f527d8e1a49f2952c06925494aa619c86d6a54f16fc2dc85669e771b9c1fa42219e760882952c5a7070d3f067e08f74a17f19f42444301860242fa94ed29d05194a8e2a9854b0b95447e2bd911ea54318f431d86fea53f19ec37f863d09154a7606b8264a41f3e742cd920f00d2189a94dc6370c6a1bfa94cc23919f5412e0e883fb20954a5e38c8f88a52b2df41898b08a01f033480752938bfe083431746758cea19cc2b3502783a2409a945c6770d294a160da83f4a04f409c07444818902019c1c4527f8cee122293ec5f901921d7293dc047225149e62a9855b24f104b609680bf032d49e62178017070d49a676684471d4d497e2d186fea49332642e25005a21a0094802805d05210a4e0f8829280ff004400c807ea48307441ab523383a21c346198356823f00d40fe87b1023d47c62aa85c4a3d34a147508ecd08b237628efc07f00b2017c1fa51cd880241728d2c38900c61daa8b5ca870b662a128adc33b0dad43e62fb83f90c35435e28586d6a16b1b8c3768694a0cf3cf47485063866e1b5a34fc5bf0b721a7a830c5bb0b821a7a501ca0300a5049e38d85f28243049c0018120a047166c2e44a0f8626283a6e6c17502f237326c4d0231b113f961948fcc8cab0da432a4fc99c5a389c1cb8e2294f3026c8b490f9004929be5088a79062a29ba7c6c31314bd28e65178a389eff2e045c784e314b1306e2b98c1a8bb700bc7bf42898bb60a22676c57d24d106360c6925e995b072c9194ae18cf62b8261ac5ff20cd2fde2bb8f68964f169c59349e58d5633b22f6c5770bd9247e28b89e48ebf07b43af47c382021f0a435c52322d50f1e85a83c68ebb101c7c64139827a04e2330c05f22b516862d08fc88cab167c2b3414d829a1d74920860724c249fc37a891f0cc2195432d8cad10d5247e0a68c350eba181492086f5123e436c5fb924920c213e488a91f09c77003c00b808097ef49043ae90db0dde1b9c368832323d230d437e86fb007603b404084f920c5247e37786e70da2053430392410eba498493f86f51c764404089486ba4f23f9417744938926247c43544938926219424f8918892712c424b8860829b477c0a68337162505363ae9241029a1b9c24990c924821d743089261234a1bbc37a86d1065a182c5fb861320c21b9c864926320d347344dd460b9c76044a249c4930eba49040a6d0d70cb6198c4f4865b0caa1984177814d0c16498493d449389264904309875d00821bbc37386d1065a1bd4040805d00b62fdc93e46138b2e16042e444938926184c920875d23f64a2c1c844938eba4a2c2495063802e) (q (ReplayFast.packedGroup 6 0x190c36e819d03361b6c3338639077e13ec8328a4f16120c545a089f689f3145c28a851907ae2dc401384f90a2e145428c8b710d4610cc1df8fe70c7242b25bdc16d0cb31abc184435587ae2d0c5bd80270a32145448c891b0a2e2dc432186dd03361b6c32e865b0ca60ba45be8c31164619645d588190f460d525d5c4330d86135c1df83d5183a0f6a32cc5190a2a246448d851716e20c3c94a8ad121c2095c33a8658968730bc5a14b9f862e2d025a1c3d70a2e146425489f487d319dc0138487085e003c83c8605085219e42e191de87af0f5c1f48b43173d2e9e2bf861c973f145c28a8b9981aa26242038f6117012d0e1f481a70be511fe1ac8bc70d0d0fb6376847f07d50f5e617843314120fb41df83ef06fa0da41f481bb0a26009c94d80dd01aa06d421986770dfe1aac59e8487098a0f5c917867887db0fa40da86f507da12224b6c58512d92d0627590a912cd2cf62c287830022159a4b6c57f12d92cc6306837d07e925b696583a325590fa601385170a2a0fa44b686f5166218e424381a50be64b82598c6f523aa18242198027235e0dfc59885850f06004432a4b31804e2cc42f68c3092db0fa421980270a261dac1fa83f306fa0dfc4b68b310bda0dac9634b318a2e145400889250cf2432403e496d86d616143c18011258d0fa61f48f4487e74a6c31c8635036e121a1f4c645004e0fa431c86f523aa182430683f30acd191601385850bdb15fc21443e98dea0fa421343f38a2a30bc2548864804f0fcc01391b707e6009c2788b3d07e6009c32286e516622e6438f86e318e6146c29781a303be134c2f68b37080e25b259ec3f3004e19143728b3117322f443c184f10016004429781a509122cf41c34b3189de430c547c1a50a5d25be2aa855906fa1352322c02707e6146c28c864512de1c6c6178b4292df009c8db83f28c8b009c1f98c730a361464547896f0c8a2cc429685f309e6069c7a28b44966331cc4b78645004e0fcc28d85190e2a4b424b7c02707e6146c28c8b99166213bc296852f0e3e077c5a0840712dd2e660138c2f07e52a3e01383f30dce46da0b3c167004917b622684490872327c2618c9a804f0fcc5e8851b0a3214540138b3f120a241c2f683b9151e2d441bb84f508322e2633e84258d4e10942b383c509992d461ca83af175d2a3e28a851b004e17b428c8b3f07e6437459a84a913c110962128b508bdb145428d8027120a146459f8b3d0bda2a3c5a8c67b23ad2cf61f983ad17a219f42cd8429075e2f041bb804109ea430c0d683c6951f145428d8027120e241428c8b3f07e62f4435385670bda475c33b8b51151e2bde1e29202951f145428d84a7166917b61c3800b1fe20fcc5e884190f0619e226acc3107de0fd41e481b5084342fc2b3402789aa0fcc210842508320db45e8802707721e0c1df801118620fba1dcc3950742324a013c3f3077e10841be84d507e6109420c836d075a2f4462983770f060044013804b0ace17441d7851b0a2e2ecc5e08b9f178a17b41dc49858c0a090c8fd442187e60efc4c284210852166c8a38678930b146428a898488430fcc1df84d517a20e541d78421214a2ebc22d837688430fcc1df85190a2a246426a83ad17a210841c4800b00c61e0c969876a88430db4306859b07021dac5e080d906ee010421044d587e60efc26a4679875e0e845d544d58a32145433c83f3075a2f4463992d7151e13540d7876b0c0a4b4c5ae864519ae2dec17591fa951f0fcc85685190a2a19e448c891b075a2f4463986ef0d4e0fbc2cd8cd709ea2d72500c1ad036a30b426a467987e6109c33c86f507d31bbc1f490fb090d19e61f98679036a3d1233cc42707e6121c3768f4507d706bc1f584d4884f121424181b50dea0fd21f9c4270cf2109c28b851507e62e0c25989fe87e70fcc28b85150a32109c5b88677090e249428d8b47124e0ebc5008a8f15ee0f342394af780920f0c7a64a8f8a2e145428c842716e2146c5a383f30cee120c1be8487036a2f443b586e70c0a4a2c2e48243174d280628a84270a2e0e841d783f30a322dc433b8487029610a423a8bab007a090c04046798a2e145496e44278a2e1464213867916ea1c6c8d889f509522d6a33cc5190a2e109c25989f4884f14ac1f983ad17a231cc33c8433084e0da435092bd06fa2bdc66b85c521fe1c7c30281a503b614b43b5848707820f0c1e686ed25822f8c00892c48d43049c33b91f28cf319e41f98487034a17cc38f86e7024e14bc0da84830a562f4463984ff0d420df43b585c512830f3421446798a36145c37286f50a5a17cc0d386790ed613fc599467987e61b942f981a5090a0da4296867d0cee19ec2958bd118e613fc33c490f9f860d5a33cc5170d42243c963452b8e2a141429644278a36145c21381a5034e122493f86f507ea2ccc5a584ab13bd109e09385f30dca1b9c38a8489250a1a821f9c42717a2146c28b851915ee0fcc27f852d0a5e1b9c38d871f034a077c29585c50b3642fc59e452b875a10a41d7839506ea2f048428cb688530eb429543f3884e2bdc1d68bd118e6144c21490c9220241ac0ef86e70dd61c6c297810f0d4210bc1f98555079a1714295c3a1194110a62138c730a2e10a4296871b0e3e1c545474429884e2bdc5e8851b0a2e144c29585f3035219e421489df09522cca214c6050851) (ReplayFast.packedGroup 6 0x1c6c86446dd927601cc03889aa8d031a048df46db975a3f72280c5010e2a14ca360c5550a9a1712347c0090f8a1052344c5f10ee63f5a343c155062a05fa33cc0f903d218b407f87dd0e4e083c50246658ab610ba32cc7a10f7610042fb80cb20da032c20087a10e86039c04e83da8cab11a490346458a42422a31bc0c3244d18d638f86228c1f034c8684609840643322f6c62b020244ba2e3c44b0892377a2b7c70702ae138c60845138196473227cc311205a05543c844d189a226ec19484f91f9a27b227cc68321c9135635491e482770ca409d44d185d227c223fc50f2551025e12f809724150a6e081829a88bb15c40fd442d8ab215442e244298aea15bc2bc8f34884f042c24344258aa6152c2e344218aa6152c2e2429383e60a4a20bc50719190fce1a6871f0c0e1bfa1f6c577196a2fda1f5c7190c450fa66e68d6f02ee35f21e3c1bd0a3a06ac29180f512e50ee6665873700a60b441ca8cb286d71ce4091405783d2015a168c5210a46028a161c23b17bd0ac62bd82b124b50ad63158416833f2c9c06f92a4833b19dc241416b869a183c37f40a38b360e0a013c19f004e314c05184f1056a1614297852d03461c6c0b5819b8c72118433340a3804e314c0cf80a30dba146c28b819d03361b6c1618467166614d458a86430a0a141c5a68a41173e277a161c51b0146145c0cf8535162a009c32186dd03361b6c646852d14821c6c38f871516962d245a6831706b20fac83842b58e2a13cc296416b89a21b8c296416782d6059a14ac03b2561067e6298645052a1e0c1bb804701e6028c0cf8645052a1e0c00583870aaa3e74633802712e60b4430e42958a2a028c28d8645120e241428c8b3f0a2e2d1c013846708320dd421283c70cfa06b4861419f8c8a146c28a80a3120e241428c8b3f0a2e2d1c0138c5316a20ddc6ae846717124372051c64501460a540cf836b0dd61b9c37180270a26145485883bf19c61b2c27a876b0cce0b440d780d50e3a1a2416182b5171e101c4c942c396ce101c4be42b58a2a0a5405183ed0dc6009c32186dd033a066c36d83b902320ad41618757061228e21dcc515052a0fb41f483b887db2964203894e87d304741d68bf48773281c203894285a31c643898666852b30bc0cfc3b907d2028c28b851505a2067c5c287170e262c941f58b80833f0fa41f9880f0f4620243c483b901461b8c28b819b033e14541f68b25052a2bfa1f6c0a30a2e14543908b81080e1082168c3e907e60ee405180270c861b7428b819f0db6145416883ed170110864c48bef15b10b463898721170a0b4459243f3804e190c36f86db075a1a1a168c6e31012202c3c487f10d820a561878317062629445858f3f23de0a541688afa87db145c28a851916e20fa434180270c2a101c2d9898901aa33a4598857f0b890ee605185170a321c7c1dc8b73080e260c06a90d1159d0ee605187150e3e0fa4341836b0dca009c322866707da0ee4214837d0b890fb62308467151e121a1f5c0270c861b7c0cd86db0c2e11fa1f4c3e90146009c28b85150d1e2e0a1f4c36b0146009c28b871b0e3e1c545c38645080e199c4c583d789fe0f260ef852e86d7028c1e4871b06d60f5c28c851713ea146428b84b316e90f5e05183c90e3e1c6c01386390a9a155437386e5090e17140d281b50a5e25043b543c986d6009c28b851513fe195c28b851525b50dae013863901461b9c37183bf07de0fac3b540a3804e028c1eb83e906d618e431a83ed0792280424343c9804e145c28a83c887db009c1b583d70146145c28a83bf0793195c5b0436b8c8a0fa4210836b07e60f5c05185130a2a4b541e4436b86da0dac1b491c6879330c44b784d50d4e159c1e4876b03760fb437f442187e60fa41eb80a3004e145c2898515124e2d84492845d08ce109c1be84290c8a30c42b384210dda1be433b8f612491108624381b5036e1dac2ee86fe87e7009c1f4842106fa10b41eb85150a2e0fcc49280a316c2195c49383c10cca159a210c517014614541eb83f316c2009c32b83d707d20fcc28b851509f210b4492892718620fd40da83c1084113e64b68026885b0f5c1f98517014614545b080270cae0f5c1f984f90a2a145c4928927186210b227cc0270b0a0f52216c51507e60f5c28b8b990ed50fce1f483d70146009c28a83bf215a42941b6863908320df448883f3215e1aac59e83d487e7009c3048655167a17b21f4c3e901460f5c28a851916ba145c5b88027077e42b423083d487d30f5c28c851501462d7428b84f516e10f5e29684ff07ae028c28b8519185e2d6a1ebcc2f0a5a0f5c2f984ff034a038405180270a2e144c96786050a0a0fcc5d383e90ccd0f5e296802707ae119c864842918fe19e21ebc0a30a2e4324617897a86ab3fd480840a396860d5434183d70866009c28b85190a2a2dc427c842d0146293c31b86670b0a0efc1ea46378c6e18e464b40a38a3214545be84330a2613ac5ca80a30c0a4a6c5d386668147146428a851716e21b740ce819b16f22df432183bf206e42b45848639062a199c5d58585014510b61eb85190a2a13e45be851716e210cc01386430dba06740cd8b410b0a15fc7bd8b7909ae0efc27d83d9149e02745d5830f062a2c240b69065085a19625d5d0ab1fb52d061aa86830866009c27c83d70a3214545be851716e2))) (q (q (ReplayFast.packedGroup 6 0x7c40f9910d05161b9c0d38293111e0d74194888885270a6406f82e702870bac42d84b111f9037e14c81d301c2145408d80df03e207cc14981430ce219bc3d28659221a0a2c37a85f5018e334441b88d28ce30cfc14943e585960b7c44e433f83ea07cc74282f31ce5050e0f781f310ae1d440a1830f04e222b20a1c0cb03a607c40f9910d05161bd42fa86ef035e06d466888db0e1e0cfc3d28d190f42135c3dd83e707ca0de41da848909a6247449486710286247a149c11b05320a4c0fa81f103e6443479b828b0dde4814476485781be07c40f98f3712110a4e0e980df03ea0a4c68c87a50cb2238c0b6890309ba136c43e91e11215196626b8658852707bc0f9830f052609c444f42998532046c06f890501b622543a8892d0bee146c0fa81f103e640bc886828b108e19ac37a86ef018e06bc668830d11b223ac41b82e711f120de1a181f503e207cc38681d11d0a39cc726882985ea1de617b82cb059a3e5a3a8c1f103e63cda06dc11b03e207cc79b80da8e5b19a416d40db8236037c81780db0e5a19ac42483ff12111cb62a88559044607bc0f885c92505036e08d902f04460a640f781f103e60044496866b01b63e82335c2990236037c396866b108d1cb614c811b01be102420089048da720d420488a88d8b20f441d8311106119be7848d190cd70ff441f448f83a21c34247455d90e60c4444f4513906a228c45688a110e622d438681d1186633aa149c1f503e60c1418381af0dde0a4a169c3132481037e06f861105250a6608d910d03e207cc14581a722ed0a5e0a88f788237226c0f781f304e2046c19b88cc82370c3c40c88750aba22f418f88bb02aa046c46384e9242a027414b8b9682370c7c45d811b0e3e157445e8f61242a22fc04e80bb106e032c1fd8442852f1d443cd87a482ff1d443cd8350823719ac08d817f22b621d20bfc11b041e22ec335855d117a232438681f503de071c0aa8311066e0b1c08c83570f421d540bf420f83ea07cc1938d0883d71a8c369411b919a157445e881910ea0c5c0e3866b03ea07bc84087a10eaa046c163811903d622ec0b688c509c629e20f5c55d117a0c5c0e3815502ff05ec04e92388237233440c88750cd6232418f88bb0572215c0fa81f1023622e434082e11186127c465411b8aba22f40e390810f321e3c83d88150d3605543cd87f10f421d543ce878b062e1c3441481e5052e0a6409e88c10236144c0bf86c50ef6022412581eb0ef219bc396820f05a5144e2ae88bd062e1c3426b84e909c605d446388c5185e22fc28d85f70a260d0441b866d130e232a460c55d117a071c84087a10eaa0c5c0aa896711823ffc26b84e3118a11cc20c849d118519ae2ae88bd10fe23343358317062621d448688ba8cd719ac43a8819866a09da335c87f119a190c2ae88bd0cd6231440c89128cd7157445e88c910fe2334321870d02da22ec34d866b0d86206640c87a319d519ae0b688bb0d36157445e81c70e1a0cfc27484eb118e2304617865f117e232c28d85f70cd622e433687e10f324202335c55d117a0cfc0fa81f10d02230c33587e10f3233aa489c4e3148124360fa81f3064a280243fc33724e521b604e9214816f02dc91c427783de07cc06182768abb0ba442b84b3119505b60b6855c864707d40f983231a11219e38790268477167411d8fee90c3171c6ec43538e0e462c1a9485f80261aa435692a680af165402b46b189c213ac2738b8487d30fa46c345619b223bd40ba8dea8abb07d40f986af0619155e0e381c51079153e27486c4894f1c348c9448f9866491a180c26b060110d627886b086db0cfc0ab8c1483331a94191850b03310da618a8ffc86cf030c493401386d20db4253801323aa121437281a50a66219a011c71b0a65004e25385610a9e15742ab885f091e218448d801321aa262c49084ab1219004e253836706da004c605846e8027123c43f855d0aae153c2b08861094e008c1b3801306da243409a811d1c1237d421a8df2891f129c4368989091d21b624e849b10d9217e2b0854f0aba155c24a8ace894f129c24a84a712622bfa253c4a709fe24c4547891a894f244c42f85610a9e15742ab84a713062c2448644a7922e129c4988920922725b44894b0b86f630d251dc70d0c35217e27f848f893a123c42f493190ce24c427f8b0b10bd24c64c184ff161628ea433c98310ce12bc259893090cf260c43384ad10d92c2e2548983094e21b2584c4a910c12bfe2b0854f0aba155c5674afba2964902567c4af10c12a3e24e8866922f245c259885e94f3071c0ab817c94831a6438386c2947712cc48b4a3183661bfa502d25d0fd528060b0830493ff1a0c2e549f58afa2efa108c595042127c633186d693bf072c03780e8939f22ac4d5c4af10a9262e1b3836d026211c24c4c36706da197c23749838cee47524b7c315221125b625084a910cd253e30283ee92874a8421749418966278a49dc29f05b5249e19a81969223130c28849079476241c51883171621241e1888f8c901f1c6c7e7480ba2d20c7c53c48098cee3baa3e1d26719da38dc2b58e3488eb107423a479183e6017c1b4803b255d1e263f485388ee7142c23b47578e26189239cc0bb1f5d1cde13c809304e11c9e1348be889a313444e7443b88761f0a126c2f3180a093238ec0d305211c5e06a92cc8dbf) (ReplayFast.packedGroup 6 0x22b444e85f90e1a0b8c45485150f4a1e6487b8163114e1a743f0866d08590b8e171826e8b9f0084287800489830b7c199c26f004202dc0a181ef0aa207c42ac84c111110bde3ed826f8042001419981ef03e609c40a1826f106e031c1a281f503e207cc41a88ad114203242fc81d10e1a40ac7368e4b189e1e6417a82f70e621de43f081370e5a22720a1c021028602e40a18021000a143c66290f6885b0bac458433f81aa1daa09fc1f503e204f409f888b0d0222420e7c0050e26008413b84fd114d050e2168143067e20da0a1c1cf07fe00140a18713004209dc7b088a2885b050c149c02104ee41dc454428b83ea07c43408919027e21920e7c1ef03e609c441a414380420014199814282a700640f781f10022073a0a1c42d004200142848293003207bc0f8801102a623e40a1888f039f01ec7ea41538042001428481f503e6342406381ef03e2073c12282eb05be01b40a992470f3a1e843c5874305161d443be88eb108e21942e782f323551df606384b1105e10243e547518042001406390c70f96212a145c85911ba12c446c41cf8042001428481cf05161d420e7c1f503e6001468480c7039e23ac41d888d01923eb20e7c0c703de07cc0e7820d04e222223a8c0c703de07c446c8839111603242048e5110cd10b601080050a1207d40f98d09018e23b42168897039e083414588da885b24b443482eb096224d2149c02103ea001406381ef0b5610b432d82c702620bac170850902a61d4414988f9107a223c3be88d08ea324b494489148527031c0f781f30bf2129c13886d2804300849398872804349cc149883500420b8e8358004852700847e6927305c61d4414981570a2e031c0e280c9068a1e140fa81f110ae227434088a5027e214a42bc13d10a50b8e0109273000a0b8c45347858e621e641a8455d91de126c47343538a0a1b5a171c71521050a4e14982e306221d42171c1f503e60014684829311c249cc2ae42939f9a008213fcfab050909f6470815510f50086939802103ea07cc0028d09018e07c444f8873115205540e4885704de392c17b827f04fa1e1444e835311423f1c171829311111e16063827d04fe14541a2820d0ef22224387878490af07d40f980051a12157445082e910a612c445743538a2a031c1a281f503e21c3c3d287a10f3206841a987e08f0b0b9c4504021800a007c00887851f8e49cc0628873000a00840f980111cda35ec0bc81731cea36fc28581348f0b07d40f980051a1249cc3c288a0906f07d40f980051a1249cc44f47db9f8e00123c2c55d1cd91dde43d84e911f11dd63bb84e90ee91dde44084db11051dd627189248d8b1e647d487a1068a03240e8862f0ce30b3c0d044938e0e4904675883085f70be424982fa8cd7031c1a282df05d6227442988af0cda434c13f87e0800b49cc00285630aa2157c2ac885505d612cc45745d785d623f214cc2df11a109be0fa8e80839f07d40f881f31c860bcc7244153963223e40e7885a800b49cc1378153000a0a6445088b510e6227c18981f1111207bc2a8855920ee13062e4928084df001414c826f114222d4444889f11521c1c189851503aa1e943d08799018e0d140fa81f103e6392c7368e81041a09fc13e82f5113a0d040d083538cd24802137c153053209bc13b887a84df054c1378277110d09be0a980052472030c04e80c710f2220c05d883101921014221415382a60a640028171197249cc450889f038e33ac0aa87a10f321e3c83d888903e2392c063834503ea07c4106827d113a1a04452885302c3146485d4153a4e622d2048d0890f7a1e8c1a84005853207d40f9816d060e0c1434b86e302a6068c0b0809111fe24ac44381c7000a09bc26084d709ba14cc499426f8f9a1e8c7ca9247126643fc49b40058122226433588df05e2031c10681f503de07c40f980051c9502460fa81f3060a05840d18153060e1b8c33582f10532031c0f781f104de0d4c338820d0eea21ec41b86c5000b38447218e491fae175c0488ccd0eee3d646de87850ec20b040028e548d8b031c0b68881041a1b141e887da8d8b05b4178856303ea00840f781f103e6399470b8e471cae1afc35d85770baa398c73386c51602398241bc1f503e60c140b08775246e21ca3edc5331106136c3ed87c72089001600287f6905300cc896477584de0a6418b8751a4e62282362c6330eea3082338c8d1062e21da1a9c88f062e21c2137c299018e09bc1a9820d24e62222137c1f503e60c140b0866b02da07bc468889d11ae21dc137856e86a707c40f7829905e205b40fa81f3060e1a5c18281611c8a385413888a1114e21cc27181c70ade0d4c83980310af63f047ee466b83ea07c40f98307060a1bb48d64299a4e60a6232cc07311110a667e682990b27158c2a8855f0ab226aa249c2490b250a6693988a8852700640f781f10022387c725807b044a347a145c56303ea15442af81f10ab21a041708492823707bc0f88fd481bf16ac30d87f910a61d0c4ef40db88f6210a063c11b0532031c817866b10ae0ffc3a88848818f0a6406d811b01be07d40f881f3205e443479b828b10661bd42fa86ef1092031c0d78cd1061a0b9c3858835107a075441d88390a2a0a4c32c8337109a3e6419a88308cb30d0c0fa81f103e63b5473c88291cb10a4e18782770d89037e06f80db0236)) (q (ReplayFast.packedGroup 6 0x83e0b88cc70009078604881c9041e22840f088a8841f001418792331145072600283370391058e06380c9000a0c3c0b141c9800a0ca40e280c70192024406d81710bf2072447088ff11e609f4381820f0eba223a107c7030d36071442d851b018e03242fc82df11a20b8c2eb41c9800a024418780c70192058e436905c81b70244002830f01b6058c0e4831b041e23fc919890a8393024406d8163000a0c3c45188b5063a05b691988a082c7001442683271069036e3598091039205c430a80050632144a048c0050122110c06d816308fa125c0b6831f11d505b6002866d02da0ca4002831f11c105b6002830f018e1c3c68c87a5103e135c27484dd09ce1e8404e87bb02da238c47888e911ca422438986a309ee0ed41ee8461099905b60b6820f125519b6002830f10f21e340b6831b110e21ec3ba8d18892f058c06d8091092e22a44398499000a0c3c26e8d191141125e0b184968933227c0b688a6892f001418c889e88fb058c41d883503930c7c002416381b60244002830f018e0d140b18497106220fc42381c902aa084428d80cd107a1e9468c87a109ae13a426e84e70f76068442688451082422461a847d0d460ed48268842892f058c0028329092e058c06d866d0932079443d882d0faa23fa336c87f02c512660638005061e1c3c436881e892f058c0488005092e0cdc49944978122058c48280db11060cac47c8155018e17fc28d8005061e124c24b87070f321b141a0432b86520012108c34f0ebd058e06d8091106a058c45481e510e6209c3ea4163812222a40b188a3000a0c3c063891b1141058e3ad800481b7001419584430122001418780c7042220fc423883d0a3617fc38787a51a321e843cc84d70f76422461a83b5064a213427284db108221140b1816d099e20ec20c80db06810c96002833b106908460028211064a1264499833b11511266002849912160cec4514499818e0014187891a864b001447f833b114108460fa81f1064a125c10888d10d02125447a4211800a0c3c06381f503e21e9468c87a10f32136c3a187bb1f521f2c10888d30d02217424c8900842301b406381ef03e2422461a8283201e45143db87331f42084224bc005061e031c0fa81f111f2241446c87070d02490448c87a10f762c2a192c005061e031c24b88f9120a1c1c28d85ff24821e843cc87431f521f2c949806d112a19b44758325115119b60f781f1068219b449785c30489125e0638005061e125c3d287a10e861eec3e58913095e217224bc005066a2282172c1f503e21a0417288f5092e23f2428c005066a20d2221c091088622140028851065623ea428c92d1212214449b8005061e031c3d28d190f42135c27284db0f762454494908902c60ed4267841924e12146002833b1159110e0638849012224b44848005061e110c49b885111f6246e3d287a10e861eec3e58913873a30d2428c005066222b2221c005061e13a468c88fb065222b2048c913000a110c19b8005061e031c00f8011018a20d443988a3038a078428288a107b60ed4048413f827e2142221c1ef03e2110c48d807f1f4220ca221c4431237088c0f781f31ce6389c65d8ec08887232400281ef03e201fc48d831f1f42031c064888d1132223c4368442923701fc0f781f11f422222464c00506520ba4173807f1192046c4444917848a2222489c005066a41dc456490d90920fec484490380ce3172477c09b0bc2098a30ec6e30dde217c30e45a5841616942ce8a0291cf037401248dd8172400246dc1571fee1f1c67548cd964e1b6495248cb8812074c7f948c98ab215442e548c78ab216742cd806b004923162778533034a430a405c59f24bd004e009880a9187004c85b429580260a52353c0130d4d230600992c082cf004c0b348bf8026401245ec013212922ee00990608d3f004c34f4675802619d245cc013254d22c60098cdc9137004c8b84891802630c2094c0130251222e009898e84a3004c128487580264362097c013025d21a60098f9290cf004c7ef48598026427242bc01319f121560098f4a90a7004c7a6483780263d0a012c0130049159e00985668fef1ae429c47db895a22a23c6c005041e0cec43c4785806a1df6316911e8ebf0014194883c8eb70cb445a4161800a0c3c063834503ea07c419b83350652237c4788887109a32b447f868102aa03241a8892302c21e823a8c0050e520cdc43747298ac615442af855910a919ce07f862d0ebd050e0a183d88c4b1bbc31245cf836228c20a9c22302a50b4e38382d28adf0c5c48945198bf228ea27ec3170add13de35184f689f7074493e44c18196412a149c093052509de3398276885b1c6c8d843f3986e30021a1c0310fed0cce28e83f28603024c18042f7804e3182171c34321e504e60f681388597070c4b34293a43647aa13bc55523b1073e28c878c82870f7c27d83ca816f0aec002402186562282002c0b7106e050c0108005018e0d140fa81f10a1e09dc0e782932126145c0ad82e3106a03240e982f7013a0ccc45185ff07fe1ca43ad873f026e3ea43c782db0c5e3e44165889c866702dc837800485ef0014010850f0dae1544008819720420f7a171c005016e1c4c01084fd0a1e007c2af903d017209be1e583da816f20dc0a18021018e0d142b185510abe156413782f7066602dc26085cf1142) (ReplayFast.packedGroup 6 0x1c0404e805511fa12b447c405580fe031c0648005061e0d5c40f87a10e8603940488055063e10144754091880a220a02ac755000a0c3c063834502aa3dc40bd81a1029e2192004c13f01ce00a41f08005061e0cd418f800911f6221447681d10e0e0d5c0aa869b0f421e6c3aa87f100aa24a41df8c2f125a13a45cb8b9b0d860274228891509ea0f6a02ac70706ae1e6c3f887a10f2e1a6c27184fd208e41d43bd8f771ea2046a004c00501ce00a409f831f066a0f8418780c7001221e4470902d25561e843cc88eb0f2e3ea46178fcb11d21cbc82340098e06031c2fc800501ce00a4047813f063e0cd406483e1061e0d140fa81f10d36024400481d120561e843cc87a31f5218bc02a88810a2e056c0d087e1019a04dc33482db10ed015606385f9000a0c3c0e8902b0f323ea431787a30f421a6c38180c902aa015417b80c7068a07d40f881a10fc2033409b866905b6235a02ac155000a0c3c815879b0fe21e643c787a10f2e1a6c38180c70bf20d1428b84e306da411c3f0877b00aa0d8c17d40098e06031c0648005061e0d140fa81ef03ca07c4416887b04fa23dc0e2851709c6037c3aa879703421a1c1b490471fee03f404f80a102361edc3c38769001207e402a81410536384a08dd165211a204a06fc69b0e06031c2fc83450efe1e4c3f1862f102a0b3414c40918e06031c2fc800500520cd41878c2f00fe02443bf87930f423f2c317902b01be23e2048c00500520cd4617807f018e17e4064830f0fb2046c815809104fd046e47c87771f8902460028029066a30bc03f869b0e06031c2fc80c9061e0d1481587a30236220c0aa8091004e0684066828b11b102460148c2f0121046e3cf87f50e0617e4204811a827f0cac073c08f05ce039c09f85630aa2157c2ac8593115504fe30a802907c200141879077185e228443988a703a21c1c1ab84fd09c61a643d0879b20ea1e5c3f8904701b71dec06d40e7811e031c17b8029000a0c3c2b185510abe156445688a10bf21c0c0e8902b0f3e1fd407386d31156046e08d861a81cf031c002830f03a240ac3cc8fa91f961c0c61788a70d3219aa06fc515018e03241a28005066a0ca418f887b11c209f417288150ef22342047c8891066001418f888d066a21c419b88990652223c675879902aa155c06380c9068a023c013813f0e61023e002833510e20cdc44c8329111e33ac3d087d90052339c44a8c2f011e224a06dd08d1ea23dda066c6710dc10246496884702c623e203fc1d3038a220a03ec07f018d014627188da805301f4028890d005101f60028091066e228c03e83fb005102460028091066a228c83b802900fa0ffc454409180fa00a404883fb10f9024603e802901220fec485409180fa00a446483fb00fa071406380c90052009c002830f068a23cc24988a30f420c7c4718155034204dc04884050c6a2412048c2d30f321c1c06381f503e21bd42fa82db06821b14469408f90da13f203ec07d069e023a03ec851106a01f441f8005063e20c4426883d0e0e031c2ff80cd107501f6014883f0a560fdc42340518052101c1fc883e8053001418780c7012201f4073805101b600a2028c1d301921c2c2fc87bd0f721d143f980e90766186a014c0910052039c0b6807d203e306402880c70192037c465839f1791037e25c84bb03a6031c06483790e16145406385f9068a07d40f8839b0c363d743fc87f30cd211ec78a8fa9026e0a1416782db09122352028c0e7012200a40b6901f00fa031c38585f900a21dfc3fc8fcb2222186c2b580de82db05b40024051818e0014028816d921623cc19888a280a3074c064874300a203a2073c029000a2134073832d1079054e20c848481cf00a4426883f00fa031c04885f9000a0c3c33787a503aa1fec3d087990f3e1eec7d487f521120a0c28c856b064a20c426e80dfa28a3d547a94029812201f43858515018e17e4002830f068a00a441f808f0cde1e940ea87fb09ca136c35a87a10f32210442287e10f7619a461a837908f64374421408f8ebe20d2014c07d03a6024438580c701be00a406485f90c321fe43a180e90f76405c274815300a30e7460c40298052031c2748c1f013a0324465806d0bf240542d581d30e16339c3e981ef03e2485448b4029818e17e4064870b02a605b481c80c7019217e40e9816d0efe0a147e585e50bce1c2c28a81ef03e216ac04787bd0e8a03a4073806d0452014401482451049023e1cd8c1880531e4c002830f018e0d140f2802904521b6c896869b0e6a1f8c04782fa82db17940e987d90e861eec29480e901ce00a480f808b0d19054e002887d11e60cbc451411b83a603243d08743076603a206fc0c7012201f4002830f01b71e9403fc7a10f3e1d0c3fa87cb0766146203ec07d018e036c064809100fe001418780df10f6417404e921510e5037e002833500fa036c0488005061e05b4451407d80fe037c002832f01220064008807d0c2a15442ac811b0b92054c444411b83de15440f88559048a0bb42e240df800a0ca443940db80fe2144418407f818e02442fc80db00fe20fc41d883501be21343818211019b055406380cd0a36001418781f503e2155c41e83570f421e6478a8fa9068204dc1428669059e0b6c41c40df90fe20d203fc1e10122036c0e480c7019217e445a8703041e222403f80df0235))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0c980fb185631dc6428c87191e07a431683610b2a15cc35c922a81f71474073c4af147103362ca8f7c81931bc40d98309012210cc28e83b513ba032406685730d7219443ff87e917fa30fc62285271471037e37b81b905520b6c05f82ee819b1bc40d983090a3a147c6478c8117b2311a064c6f103660c2426b851d0a3e320c64887ef146a2ce205fc6e903560adc1ae40a18d22173204fc00b2565024604f80910a3a148432d8490813f1ba437884d70d9e024604880a1013e27aa050c51d0a3e1ac405084d909be2972050c51f0a3a1ac452b84e514a1027e048851d0a3e027c5238a48813f147428f84e909c62d82048c09f0576024204fc091056e0a9c05084d7036606ac04f8191017e1ba437b86830d2a03245eb8bf90af61124062864d10061eb48d4912917c9032637486f70d2a1a0c0b8844b019203346138035024a1d2c3d580df1852329a06fc6e90dee1a5426b81b30356027c0c880bf22510336064844b02e203140668125103a00dc01a8ba1222a3022066c74d100619345ee857b18450326290851f01f610ac3e440c58c5218ac3168f6518f9028628e85210921027e15c809189ae06ac0d9851f032a030c048809f01422b3426d8ac48143139426c8adc813f06cc26b81ab032a030c04f851d0a42147c5688ad9081a2b1a04fc09f09ae06ac0d981932302332204fc09109ae06ac0d98193230243dc28e809f0142322c06680c501922daa066c51d0a3e2e14064c6bd0582337a062c51d0a46137c05bcb5307f6264a050c1b309ae43dc048809f0a3a148428f852301422d1c5dd8b3e814302440d984d721ee027c28e80a107f625f2050c09f0142147428f852309be25c2050c51d0a42147c5be8b85081a2daa04fc523013e136426d8b3b07fe260204fc51f0a46027c1ff8be0813f25ec272898c8123135c37886e90da9023e37886e9244101fe60784b7182d01f64e4899b0626267203dc65d0ca6159a02acb27193900a62cb858120fa0e1c5708536804f09ac0c48084804318b42b986bb0baa193c3fe8f5901f2093200fc23f1fa500462bc84530d721cac40840098012031c02a801f000a07d40f781f100220084194831f066a23c441588e110f233ac3cc8fa9004e233c10680b705723924708862f1caa36f42bd85fd0bf619ca013c1f503e21a04170855c8043004406380550192007c01483e1000a0c3c0fa81f3104e22d444f849906420c6428b887301ce228427e84e302ae1c1c249836d013e028457d87a10f361e5c3f890471fee15bc39784450c5639ac09c8fbe8023002402a822300fa196406380090022088c00c81f10042083403d4021804201f40b88005003e0bc419e82dd1139008603e8027004221ca013c00900aa01f4013806f0e51009e0048223003207c4008802700f701ec68a40278012088c00c81ef0022037c004805503a201f41118005061e07d400c81f300220d443d0807b1a36347417a802680fb002406380550192007c002830f06520cd4073807d110e21ec24987a10e8601fc43680e480ff01bc427407d80aa0014194833501ce002406380c9005201f40489215013a01fc34387530e820394037885a80ff1ddc2718c2f11ed01f690a815500aa0014194833501ce031c00f8029061e027403f807d126e18147b086350e0224cc6088527103d01fe04e8009018e01540648005061e124c3d0874300e6039202ac01f000a0c3c42688350ebe0c7c19a8493107620c43d081c70eaa485404e807f0d0d007e43f801f000a0ce4439401f800a0cdc19683230aae007c0aa889e803f001419b88350d66001419b8323011e1d0c00f8171002203140048223018e00640f781f10192227c06680550e5201bc06fc07b1a21015600283370d6601543cc8fa9018e03240f88027050209248208e52804f031c0648743068a07d40f8820d044a1ca444e80e90d02009c85d88a4819b35d482a8d78811f1e8441a8055800a0c3c02a8d610ea100260028009011e213419b8834811f033400280df067221cc0478009019a001406f832d06720154073830f01fa1e841a840fd8646227c0aa8005065a0ce407380c7019200a418783450e8603f445685f90e1a40b43cc879f1f521e3c3fa82850236009c36981a1185e0f947c888a68237031c2fc80c903de07c430d91bb01d103f6302852b0eae170c3ed88ae81cf07440e2887a81bf033400488b4819b002406380c9011e00a4002830f068a0cd418f8337012223c444381d102aa01f449b860505ee442c49c870924821e840d080cd027a21ba066c005063e05843a8407d82aa074406380c9000a0c3c1a281f503e217e4386902d0f421e647d4878f0c5e3f2c03e892b0a2e3e4434e81a10ef21f8409b872d11bd01f66178933081201f2048c00506520cdc47f4055800a1d6c4504021800a0cd401080048013023c002830f018e0024411805510921c0c41a875f066a0c7c41884931076071c3ce87a10f321e6c34d81550f161d543c787f109f20be412382490122179c03f8fdb16d205f4017916d05d60b7c39a884b105e20e433c90f080ff00a4274807e81231a6c0148005061e153c4b7807f908e138c617884480ab20d40148605000a0c3c3af8335063e124c418883b0c6a48543d08155108e02743aa8f708013023c01480e7027e002430282f722163d8431a8819242a) (q (ReplayFast.packedGroup 6 0x189c309829080bb0f24041405780ae417c86f805b03f601720e0c7d719cd017682f805d093a12544f0837b1d55017686f811300ba01642d5806d038227dc5448a4f16fa2cfc0e182e916461c1c675879f0fea43e45bc862715ea08341708af8838312bc4d089fd09d2346417489d080af437c88a80190252020a027d0df00b2027404180f5038207745f9905f081601740279115086616ac03685cd0c262c5c10f865f08e60f341a8879d0eda08bc0fb828f0536015c759428f872a3aa20f3c10102e6022e0179149014d015e0458365072a11e402b8e051e5e079c01881010c561a3a02bce3d051e015c71c42f5947212bc24a807d13f906662e681b105d205b458b819902de1a8c4838403145d066658b819905ea0bee18b82f985f2279c2578b5285f30fe41fb8b8e85eb291417a82f787f2290a17aca07093a2de2140c0310ef909fe587827f05020fdc54f8aaf041a2a8a13fcb0f04fe2a84559820d15490bb62ee83ca815706c486f805b00b2417c88a81fb08e602ac26585ce85cb1afc29c42e38baa1a22106c20d0e0e0b4e9488358816f02dc202922c85a32b5c24a8ae2859f15cc35c8a050fed07a61818266828308cc0f48c6d18b631a4638814118c90b361a4885f027d0a7657184af13890a6e0458160828315cc2e98363096e18ac3ef85470f661f040a0405782020d8c2e983951c7e35dc70c808b005e18ac2b98056853300bc1b59096851f36ec1ca8db885170a9c154827882d305a4142c165004908862c0828300820882141c60523f507ee85f927f03f50a061fb89ad093a29ea13fc9b304fb1274544424992aa0fec2028a7c848f142c88a42298a5e14b40d2910484434b248ef421f843e100c1fc8957259229f210fca9512b20fdc9648a7e84233fd41ec420f88322bda100c25b02d241fc14741fb8b02172a0fcce311da208ac69641f18dea168c19f838683cb47c433341e18aee07ea029c05312050726029880a837f014c4a1409780a6025a0b5c05302d506f6029929e8373014c95041b380a64a6a0d5c053044106860298c48832b014c64c419180a62d520c4c05310d1043e029810e8303014c42c417d80a63eea0bdc053030105b60298fbc829f014c7c7410580a6041209fc0530dfd04e602981be8253075c09440cd838e0c444878ffe8157014c95080aa8193014c4818386818b155431d82db2446414a03fc8ef2069014e03f83a100a5023e8508f6a80a701fc1c7813f019a014a03fc6fb0dd2188c03f83b918aa023c1e983c6811f315403f83b9079a053c66a8cd3198215cc2e9808f018a3322047c14f18aa3354315807f07720f4c5e7808f22fa32bc23c84390192014c88a846917d60404017813908290316047917d195e0d8403f83b91786468c22d8beb018a31ec88a81ed00a6087c7c1914082c744dc10041619fc600c489b415b8aaa15342e4414f8a3a14840898691132201fc1dc8137011f053c0478053075a2ee209cc1010c5610cc3e287bf0e9e1ff409c8122811f0b440478bb082ab18cc14e414f87660e741d78053027f0b44657413788ce4462048c23922c501fe04884d70a42148c03f820b071604dc2088053195e04fc1d78ba2827f251c09f84770afe1a4494c413f846e0dd48c34137826e01fc37480910cbe1bdc34a82e10476023a09ec59d0b9101fe066805300fe1a4409bc51d0a42044a066c3ad01930e6c1d98bd2817f00c488f408f873a0e545dc407f817e148429180cd00fe028c65f407f819a01fc06486e90de2135c36780bf012210cc2bd8137027a0b445f38cbd1ede1ae4658862b011e191c3fe87ff1eaa1efc3f4813f195612dc0a0c3bd000e0ad209fc9dd102e310a09ec5210a46028c64a4137819a02fc2908523026e1ae40518cbc826f01fc2bd8091086646a43d587e506de033405f84d7023611bc29085232346028c63c411b8af6466a066c0cd072a334a066c6e90de2135c36781370d72147429080cd01bf2df425789fc819b1474291849506f62d4a047c4ad0a3a148424d8b7c80ff032437486f109ae1b3c05f808f0a42147c6138bfb18462f5c35c80cd05a230341c78c091ede305c03f847916ed03366138c230d72037c2b980cd23423032066c13d03d20332064c08f0236309c5fd8c230ae607a435c813d019204fc60791a1181a03361b080cc827f309c06481e91846050409f40c98c5618b40648c1682831484291858b0b2a0e0c606413f86c604f461385730fba459a09ec5d30baa303c4ee8bfe8237046c2bb857b19dd046e05f811b05a232fc09bc39519a9046e08c809109ae046c2058472823702fc04884330236088c63786b9026e19443418bbd0b9904de01a914d1009046e0488035086607f43b287630fca1fa409b86b9023603fc3169123027346243264137812210cc32785430c5a17c408dc5210a3e32048bf8cda81fb07ec3b287630fca1fa407dc64f0a863d5a06fc6290c561e5460b40c9a346300a05fcc7500a6135c37886e9203a1b3c28e852318c631bc30b86b9081d023e047823f047a40740de851d0356148c07b897318c5023e15f86e909ae023c15e80bf012206e437b84730d2a468c927408f817e024426b851d035606cc28f82bd057e0adc154808f0326037c34189a305a2135c37881b3061206ac0c9851d019203ec0738c9081f71bc40d9830909ae) (ReplayFast.packedGroup 6 0x469c02e80ab09f20b6c2ce84bb20a63f842d5846f0a3e469c02e80ab09f212ec16d8499100e09e418786230e024afc105806d199e1c5c85183b5161e203450484190459147e25d80bb051612ea28ec031173906e60dc84868a370cdc0c34111822204e2129c4bb04a6404a28cc113246a1be40de45178a2e29bc18b831114e5145e50b8a0f14210a8615083048a2b0a8c1834513a3ba215a285c853090d0ef642b83bc80bb017427cc6210486139a27bc69f1ff108966938e4f044a38aa09dc4bb0176485202ec4bb00ba04ec177405d8976017490944e7a42612ea02ed0db0c4208ec80183eb0dde180425d80bb00ba3314145921089b33e7482f905a85a30b4409f44c389862aca269c60713950e3e24b838e899f387c8a78e8c8993453c71344bb8976440424a84a10cbe4ad42dc85bf0e320a6c7b08277139d125624a84c9137d128683484a1095226fa266c315154d132e513831715d10236188808c899312548ff44c3a3822b8a24ac495095e26f225dd10121cd0dae376836a88f312ec1d784788977350c1ce8eec897300f471d81348437082c10d82330b49015602a86808343059c267412f8172075c7d38b2d209203c40d0812e837b06f485f85668933181c930438f9d560e3c74e449787420e5474d449389b2295a104c5490aa648241044491867a0a7c186447d90aa0bba191d187064511ee2a485550ccd11e61ca8d3e88230cf415383588647436c42a832286af00648068220845b492c11687710ede1e5c3cf8357082212bc4ec899d208e274a237c113242e4a94340446d802a3e72235c07d1351110e74a8431872e3a3a215c3ad1c5900de01b8db6883f0eb4751441193aa12cc594440f8aee49aa1ccc0ed073110368eb81b50ed50fb60da85ef05210f964d889b287c713c482c43dd87b20f7c27889da878f116441043bd8bc6159a1dcccfb0cfd0e660758105106d04be067812e87270a9c15c8116871711ac27484db14a50dee2cd90be86db1be40db848886d7178c460412b82560092137c7b51035025e137809686cb02b442943598d5e44921a2c08501260c8412f434187861daa19cc33d054e0c32198c6e30c490bf637682fd05b509fe364827e865701c44ac4323854e0b6a17fc07b12a5031e303827b018e0d3438c8675027d0bd616c813e85a3191433e856685871a9c8fb428f8986276a13fc6cd027d09d648883d884df0bfc09c426384c609bc69f838d1a7909be1cc83a51dcd04968ce81248313021414641878cb61c44368417b835e069c0c940658126429c049817b030e01940c442639dda350c1c98ee8848f010484241fb8762352a0eec1dd01e9079e084802483871ae435f8e9880b301647d240578bee27e2027c057009d050605883db013609ca055c6e50dea188a054c0350aee3dd43b187e9015239fc8ba8e7c815315dc5fe86b91d79022e017874d0e7602a202ec2b7051d00662c082c30486437c02d8c7f00b200645e680c5017633140e180150282046488a805d079a11cc045827904ea276c2f084c90645022e12190df18fe16041618059003202ec0e18015011501762c082c30486437c02d8c7f00b200645e680c5222a02ec07081c3002a050421983db08b60174045c243056e0a3c19885c880bb417c13c82a900ba0cac04583951b01022e0b981e7011603fc743405d9d823b0c6c28e910bb63aea00cc2430032020a02bd1f907f62afa027c95f12c100662c082c30486437c02d805900ba03d40ee80c503522fcc88a80190252038400a905f03f6005c0a080ab048e116c089826320be437c02d81fb0282046406f8057072a3ab40278d8084c71a4c2c082c30486437c02d80c5003216e414d86230ace222c12190df00b6417c0fd82a705460bd41958056818b1a442e582ef0b3249d2055c581023211cc08986930156172414d8567083e09ba055c555032a10c426483da80bb090c86f905f00b607ec00b8141023244542c083d3079e03b402e85cd0b92184c348868b0d26155423980ab086205f437984d280bb44541e9824320be437c02d81fb00ba03b400c81290b020b0c02c81c3002a098c00b8141023216ac03681130b721c643488623053611cc37786fd10ae301c8e9817d083e03140b78307061e015c1748c0704fe0b42198c55321c50cbe2bd8f628283090c0a0432d97aa17a2192cbf71f0a1fda18ec42d12e50c6e4298484860719dc8eb422f8ba60fb20ccc29b0acd0506041905f21be016c0fd822f002e006400a911508661604094830307a60f3c07683c9063611b42318113063a1724309858b0282060415c819906550c76236831c84c7098c19292a2863b1c64196862286370c0c1e983c9079e0c74117905f1ba237646e9852707c62afa181d0df00b208bc82f805b03f62fcc08991150cbe1a0c219830308c60c6a196c4630556222a195c3951d1d0c96131920d0aa60fac2e4432385160adc908428f851e438c38c829a863b02ec86f805921a2445482f805b03f608bc219830308da118c089868306370e546c08ead1d6a18ac05f82bd1c450c0e1ca8dd085371804311428fa546438a117c0831baa445423483c921be0064094846d05721b5c82f90df00b607ec08982e900ae037e06f849d092a2694505831713a9037e117828f062e037a147c9d1095e2c8a117c6311341083644586228387))) (q (q (ReplayFast.packedGroup 6 0x2f4012421da14620348aa40dd87e20fbc06e821c8ab3389c75f822b1a49155e7158ec90456349a2a7c4b3093624fa281c5031919151e6ad83b11e4114ee202840312b1124e18281ad0925148e06c88e68a43447418c451b92ca3cb228cc6e70b51144e263848685b7215416d44f982e636aa267c6e5099d139658d8a49062e2daa26fca5d09be2942267c6ed0dea0b42263c6ed0dea1be416844b1862e3462253c9e512ea159a24ac0ff078d014e02981390192036401243b98e260ee4311449384aa0c140d788c688df14e47c281e087c70f7c1f183d8812f472404b446b91763e1a074cf6723ea03a222bce991d2e1ae4749445580ea01f2221c05d0012144a20fc4e31705102638f91b0880310b43c141b986f6159c46081b887ff15dc65a8f748617095c18543fd8b02446a1f2d1a501450f8e1df8510859f10fc16743a1947201f4258818a80fb01f423589d9062227320c5ca3303150e3638f900a86bb01742e64195832a159a1aac50d026211da13ec3e5095e09f2191c5810279041608291da8633194429d864a86270734923412b826604aa176c58120450a3e06991c8850b22441f7425b860e0c2412d828484eb1ac427284928317062c5818315165d08ee1ef83d9098e0bb20a1c23b06262c8418a8afc8113050c044423b86260c5c1888b06840308ec100899308022d4a100c3fd081225e20c5ca33147906160d684f8807f062c0c28138800f00fc00391cf00be317c62b8397071a31ac1008c5080b72b7c1fb8ac0807f001c041827501da00fc02d828b8e360a061e9853280b709d400391cf00be016c041927f0176125201fc007007e473a13ac007050209d414583d30e090a2e00380830176001c04180ed239e016c02f80eb0076436c94783cf141249141b986e50dda1bd400d851906ba025c2f142818106001c8e7805f04ea0f4c1e4831884eb020c00391cf00be017413a425f8c2e3b2a129c6171bb909067488ec31d0a39cc0108ec08477265c5c783ff16ad044637a871c821b0434088421184222b544e14211893612cc4de4207839a129a0eecd891d910586887816108ad075e1478272837b19941e54191a452278c1fb8a068307060c20f8e9c83070e841d38ebe83030fc41f790cb034e06d490c4163a06206f20b0d10f187a115479840a79dea36840b98e00814b47b48b440818aa6152c1084055865209e201fc05f071d001e00380a5040e148401f902304020e3a01fc0a5056e0afc01f8007242a015417490b50a36097c94680831c761504899887500b649fc8198bf301be0202052c00704f20ae415d828b00aa1a0c0ee928d0402023c1d6854e811f37547138ec31d0a11443c2408188863a42003c055000e4a34020808100b6020c93f86df0929001e04180e11c76436c947805505c21a0c04782410d2208ec7a481dd000e00f4155808110ea058c02d84330a8e04d40eb81910306328c0c08bcb18e230ec6368c01189a00c435d80a4800f07747a49263099e029c7528d7f1c42373c003816083bb3d2415382b924c6094c8a78d751c5e38c470e917319b1023e12f808e82c7133c0538d7f1c423a0c1408ea6811f07743e1808301c20154341808f007a058c32f86df0941023e047808082c7498c2679253014e35fc7108dcf02c6001e0038f8083bb0ae415382bb056e01540bec68324c601b6036825280ab020c71d8055000a05f413c803f0a8221d402f8bf303ba0c6690b82ee84eb17341c8417d9c76020c02a800502fa010443a8bf321cd097e047854082fb020c6208cc521b614842e690e703be40a40be83df07c6154c1c3839084a31bd437786411121022e0b9808a81130f7c128827480ab01540208083251e38ec43a8bf303ba148c17740558106038486d85210b9a0c8c15c82a705760adc931808904be015408989e909fe11da12fc2ef0632145412f4323854e0aec15b808300360bbc191804106a90c8e71d90db099222fc37a832286ab14842e685890106034c8d38bf301a6044c504846f15c218445988355067d0a3e1ec828f07bd15461f183de86e313a44cf408f80be0e42044d253011e35fc737808902c50bde52282f714b1029e8a78d751c6200cc1b887af0f561cf43f280a7222e05cc70e82ab1b6d153e1ca8eb0811f453c6ba8e311c3636dc019808f22d9151e934844d08923a82189ca2d149a0c4c51b45378b8e21842288ecc8a53219c14844579e42115c78d429f853e0c24376893a82c735fc6e78e21005e058a293c80d23320152291d28d242d148602e80828a3f0aec13c451586520bba27cc1a5031d0e2e292838a80cb454c03242cd8e320b3227ac57717f9139e88688c2877b1c341de44cb8d521452110c2692181083e355820e8403088400c40d781ae08020a3c147101104ee09d8008899340bc00444bb8a9a10ba24ccb2b2469111622285ec877b16d487c43b9800a22c21abc4cb156d0c3e02e8009077908462ad821084a73a9c7418e210f0a373a128c3d9079613d41ef406d8742132202ec62109ce017438f8f610976006405d84bb00ba441c38f8f610c6a2fcc067923d09e2176202ec06d05c20172036c4bb0176188403684e6845b0ee42e5406da34e13e41ab851f00ba12ec90a8f8b01560b6c874859d0932414c95f82531fc201b42c1803f057e159c1288641084609d480d406d8a3e) (ReplayFast.packedGroup 6 0x91413e4455870218341f7859b0b4e09141c0860d07de166c2d38fd50c1a1dac0d383ef06fa2a344f484ff0a5d0e0630683ef07020cfc91791fc82f714340bd413d8b0604f2223c4470bae343c1d78e06888f383c1d68e068883088c003422f8c2e08ba1f3c19707cd0b0e33d82c287170b9c0f142a5814e04fa140c38b1efd070e22b81c30c7d0806003851708aa10720dbc2b9058231c414081b718a21104100818d18c90a0604e81b7054a0a045868ca9088e312c6268c3b004231b2223c2c118e10a060db8c5103ee06ec4fa420185820a0467282bd036e0804628844d0ca10a060db8c5104020af4223865084030af40ddc223000e0fca0dbc1b7040206ec0d480f684030a0429282c1079e31c437986fd03761bac93683d318da317c3b58c690d7208020dbc6eb035217cc1758a09036e12f2140c6eb03520a0225ec6f908c612f2292c6fd0dd6188a222c151088914063198df8806300c489b8bf6876f18ac1db44f783be1402169c0050cb613da03ac075039a1c342da82d28a1f170c08944cf899e120a21ac395075e348a206c3af18bd06e62cd83e5081a06e211ac5550aa6414421a8532827b08d409e444b846e001a11cc239064504862258177024100f6004803d0b8e16aa279c23d000d13163d88120871308f404b42d185a20e2225ec487022510f61018006867727bc49e89c7183e27b20d9c33b087a030c8ad82c50a1d065636586c70366065221ec0c3228503960e880e482bb06bc0ae88c6817b02f421e84f2891f00c489f8f68881734e469786bb1a750f9e1f4813e86f342cc90742078e3e14c209fc999027e191a092c62d01fe049209fc13f093a287a09fc4b3144e04fc36f8948827f0de451284b3144e19dc38d8207024e14d429686a1034e06a450d84d7081604fc2478697098a2874510876b076a12f43e687a306250de62598a27040e1c6c3114207840e289c2598998840f1b9c103862714460de450e8605144a101c864894886f30fec1fc8652840f26641bc8a250bea0bac1748a0d143616d410343798a4a288c2fa805d0c0a181c4a48a1d1432032c4cc807103963d9c39f87b916160f9c50f837924fe069409345258a4a2664323c4af1445189e32384050c4d194e512862780ba25220f4c23d162601dc03c91a703d20f641bb854b0ca6189c5f98a088ca7183c50441e987b20dcc22d8273242a0f64662805d06ee0f5c0f48393004a0964289811281ef001c07b464581761912328cc5113ea2c320f2c57f03c919360c1864b8bae4962143c4ef0832231429986ed2369019614380648a1f143c0cb455d85721572320ce891a3a08ac70e46119b6e376c1158d0289b31ae418c8bd51ebd0a2616c828885eb42cc30882f485bf126c54540d18a1e1b5a04bc2eb01a2025c11c82b92426439c00280f3015a47440ef905709b2487409583fd16bd06ae201923e81a303cc06880bb21cd034604b80ad03be03dc0688fa305be0ae415e81ab000a1524095911b24a1025e1758641047e025c3258b1321cd192e11f8b1307ae2b2a322c0d52166191204bc2e705d603cc320809723a241ac02e8a0902261dcc1bd85810b89025e90990e70c82484c7d1905703be474484d80b9067a0a9c02e842109b2025c18686e320320f4c5af464788062892322c0932131190617586412426439a320c3c901e618661e9925086b3186476d407f80fe0d62180c6ef060240920bcc9a3096605e20e1c6bd03863b4a31fcecb0d763b3231dc4cd157118ce0b98d988a8b15cc2b58ed08a7b151429e85f08c63175491841aba13606aa317c6e70dde1b42313c0cf21c5177e2bb903f17ed173e35287150da10e260e4838881330e0c83e85a3013107a6366835a813302642e785df03d1059e0b38fd08c4b2b241fc8aba8997490c8b54289851204fa20ec41d1a5510a621484cb1e4215cc78f44cb8ad615b47914107820e132a30dc6eb213d186630c8d37074634c230cc3b1074a3b722ffc3b11ab117f62bc872a881f103c717856b1c59132e265856689b728a426d45fb84ae09c218aca2315c60c5455445299b4638140b98ef8883b346c68f8d2d0042347200ec01d083a142a21ec453087a3b1a1b0c35f06c23c1a28cc6e50a3113ce76284411d9903f635d80fc89931324294430b8d5a0c2a26fc2df000d079e0fa81e689bb002402e8896818b15fc062401383e6004a1b5c6f506d503f62b980fc84eb1d1c13a84de89b72b8c56c84e3144505e60bc8a5b14c2136c52a441f8dce43f20bcc41f09d213745c540a782f2029a0f5c71509e607aa263c6e5098d17e64b5894b12d20c444a845f79e060ec46a645ef875a0ebc6a445ed8ed60fc430683888bcb18fc08a85e48bcf3bdc3428efa81bb1b6459380dc8bcb148c448876a80a3102c02845618ac2116c114456189061214372918282f305e42b045e3a54a1b6410e45dd9a4a0e7475545db8dc63e7a2ecce950d0a3a622ebc243000d171e00791848b57148c1fa45a99c5627d475045a59d3a27d4713459fa40e2edc2854341804a148c1a0459585d6001a2c9c59f228d0a56291829507e10d6e1ad87248adf166c5af454780fa12cc0c5451b8a36151c1d183a51ad906068b4818082f305dc0bc8d72835706ac122441f883e2e422afca9d152e13a450a455d85562dea05ece9f1d4e10fc75040af815e)) (q (ReplayFast.packedGroup 6 0x17342e4927700d605b40b4816680470adc11a913320660afc86b823f057a067404584090646173493b853500460f5c0d3829103860fa450b8951147e297c27d8a2a81170adc279847901be18540ce82b7046a44cc81982bf21ae10cc2798003057a0e141af808b0d7e1af4769408b8742022c793839d1ad1022e35d808a874336b435d8dae870b05dc6788173073a366a1afca5d095e26a2172c2e90c06201a045c08b0fda0b94766424f8d7614e45ea831881bf0adc11a913320660afc86b801f0b0608fc2e685c905d21a2c06f42058ae6136206fc4f3056e11e407382b709e611e41548305049e081406f419d856e08d48999033057e435c11f84f309fe116c23c835f0b9a0ba40ce80de86bf0adc27984790b060aa415f81ef1116201c1af825501cf039c03e435f857e160c15481ef1116201c15b84f308f2188c3718fb907410b0e1e282c30acd095642f8308846b13cc5af4209846a03da102c1ef060a08241028255239508d60a88d1e82d713240b581a7046908b611682ee85e736540b98ee8838f071c55640fb8d7615cc07d422f889e31420b2c57901fe18b461240f79d323a0424a8e8c81a305942494085876e01cc2fc402182e63132001c2bd09e6000c68680211c1a0ec47024021857a000c2eb8d0d075e3812001c2bf057a111c1f286bb00420214001844d0ae6193c8048cd880070af40018d6e810b021406882bd1b9d034611e843d1fa5021604282bd1a05021615e83af1ba9008600182bf057a111c1f286bb0ae60aa42a1862d1ae217c43f687eb0f5a1f94010831919b21a0c6f086851bd208fc2eb900d1a0a0e746f14021857e0af422382a90c5a10cc01091331bc1008615f82bd089a111a001c0f707a6000c15f82bd088e0f941548021047e160c1c28dcb0d7615cc0f6862d049a370c6e083630ba63d047be87eb0b161f944ff8648804303dc0018045057e0af422383e5056e008431780d10a0a08bc12682f31c0637dc6e48269010a0cfc0098e6885e70afc15e844707ca000c117824d0c5a07b415b802101a218bc3ab80450d7615cc1798c511bde37046f883630ba609a40428f250c2e3df41c487eb14ca1f942d8864885e70afc15e844707ca000c11782f3074637ea179c35f0c5a07b435d85730ba63d047be82e38fd61f942d78648845f0af415483f71bd1008600182bf057a111c1f286bb0ae60aa4010820304d208bc171824d1b950b8e6e083ab000e3402126c6bb0ae617545fe87e71eb203e4126422f9bd237fc6e4816185e60b8a010c003057e0af422383e50d760adc15481610042380c6fb83a509e6342a010c2bf057a111c1f286bb0552008431683f6804315cc2f887eb0fca22dc4598f7d0c9216c42d6802114d105862e885d30baa37fc6fd8dc30c2e024c3938c1315ce01748058f3f256d03de00182bd01ee174c6e940f7857e0af422382a901ee18b46e540f7857e0af4223857307ca1aec2f887eb0fca03dc1c282b70dae09a445b88b30c9e3df4324822f0b5e05821c2c23f1f6508be00f862115ce16b46ed40f7857e000c15e844707ca0aa407b8433226608ba126c62d049908be35d8573045e0e1417182f31bc2114c6f343859bde114c6fe422f9b8e114c6e040f7857e0af422383e5055208ba010c23f0c422b9a008c0d503be03da001c095057e0af422382a907a20f3c0018de71bc2114c1fb838480070afc1e883cf057a47a415b82bf07a21b5c1e78003012a0af422383e50d762b34010801104d237041d18dc48007025415f82bd088e0f9435d8573055210cc1e883cf070a0fdc31680210c9e1ff43ff87e90a7214f42f886170a7e371470080031be10fde6f083a31bc90e1615e82a91b96004615f82bd088e0f9435d85730c5a008432787fd0ffe1fa429e85f10a7e0fdc7058dc91bee000e008826900060e121fbc23f1f6636fa117c22f1b950cb62b9832d0c9d0f9627982bd056e341c192c3af1bd508be0108dbe845703744b9411b8e323e2462c4115822a0e9c6e741158b0e36dc08a82230456001c6814115845e37642c284471bba161c6db81151ba60f3c6ea8d6f0c2e0c9208ac22f1bb20dcc6ee8585088e1ae42c38db70a9a15a42e98dd50c2e17a43f387ed0fd63d543e787e5022a375c21f84b7232a0fdc2764115888e0f9408a8dcb0a6e046a1f2cdd9085e12d429b9264845f37742c38db7079a0f4c6e98dd5045e35ba1dbc2030a2d0e66080915f18350db63b287e50ece00d4315843b076d00760db8398801f003c00e42c38ac60b0a145c1df05150a8638f8f6082cb0594150436186c60d82044c55101110a56961859e807700ec14a416386da058a1c0c1f50bc90b0e2aa82c286cb166c1f2425b800a096a0f4c05d0491075e448833e80b7465c02d41918bae060a009c5950026439a0a0c365234d004e2ca8007046e08f40eb807900ee02ec8d38cc503220e041bb85490a9609cc7f884890dda1bd438e90e3002607a40a043818322001c0eb823d0176115c1c0841908b6276c1ed4381800e01dc05d91a70701115e05d827283af001c03b80bb234e06440eb8381890e12142d1838683af001c05d823d03ad064602e81910702127c2ca8b8c88ab0b9c0034381a322100c8c741278702049c30683ef0b360df61d783ad1a51049e30683ef06fa0e043b581a708aa049c2cd85a71a26) (ReplayFast.packedGroup 6 0xd8c2e9861701bd00ae02584f300060adc154802b00d644cc0428d391a961af46b483d308b633f46b39159200e3d3a042c3b3009501ae025804509e601aa015c04b008a13cc015806b8bfe3c5a015c04b005e44cc21984f300060aa4695856d005604941d88ee28097007c767801f09e634a40018451000600ac2b9802f003e0adc15483af1dee3b8435d8124808b00bc00f84f300060aa40258f6b0f5e1d3c3e880451a6e0e9477040458552000c025802f1ed61ebc3a787d109e60114035800300963dac3d487e90f561f9422c80fa80d7007c1b7808a80970afc00f836f09e6146a017c01f09e60afc017851b010a0aa415b800309e6007c017804b08b23dac3d587a90fca1fa40358ed901f63b92035cf6b0f561f943d7874f0f4e03e407f806b078e05446a44085857e0aa415b800309e600bc02580850746350c6b28d331ac61aec22c8f6b0c5a17f2042c02f0756012a035c45902c900be00f84f300060adc15f82bd226610cc017806b19e6008c1e6845b0132021477b409982e6369c6d883991b65021600182b705523b646c98ef101fe038c0a8829880d7007c00182b705520afc1e783d31d9205dc7818ed91e02419c0538ef0805f44cc00182b7057a01ac042802f1df214a40bb8f2a805f10cc00f84f300060adc15482bf0ad600bc1e980991dde3bd476a8efb20ce029e2e980f6813305dc75e402f87b6116c01781731b4a33dc1cc8d9e805f3bcc6c88d431df6179c0178444810b0f3c1e680a680d70adc27982bd00d60f3c1e683b119e101ae15f808500d60264794406b810a13cc15b806b07623502035c6170ad60214899843300060aa415f817702e6039c063806b1b39039e6c683d31dbd031e35d862d0c9e1e243ff4085856e44cc21984f300060aa404280990c2e174c06383d30762041c0bb86bb01ce34d2083cd471a5e03de35c80e78c5a0cb2063c0850132174c30b856d226610cc00f84f300060adc15483db08b6031c2f740df83da18ac080856d0ffa1ffc07c87bf0fba1fa478c8fd9082a0ad42c8858d0bd21a7435b81ce81a33b5c8b08d44818f05cc35d85e90fd61f9460d864f0c5a363a04cc56d226613cc00182b701320f6c22d80d102e633f40638da881a315b46a58efd018f00ac342844481330adc279800307a602640bb81fa81330ec46b4408580060adc15f80851e0a05dc0b98f3307a636d2042c2a9057e3a2c8998433003e13cc00182b70ad6185c035808502e617ba042c0ff19fe00ac0a881230e921fa47bb406b857e0adc00f84f300060f4c1d885f702ee35aa025c01f09e60afc28d801f09e60aa41ac8003010a01ac0bb801f057a07b43168099018e034478e8f1f0a02397c1e88231119a012a068c08500d602640018177003e13cc0688f1b1b2e39741e88231119a30e2068c06b0d7618b415f801f0852034429f82e31ead0346042806b0d76000c0bb81ed0c5a026406382b701a20ec417940d1800601ac0bb82bf003e10a406883d107623c4a068c0df01a20d8c1b08e5b0462233206fc5d307623c3a068c1ed1ef9031e15f801f085213cc6aa8d531ab2355c67a8d1707a2185c35d8231119a35446a783610ba6163c06340998c5a07b40018177057e007c21484f3013235546a98d591aae33d41e886170d7616446a883630ba6031e3ee87e70bd1026600f80991e2e0ec478f4099800605dc62882bf003e10a40b884f3056e1aec04c8f1b1b2e0f4478881611cf609a40498221012e1ce42a5826505e21e0204cc6bb0c5a07b40bb859107620bcc78983d11e1e0d8c915408b89e60adc4fd4085803e13cc00182b702e627ea025c39f1e1901161d58d388047008c0bb81751b25008e27c8efe803f022c15b8045047e160c011859b0b960b4c345871905d20aa415f82bd03de007c02583550812039c1a4861d04aa0b34083814f018e21ac22180988097160c2cd85cb05a607bc0258f9d010a002c1ec8fb71f62030c08380df0285012e2c18bed0b95007e04582b7008a08fc2c180230b36172c169868b05d20aa415f82bd03de012c00f913301a210041b384730902039c1a4861d059a21ac014885681a344cc2c1859b0b961c640f7845b0419022e0359133047e160c011859b0b96011438c84f3056e0aa415f82bd03de06642ad859b0b961a2c38c808b01a211cc31e841b10d60e0a068c3cd08b6222c0dc408b99120ebc5d440858b363e740518015002e0c0c16181bc80d70adc15f84f300060aa410440458046166c2c1823f0b91008e11f806b208601ac11f858300463ebc05d80c31f6201142798003056e0aa415f82bd03de17342e49277027a034414680df083a05440458353010a10b4899408b813a022c36b90d709ae0cea06fc4332266498a045c15b040208241e783d3050a022a042c41d010a03da035c4f300d610cc8998b5e80d70aa415b84f3047e160c0118fb11f5e0b940618f8b07720c1c035814308f101ae011823f0b063ebc7d882a9056e0ee415f84f305ca02ec204806b0e323d845af83d3011709040e180b680d708fc2c180231f5e02c402282a903de11f41164023846a160c11f84f3056e0aa415f913321ae40cc01181a3035a022c843822d056e068c279808b210e06bc0d6804b0b0608fc0f782e108021a2c23c80e702d20b34269806a811706c40d781ad0096160c11f81ef0646)))) (q (q (ReplayFast.packedGroup 6 0x2ac1ba805308b6106c1ed80639fea0662029c05d0012475c28583c300a5003e11f85c10b76170c049800f141227a4150871f015617cc7c486230536475c0d191d30525003e21980930b8616ec2e0806300ba00241118409022602ac00785a5092e1e4492c40938b8616ec2e080630156024c50489e905421c7c2f981a5014a1222049c5c30b7617040318f8b00ba0024204811301860f4404940c380ba002423b847107aa18e42b383c1071e02967f8925880c701740048c1d079e0f4c2048f8b0226018c049c30f0ab6106c57080c90285018e7c58c1d0812044c055811900ba002400780470126214c24c802515c2018c2b3829b0e42439c061826b0bf6078c0b7811e812b15dc19786b90bd5014e24180c9090d005e2878095014a005c00a8f9d01b24b3200bc0950b82170c00b92bb1412117c1ea40178b86282405285bb012a032424386e51ec20e1c00b800b0b82017400484c706d6170c0b3813100ba0e2c02e800900a605bc12b90e6819306b40d281b5259a0322052c5c300ba0024091814b141204ac091814b00ba42f42e180a5012a17042dd800902a6475c0a1836b04b2439a0a9d2bb24b1048e24485c1090a042c02e80090dea1b942dd8153094e04c4091415380ba00242e184850b824aec1118a090866054c232845f08d605e42d440a5929e025602e8009014a010c04a8187014a025402e80090086214c0c5837f0156109c012418b814a0f3c82f9258814b062c2e1819d06f2439c0528272833b17042e185bb00ba00240ce8ff50bc2050c20d8a08833b170c0ccc27321cd065674f89f51c51063e30a82ce8317170c2e09298830f02ac8e541778cc248ba0bac57f253105ce1e0828482db05d46ea416980ba002442b403988fe198c284847f0cb606cc2514037807200dc7104039807200d46e7408b811610142038ade81eb03cc07a80d50025059e10784c681e30a1c37286e3023103be352818680eb2c9c05f401b80ea006c0b3805d02ee271c578831301de2bbc0ef879f0fea05b41de8aed01aa02ec00380f081df01d425789c680eb05b403a833700062c4a03ac16d01a6059c00380ef02ee006c02e860f00ea05cc25789f3133e05a420184b082e712bc4f7407582e60d3c02e8b6713da1394815879f0fea01d41de820b21662cd20bbc16d02ce29ac069817721a22a0a0bbc4af135d05ce0ea81cd13d905b64dd84af158e1b7c565416782da059c2508fa30896077c8bb871c82db059c30782eb141105a61b889f282cf0bac57984b3138d059602e85d7012e173200dc16500360ba45758ab105d6001c05d8f9a82cb12cc268401b963e006c57941618b9a02fa071c21301c502a66ea8ec301523b020adc2eb159500860108194829f008416841438042133a04bc021012d04160108104827b008417a413980420a22029c02100a50436010810c807f008401f4135804209fa064c0210191049601081c8824700840df41218042218a087c021021d047e01081388233430c20c8f38822b001c5af4107917a237207dcb6316de2c7427e8a4a81ef09d478586b116ca13a45b040e78a76255c2038a9481c74a7426440df827e0236046863a803b0084002801d01d603b441b810d013103460b984c50685031e08a8dda817f088c00380031fa9026600182c6810b02646f683250109029e342844681330eb46f5408ba31a258a042c5d71a0d01f619385ce80d700841c440458aee15c4767403388c60ff2010c003046630040108227013231aa010c08b18e20aec0458c7100663004035807d18d615c40228bdb055a312c07f8c4d004212ac3ac8f8102ee0212010cc4d011631c40198c01008a2f6c1568c4b006a01f463581ff0ece1d342b880ff023e0484010808598d20f4c5e5407d811631c40228bdb00660d240d481b1068e0aec626913b0bae2e940a8807d010a0f4c30d40859796011401981a9036244ec13c808480d701145ed808b18e200cc1a481a903620d1c03586910576313489d818b0cc644545d28349068e05444d3408b980201145ed857b06960d1c228808b18d6026419787670eca0db43a687e518ca44e462580ff222e20743418ba504860bba04cc5d707e5022e600804517b615ec01a8233044e07fc3b2836d0fca31948ac913918950116600804500d731ac1d68c5e808b0aac62581b7179600cc02286830d2231c431680bf08660ff2022cca5081a090c5d2403398a200cc1d18c5e806700cc0358c51069206a40d8834d189a30ec8b48c5b008a449c1308c6d179617442ba808b06920d1c15e81bb1802123c2ef83170999011602281b7057a09e2019cc6d00d6011401982c505663134638824d189500ce02281b7023206ec6288c0100662f2a045c18f010b04fc010c02117b501ae15c804597b631440018c01045e453a019c57d006607f43b387ad19b21d8c3f4873b0ec23d6489580451051012e2e38134808b07147b9824b1fba20a45fe84eb0e060da487a9102805f148c1f8402b898e142a00fc05d1369000e001801f057e13cc696401f857e000c76182bf0006007c1d88ed08007021402284f31a4200ac27982b7000600bc35c86bb1a8d00be89984330056012c34283190ffe1fa427985390c2e3492001c2bf056e44cc86b84330056012c01784f300060aa41e6845b0a1a13fc1af86bb081635046a180d122b2) (q (ReplayFast.packedGroup 6 0xf0401983cd0046118c01585d720ce012e569849d1381008e042819704f2012c09f85d7075a008a049c041006600141ed805908ce09e404990670c424ae44a985d915c9024e02080c9000d021e1eb8b4e807b091c01e4083875a3a52025c197054900ce019804b008244cc88a805d010a0014003906700ee2c4c56489c1023a041c09f4033a22a091c0418e95086200ca025c0412266021c02584b91626056a043c0070c6e1654565404986ae12b4261402d80923b0c15f80491d860ab40438ebf01260124761864d0b0a3a141bb80330866001c71380871d7e00b46ea8d250ab20a5a019c0871d7e024c01980491d864464326409387663492019c0931a4a021c0194093812608f471340938446021c75f8571005a375401a80491d8619342308ebb0202119c75e8433224607fc8e1876101521efc1e78eb7096e127420940878c9a175c69280491d861a442c2839d028501260249259088201240168dd5000611442d24049805a37540018e270092088c19787670e9a021c6928093103a3a4407f811a810f000c713857b005a37540248223065e1d943f2803508a2175c75f868502460c640938e908093012474282a71d22021c049c02d1baa000c71384510c8605441d98ebf002e03446c240498006389c0168dd501fe01243a58765100101260168dd5103a021a016c2bd005a04c40248e271d7e15c40498ec30d0a04ec7429117100a1da422e413b805a3afc0498ec30d0a3b0409880491c4e0abc74886bb0a420782049d121012504c611180070ab101260248093805a060a024c0491d7610e409d4049826234940248433005a3afc1608bb71d860ae42ca80390d0a11247488ebd031a3b040499134826300b4019c3b31d7d00b60198ebb005a10cc21b8130805b175c692802d1d7a0ea474e858108d2446a016c02d0c95050e08c8eaa805b00b409dd1211d8500b60198ebb1d821ae40c780331d76389c2eb8d25005a08e47d082b0819300344c280c8806700cc325413187fa3a72093c6bb1d81048e0ff87650fca445c08dc2a71d0904662cd808e821b165487340fd817e08ac2ac40f183562aaa071c83701d60432070c059169d0326093811a816f13bc07840a982da3612043c0071a4901162a9854b011d00c60188007048e02a46c180031aea033c5f980870446362c2e9903b1b0a0f6c009865507c235bc1dd803521221eda018c247000e033c5f9808701c2088c2eb8003008a00c47168e2700260f841e18e25176a3c92054c0cf17e60f0c0098d84808b091c07080070446175c0548d8b008a1472054c0030bae39041d68e3c814b097c7644095806a3d6a047c5cb001a1712021d0cb0301005e1e7801700860034175811a808749ec1e780470b020a0c064833f0ed60d9480680090245005e0018017014a0f3c1e980b7011e0ae402180a90b9a185475e8eb71c4e3b046ea85d3012902a600180b70572010c04781650b024a6407e83cf07a6011c00685c508421b04071826b0151038e08c80e30642062208cc345015302a47134043811e05942c080fd002e49ec0a3800d0b8a014c4b9859b0ac2046402183fb12810466203854e811f49ec21680fd002e0bac04781e90285023e05b800305720a9c341808e81fb005c93d85810b2e03f430985cb0276215c216827704f903f62c08118816f000c00b80a50b0202dc07e8119801a0bac8f340fd8b2e001400c927b086616041e783d30c26172c30a805d10ae1a0c2168629049203f412781311c7902de08c83d3002e029493d8433079e051c0a585cd0d0602dc760414b8006005c1e9861503863b042378e26828f050c02e86230e3e09220a1c2ed0b9a10b40a140fd9df203f47194143863a038410f4131a23e00b46b140fd81fa350c7498eef005a45d208cc0190262166c2ee85bd0b3649ec1e9800d0dae05944b981c3023104c6006858105d61712093c3ef0ed60d94091c1470a45046e2c090ed209e171208cc56101b303641fc8b9309362dfa06ccb5909362d1200bc003002d02de75e82051d6d005e00b85d71f42088c2c0859d19f6046c19140178446175c0528581079e0f4c06c9063023233ec2e6900d0b9603242cb8599000602ec00480b10446011c31a8225016e1ae435e8e97054e09ac16d80168233000c93d85810d06036405d82230bae0f3c34981230c4600a421a40d9844649ec1e780d9085a046402e8613067e016a08cd27b04463f4c06c8683079e048c93d842d0d26046431141238b02172409380528233088c2c08283009d036611185810b96165c1e7900d019217340b286230e3e013a061c409085a1732052c0a50185032614183ee8187175c69640a5875e3b0a049c0032449022636e8d1e80cf0ba429a917915bd018e22c8ea280a70c744bb404389662512014c05d0012215c3028f9d00ce00a200bc51504e1003e310800d847e003c2e18017001a0ae4049400d802e014c38f82a10086003414d85508087003c2e18062802f003c2e18043002e018e204907701560a544f44017802e003a029c00f0b76170c1fe84630092102408980ab00a5003e2e1800f00c628244f4871f0be6069429585c10b76017400482a10536188c2b3851302c6319c01480150111018e11f85c3001e17042dd824300c5024e13c90e680c7102408980ab01260f6402680530836018a049c4090226) (ReplayFast.packedGroup 6 0x17408291e900de01b42d992528047432c01140b78576025a057d0b321c500462d985b50021028608181548127030c894408f8b024a62035c581011d019e0068096807b14b401e852e809301ac139403989761e0a010c2790091003600685d70d2215fc2b7808e801b1a4415d8005001a15fc0478597008a0084233847a801b0034348857f011e166c873822904210036348857f2532019c0498039001a1c7c8c180c48073024c03382c1055a000c348857f011e165c2cd85990aaa175c94c82bb0072028413c80c1015e182426483ed09ce05ac0d781170e2a066c2a38262815f1a4402282bb0afe023c001873704e2024c156859704ce02bc23d84ff0a5a176c29740af800a008484740938576000c34882790e6e15fc047859b0b32030424c40678d2215fc047859705ce201c2e640398d2215fc15d82c1000a4a6401c800d237a0bbc0628149028a0614057806680731a442bf808f0b2e166c2eb82bb000a0b0401c81e5025e14340bd812d07ea032c04980a880fb020413940719f0a3dd2037c9ef00e201f458e806f003e0bac8d9407d93de0ba42598b6c80e327bc8d984af0dbe2d9a037c0c9082e292c0378071019a1d043cf8cea80e325fc0e880cd0e0e0c5c67587a10f361e5c3f884c1166e30bc5b180ff09c61a6406d80b680df25fc0e880c900de1d043cf8ceb06a2071c5b7831116da2b24582865b00f901be4bf80c900de05c41a7852b00e103365b7852b019101c658e80fb01ca30bc03840c9895e2d9a030c5ef00c102de07f84bf096e41ca04ecb1705f60bda048c47723d2006a042c581023101866a183b31ded008e10c8061004501461e783ee803f26d405b8a8500a226d400f8a13016e2a14252880f1529007e00f89b5016e2a140428317012229d2042c0b7150a26d404280df2279021606689b5016e2a1408e8085003e29d404e8a710192055c2ae8a90813b007c4da80b7150a027453a40cd803e26d405b8a8500960ca419a831f14ea284c538809d8e0e047427580cc803f2a6c00f833714c9007e05b91571536034432d8039142602dc54281eb15221384077809d14ea26d405b8a85153600e4509811d003e25640e58a7124aa05fc7ff40d1936a02dc0288a84813b027405bc02d016e007c07340b781a2135c661842d00220b7c54d80d109ae02dc5488c8d09c6284a068c4ff003e001c0688d2681bf1c8c04eca85136a024617480518956004200fc01f00b229d200fc0df14260274542834f003e024400882ef020213dc05b8a9b1522014440640df813a2a1426e8128813b0244071801081231b7c00fc01f095e2a52044d17b00950196138804980ba024402487131ec2013c01640498122019c032800d00ba01240038088809304fc006805d0092037c18a895d0e42074c2028f610dba03a43a081c10539012602e8009005a02ac02786051ec20b3439080488123019c006805d00123f3438f84090be60a6c003852b03461b7468f80df1596135445c40678072003402e85d700ce1a4436e8d2b1a3e34b435d90770539019e87382071595019603386070c461c4c7c580ab0666019494b800d219642cc2b2900d1f6a01a479f825b07c604cc04e406580ce404403290b300cf017401680ab1f160ccc027406580ba019494b800d00ce024404ec099252e05d2033c05d042a12340ec82ee8097012c4e091b900ce140c56491e3101e019e09f810715ce019c55a809d09522b2204ed0eb15be042467587a10f2e13f4823809d21d60ed44a68ade821302dc56d41078a5643ba080c05d05bd03fe67587c7208d018e76880631bb5038e255801e81bb15dc7b940cb835a032a01dc03b000d00862bf80208197057c0ae407181962cda02bc3bf01b90046533924d152e3f940088a87095226da008d24d152e14ac02b924d152e140c0084057a49a2a5c02b90771429015e0b8924d152e1c7c02b91b71525015e02b852b1539015e50a89b700e229dc7f28a6680232a7453b8a151532492c4db8011136e0c5c02b8a81185e01c4549405787f2015a038cceb0f421e5c0ab904709fa03241da809d129a2a1a008ca99153a29dc50a831700222a5c2af84031a31004653b8a9d00e2256c54c801115020fe40718a9309e203fc536860f14cd03fe6758a670f4202ec3dd91c507b5038e038895b02ae03241eb84ca802329dc038801112b501c654c831700e2101c9258ceb24661e8454087430f2e30bc3e58a9314da411c1da86d881a30cac4da40c999d60c5c7e182ca815325cc016402fa43e0024017405b8aca016a049c1db0a0e064a02cc00300b1020e00380770a81016602c80bb00a9016617490e708aa016402e911280b303cc38283d308aa494201dc1f501a100ce19f801280472c9c4e583f48033008c00c8058804700cc0028023012603241b9803a80b3020c016403b80820f3c1e9889100b200ec23984230836148c2f6403b879e016437a804108c6094405481090b2600ea068c0ed015a038a064c02300820f3c02c92b88153142c05681768127357400280230b0a0f3c020803308ce01640d080932242175c3109067015200144f88657050222440bd876a81533bd41d68efe8047000c011409389fe0f5c297852d048e00f60d38f3a804700cc1b98022805709e41f3402381260f34011827900560174302803c8057001402080930786))) (q (q (ReplayFast.packedGroup 6 0xa61d6802c8043002c2e640158016020a007c00f001a34aa007c3af005900362eb8ecf001a01e41cd8eb2801b175c76783a71d49002e0078015001a0bbc3908f610042002c027802c804301b402a400d801a0b740018015001601b400786210156182c010400d89be000c00a800b00da003c16b86210042023c00682b9009a00a42d092a500d2428c0cf805707be019c01f92bf08ea1442014c0150c42023c0078114802b1c6400a861f17da003c005802900b600b2014c0150dde181c04d80be802b0fac30085b900b200b42df806d0bae000c019802123a60ae40be80290869002e38f8f61001e001c016871f075a0ebc1ca804500160cc430f8d5f024a0172005c00f005a001c00580a30869002e38f85f3034a0564278840900da003c93f86a11f3a49e4005801501261542022c71f0be606940078007081201b44f480a1008a0dec0358b5f08da1542050c15909e2003c2048535071a149c177405580060152036c00f000e01b204ec26b17d101b6310800d00d9026e007871905c2086a03ec07d015d007618f801c8053160401440098a960022040c223010100262ad800880ff09ac03f4097848a018a00dc21d0909004e00d801307f62d5a00dc40707f2006a048c0911bb5007626a830b00390196001851e80bb180402e403380061804303816900660a8c153802122de0192048c253005902360538dda81173dd43b187e922a22ff47384089806a01c2002c00501c1021e0028088810700140544009801205ca040c00501f9014e002805280ff00141a2407b800a022a03cc005048d01de004814e80eb00142e3406780120d02031c00501cd0186004831a80bb002417f404f800a013a02dc00504910166004807a804f00140134049800a48ba021c0051ed900ce004888a8057001486240258012214a011c009004900760048566803700144bc4017800a2652009c005132d002600480058056001400980b7002d001600b82e7003600741e983cf016a001200dc013002e019c03040058026005c04b8585000a019c024802d00ba41e402189f10cae075c04e401780b2008c17780630092005c03f80bf164e485a00bc013213601d400280590046000c177801d009209ec03b82d5042a00cc7f48b7b09aa035c02d800d002e49bc0958fed0a2202f400d405b80ea016401182ef00ee0b54019825d000a085c009909b09aa159c5bd8fe90006018c024915d0a2203dc2ab4033809200b402e803300b501de06980132136474403a805900460bbc00e829f017642e203ac05900460bbc00e80490026017405d80770e4a0cf48e8909b00ea0c0409e84910272044449d4075803a01e41e9806300fe01d41c8407f80460d7203cc013003a016401182ef054e01dc84d91d101760cf405682bb05720b24001806300ba01e400b842507aa020403f8be907960c3437782fd164e4b22040c05900460aec00e806300060bbc16482a7057201e400b827b012101de02c802300060bbc031814d05760ae415382c900ba01dc16c81350b9a01e2038c07109e901e6009925703f2155c32086110c5a09bc78c407780ba0582011c01d002601dc036801d00c601dc1708003009200b4009805d017e495c0fc8f4700460e441e985570d720be41708f4707220f4c3888ffb0d2901de006865f0cba3074030406d802e4962031c05d003e0074024802d080602ec531406180264942024c3c9002603cc02480130c31012600686df02c9010e00980608077017c01bc013217900ce009921280633b3c76886b91d9100ae00990ce803b03cc009c5d7030600ec01983db005600cc003801d0092020c13c802d063e00dc067803117e6010c0094037803a00cc90a8007046e020c13c80b3234e331401688370726116c3c1854b006d00ee0158033000e00740248237010600b42f0809b006f02bc871860f002500ce05d801c8057007405d801d0106147a00ec003003a00cc01b82bb005604dc0c84037805a00dc00980d5003a001c03b8079032235741e780ad07e217b40f882bb000a142a01bc191003a0f5c88c403385820076016803700c60f4c1e7801d20d6301c019401d80da00b42eb803700c60f4c02e804b014a0f3c00e80b9007603b402c80070132331c20884db0a660fe437186e706720cfc451889a80db00b42eb803700c60f4c02e804b014a02e409f83cf015a03ac076800700f208dc0f986451946004c44d903520d60a2c08f814107f203642718abc80c7469c662806302420174016803700da0dcc312804b0b2a0fe456184ab137101b6016806301ea00dc0038077010e0dda031c00703be467a01bc03700da00b4003807700f201642eb805d003a33141ec80810096018c0d380cf01aa03d40f3823b20d6141c15c8309027e023479e406380ba012c662802d000e01dc03c80590bae2fcc81d80130786079c15c8f3d060a03c200ec007015a007201bc0030bae103c0168007044608dc01b80c1018603b4075803b015a07f4031876103e6328c07c883705e2043c4eb819513ea028474140c38bae000c0038223005a0304031808187b200b40038237010223bc14790b317e6004a031c037081e07f4061806324a5030e06183a31d49030e3b187e90c2e0e8c06e8e6e818338b41d18e2080db0f7c00380ad00da007615c801c80db11dc1ef803b01d640ec07680030bae) (ReplayFast.packedGroup 4 0x94024827300fa0f72012c2370b2a017c02483d904f209cc91d8065250e17840128589015e08ec03b404585d600ea01fc5d7005100ee0038028806b1a0c2db801e806700fc0174031805a00fc7514029805a0df40169259086a021492c802d086a0bac014401f8022007a005c00b010d007e005801e805f002c025402980160bb2013c00b00f50096005835a802f002c00b401b80660e5c018400180160f3c1e9802d001e008c00d800100f5008e00580830a56004a007c3ad00610006058800300020f3c023800f02164aec231802f004615341bf8fea801f0f3c1e9801b0162000c000802d008e003c012805112a6044a012c00b0076178c0408096803714bc20f852c801f002c36c848b004a006c243803b017e0914372852d00c500061e98001005200c2000c00f005a10ac1e7802707c2151401a85d500e213d404480010fce09b46e94035808a011c1e783d30f0611cc01383810db2026403f80291ced009e0058047008a1e0c01683d300a60054046842b0a5614bc01a80270386004e0058012804f00b41e983cf008e009c00786310a8a022c1ff803f0061011600583d30a6e00b41e78047001e15142a5858706e6031c037803f014a38b475c8031006a02540388e951cee009c04e852f0db2020a01fc617001d00ce75a86b91d5d)) (q (ReplayFast.packedGroup 3 0x2a002c0070009000601680010181002e0008fc88013000471640059a220006014800500020432002c52b000a00dc02f803b082e027c27f803d005a004c12182c1001d00160008043000a002c01540058882000401785d701220024002800b805a105c0134005827e00b40058033000a0f340ee4009805e00c422789f48003005429581f7007608dc01280090082010c03a863700f20b9c2ca85d7005a0034011801b07a60004296852f0576161428c81a3003200742a3401b805a019400d84f109fe00e403089e8802b07dc01d8237004a0054004c04300f2001400483cf015d0096021803b046e175c0fb839100be) (ReplayFast.packedGroup 1 0x2000c0168033007e0022000c0450002008400280030011001600180450002007c01a8011002e01cc0024001840600fc014800100f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24878 : (runProg 6 (evenMask 217) (s24878,get4 s24878 0) p24878).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h44 h76 h88 h90 h92 h100 h102 h104 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24878 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3847,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5048 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2040,(R (R Z6178 u24 24) u88 88),Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R Z7154 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4170,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1150 u24 24),Z5290,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2230,(R Z6444 u118 118),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4626,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1482,Z5660,Z1482,Z1482⟩,⟨Z2386,Z6733,Z2386,Z2386⟩,⟨Z3264,(R Z7730 u118 118),Z3264,Z3264⟩⟩,⟨⟨Z702,Z4888,Z702,Z702⟩,⟨Z1810,Z5863,Z1810,Z1810⟩,⟨(R u113 Z2570 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5083 u22 22),Z969,Z969⟩,⟨Z2116,(R Z6226 u118 118),Z2116,Z2116⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z7205 u24 24) u88 88),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z258,(R Z4270 u22 22),Z258,Z258⟩,⟨(R u90 Z1267 90),(R Z5323 u22 22),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6559,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3152 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z482 u26 26),Z4688,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1532 90),Z5737,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6796 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),Z7767,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4915 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5964,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2633 113),(R Z7018 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4022,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1012,Z5167,Z1012,Z1012⟩,⟨Z2144,Z6314,Z2144,Z2144⟩,⟨Z2961,(R Z7290 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u102 Z292 102),Z4342,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5394 u22 22),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2319,(R Z6604 u104 104),Z2319,Z2319⟩,⟨Z3199,(R (R (R (R Z7550 u24 24) u88 88) u104 104) u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z529 15),(R Z4746 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5825,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z6831,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3395⟩,⟨⟨Z758,(R (R Z4949 u22 22) u76 76),Z758,Z758⟩,⟨(R u102 Z1900 102),Z6019,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2686,Z7072,Z2686,Z2686⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1071,Z5192,Z1071,Z1071⟩,⟨Z2170,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2170,Z2170⟩,⟨(R u90 Z3009 90),Z7371,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5413 u22 22),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2355,Z6691,Z2355,Z2355⟩,⟨(R u63 Z3247 63),(R Z7615 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4795 u22 22),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6866 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R u79 Z794 79),(R Z5032 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1977,Z6128,Z1977,Z1977⟩,⟨(R u113 Z2745 113),Z7097,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z913,(R Z5052 u76 76),Z913,Z913⟩,⟨Z2050,Z6196,Z2050,Z2050⟩,⟨(R u127 Z2846 127),Z7159,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4190 u22 22),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,Z5299,Z1168,Z1168⟩,⟨(R Z2240 u108 108),(R Z6506 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,(R (R Z7498 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),Z4638,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1496,Z5694,Z1496,Z1496⟩,⟨Z2390,Z6744,Z2390,Z2390⟩,⟨(R u63 Z3271 63),(R Z7734 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z711,Z4894,Z711,Z711⟩,⟨(R Z1815 u100 100),Z5867,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2593 u118 118),(R (R Z6956 u24 24) u88 88),(R Z2593 u118 118),(R Z2593 u118 118)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z980,(R Z5087 u22 22),Z980,Z980⟩,⟨Z2130,(R (R Z6238 u24 24) u88 88),Z2130,Z2130⟩,⟨Z2912,(R (R Z7209 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4298 u22 22),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z5359 u22 22),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6570,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u127 Z3163 127),(R (R Z7531 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z492,Z4698,Z492,Z492⟩,⟨(R u90 Z1537 90),Z5748,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2478,(R (R Z6803 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3323,(R Z7817 u118 118),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),(R Z4920 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5986,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨Z2645,(R Z7025 u118 118),Z2645,Z2645⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4038,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5174,Z1038,Z1038⟩,⟨(R u44 Z2148 44),Z6348,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z2987 u26 26),(R (R Z7307 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z4358,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,(R Z5400 u22 22),Z1341,Z1341⟩,⟨Z2338,(R Z6632 u104 104),Z2338,Z2338⟩,⟨Z3213,(R (R Z7561 u24 24) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z555 79),(R Z4752 u22 22),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5829,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6836,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3415⟩,⟨⟨(R u15 Z762 15),(R Z4991 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1911,Z6040,Z1911,Z1911⟩,⟨(R Z2696 u100 100),Z7079,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4110 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,(R Z5207 u22 22),Z1108,Z1108⟩,⟨Z2180,(R (R Z6386 u24 24) u88 88),Z2180,Z2180⟩,⟨Z3018,(R Z7380 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z378 u24 24),Z4494,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5417 u22 22),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2364,(R Z6703 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3251 127),(R Z7690 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4848,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,(R Z6879 u118 118),Z2541,Z2541⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5036 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2015,Z6140,Z2015,Z2015⟩,⟨(R Z2774 u38 38),Z7104,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,Z5062,Z941,Z941⟩,⟨Z2096,(R Z6206 u104 104),Z2096,Z2096⟩,⟨(R u127 Z2852 127),(R (R Z7174 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4230,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5304,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2245 44),Z6532,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u92 Z3112 92),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u65 Z449 65),Z4658,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,Z5706,Z1503,Z1503⟩,⟨Z2397,(R (R Z6750 u24 24) u88 88),Z2397,Z2397⟩,⟨(R u127 Z3291 127),Z7745,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,Z4899,Z719,Z719⟩,⟨(R u36 Z1821 36),Z5871,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),(R Z6985 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3978,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z998 92),Z5135,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2135,Z6264,Z2135,Z2135⟩,⟨(R u49 Z2930 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4308 u22 22),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u90 Z1321 90),(R Z5366 u22 22),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2261 44),Z6580,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3175,(R (R Z7536 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u90 Z504 90),Z4716,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1541,Z5817,Z1541,Z1541⟩,⟨(R Z2503 u108 108),Z6808,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3327,Z7850,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z4931 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1837 36),Z5996,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2656,(R Z7034 u118 118),Z2656,Z2656⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4054 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1052,Z5183,Z1052,Z1052⟩,⟨(R u44 Z2152 44),(R (R Z6362 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2991 u26 26),(R (R Z7317 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4426,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1364 u28 28),(R Z5404 u22 22),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2344,(R (R Z6646 u104 104) u118 118),Z2344,Z2344⟩,⟨(R Z3225 u118 118),(R (R Z7565 u24 24) u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u44 Z580 44),Z4767,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5833,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2529 113),Z6840,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R u15 Z766 15),(R Z5006 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1959 102),Z6091,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2700,(R (R Z7086 u24 24) u88 88),Z2700,Z2700⟩,Z3756⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4122,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5255,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R Z2184 u108 108),(R (R Z6398 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4510,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1447,Z5491,Z1447,Z1447⟩,⟨(R u102 Z2376 102),Z6713,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3255 127),Z7709,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,Z4878,Z671,Z671⟩,⟨(R Z1737 u38 38),Z5853,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2545 49),Z6888,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3514⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5040 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2025 u104 104),Z6155,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7130 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z964,(R Z5073 u22 22),Z964,Z964⟩,⟨Z2110,Z6220,Z2110,Z2110⟩,⟨(R Z2883 u24 24),(R Z7181 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z4250,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,Z5310,Z1248,Z1248⟩,⟨(R u44 Z2249 44),(R Z6544 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3127 63),(R (R Z7521 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4678,Z459,Z459⟩,⟨(R u90 Z1527 90),Z5729,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6772 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7753 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z723,(R (R Z4905 u22 22) u76 76),Z723,Z723⟩,⟨(R u36 Z1825 36),Z5959,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2622 113),(R Z6999 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1005 92),Z5144,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u44 Z2139 44),Z6292,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2946 113),(R Z7258 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4318,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z5372 u22 22),(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2303,Z6592,Z2303,Z2303⟩,⟨Z3194,(R (R Z7543 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z513 15),Z4730,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1545 90),Z5821,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2510 49),(R Z6816 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3376⟩,⟨⟨(R u79 Z753 79),(R (R Z4944 u22 22) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R Z6004 u104 104),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2678,Z7044,Z2678,Z2678⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1059,Z5187,Z1059,Z1059⟩,⟨Z2156,(R (R Z6368 u24 24) u88 88),Z2156,Z2156⟩,⟨Z3003,(R Z7346 u104 104),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),Z4454,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 Z1376 92),(R Z5408 u22 22),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2349,Z6664,Z2349,Z2349⟩,⟨(R Z3229 u118 118),Z7585,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4781,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5837,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2533 113),(R Z6846 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3460⟩,⟨⟨(R u79 Z787 79),(R Z5011 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6108,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u113 Z2738 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3762⟩⟩,⟨⟨⟨Z179,Z4142,Z179,Z179⟩,⟨(R (R Z1128 u88 88) u118 118),Z5267,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u44 Z2191 44),Z6416,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3051 127),(R Z7437 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4538,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1470,Z5639,Z1470,Z1470⟩,⟨(R u102 Z2382 102),Z6727,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3259 127),(R (R Z7716 u104 104) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,Z4882,Z691,Z691⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R u49 Z2549 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5044 u76 76),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u36 Z2036 36),Z6168,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2815 63),(R Z7135 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3848,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z901 90),(R Z5049 u76 76),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u36 Z2047 36),Z6184,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2837 127),(R Z7155 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4174,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1153 u24 24),Z5294,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2236 u108 108),Z6448,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,(R (R Z7491 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z426 1),Z4630,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1493,Z5661,Z1493,Z1493⟩,⟨Z2387,(R (R Z6734 u24 24) u88 88),Z2387,Z2387⟩,⟨(R u63 Z3266 63),Z7731,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z704,Z4889,Z704,Z704⟩,⟨(R Z1812 u100 100),Z5864,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2571 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,(R Z5084 u22 22),Z970,Z970⟩,⟨Z2119,(R Z6228 u118 118),Z2119,Z2119⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R Z7206 u24 24) u88 88),(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4282 u22 22),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 Z1268 90),(R Z5344 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 Z2254 44),Z6560,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3153 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4690,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1533 90),Z5739,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6797 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R Z7768 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4916 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1830 36),Z5968,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2634 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4026,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1016 92),Z5168,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2145,Z6316,Z2145,Z2145⟩,⟨Z2965,(R (R Z7293 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z293 102),Z4346,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1333 90),(R Z5395 u22 22),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2326,Z6619,Z2326,Z2326⟩,⟨Z3200,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4747 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5826,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R Z6832 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨(R u15 Z759 15),(R (R Z4950 u22 22) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1901 102),Z6020,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2691,Z7074,Z2691,Z2691⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4100 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1072,(R Z5204 u22 22),Z1072,Z1072⟩,⟨Z2171,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2171,Z2171⟩,⟨(R u90 Z3010 90),Z7373,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z366,Z4482,Z366,Z366⟩,⟨(R u92 Z1425 92),(R Z5414 u22 22),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2358,Z6692,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R (R Z7616 u104 104) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4796 u22 22),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5844,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R (R Z6867 u104 104) u118 118),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3491⟩,⟨⟨(R Z810 u76 76),(R Z5033 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1978,Z6131,Z1978,Z1978⟩,⟨(R Z2750 u118 118),Z7098,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5053 u76 76),Z917,Z917⟩,⟨Z2083,Z6198,Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z7167,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4202,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z5300,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨(R u92 Z3106 92),(R (R Z7500 u24 24) u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z441 65),Z4646,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1497,Z5698,Z1497,Z1497⟩,⟨(R u102 Z2391 102),Z6745,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3272 63),Z7738,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z713,Z4896,Z713,Z713⟩,⟨Z1817,Z5868,Z1817,Z1817⟩,⟨Z2594,(R (R (R Z6957 u24 24) u88 88) u118 118),Z2594,Z2594⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3927,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z5101,Z986,Z986⟩,⟨Z2131,Z6252,Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4300 u22 22),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5360 u22 22),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u44 Z2258 44),Z6572,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3164 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4706,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1538 90),Z5749,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2496,(R (R (R Z6804 u24 24) u88 88) u118 118),Z2496,Z2496⟩,⟨Z3324,(R (R Z7828 u104 104) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4921 u22 22) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1834 36),Z5991,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2647,Z7031,Z2647,Z2647⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u22 22),Z5175,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2149 44),(R (R Z6350 u24 24) u88 88),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R Z2988 u26 26),(R (R Z7309 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),Z4362,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R Z5401 u22 22),Z1355,Z1355⟩,⟨Z2340,(R Z6640 u104 104),Z2340,Z2340⟩,⟨Z3215,(R (R (R Z7562 u24 24) u88 88) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),Z4756,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5830,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),(R Z6837 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3417⟩,⟨⟨(R u15 Z763 15),(R Z5000 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R (R Z6046 u24 24) u88 88),Z1923,Z1923⟩,⟨(R Z2697 u100 100),(R (R Z7082 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3739⟩⟩,⟨⟨⟨Z139,(R Z4114 u76 76),Z139,Z139⟩,⟨Z1110,Z5215,Z1110,Z1110⟩,⟨Z2181,(R (R Z6390 u24 24) u88 88),Z2181,Z2181⟩,⟨(R u63 Z3024 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z380,Z4498,Z380,Z380⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5457,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2367,(R Z6704 u118 118),Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z7694,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4858,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5849,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),Z6880,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5037 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R Z6144 u104 104),Z2016,Z2016⟩,⟨(R Z2775 u22 22),(R Z7121 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z5070,Z950,Z950⟩,⟨Z2105,(R Z6208 u104 104),Z2105,Z2105⟩,⟨Z2855,Z7175,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z226 65),Z4234,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1181,Z5305,Z1181,Z1181⟩,⟨(R u44 Z2246 44),Z6535,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u92 Z3115 92),(R (R Z7518 u24 24) u88 88),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z450 65),Z4660,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1504,Z5707,Z1504,Z1504⟩,⟨Z2401,(R Z6757 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3292 127),(R Z7750 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z720,Z4900,Z720,Z720⟩,⟨(R u36 Z1822 36),Z5872,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2609 49),Z6989,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3982,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z5136,Z999,Z999⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u49 Z2932 49),(R Z7241 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z285,(R Z4309 u22 22),Z285,Z285⟩,⟨(R u90 Z1322 90),(R Z5369 u22 22),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6588,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3177,(R (R (R Z7537 u24 24) u88 88) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z505 90),Z4718,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1542,Z5818,Z1542,Z1542⟩,⟨(R Z2504 u104 104),(R Z6811 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3328,(R Z7851 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R Z4933 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5999,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u36 Z2664 36),Z7035,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4058 u22 22) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1053,Z5184,Z1053,Z1053⟩,⟨Z2153,(R (R Z6363 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u90 Z2995 90),(R (R (R Z7318 u24 24) u88 88) u118 118),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 Z334 79),Z4438,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1366 u28 28),(R Z5405 u22 22),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2345,(R (R Z6648 u104 104) u118 118),Z2345,Z2345⟩,⟨Z3226,(R (R (R Z7566 u24 24) u88 88) u118 118),Z3226,Z3226⟩⟩,⟨⟨Z618,(R Z4768 u22 22),Z618,Z618⟩,⟨(R (R Z1628 u24 24) u28 28),Z5834,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2530 113),(R Z6841 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3455⟩,⟨⟨(R u15 Z767 15),(R Z5007 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 Z1968 102),Z6092,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2706 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4126 u22 22),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5257,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R Z2185 u108 108),(R (R Z6399 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3045 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4522,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1452,Z5492,Z1452,Z1452⟩,⟨Z2377,Z6720,Z2377,Z2377⟩,⟨(R u127 Z3256 127),(R Z7712 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,Z4879,Z688,Z688⟩,⟨(R u102 Z1755 102),Z5854,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2546 49),(R Z6894 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5041 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2027 u104 104),Z6156,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7131,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z965,(R Z5077 u22 22),Z965,Z965⟩,⟨Z2112,Z6222,Z2112,Z2112⟩,⟨(R Z2884 u24 24),(R (R Z7188 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4254 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),Z5311,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6547,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3128 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z470,Z4680,Z470,Z470⟩,⟨Z1528,Z5734,Z1528,Z1528⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6779 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),Z7763,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4909 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5960,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2623 113),Z7005,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4002,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,Z5145,Z1006,Z1006⟩,⟨(R u44 Z2140 44),(R (R Z6294 u24 24) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2952 113),(R Z7275 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4322,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5390 u22 22),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2304,(R Z6594 u118 118),Z2304,Z2304⟩,⟨Z3195,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4735 u22 22) u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1546,Z5822,Z1546,Z1546⟩,⟨(R u49 Z2511 49),Z6817,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3378⟩,⟨⟨(R u79 Z754 79),(R (R Z4945 u22 22) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1894 u38 38),Z6008,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2680,(R Z7046 u104 104),Z2680,Z2680⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4078 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,Z5188,Z1063,Z1063⟩,⟨Z2167,(R (R Z6370 u24 24) u88 88),Z2167,Z2167⟩,⟨(R u90 Z3004 90),Z7354,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z343 79),Z4458,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1393,(R Z5409 u22 22),Z1393,Z1393⟩,⟨Z2351,(R Z6668 u118 118),Z2351,Z2351⟩,⟨(R u63 Z3235 63),(R Z7590 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4782,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u92 Z1645 92),Z5838,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2534 113),Z6847,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3464⟩,⟨⟨(R u79 Z788 79),(R Z5029 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R Z6114 u24 24) u88 88),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u113 Z2739 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3763⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4146,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1129,Z5286,Z1129,Z1129⟩,⟨(R u44 Z2197 44),(R Z6424 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3056 127),Z7450,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z406,Z4542,Z406,Z406⟩,⟨Z1471,Z5643,Z1471,Z1471⟩,⟨(R u102 Z2383 102),Z6728,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3260 127),(R Z7717 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z692,Z4884,Z692,Z692⟩,⟨(R u36 Z1770 36),Z5858,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2550 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5045 u76 76),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u36 Z2037 36),Z6172,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2821 63),(R Z7145 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3849,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 Z907 90),(R Z5050 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u36 Z2048 36),Z6190,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2840 127),(R (R Z7156 u104 104) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4178,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1154 u24 24),Z5295,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2237 u108 108),Z6500,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3085 44),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4634,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1494,Z5690,Z1494,Z1494⟩,⟨(R u102 Z2388 102),Z6735,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R Z7732 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z707,Z4890,Z707,Z707⟩,⟨(R Z1813 u100 100),Z5865,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2575 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3907,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R Z5085 u22 22),Z973,Z973⟩,⟨Z2121,Z6230,Z2121,Z2121⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7207 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4290 u22 22),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1287,(R Z5348 u22 22),Z1287,Z1287⟩,⟨(R u44 Z2255 44),Z6566,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3154 127),(R (R (R Z7529 u24 24) u88 88) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4694,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1534,Z5743,Z1534,Z1534⟩,⟨Z2454,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2454,Z2454⟩,⟨Z3316,(R Z7779 u104 104),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z743 79),(R Z4917 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1831 36),(R (R Z5974 u24 24) u88 88),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2635 113),(R Z7021 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1019 u88 88),Z5169,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2146,(R Z6324 u104 104),Z2146,Z2146⟩,⟨Z2977,Z7296,Z2977,Z2977⟩⟩,⟨⟨Z294,Z4350,Z294,Z294⟩,⟨(R u90 Z1334 90),(R Z5398 u22 22),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2327,Z6620,Z2327,Z2327⟩,⟨Z3201,(R (R Z7553 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z550 79),(R Z4748 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5827,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2519 49),Z6833,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3399⟩,⟨⟨(R u15 Z760 15),(R (R Z4951 u22 22) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1905 102),(R Z6023 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2694 u100 100),(R Z7075 u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4106 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1074,(R Z5205 u22 22),Z1074,Z1074⟩,⟨Z2172,(R (R Z6378 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u90 Z3011 90),(R Z7375 u118 118),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z374 u24 24),Z4486,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u92 Z1429 92),(R Z5415 u22 22),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2360,Z6698,Z2360,Z2360⟩,⟨(R u127 Z3249 127),(R Z7630 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4798 u22 22),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5846,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6868 u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3493⟩,⟨⟨Z811,(R Z5034 u76 76),Z811,Z811⟩,⟨Z2001,Z6132,Z2001,Z2001⟩,⟨Z2755,(R Z7100 u104 104),Z2755,Z2755⟩,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z5057 u22 22),Z922,Z922⟩,⟨Z2084,Z6200,Z2084,Z2084⟩,⟨(R u127 Z2849 127),(R Z7170 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4206,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),Z5301,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2243 44),Z6524,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3108,(R (R Z7512 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),Z4652,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1499,Z5701,Z1499,Z1499⟩,⟨(R u102 Z2392 102),(R Z6746 u118 118),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3273 63),(R Z7739 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z715,Z4897,Z715,Z715⟩,⟨(R u36 Z1819 36),Z5869,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2595 49),Z6963,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z995 u24 24) u28 28),Z5131,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2133,Z6256,Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R (R Z7212 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4302 u22 22),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5362 u22 22),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z6574 u104 104),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u127 Z3165 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4710,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1539 90),Z5751,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6805 u24 24) u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3325,(R Z7831 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4929 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5994,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2652,(R Z7032 u118 118),Z2652,Z2652⟩,Z3639⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,⟨(R Z1048 u22 22),Z5177,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2150 44),(R (R Z6358 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2989 u26 26),(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4366,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,(R Z5402 u22 22),Z1356,Z1356⟩,⟨Z2342,(R Z6642 u104 104),Z2342,Z2342⟩,⟨Z3219,(R (R Z7563 u24 24) u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z557 79),Z4757,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5831,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6838,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3418⟩,⟨⟨(R u15 Z764 15),(R Z5001 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1955 102),Z6068,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2698 u100 100),(R (R Z7084 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3741⟩⟩,⟨⟨⟨Z141,(R Z4116 u76 76),Z141,Z141⟩,⟨Z1119,Z5220,Z1119,Z1119⟩,⟨Z2182,(R (R (R Z6394 u24 24) u88 88) u118 118),Z2182,Z2182⟩,⟨(R u63 Z3025 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,Z4502,Z390,Z390⟩,⟨(R u92 Z1438 92),Z5481,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R Z2369 u38 38),Z6708,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3253 127),(R Z7698 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4876,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5850,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6882,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5038 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z6147,Z2022,Z2022⟩,⟨(R (R Z2776 u22 22) u38 38),Z7125,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,Z5071,Z960,Z960⟩,⟨Z2107,Z6210,Z2107,Z2107⟩,⟨Z2859,Z7177,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z227 65),Z4238,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,Z5307,Z1235,Z1235⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6536,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R Z3118 u108 108),(R (R Z7519 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4662,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1510,Z5727,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6765 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7751 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z721,Z4901,Z721,Z721⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5939,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2610 49),(R Z6994 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3986 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1000,Z5137,Z1000,Z1000⟩,⟨(R u44 Z2137 44),Z6280,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2940 113),Z7254,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4310 u22 22),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u90 Z1324 90),(R Z5370 u22 22),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2295,Z6590,Z2295,Z2295⟩,⟨Z3185,(R (R Z7538 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R Z507 u76 76),Z4722,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 Z1543 90),Z5819,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6814,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3372,(R Z7852 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),(R Z4934 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,Z6000,Z1871,Z1871⟩,⟨(R u36 Z2666 36),(R Z7036 u118 118),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4060 u22 22) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1057,Z5185,Z1057,Z1057⟩,⟨Z2154,(R (R Z6364 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u90 Z2998 90),(R (R Z7319 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z335 79),Z4446,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u92 Z1369 92),(R Z5406 u22 22),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2347,(R Z6652 u104 104),Z2347,Z2347⟩,⟨(R Z3227 u118 118),(R Z7581 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4776,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1629 u28 28),Z5835,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2531 113),Z6844,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3456⟩,⟨⟨(R u15 Z768 15),(R Z5008 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6102,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u49 Z2707 49),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4130,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5265,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R Z2186 u108 108),(R (R Z6400 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4530,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1464,Z5495,Z1464,Z1464⟩,⟨(R u102 Z2379 102),Z6721,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3257 127),(R Z7714 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,Z4880,Z689,Z689⟩,⟨(R u102 Z1756 102),Z5855,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2547 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3521⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5042 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),Z6159,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,Z7133,Z2806,Z2806⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,(R Z5080 u22 22),Z966,Z966⟩,⟨Z2113,Z6223,Z2113,Z2113⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z7202 u24 24) u88 88),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z247,(R Z4262 u22 22),Z247,Z247⟩,⟨(R Z1260 u26 26),Z5312,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6548,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u63 Z3140 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4682,Z472,Z472⟩,⟨Z1530,Z5735,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6793 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7764 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4910 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5962,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2624 113),Z7015,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1010 92),Z5146,(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2141,(R (R Z6296 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R (R Z7276 u104 104) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z290,Z4326,Z290,Z290⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z5392 u22 22),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2316,(R Z6596 u118 118),Z2316,Z2316⟩,⟨Z3196,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z518 15),(R Z4744 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1550,Z5823,Z1550,Z1550⟩,⟨(R u49 Z2512 49),Z6829,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3380⟩,⟨⟨(R u79 Z755 79),(R (R Z4946 u22 22) u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1896 u38 38),Z6016,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2682,(R (R Z7054 u24 24) u88 88),Z2682,Z2682⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4090 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,Z5189,Z1064,Z1064⟩,⟨Z2168,(R (R Z6372 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u90 Z3006 90),Z7359,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z344 79),Z4462,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5411 u22 22),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2352,Z6670,Z2352,Z2352⟩,⟨(R u63 Z3239 63),Z7594,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4787 u22 22),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1656 u88 88),Z5839,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2535 113),(R Z6849 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨(R u79 Z792 79),(R Z5030 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z6116 u24 24) u88 88),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2743 113),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4158,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1141,Z5288,Z1141,Z1141⟩,⟨(R u44 Z2198 44),Z6428,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3061 127),(R Z7461 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4546,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1480,Z5656,Z1480,Z1480⟩,⟨Z2384,(R Z6729 u118 118),Z2384,Z2384⟩,⟨(R u127 Z3261 127),(R Z7721 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z694,Z4885,Z694,Z694⟩,⟨Z1808,Z5859,Z1808,Z1808⟩,⟨(R u49 Z2551 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R Z887 u22 22),(R Z5046 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2038,Z6174,Z2038,Z2038⟩,⟨(R u63 Z2824 63),Z7148,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z908 90),(R Z5051 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u36 Z2049 36),Z6194,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2841 127),(R Z7157 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z4186,Z194,Z194⟩,⟨Z1167,Z5296,Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z6504,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3093 u28 28),(R (R Z7495 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u65 Z437 65),Z4636,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1495,Z5692,Z1495,Z1495⟩,⟨(R u102 Z2389 102),Z6737,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),Z7733,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z708,Z4892,Z708,Z708⟩,⟨(R Z1814 u100 100),Z5866,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2577 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3561⟩⟩,⟨⟨⟨Z35,(R Z3911 u22 22),Z35,Z35⟩,⟨Z974,(R Z5086 u22 22),Z974,Z974⟩,⟨Z2125,Z6232,Z2125,Z2125⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z7208 u24 24) u88 88) u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4294 u22 22),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5352 u22 22),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6568,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R u127 Z3162 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4696,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1535,Z5747,Z1535,Z1535⟩,⟨(R u44 Z2465 44),(R (R Z6802 u24 24) u88 88),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨Z3317,(R Z7792 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),(R Z4919 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R (R Z5975 u24 24) u88 88),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2636 113),Z7024,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4034,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,Z5173,Z1037,Z1037⟩,⟨(R u44 Z2147 44),(R Z6344 u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2986,Z7299,Z2986,Z2986⟩⟩,⟨⟨Z300,Z4354,Z300,Z300⟩,⟨(R u90 Z1339 90),(R Z5399 u22 22),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2329,Z6628,Z2329,Z2329⟩,⟨Z3209,(R (R Z7556 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4749 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5828,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6835,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨(R u15 Z761 15),(R Z4959 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1906 102),Z6034,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2695,Z7078,Z2695,Z2695⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4108 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1075,(R Z5206 u22 22),Z1075,Z1075⟩,⟨Z2179,(R (R Z6380 u24 24) u88 88),Z2179,Z2179⟩,⟨Z3012,Z7376,Z3012,Z3012⟩⟩,⟨⟨(R Z377 u24 24),Z4490,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5416 u22 22),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2361,Z6700,Z2361,Z2361⟩,⟨(R u127 Z3250 127),Z7688,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4838,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5847,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6872 u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5035 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2002,Z6136,Z2002,Z2002⟩,⟨Z2764,Z7103,Z2764,Z2764⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z5061,Z937,Z937⟩,⟨Z2095,Z6204,Z2095,Z2095⟩,⟨(R u127 Z2850 127),Z7171,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4210,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1179 u88 88),Z5303,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6528 u118 118),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u92 Z3110 92),(R (R Z7513 u24 24) u88 88),(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z447 65),Z4654,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R u102 Z2394 102),Z6747,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3274 63),(R Z7741 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z718,Z4898,Z718,Z718⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5870,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2597 49),Z6965,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3974 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z996 u24 24) u28 28),Z5134,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2134,Z6260,Z2134,Z2134⟩,⟨(R u49 Z2927 49),(R (R (R Z7213 u24 24) u88 88) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z281,(R Z4306 u22 22),Z281,Z281⟩,⟨(R u90 Z1320 90),(R Z5365 u22 22),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z6576 u104 104),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u127 Z3166 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z503,Z4714,Z503,Z503⟩,⟨Z1540,Z5752,Z1540,Z1540⟩,⟨(R (R Z2502 u104 104) u108 108),Z6807,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3326,(R (R Z7832 u104 104) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4930 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5995,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u36 Z2655 36),Z7033,(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3641⟩⟩,⟨⟨⟨Z88,(R Z4050 u76 76),Z88,Z88⟩,⟨Z1051,Z5179,Z1051,Z1051⟩,⟨(R u44 Z2151 44),(R (R Z6359 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2990 u26 26),(R (R Z7316 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4422,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1361,(R Z5403 u22 22),Z1361,Z1361⟩,⟨Z2343,(R Z6644 u104 104),Z2343,Z2343⟩,⟨(R Z3224 u118 118),(R (R (R Z7564 u24 24) u88 88) u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z567,Z4764,Z567,Z567⟩,⟨Z1606,Z5832,Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6839,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3420⟩,⟨⟨(R u15 Z765 15),(R Z5005 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1957 102),(R Z6076 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2699 u100 100),(R (R Z7085 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3747⟩⟩,⟨⟨⟨Z158,(R Z4118 u76 76),Z158,Z158⟩,⟨(R Z1123 u88 88),Z5247,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2183 u108 108),(R (R (R Z6396 u24 24) u88 88) u118 118),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z400 u88 88),Z4506,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5490,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨Z2375,(R Z6712 u118 118),Z2375,Z2375⟩,⟨(R u127 Z3254 127),(R Z7705 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4877,Z669,Z669⟩,⟨Z1712,Z5851,Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3512⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5039 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2024 u104 104),Z6148,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7129,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z5072,Z961,Z961⟩,⟨Z2108,Z6212,Z2108,Z2108⟩,⟨Z2871,Z7180,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),Z4242,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1247,Z5308,Z1247,Z1247⟩,⟨(R u44 Z2248 44),Z6540,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3124,(R (R (R Z7520 u24 24) u88 88) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4668,Z455,Z455⟩,⟨Z1516,Z5728,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6769,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3294 127),(R (R Z7752 u104 104) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z722,Z4902,Z722,Z722⟩,⟨(R u36 Z1824 36),Z5942,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2621 113),Z6998,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3990,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1004 92),Z5141,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R u44 Z2138 44),Z6284,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2943 113),(R Z7255 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z287,(R Z4311 u22 22),Z287,Z287⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5371 u22 22),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2300,Z6591,Z2300,Z2300⟩,⟨Z3188,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3188,Z3188⟩⟩,⟨⟨Z512,Z4726,Z512,Z512⟩,⟨(R u90 Z1544 90),Z5820,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2509 49),Z6815,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3375⟩,⟨⟨(R u79 Z752 79),(R Z4935 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1885,(R Z6002 u104 104),Z1885,Z1885⟩,⟨(R u36 Z2667 36),(R (R Z7039 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4062 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1058,Z5186,Z1058,Z1058⟩,⟨Z2155,(R (R Z6366 u24 24) u88 88),Z2155,Z2155⟩,⟨(R u90 Z3001 90),Z7324,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z340 79),Z4450,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u92 Z1375 92),(R Z5407 u22 22),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2348,Z6663,Z2348,Z2348⟩,⟨(R Z3228 u118 118),Z7582,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4780,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),Z5836,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),Z6845,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3458⟩,⟨⟨(R u79 Z786 79),(R Z5010 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6104,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2719 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3761⟩⟩,⟨⟨⟨Z173,Z4138,Z173,Z173⟩,⟨(R Z1127 u118 118),Z5266,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2188 u108 108),Z6408,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4534,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1465,Z5499,Z1465,Z1465⟩,⟨Z2380,(R Z6724 u104 104),Z2380,Z2380⟩,⟨(R u127 Z3258 127),(R Z7715 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z690,Z4881,Z690,Z690⟩,⟨(R Z1762 u100 100),Z5856,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2548 49),(R Z6910 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3522⟩,⟨⟨Z864,(R Z5043 u76 76),Z864,Z864⟩,⟨(R u36 Z2035 36),Z6160,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2814 63),Z7134,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z967,(R Z5082 u22 22),Z967,Z967⟩,⟨Z2115,Z6224,Z2115,Z2115⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7204 u24 24) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z249,(R Z4266 u22 22),Z249,Z249⟩,⟨(R u90 Z1262 90),(R Z5319 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2252 44),Z6555,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3151 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4686,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1531 90),Z5736,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6795 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7766 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4914 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u36 Z1828 36),Z5963,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2632 113),(R Z7016 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1011 92),Z5147,(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2142,Z6308,Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R Z7277 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4338,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5393 u22 22),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2318,Z6600,Z2318,Z2318⟩,⟨Z3197,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z519 15),(R Z4745 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5824,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6830,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3392⟩,⟨⟨(R u79 Z757 79),(R (R Z4948 u22 22) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1899 102),Z6018,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2684,(R (R Z7068 u24 24) u88 88),Z2684,Z2684⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4096 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1070,Z5191,Z1070,Z1070⟩,⟨Z2169,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2169,Z2169⟩,⟨(R u90 Z3007 90),(R Z7360 u118 118),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z346 79),Z4466,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5412 u22 22),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2354,Z6672,Z2354,Z2354⟩,⟨(R u63 Z3242 63),Z7608,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4791 u22 22),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5841,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z6853,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨(R u79 Z793 79),(R Z5031 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6120,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u113 Z2744 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3769⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4168,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1142,Z5289,Z1142,Z1142⟩,⟨Z2229,Z6440,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z7470 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4550,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1481,Z5659,Z1481,Z1481⟩,⟨(R u102 Z2385 102),Z6730,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3263 127),Z7727,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z695,Z4886,Z695,Z695⟩,⟨Z1809,Z5861,Z1809,Z1809⟩,⟨(R u113 Z2569 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3542⟩,⟨⟨(R Z888 u26 26),(R Z5047 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2039,Z6176,Z2039,Z2039⟩,⟨(R u63 Z2826 63),Z7149,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3845⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24878 ok24878)
