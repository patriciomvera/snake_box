import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s36914 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 9002947946860493013028) (lf 57349)) (node (lf 1368227) (lf 9150539902853831098384) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 9298167921729048674362) (lf 5302181895) (lf 5302181895)) (node (lf 1990887) (lf 122610042732600) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3162443) (lf 909835981346619448) (lf 13624254603)) (node (lf 8633913991695816810658) (lf 8043735265026314502172) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 100949364644900102929465358) (lf 9298167937122211463254) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980467885) (lf 1044946177043005514) (lf 16980467885) (lf 16980467885))) (node (node (lf 1269907) (lf 3391869) (lf 9003002014245277368400) (lf 1269907)) (node (lf 11289920815357025861650) (lf 8265096200508301541416) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443416773) (lf 105013293023252) (lf 16443416773) (lf 16443416773)) (node (lf 16577880247) (lf 7231970430594467725324) (lf 16577880247) (lf 16577880247))) (node (node (lf 86322065875085) (lf 7084252365015470014480) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227824150620029098) (lf 1135001672419770412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 891817740720455718) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980353213) (lf 9002893894868871446548) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7674728331454972461094) (lf 1335435)) (node (lf 30239724216359) (lf 6715371533333206204444) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159879) (lf 8265105220901695832128) (lf 7047159879) (lf 7047159879)) (node (lf 15638241445) (lf 972882535489667132) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731940491) (lf 3490135) (lf 7674728343549600366652) (lf 9731940491)) (node (lf 95119232770189) (lf 9298275991627431346204) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965263) (lf 738667311078342668) (lf 7583965263) (lf 7583965263)) (node (lf 16040911023) (lf 1004423677678944344) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220741) (lf 1008895936393117712) (lf 1220741) (lf 1220741)) (node (lf 16443138197) (lf 6715398563727063498796) (lf 16443138197) (lf 16443138197)) (node (lf 14564384967) (lf 1004417076045676564) (lf 14564384967) (lf 14564384967)) (node (lf 136905775554793) (lf 8117540246923703418892) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 8117414155484147122316) (lf 9150341744470226436112) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11658900736126696652828) (lf 8265006131814288850990) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 139103053766813) (lf 1099000915765919782) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 9003056024455457079316) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 7674737340853250474026) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772278987) (lf 9150539936938691559502) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 972885284470063172) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3473761) (lf 8560280145480326545468) (lf 5301985295)) (node (lf 131403384971431) (lf 7600842277067709333544) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150803) (lf 1004406080392364044) (lf 14430150803) (lf 14430150803)) (node (lf 2056435) (lf 6051198665889813790732) (lf 2056435) (lf 2056435))) (node (node (lf 14429905047) (lf 94568939651116) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 837764096207568940) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526963769429) (lf 1004400584444756004) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255135803) (lf 9002758786880050085908) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826977) (lf 7822203192758487072784) (lf 1826977) (lf 1826977)) (node (lf 16980091053) (lf 7822257256844736544822) (lf 16980091053) (lf 16980091053)) (node (lf 1843423) (lf 1044940128319766570) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 7674647265562168016932) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 9002947954557074407474) (lf 13356032135)) (node (lf 127554691580068) (lf 837755300114546716) (lf 127554691580068) (lf 127554691580068)) (node (lf 14832722061) (lf 9150548947436481200212) (lf 14832722061) (lf 14832722061)) (node (lf 128108541542568) (lf 972886377539240006) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9731956877) (lf 3482023) (lf 9003056050843736145988) (lf 9731956877)) (node (lf 7583686673) (lf 837761897184313384) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076821) (lf 1004423672578670604) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641205973) (lf 6936723446222775697420) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14698127515) (lf 1117005968225271886) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 8265096202707324796972) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 990896932388569124) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227422780) (lf 972858889278521364) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6510092321) (lf 7822284257551779889168) (lf 6510092321) (lf 6510092321)) (node (lf 96718788228421268288241696) (lf 8265123229802647207990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8302034753247350751392) (lf 1044932977064927282) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3252619) (lf 8117414159328276348964) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 90119) (lf 3490077) (lf 8560280132286187012132) (lf 90119)) (node (lf 10773096719422698307588) (lf 963849492611383312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 118211393151111) (lf 7896134310629814681664) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990819) (lf 127550328922168) (lf 1990819) (lf 1990819))) (node (node (lf 7453250302387237781643) (lf 3293515) (lf 1098987168514752568) (lf 7453250302387237781643)) (node (lf 1417261) (lf 8043744272225569259548) (lf 1417261) (lf 1417261)) (node (lf 131405666967751) (lf 9298167939321234718810) (lf 131405666967751) (lf 131405666967751)) (node (lf 1876141) (lf 972891881539829840) (lf 1876141) (lf 1876141))) (node (node (lf 10182981046450943836164) (lf 3359103) (lf 9003056061838852423768) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 8265105207707556298792) (lf 12550824083) (lf 12550824083)) (node (lf 121510599237781) (lf 1004406080929234964) (lf 121510599237781) (lf 121510599237781)) (node (lf 9150697582724241866934) (lf 8560136003903971360780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 9297861653864642740240) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 7822239238048180518958) (lf 1548349) (lf 1548349)) (node (lf 53332555767837) (lf 936853736994242598) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 9002902902068126203924) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 9002947947960004640806) (lf 1409392645)) (node (lf 100617059377319) (lf 8043537106642709839900) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159889) (lf 8265123235300205346880) (lf 7047159889) (lf 7047159889)) (node (lf 16443547845) (lf 1044940129527726140) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743109) (lf 3359067) (lf 7674737350748855124028) (lf 95117487743109)) (node (lf 11611234445) (lf 7084324435803647606824) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434513) (lf 1004393985764278284) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584161873) (lf 1098997069152944216) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 783718705078321192) (lf 1237015) (lf 1237015)) (node (lf 16443023509) (lf 8264925065921484406828) (lf 16443023509) (lf 16443023509)) (node (lf 16577650887) (lf 990896931314827284) (lf 16577650887) (lf 16577650887)) (node (lf 141303956283609) (lf 738671706507608084) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 778273) (lf 6862963493724590800912) (lf 778273) (lf 778273)) (node (lf 139101174472891) (lf 8265069182209072152622) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980386013) (lf 882810541734133802) (lf 16980386013) (lf 16980386013)) (node (lf 2056383) (lf 7674593222366639472676) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3522871) (lf 8117540263416377835562) (lf 1105927)) (node (lf 57727112241189) (lf 9297933718055750565916) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 9150548944137946316878) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 990899676537126980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892722831) (lf 3162467) (lf 8560181070686570725444) (lf 13892722831)) (node (lf 1071961176664260750) (lf 9150368779262130241576) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309248215) (lf 891817738975625228) (lf 16309248215) (lf 16309248215)) (node (lf 68727597867093) (lf 7674512144379207122956) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1319061) (lf 1008901984982138926) (lf 1319061) (lf 1319061)) (node (lf 855784546461073558) (lf 7896071249239915102252) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 882810541331480612) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980598971) (lf 7969759133148945661972) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826971) (lf 783705507516235792) (lf 1826971) (lf 1826971)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 860290894866645042) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 846766893926121508) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1187973) (lf 3227973) (lf 936852081955274808) (lf 1187973)) (node (lf 90068884478223274941366282) (lf 7822284264148849655836) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027366541) (lf 1008922872280514644) (lf 14027366541) (lf 14027366541)) (node (lf 1925227) (lf 1004423676470984774) (lf 1925227) (lf 1925227))) (node (node (lf 14027071633) (lf 3309941) (lf 9002947965552190685254) (lf 14027071633)) (node (lf 4362444817) (lf 7822284270745919422504) (lf 4362444817) (lf 4362444817)) (node (lf 64327672045637) (lf 1098983321835044876) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 7305676342096147333132) (lf 16980549845) (lf 16980549845))) (node (node (lf 14698111115) (lf 116555749425219) (lf 14698111115) (lf 14698111115)) (node (lf 32439015923739) (lf 8043744281021662281772) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 1098983323445657636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 7231970434992514236436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 15100813469) (lf 864770300809052176) (lf 15100813469) (lf 15100813469)) (node (lf 140750441922720) (lf 9298276005921082507318) (lf 140750441922720) (lf 140750441922720)) (node (lf 843877) (lf 105015977410616) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 882796790993584166) (lf 1106053)) (node (lf 10773348923200854310916) (lf 9298140877041540218896) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457663250566) (lf 9298086860234290741312) (lf 126457663250566) (lf 126457663250566)) (node (lf 7047258181) (lf 882808887433527356) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3440975) (lf 1098992666072973368) (lf 24740957921293)) (node (lf 33538124898341) (lf 981870488190664732) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532684431) (lf 1135030259722092640) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 1004423677142073424) (lf 7584211023) (lf 7584211023))) (node (node (lf 1243039678521843716) (lf 3506559) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 133602945163411) (lf 8265123222106065813544) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206549) (lf 891817739512496148) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528305946681) (lf 8117450174931155845132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103914386137229) (lf 6862945479326081286160) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 7822257252446690033710) (lf 33539064438813) (lf 33539064438813)) (node (lf 12839366271999406669852) (lf 1004421475300212774) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007711) (lf 8117504222524730900500) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 9002812842170206535722) (lf 4630683653)) (node (lf 100617059360903) (lf 9297915703657241051164) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 9298167925027583557696) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 891820484734795844) (lf 7047274567) (lf 7047274567))) (node (node (lf 11611021453) (lf 3178845) (lf 7674755365147364638780) (lf 11611021453)) (node (lf 12684992653) (lf 8043555127638289121320) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192721) (lf 860285394758287372) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986896947) (lf 1044956066809110620) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237139) (lf 954855490918711336) (lf 1237139) (lf 1237139)) (node (lf 134152365310100) (lf 7084369473998944649260) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777753) (lf 1044916484390510612) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284712) (lf 7969732111551181389844) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 188431) (lf 7895981161854204739600) (lf 188431) (lf 188431)) (node (lf 103916399599773) (lf 963865985285799982) (lf 103916399599773) (lf 103916399599773)) (node (lf 14832803997) (lf 891806191083634730) (lf 14832803997) (lf 14832803997)) (node (lf 1958111) (lf 765702100364902436) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1171591) (lf 3359035) (lf 8560136024794692288562) (lf 1171591)) (node (lf 3825541157) (lf 8264925057125391384604) (lf 3825541157) (lf 3825541157)) (node (lf 14027415749) (lf 9298140911126400680014) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642281) (lf 1044957722250641476) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13892706439) (lf 3342691) (lf 8117504248913009967172) (lf 13892706439)) (node (lf 4362461229) (lf 7822239234749645635624) (lf 4362461229) (lf 4362461229)) (node (lf 133055538446548) (lf 909804096918732812) (lf 133055538446548) (lf 133055538446548)) (node (lf 139104933028083) (lf 738667308461096972) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118757994446996) (lf 102265521045562) (lf 118757994446996) (lf 118757994446996)) (node (lf 9076653868811560468630) (lf 9150449846254446313516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 891802892548751396) (lf 15101272279) (lf 15101272279)) (node (lf 16846250171) (lf 7674647256766074994708) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564815) (lf 7822239221555506102288) (lf 1564815) (lf 1564815)) (node (lf 516143) (lf 7896134305132256542774) (lf 516143) (lf 516143)) (node (lf 106390194929471084095537184) (lf 1004411580500721714) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17249050817) (lf 972867685371543588) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 92368641507460) (lf 3162439) (lf 1098981670956531768) (lf 92368641507460)) (node (lf 129204361732267) (lf 9150449837458353291292) (lf 129204361732267) (lf 129204361732267)) (node (lf 1810629) (lf 1135023662652325972) (lf 1810629) (lf 1810629)) (node (lf 1958123) (lf 1098987168514957382) (lf 1958123) (lf 1958123))) (node (node (lf 3422773267) (lf 3424633) (lf 9003002008747719229510) (lf 3422773267)) (node (lf 7583834153) (lf 864783494948585512) (lf 7583834153) (lf 7583834153)) (node (lf 12544308438262711230484) (lf 738671709124853780) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8121147479) (lf 9002812825677532119052) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537050976269) (lf 119857707090010) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648939) (lf 8265123224305089069100) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003542139035) (lf 860285396503117862) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050869) (lf 7969840197942238478356) (lf 17249050869) (lf 17249050869))) (node (node (lf 12953329809) (lf 7896134284241535614992) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 8265006138411358617658) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 108864469516344) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 7674737337554715590692) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 1044926379994841126) (lf 1138823)) (node (lf 11611185285) (lf 1116971880479064080) (lf 11611185285) (lf 11611185285)) (node (lf 5973270597) (lf 954868681635692608) (lf 5973270597) (lf 5973270597)) (node (lf 6778560549) (lf 909830485197799484) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887652997286160605194) (lf 3490133) (lf 1044956066809086008) (lf 9887652997286160605194)) (node (lf 3020201997) (lf 9150593952646429409308) (lf 3020201997) (lf 3020201997)) (node (lf 8781650092566125265038) (lf 860268902083624972) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449731119) (lf 1098992666073096272) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 819744752043212816) (lf 10537312403) (lf 10537312403)) (node (lf 12685041813) (lf 9298167911833444024360) (lf 12685041813) (lf 12685041813)) (node (lf 12618104422856315822150) (lf 909808494965243924) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955258445950812216) (lf 8560181039900245147660) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6936696433977169445004) (lf 7895963147455695224848) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311917) (lf 7600923345159537033262) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103322218715) (lf 1044940128051331110) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 8560262109091584475156) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1351813) (lf 3195187) (lf 7305757423382114566186) (lf 1351813)) (node (lf 6715398561535624495238) (lf 7084324429206577840156) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 7896161339924160348238) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 9002947960054632546364) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 9297933724652820332584) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 76972189745164) (lf 15101206673) (lf 15101206673)) (node (lf 2007283) (lf 1099000919389798492) (lf 2007283) (lf 2007283))) (node (node (lf 12282159251) (lf 1116985077504344104) (lf 12282159251) (lf 12282159251)) (node (lf 31339772796951) (lf 819749697698054188) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510288983) (lf 1099000914557960212) (lf 6510288983) (lf 6510288983)) (node (lf 1153058410180968664) (lf 6936723450620822208532) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1319067) (lf 9297933711458680799248) (lf 1319067) (lf 1319067)) (node (lf 12953559197) (lf 9298167915131978907694) (lf 12953559197) (lf 12953559197)) (node (lf 794719) (lf 972882534281707562) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 7674611236765148987428) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 7674737345251296985138) (lf 11208351879)) (node (lf 11342766245) (lf 9150404801462079504412) (lf 11342766245) (lf 11342766245)) (node (lf 14832722117) (lf 1117005965339525198) (lf 14832722117) (lf 14832722117)) (node (lf 136904835915945) (lf 909835982755938374) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973581) (lf 3375473) (lf 8560262135479863541828) (lf 1140973581)) (node (lf 3154452497) (lf 9150404808059149271080) (lf 3154452497) (lf 3154452497)) (node (lf 133055538446482) (lf 972882532268441612) (lf 133055538446482) (lf 133055538446482)) (node (lf 16443662549) (lf 7674584201973245181964) (lf 16443662549) (lf 16443662549))) (node (node (lf 6107389979) (lf 105564055928896) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023593) (lf 927836088755142700) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 936853736860024868) (lf 16711885013) (lf 16711885013)) (node (lf 68727329235005) (lf 882786895388934164) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 4362346525) (lf 7084387473004291375120) (lf 4362346525) (lf 4362346525)) (node (lf 1564847) (lf 9150539923744552026166) (lf 1564847) (lf 1564847)) (node (lf 141302345474209) (lf 1004421476105519154) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157563659344150720) (lf 7231970443788607258660) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 5033517067) (lf 3375433) (lf 972885277557686328) (lf 5033517067)) (node (lf 102816082649227) (lf 8265069172313467502620) (lf 102816082649227) (lf 102816082649227)) (node (lf 990906280788394124) (lf 9150566962934502342742) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943787) (lf 972888576562495562) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220755) (lf 3539321) (lf 8117540284307098763344) (lf 1220755)) (node (lf 1466419) (lf 8265069178910537269288) (lf 1466419) (lf 1466419)) (node (lf 14564368533) (lf 860280997248581652) (lf 14564368533) (lf 14564368533)) (node (lf 16712130791) (lf 936825693676175372) (lf 16712130791) (lf 16712130791))) (node (node (lf 85835946946058649289785356) (lf 6198808649475800924176) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 1008900882047959084) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 860290894061338662) (lf 1810525) (lf 1810525)) (node (lf 17249050813) (lf 7674728321559367811092) (lf 17249050813) (lf 17249050813))) (node (node (lf 319523) (lf 7896161305839299887120) (lf 319523) (lf 319523)) (node (lf 125358554259588) (lf 8265069188806141919290) (lf 125358554259588) (lf 125358554259588)) (node (lf 1925349) (lf 114362027737144) (lf 1925349) (lf 1925349)) (node (lf 3490065) (lf 7674755351953225105444) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 90117) (lf 3293461) (lf 8117540260117842952228) (lf 90117)) (node (lf 1400995) (lf 9298113855443775946768) (lf 1400995) (lf 1400995)) (node (lf 5839052807) (lf 1135009369001164858) (lf 5839052807) (lf 5839052807)) (node (lf 1892515) (lf 120959097602104) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3195211) (lf 936857579513495608) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 8265096193911231774748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100949364644900102929432590) (lf 1117010363386036310) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925293) (lf 1044946171204460618) (lf 1925293) (lf 1925293))) (node (node (lf 1466515) (lf 3416479) (lf 9003056057440805912656) (lf 1466515)) (node (lf 12550856883) (lf 954855487496159272) (lf 12550856883) (lf 12550856883)) (node (lf 14295802005) (lf 122605479067668) (lf 14295802005) (lf 14295802005)) (node (lf 16577781975) (lf 7305757406889440149516) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186389) (lf 7822122127965194256400) (lf 103914386186389) (lf 103914386186389)) (node (lf 9224227824150620029082) (lf 9298276000423524368428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 891803992060379174) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345000124) (lf 7674737328758622568468) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335443) (lf 3211559) (lf 8560172046994641551398) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 6862945485923151052828) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5973352517) (lf 963875880890449984) (lf 5973352517) (lf 5973352517)) (node (lf 2007269) (lf 990896933999181884) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049483) (lf 3539287) (lf 7969876248729490063420) (lf 95118293049483)) (node (lf 11611234469) (lf 6420241649148895789096) (lf 11611234469) (lf 11611234469)) (node (lf 5436465169) (lf 1004392886252634124) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 1044953873624399960) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295408773) (lf 89619862257680) (lf 14295408773) (lf 14295408773)) (node (lf 12684927125) (lf 6862972516317008347180) (lf 12684927125) (lf 12684927125)) (node (lf 14564384919) (lf 972882532805312532) (lf 14564384919) (lf 14564384919)) (node (lf 136905775554777) (lf 8560262104693537964044) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 8117414157133615890572) (lf 9297915697060171284496) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559227) (lf 864786793483468846) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 860285396771553322) (lf 15101305045) (lf 15101305045)) (node (lf 2056439) (lf 747687701855387684) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 8117504234619358806058) (lf 11074183301)) (node (lf 1384489) (lf 8264916049926136627228) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 8043744299713359953998) (lf 13893197963) (lf 13893197963)) (node (lf 16577781959) (lf 972885278027612228) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731956875) (lf 3490145) (lf 9003056046445689634876) (lf 9731956875)) (node (lf 131403384971407) (lf 7822203205952626606120) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309248213) (lf 882810539720867852) (lf 16309248213) (lf 16309248213)) (node (lf 16846315699) (lf 666609714423037964) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237141) (lf 94565516730412) (lf 1237141) (lf 1237141)) (node (lf 93696104730989123407757334) (lf 9150422824656682041388) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 105014366765092) (lf 8120901717) (lf 8120901717)) (node (lf 16980599027) (lf 765693304271880212) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269911) (lf 7895990169053459496976) (lf 1269911) (lf 1269911)) (node (lf 16980091037) (lf 9150422830154240180278) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 1098983323848310826) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 7969795170742057713700) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1187975) (lf 3522881) (lf 9002983983354093436978) (lf 1187975)) (node (lf 1400875) (lf 9150422815860589019164) (lf 1400875) (lf 1400875)) (node (lf 1663117) (lf 8265123246295321624660) (lf 1663117) (lf 1663117)) (node (lf 1117020816129425576) (lf 1004421477447696454) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 14026940559) (lf 3506545) (lf 7969930297422576746566) (lf 14026940559)) (node (lf 4362444841) (lf 9150422822457658785832) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610181) (lf 1044940126306500620) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712114405) (lf 765688906225369100) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627475) (lf 1008922875703066708) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 954857686519414828) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 990882084351082532) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020088513050675216444) (lf 990873288056438804) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1319069) (lf 7896071233846752313360) (lf 1319069) (lf 1319069)) (node (lf 106115624304800) (lf 9150566945342316298294) (lf 106115624304800) (lf 106115624304800)) (node (lf 9445746397716005191840) (lf 1044957721042681906) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260675) (lf 8560136017098110894116) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3522845) (lf 9003056033251550101540) (lf 155655)) (node (lf 10773348923201055662114) (lf 8265123208911926280208) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 127007486173319) (lf 8265069192104676802624) (lf 127007486173319) (lf 127007486173319)) (node (lf 1089999768121016482) (lf 134153237332024) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 1155085) (lf 3342667) (lf 972888576092618808) (lf 1155085)) (node (lf 3020251173) (lf 8265105201110486532124) (lf 3020251173) (lf 3020251173)) (node (lf 114912858267791) (lf 1117012562409291866) (lf 114912858267791) (lf 114912858267791)) (node (lf 2072749) (lf 972891875097378896) (lf 2072749) (lf 2072749))) (node (node (lf 1243039678521843730) (lf 3383707) (lf 9003056064037875679324) (lf 1243039678521843730)) (node (lf 16308986035) (lf 963862686750916648) (lf 16308986035) (lf 16308986035)) (node (lf 134704738771141) (lf 882810540257738772) (lf 134704738771141) (lf 134704738771141)) (node (lf 2039929) (lf 7305793435686459179020) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 6346436645261274316816) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026797) (lf 819750797209681966) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 936839988334166054) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 7969903248337021779988) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 8560262118987189125158) (lf 2483134469)) (node (lf 96218610196615) (lf 8264898035527627112476) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101532535098593296452) (lf 981890279399964736) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16443547813) (lf 1098983325056270396) (lf 16443547813) (lf 16443547813))) (node (node (lf 9731940485) (lf 3391835) (lf 7969885255928744820796) (lf 9731940485)) (node (lf 103915460010125) (lf 7600833269868454576168) (lf 103915460010125) (lf 103915460010125)) (node (lf 7584096337) (lf 860280996711710732) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323209296) (lf 1098997064119607384) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691175955) (lf 819747502097350696) (lf 3691175955) (lf 3691175955)) (node (lf 103366039732372) (lf 783720900679024684) (lf 103366039732372) (lf 103366039732372)) (node (lf 14430036119) (lf 990873288258060308) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238745) (lf 6936714443421567451156) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 221207) (lf 7084324422609508073488) (lf 221207) (lf 221207)) (node (lf 12685107373) (lf 927837188266770478) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 882798991828877354) (lf 15101304989) (lf 15101304989)) (node (lf 2023663) (lf 7969741127546529169444) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 1098976173398360114) (lf 2617368583)) (node (lf 3825541159) (lf 6862972507520915324956) (lf 3825541159) (lf 3825541159)) (node (lf 120410416439435) (lf 9298122896727891165262) (lf 120410416439435) (lf 120410416439435)) (node (lf 1908841) (lf 1004423676336767044) (lf 1908841) (lf 1908841))) (node (node (lf 11745222795) (lf 3195235) (lf 9002902928456405270596) (lf 11745222795)) (node (lf 1071961176664227982) (lf 9297942731852075089960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602643) (lf 891789698409218060) (lf 14698602643) (lf 14698602643)) (node (lf 13724918087124272316500) (lf 7969660049559096819724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14563942549) (lf 95668451278894) (lf 14563942549) (lf 14563942549)) (node (lf 1107989974220161190) (lf 8043645201829859950636) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136903762043093) (lf 882795693293994020) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846315739) (lf 9002776801278559600660) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237135) (lf 9150368766067990708240) (lf 1237135) (lf 1237135)) (node (lf 532543) (lf 864791191529979958) (lf 532543) (lf 532543)) (node (lf 53332555800657) (lf 882810542271004722) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657838145) (lf 882795691481956388) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11342585989) (lf 3260741) (lf 972880879511109688) (lf 11342585989)) (node (lf 90068884532266470469812234) (lf 7896071240443822080028) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810641) (lf 9150593983432754987092) (lf 1810641) (lf 1810641)) (node (lf 7449960491) (lf 1044943978019749958) (lf 7449960491) (lf 7449960491))) (node (node (lf 936836693155233932) (lf 3252619) (lf 8117540278809540624454) (lf 936836693155233932)) (node (lf 7583834157) (lf 7896071247040891846696) (lf 7583834157) (lf 7583834157)) (node (lf 51132995510293) (lf 1098955282677751820) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 7674611223571009454092) (lf 16443547861) (lf 16443547861))) (node (node (lf 14698373275) (lf 1008923975214694486) (lf 14698373275) (lf 14698373275)) (node (lf 67623924949035) (lf 8265105209906579554348) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853195) (lf 1098968476817285156) (lf 14832853195) (lf 14832853195)) (node (lf 16980599005) (lf 7305757411287486660628) (lf 16980599005) (lf 16980599005))) (node (node (lf 1319057) (lf 9150449830861283524624) (lf 1319057) (lf 1319057)) (node (lf 565315) (lf 7600923351756606799930) (lf 565315) (lf 565315)) (node (lf 876645) (lf 107764957872184) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 7969876235535350530084) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 936839987327336486) (lf 1138821)) (node (lf 11611218085) (lf 1008885488885170192) (lf 11611218085) (lf 11611218085)) (node (lf 126458200121478) (lf 7896161332227578953792) (lf 126458200121478) (lf 126458200121478)) (node (lf 7047258149) (lf 1004410481660166204) (lf 7047258149) (lf 7047258149))) (node (node (lf 80999653353768227677749252) (lf 3457359) (lf 990910671452045368) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 9150566931048665137180) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 107764958093380) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 1044949475577888848) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537312403) (lf 734172510832263184) (lf 10537312403) (lf 10537312403)) (node (lf 133603213598867) (lf 981877085260431400) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 891794096455729172) (lf 134704470204565) (lf 134704470204565)) (node (lf 66527500640313) (lf 8560172032700990390284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572181645) (lf 7084306408210998558736) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 8264979110216524578862) (lf 68723570860077) (lf 68723570860077)) (node (lf 12839492374438441861148) (lf 990896932522786854) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974943) (lf 8560226080294565445652) (lf 974943) (lf 974943)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 936842186350592042) (lf 4630814725)) (node (lf 127005875364007) (lf 6420241642551826022428) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 1116998268758130752) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537246853) (lf 3195229) (lf 8560199080687033729084) (lf 10537246853)) (node (lf 846771849111306380) (lf 8264916056523206393896) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206735) (lf 801717705861644300) (lf 15101206735) (lf 15101206735)) (node (lf 8255332403) (lf 1044957723861254236) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237127) (lf 954855485616971816) (lf 1237127) (lf 1237127)) (node (lf 134153036398740) (lf 7600878308063751618604) (lf 134153036398740) (lf 134153036398740)) (node (lf 53332287348821) (lf 1044957719029415956) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058410315284696) (lf 8560027921910960783380) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 778263) (lf 8264916043329066860560) (lf 778263) (lf 778263)) (node (lf 139100906021037) (lf 8265123225404600696878) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353181) (lf 909820589593149482) (lf 16980353181) (lf 16980353181)) (node (lf 1958079) (lf 6936741473815424745508) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1237127) (lf 3506491) (lf 9002857882564526833714) (lf 1237127)) (node (lf 7046766629) (lf 783712104586002460) (lf 7046766629) (lf 7046766629)) (node (lf 14832771275) (lf 1008919573745631310) (lf 14832771275) (lf 14832771275)) (node (lf 7584161833) (lf 1098986074036666436) (lf 7584161833) (lf 7584161833))) (node (node (lf 13892968591) (lf 3178857) (lf 8560226106682844512324) (lf 13892968591)) (node (lf 3154485265) (lf 7896026211044618059816) (lf 3154485265) (lf 3154485265)) (node (lf 119861130461330) (lf 936853735249412108) (lf 119861130461330) (lf 119861130461330)) (node (lf 136905641320661) (lf 6936714439023520940044) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269787) (lf 927847087293972544) (lf 1269787) (lf 1269787)) (node (lf 35737953558569) (lf 9298023798844391161900) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711885015) (lf 1004411579561197604) (lf 16711885015) (lf 16711885015)) (node (lf 16846119099) (lf 7969795161945964691476) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826959) (lf 8264961079325340647440) (lf 1826959) (lf 1826959)) (node (lf 1581247) (lf 8265069186607118663734) (lf 1581247) (lf 1581247)) (node (lf 106390194929471084095471648) (lf 936853737799548978) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249018081) (lf 990882084149461028) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1138699) (lf 3211591) (lf 891820483057057848) (lf 1138699)) (node (lf 102815948431499) (lf 9298023790048298139676) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832672909) (lf 9298276022413756923988) (lf 14832672909) (lf 14832672909)) (node (lf 2056427) (lf 1099000917913403462) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 3449251) (lf 9003056051943247773766) (lf 10134659219)) (node (lf 7583637521) (lf 9150449844055423057960) (lf 7583637521) (lf 7583637521)) (node (lf 14832836821) (lf 1004392886789505044) (lf 14832836821) (lf 14832836821)) (node (lf 8121147447) (lf 846753699786588172) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237020685) (lf 123156241973344) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648923) (lf 981879284283686956) (lf 103916399648923) (lf 103916399648923)) (node (lf 16846119115) (lf 1004400584578973734) (lf 16846119115) (lf 16846119115)) (node (lf 141304224719069) (lf 8117414150532183326740) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15100813457) (lf 8265069165716397735952) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565910645915652) (lf 864793390553235514) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942187) (lf 108858027065400) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 7969885242734605287460) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 1098969576328593446) (lf 1204359)) (node (lf 15369347237) (lf 1134986279256981520) (lf 15369347237) (lf 15369347237)) (node (lf 7047012421) (lf 9150539929242110165056) (lf 7047012421) (lf 7047012421)) (node (lf 1908965) (lf 936853738470637628) (lf 1908965) (lf 1908965))) (node (node (lf 9887652997285959254020) (lf 3359063) (lf 1098999263142838328) (lf 9887652997285959254020)) (node (lf 4094009357) (lf 9298167905236374257692) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092016033906830) (lf 666609717040283660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1099000918584492112) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537312389) (lf 837759150552727568) (lf 10537312389) (lf 10537312389)) (node (lf 16443220147) (lf 1116985074618597416) (lf 16443220147) (lf 16443220147)) (node (lf 12617996333166656798742) (lf 1004413777510744084) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 113643491687329514818043960) (lf 7969930265536739541004) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8117288054694580748428) (lf 8043537100045640073232) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723839311901) (lf 7822284274044454305838) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853205) (lf 1044926379995160614) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 9002983966861419020308) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1613957) (lf 3227955) (lf 7674692304856976687146) (lf 1613957)) (node (lf 8486322024707362447522) (lf 7600833263271384809500) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 8043735292514105196622) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15638257863) (lf 936856487451033668) (lf 15638257863) (lf 15638257863))) (node (node (lf 1171471) (lf 3375457) (lf 8117540273311982485564) (lf 1171471)) (node (lf 7449468967) (lf 6715398561528040243240) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751184) (lf 122604942196748) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662515) (lf 1099005865245966440) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 864785697394393132) (lf 14429642899) (lf 14429642899)) (node (lf 30239992635415) (lf 9150404810258172526636) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769431) (lf 860278799299035172) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 7674593213570546450452) (lf 2056315) (lf 2056315))) (node (node (lf 1319063) (lf 6715398548333900709904) (lf 1319063) (lf 1319063)) (node (lf 16980123837) (lf 1116988373153480750) (lf 16980123837) (lf 16980123837)) (node (lf 778331) (lf 990896932791222314) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 8560054952304818077732) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 9002902918560800620594) (lf 13355835527)) (node (lf 128104447402149) (lf 9297978754052024352796) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663173) (lf 8043744303011894837332) (lf 1663173) (lf 1663173)) (node (lf 136904835899561) (lf 936857586962661446) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 2214731789) (lf 3408241) (lf 9002983993249698086980) (lf 2214731789)) (node (lf 7583686697) (lf 9297978760649094119464) (lf 7583686697) (lf 7583686697)) (node (lf 1744981) (lf 972854491702034444) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 7969732107153134878732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537361555) (lf 1135012670153392192) (lf 10537361555) (lf 10537361555)) (node (lf 1405158271937331240) (lf 9150512896649229615148) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16711950553) (lf 936838888822538276) (lf 16711950553) (lf 16711950553)) (node (lf 14020102025499227619420) (lf 891794094777892884) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6509830173) (lf 837748703044780048) (lf 6509830173) (lf 6509830173)) (node (lf 1581121) (lf 9298113876334496874550) (lf 1581121) (lf 1581121)) (node (lf 141302345441489) (lf 990896933328093234) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162371) (lf 7305757420083579682852) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3424585) (lf 990899676335603768) (lf 9597722763)) (node (lf 129204361715851) (lf 927827292662120476) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 9298140915524447191126) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 990902981514461258) (lf 16846250155) (lf 16846250155))) (node (node (lf 12013723795) (lf 3187075) (lf 8560262142076933308496) (lf 12013723795)) (node (lf 11289668611578869858322) (lf 927833889731887144) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14832804037) (lf 1004396185324437524) (lf 14832804037) (lf 14832804037)) (node (lf 16712130775) (lf 972854491232010252) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127537679366701088780) (lf 6346382602065745772560) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 9150593961442522431532) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 882810541465698342) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549853) (lf 7969876226739257507860) (lf 16980549853) (lf 16980549853))) (node (node (lf 352291) (lf 8043735258429244735504) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 954865383100809274) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 114355585286200) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7969930278730879074340) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 8560262117887677497380) (lf 155653)) (node (lf 1466531) (lf 8043744265628499492880) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 9298276008120105762874) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 122610311200824) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3244363) (lf 972886377069330488) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 954848890426392604) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858300615) (lf 1008926170815397978) (lf 114912858300615) (lf 114912858300615)) (node (lf 2072805) (lf 1044957722653294666) (lf 2072805) (lf 2072805))) (node (node (lf 1220629) (lf 3506557) (lf 8560280160873489334360) (lf 1220629)) (node (lf 12282388627) (lf 9150539916047970631720) (lf 12282388627) (lf 12282388627)) (node (lf 16443416725) (lf 860290892853379092) (lf 16443416725) (lf 16443416725)) (node (lf 16577781943) (lf 7674692288364302270476) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150619963546) (lf 6863008546213539004462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 1004411579695415334) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056891) (lf 7969885233938512265236) (lf 1056891) (lf 1056891)))) (node (node (node (lf 729663413244969092) (lf 3227943) (lf 8560181054193896308774) (lf 729663413244969092)) (node (lf 88859811084653856798556166) (lf 7084306414808068325404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047094341) (lf 9150548936441364922432) (lf 7047094341) (lf 7047094341)) (node (lf 1876165) (lf 990895278490615868) (lf 1876165) (lf 1876165))) (node (node (lf 10537246859) (lf 3211609) (lf 8117450201319434911804) (lf 10537246859)) (node (lf 103915460059277) (lf 6715389554328785485864) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192783) (lf 860278797688422412) (lf 62128917192783) (lf 62128917192783)) (node (lf 1076488969238724782) (lf 1044953867785855064) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1745045) (lf 1134996725959720976) (lf 1745045) (lf 1745045)) (node (lf 16443220133) (lf 7084333445201925619756) (lf 16443220133) (lf 16443220133)) (node (lf 135804250415303) (lf 972858889748545556) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 8560280119092047478796) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270359) (lf 6420241635954756255760) (lf 270359) (lf 270359)) (node (lf 106115557187757) (lf 9150449847353957941294) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218709) (lf 105014769418282) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056431) (lf 6936723459416915230756) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 8560226092389193351210) (lf 13221666949)) (node (lf 2751782949) (lf 774704905331245084) (lf 2751782949) (lf 2751782949)) (node (lf 15772377291) (lf 8265105228598277226574) (lf 15772377291) (lf 15772377291)) (node (lf 16577781927) (lf 1004421477313478724) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956871) (lf 3514795) (lf 7674737355146901635140) (lf 9731956871)) (node (lf 855780147877691534) (lf 8264925063722461151272) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14698586259) (lf 882782499154460684) (lf 14698586259) (lf 14698586259)) (node (lf 1990835) (lf 6936642381429482881036) (lf 1990835) (lf 1990835))) (node (node (lf 14563860629) (lf 1135001675037114412) (lf 14563860629) (lf 14563860629)) (node (lf 100617327796375) (lf 7600923344060025405484) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 122606552809508) (lf 8120967257) (lf 8120967257)) (node (lf 16980599019) (lf 6936741465019331723284) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269903) (lf 8043564121643404345360) (lf 1269903) (lf 1269903)) (node (lf 139100905906333) (lf 9297996782744185028662) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827031) (lf 105015306289202) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 8560090981101837107236) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11342585991) (lf 3547567) (lf 9003001997752602951730) (lf 11342585991)) (node (lf 32438747504683) (lf 9297996768450533867548) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832771269) (lf 981901274516242516) (lf 14832771269) (lf 14832771269)) (node (lf 136355080093864) (lf 990900782491205702) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 10805715085) (lf 3178869) (lf 8117504250012521594950) (lf 10805715085)) (node (lf 3020234769) (lf 9297996775047603634216) (lf 3020234769) (lf 3020234769)) (node (lf 48933972254741) (lf 1044912086343999500) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114389) (lf 6936741460621285212172) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698111123) (lf 116555749425187) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487963) (lf 9150539918246993887276) (lf 33539064487963) (lf 33539064487963)) (node (lf 67626072629275) (lf 1004423674189283364) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025498824769596) (lf 1044916484390191124) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10805813393) (lf 8043645186436697161744) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231151776) (lf 9150593966940080570422) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005126304) (lf 1098983324385181746) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3285391) (lf 9002857874867945439268) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 9002812839971183280166) (lf 155659)) (node (lf 88255274378863047984037892) (lf 981863891120898064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 126458200178887) (lf 927847083871420480) (lf 126458200178887) (lf 126458200178887)) (node (lf 1876069) (lf 134155384815672) (lf 1876069) (lf 1876069))) (node (node (lf 15944059559947) (lf 3359055) (lf 972891874627551288) (lf 15944059559947)) (node (lf 4094009387) (lf 9298122869240100470812) (lf 4094009387) (lf 4094009387)) (node (lf 131405532717255) (lf 1135026961187209306) (lf 131405532717255) (lf 131405532717255)) (node (lf 138554170441900) (lf 990906280049344592) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 1243039678052057092) (lf 3441023) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16308920467) (lf 9150548923247225389096) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 882786897200971796) (lf 119311307415701) (lf 119311307415701)) (node (lf 66528306077785) (lf 7674728317161321299980) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506840682645) (lf 6420223621556246741008) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026781) (lf 9150404811357684154414) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 1004417077253636134) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 9002920916466635718676) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 8560280133385698639910) (lf 4630618117)) (node (lf 127005338443943) (lf 756690506821730332) (lf 127005338443943) (lf 127005338443943)) (node (lf 1477237858288402502) (lf 1008911877164236864) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 15369543845) (lf 1098981670956818492) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 3490139) (lf 8117459208518689669180) (lf 95118293082253)) (node (lf 12684992677) (lf 7822194198753371848744) (lf 12684992677) (lf 12684992677)) (node (lf 6510223377) (lf 765688908842614796) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 1099000919121363032) (lf 1990771) (lf 1990771))) (node (node (lf 3691175943) (lf 864783498371137576) (lf 3691175943) (lf 3691175943)) (node (lf 134153036513444) (lf 9150368781461153497132) (lf 134153036513444) (lf 134153036513444)) (node (lf 16577650839) (lf 1004423673115541524) (lf 16577650839) (lf 16577650839)) (node (lf 141303956185305) (lf 7231862348601457147924) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 221199) (lf 7600833256674315042832) (lf 221199) (lf 221199)) (node (lf 12685107357) (lf 954858786031042606) (lf 12685107357) (lf 12685107357)) (node (lf 139103322218653) (lf 1004410480452206634) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023647) (lf 8117315080136474017828) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 7674692309255023198258) (lf 2617434119)) (node (lf 7046766631) (lf 7084333436405832597532) (lf 7046766631) (lf 7046766631)) (node (lf 129206509461643) (lf 8265123242996786741326) (lf 129206509461643) (lf 129206509461643)) (node (lf 8121032805) (lf 1044942878508122180) (lf 8121032805) (lf 8121032805))) (node (node (lf 13892706443) (lf 3228003) (lf 7674755369545411149892) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 6863008542915004121128) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215379) (lf 1004411577950584844) (lf 16309215379) (lf 16309215379)) (node (lf 13724936101522781798484) (lf 9002677717688710758412) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1777813) (lf 864791194952532022) (lf 1777813) (lf 1777813)) (node (lf 1107989974220161174) (lf 8265006130714777223212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564384981) (lf 1004410480049553444) (lf 14564384981) (lf 14564384981)) (node (lf 16846315707) (lf 801722101290909716) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564823) (lf 9297942718657935556624) (lf 1564823) (lf 1564823)) (node (lf 516155) (lf 9150449851752004452406) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537232) (lf 882803389875388466) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249050873) (lf 891802890870915108) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1384581) (lf 3293509) (lf 990895278289027128) (lf 1384581)) (node (lf 102816082665643) (lf 8265006121918684200988) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832771213) (lf 9298167936022699835476) (lf 14832771213) (lf 14832771213)) (node (lf 8255266859) (lf 1044943972181205062) (lf 8255266859) (lf 8255266859))) (node (node (lf 1204243) (lf 3375481) (lf 8560262136579375169606) (lf 1204243)) (node (lf 7583670289) (lf 8043645199630836695080) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045589) (lf 1099000914021089292) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 8560054939110678544396) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8043618171440365453450) (lf 117658683834454) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550665754) (lf 963864885774172204) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16846135515) (lf 1099000915631702052) (lf 16846135515) (lf 16846135515)) (node (lf 16980598973) (lf 7453331363877431509012) (lf 16980598973) (lf 16980598973))) (node (node (lf 1581217) (lf 9298023783451228373008) (lf 1581217) (lf 1581217)) (node (lf 581699) (lf 7822284280641524072506) (lf 581699) (lf 581699)) (node (lf 942181) (lf 107758515421240) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 8560172045895129923620) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 972868784883171366) (lf 1204357)) (node (lf 11342749829) (lf 9150593946049359642640) (lf 11342749829) (lf 11342749829)) (node (lf 1035945575865442438) (lf 8043735284817523802176) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7852564549) (lf 1004411581171810364) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 1044953867785797688) (lf 9887580933094851559428)) (node (lf 33538124898317) (lf 9298140883638609985564) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 120959097626716) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 1044949469739343952) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220755) (lf 774708755769425936) (lf 1220755) (lf 1220755)) (node (lf 8929061901273685835922) (lf 1008898683024703528) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834291348) (lf 1004411578487455764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445950943320) (lf 7674737324360576057356) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719730837) (lf 7600815242275805528080) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 837765195719196718) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890978005) (lf 990883183862710310) (lf 123709890978005) (lf 123709890978005)) (node (lf 909407) (lf 9002947938064399990804) (lf 909407) (lf 909407)))) (node (node (node (lf 1155205) (lf 3244337) (lf 972870983906426922) (lf 1155205)) (node (lf 127005338427527) (lf 6715389547731715719196) (lf 127005338427527) (lf 127005338427527)) (node (lf 12175328519692063694914) (lf 1135012667536048192) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 6912794663) (lf 909834889686761540) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988677) (lf 3244381) (lf 8117504244514963456060) (lf 11610988677)) (node (lf 1433647) (lf 774711502401011752) (lf 1433647) (lf 1433647)) (node (lf 14027448465) (lf 1004400582834143244) (lf 14027448465) (lf 14027448465)) (node (lf 16577896691) (lf 1098999268176199772) (lf 16577896691) (lf 16577896691))) (node (node (lf 1499287) (lf 92369916395560) (lf 1499287) (lf 1499287)) (node (lf 1499191) (lf 7822239236948668891180) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 1098983322371915796) (lf 5973401685) (lf 5973401685)) (node (lf 1121531563521933528) (lf 9002749779680795328532) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 778255) (lf 774698308261478416) (lf 778255) (lf 778255)) (node (lf 139100906021021) (lf 981880383795314734) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811344028) (lf 936853737262678058) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1827007) (lf 7231889378995314442276) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1368199) (lf 3277117) (lf 7674728338052042227762) (lf 1368199)) (node (lf 57728185999397) (lf 7084369465202851627036) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712331) (lf 9150593980134220103758) (lf 1712331) (lf 1712331)) (node (lf 8121032745) (lf 1098986069003329604) (lf 8121032745) (lf 8121032745))) (node (node (lf 7600842263877932630150) (lf 3211625) (lf 9002947964452679057476) (lf 7600842263877932630150)) (node (lf 7583686701) (lf 8264961092519480180776) (lf 7583686701) (lf 7583686701)) (node (lf 133055269994642) (lf 936825694683004940) (lf 133055269994642) (lf 133055269994642)) (node (lf 16712114419) (lf 7231862344203410636812) (lf 16712114419) (lf 16712114419))) (node (node (lf 3959660571) (lf 963875884313002048) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023607) (lf 8043708252224643252268) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930389) (lf 909832139095752740) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298289549712696230074) (lf 9002812830075578630164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627507527822) (lf 819734304535265296) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564859) (lf 8265096208204882935862) (lf 1564859) (lf 1564859)) (node (lf 106390194929471083827036192) (lf 1004417078058942514) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249018049) (lf 1044925280483213348) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2885787659) (lf 3293511) (lf 909834881834975288) (lf 2885787659)) (node (lf 129205167038635) (lf 7896134290838605381660) (lf 129205167038635) (lf 129205167038635)) (node (lf 1613965) (lf 8265123247394833252438) (lf 1613965) (lf 1613965)) (node (lf 1925323) (lf 936859779543466058) (lf 1925323) (lf 1925323))) (node (node (lf 10403094675) (lf 3473785) (lf 7969930299621600002122) (lf 10403094675)) (node (lf 7583834129) (lf 9298023796645367906344) (lf 7583834129) (lf 7583834129)) (node (lf 14564368581) (lf 860278798225293332) (lf 14564368581) (lf 14564368581)) (node (lf 7986667575) (lf 882782497342423052) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 136350381572208) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 9150566939844758159404) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698504347) (lf 105014500982822) (lf 14698504347) (lf 14698504347)) (node (lf 141304224719037) (lf 8560136008302017871892) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15101075617) (lf 927820695592353808) (lf 15101075617) (lf 15101075617)) (node (lf 15369674949) (lf 9150449853951027707962) (lf 15369674949) (lf 15369674949)) (node (lf 106994141370981130044981282) (lf 122608834625592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 8560181053094384680996) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 7674692302657953431590) (lf 1335431)) (node (lf 8412490009117514285188) (lf 6346436651858344083484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352519) (lf 9298113881832055013440) (lf 5973352519) (lf 5973352519)) (node (lf 16443580645) (lf 936852082962071612) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652997286160605188) (lf 3424599) (lf 1099005860212703288) (lf 9887652997286160605188)) (node (lf 33538124849165) (lf 1116978477548830748) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 1004384090159480844) (lf 1712209) (lf 1712209)) (node (lf 16040943791) (lf 990910678095855704) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286293) (lf 864780748316999696) (lf 1286293) (lf 1286293)) (node (lf 12013838485) (lf 1134999473396514856) (lf 12013838485) (lf 12013838485)) (node (lf 12618104422856315822102) (lf 936853735786283028) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 113643749955258445145505848) (lf 8117504218126684389388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939732) (lf 8264898028930557345808) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570745373) (lf 7896071250339426730030) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353243) (lf 1098983323579875366) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 8560280123490093989908) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 8560136020396645777450) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 7822194192156302082076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233317385788735498) (lf 8265096221399022469198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257831) (lf 936856481008582724) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154255887) (lf 3408225) (lf 8560262131081817030716) (lf 3154255887)) (node (lf 61026049810471) (lf 6862972514117985091624) (lf 61026049810471) (lf 61026049810471)) (node (lf 14698602709) (lf 860290892316508172) (lf 14698602709) (lf 14698602709)) (node (lf 2023667) (lf 1099005860212703327) (lf 2023667) (lf 2023667))) (node (node (lf 12282159239) (lf 1008900885470511148) (lf 12282159239) (lf 12282159239)) (node (lf 65424633258023) (lf 7084387488397454164012) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901719) (lf 860280998322323492) (lf 8120901719) (lf 8120901719)) (node (lf 8389615707) (lf 7969741118750436147220) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319055) (lf 6862972500923845558288) (lf 1319055) (lf 1319055)) (node (lf 106115557073053) (lf 1135002771931398190) (lf 106115557073053) (lf 106115557073053)) (node (lf 778327) (lf 990885382885965866) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 9002776810074652622884) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 9002920932959310135346) (lf 11208417415)) (node (lf 15637749927) (lf 7084387479601361141788) (lf 15637749927) (lf 15637749927)) (node (lf 13624713357) (lf 8265105231896812109908) (lf 13624713357) (lf 13624713357)) (node (lf 136355080093924) (lf 936857580520210502) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5435957261) (lf 3441009) (lf 8560280149878373056580) (lf 5435957261)) (node (lf 4362461201) (lf 7084387486198430908456) (lf 4362461201) (lf 4362461201)) (node (lf 51133264076869) (lf 990896930777956364) (lf 51133264076869) (lf 51133264076869)) (node (lf 139104933028053) (lf 8560027917512914272268) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10537361547) (lf 1008919577168183374) (lf 10537361547) (lf 10537361547)) (node (lf 1405189058262908968) (lf 7896161321232462676012) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1117015867454570708) (lf 972882533879054372) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 14020102025499227619388) (lf 909808493555810324) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 4362346513) (lf 9297996761853464100880) (lf 4362346513) (lf 4362346513)) (node (lf 4362575929) (lf 8265105215404137693238) (lf 4362575929) (lf 4362575929)) (node (lf 123709622460577) (lf 1004423675128807474) (lf 123709622460577) (lf 123709622460577)) (node (lf 3187075) (lf 7674692301558441803812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3457353) (lf 1044942872669356088) (lf 10403029131)) (node (lf 129205167022219) (lf 9150512887853136592924) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523139655) (lf 1008923971792142422) (lf 44535523139655) (lf 44535523139655)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237139) (lf 3219847) (lf 9002983999846767853648) (lf 1237139)) (node (lf 11289920815357227327522) (lf 9298086847040151207976) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16443482325) (lf 860285395295158292) (lf 16443482325) (lf 16443482325)) (node (lf 16712130743) (lf 990868890009927692) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663781805736280084) (lf 6420169578360718196752) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 9298167914032467279916) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057755) (lf 882796792805621798) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549821) (lf 8117450179329202356244) (lf 16980549821) (lf 16980549821))) (node (node (lf 417827) (lf 8265096187314162008080) (lf 417827) (lf 417827)) (node (lf 5839118407) (lf 8265105217603160948794) (lf 5839118407) (lf 5839118407)) (node (lf 1876131) (lf 122609505796152) (lf 1876131) (lf 1876131)) (node (lf 3195157) (lf 8117504231320823922724) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286725) (lf 3391773) (lf 9002983975657512042532) (lf 286725)) (node (lf 1351717) (lf 8265105194513416765456) (lf 1351717) (lf 1351717)) (node (lf 127008023109831) (lf 7822347334334842257472) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 127556167467064) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3260747) (lf 1044943972181000248) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 9298113862040845713436) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 9150593986731289870426) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980418733) (lf 1098989367538212938) (lf 16980418733) (lf 16980418733))) (node (node (lf 1243008891726479364) (lf 3539325) (lf 9003002018643323879512) (lf 1243008891726479364)) (node (lf 16308953267) (lf 9298113868637915480104) (lf 16308953267) (lf 16308953267)) (node (lf 134705007239381) (lf 846758100181942292) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577650871) (lf 7969840193544191967244) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186381) (lf 702640714223419408) (lf 103914386186381) (lf 103914386186381)) (node (lf 9224227823600260169882) (lf 7084369475098456277038) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 909832139229970470) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056887) (lf 8560181044298291658772) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3309863) (lf 8560226090190170095654) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 7822176177757792567324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047159877) (lf 9298122889031309770816) (lf 7047159877) (lf 7047159877)) (node (lf 1876133) (lf 1004423675799896124) (lf 1876133) (lf 1876133))) (node (node (lf 11610988683) (lf 3277145) (lf 8560172059089269456956) (lf 11610988683)) (node (lf 12684992683) (lf 6862963506918730334248) (lf 12684992683) (lf 12684992683)) (node (lf 53331750412305) (lf 747674510333100044) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211049) (lf 1044957723592818776) (lf 7584211049) (lf 7584211049))) (node (node (lf 14295474325) (lf 774711505823563816) (lf 14295474325) (lf 14295474325)) (node (lf 16443220117) (lf 7822203208151649861676) (lf 16443220117) (lf 16443220117)) (node (lf 119311441649815) (lf 1004421474092253204) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 6125057704176870785044) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 270351) (lf 6715389541134645952528) (lf 270351) (lf 270351)) (node (lf 106115557187741) (lf 9298023799943902789678) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890928797) (lf 860290894329774122) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056415) (lf 7231871364596804927524) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221798021) (lf 3506487) (lf 9002947950159027896362) (lf 13221798021)) (node (lf 31338833174565) (lf 9150359765465805717532) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698504331) (lf 963883577471844430) (lf 14698504331) (lf 14698504331)) (node (lf 15503777959) (lf 990899682979577924) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745239183) (lf 3539297) (lf 7969885260326791331908) (lf 11745239183)) (node (lf 1071961176664260774) (lf 783718701655769128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309198995) (lf 1004410478438940684) (lf 16309198995) (lf 16309198995)) (node (lf 2007157) (lf 7231790286609372577804) (lf 2007157) (lf 2007157))) (node (node (lf 1777815) (lf 864786796906020910) (lf 1777815) (lf 1777815)) (node (lf 135801968418983) (lf 7822284272944942678060) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 860290893927120932) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16980599003) (lf 7674611227969055965204) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564827) (lf 8264925050528321617936) (lf 1564827) (lf 1564827)) (node (lf 9298023808194401632412) (lf 7822284278442500816950) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1827023) (lf 122607492333618) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 9002812838871671652388) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1384583) (lf 3178821) (lf 9003056040948131495986) (lf 1384583)) (node (lf 32438747488267) (lf 7600923335263932383260) (lf 32438747488267) (lf 32438747488267)) (node (lf 1712325) (lf 9298140914424935563348) (lf 1712325) (lf 1712325)) (node (lf 136355080077480) (lf 990900776048754758) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 14026940557) (lf 3277173) (lf 8560226107782356140102) (lf 14026940557)) (node (lf 7583670313) (lf 7600923341861002149928) (lf 7583670313) (lf 7583670313)) (node (lf 64327403610133) (lf 1044957718492545036) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549861) (lf 7231889365801174908940) (lf 16980549861) (lf 16980549861))) (node (node (lf 12550627467) (lf 116559172206676) (lf 12550627467) (lf 12550627467)) (node (lf 67624059232307) (lf 9298113870836938735660) (lf 67624059232307) (lf 67624059232307)) (node (lf 12765696389844770185242) (lf 1044940127917113380) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 16980599029) (lf 1098959680723943444) (lf 16980599029) (lf 16980599029))) (node (node (lf 12953329821) (lf 8265006115321614434320) (lf 12953329821) (lf 12953329821)) (node (lf 1153027620231151776) (lf 1116992771199991862) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397715736690848) (lf 1099000916571226162) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3318163) (lf 7305793448880598712356) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 846767993437749286) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 9150566924451595370512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117661570228358) (lf 9150512907644345892928) (lf 117661570228358) (lf 117661570228358)) (node (lf 7852597349) (lf 882810542942093372) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 3408207) (lf 1044949469739221048) (lf 15944059559941)) (node (lf 3020251149) (lf 8265123215508996046876) (lf 3020251149) (lf 3020251149)) (node (lf 113813078204559) (lf 1117015860944175200) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 990906273606893648) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 3473791) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 133603213631667) (lf 9298122875837170237480) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206597) (lf 1004410478975811604) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077753) (lf 7969876222341210996748) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506840682637) (lf 6715371526736136437776) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311931) (lf 7084387489496965791790) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861204) (lf 972882534013272102) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 7969930269934786052116) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 9003056034351061729318) (lf 2483200005)) (node (lf 127005875314855) (lf 9150341751067296202780) (lf 127005875314855) (lf 127005875314855)) (node (lf 1477237858288402500) (lf 9150593972437638709312) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1892455) (lf 891820491177246788) (lf 1892455) (lf 1892455))) (node (node (lf 10537279629) (lf 3539291) (lf 8560181066288524214332) (lf 10537279629)) (node (lf 11611185293) (lf 7895981175048344272936) (lf 11611185293) (lf 11611185293)) (node (lf 7583965201) (lf 1004396184787566604) (lf 7583965201) (lf 7583965201)) (node (lf 7852679219) (lf 1044956072647655516) (lf 7852679219) (lf 7852679219))) (node (node (lf 5838921751) (lf 927833893154439208) (lf 5838921751) (lf 5838921751)) (node (lf 134153036513428) (lf 9297942734051098345516) (lf 134153036513428) (lf 134153036513428)) (node (lf 9076798002144061472918) (lf 1044940126843371540) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812360920) (lf 7674584206371291693076) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 778267) (lf 7822194185559232315408) (lf 778267) (lf 778267)) (node (lf 16980091067) (lf 8265105211006091182126) (lf 16980091067) (lf 16980091067)) (node (lf 16980353237) (lf 891817740988891178) (lf 16980353237) (lf 16980353237)) (node (lf 2023615) (lf 8560036937906308562980) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4765048839) (lf 3326265) (lf 7969840214434912895026) (lf 4765048839)) (node (lf 57728185999399) (lf 7822203199355556839452) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173398212746) (lf 9150566958536455831630) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8121098345) (lf 1044942872669577284) (lf 8121098345) (lf 8121098345))) (node (node (lf 11745222791) (lf 3260771) (lf 7969930296323065118788) (lf 11745222791)) (node (lf 3154485289) (lf 7084369471799921393704) (lf 3154485289) (lf 3154485289)) (node (lf 16309248147) (lf 909832137485139980) (lf 16309248147) (lf 16309248147)) (node (lf 13724936103172250566740) (lf 6272631652368769122316) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1777825) (lf 100066497790006) (lf 1777825) (lf 1777825)) (node (lf 1107989974220062870) (lf 864785693971841068) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 891817740586237988) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 6936777493816350752788) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826967) (lf 7084369458605781860368) (lf 1826967) (lf 1826967)) (node (lf 516151) (lf 9298023804341949300790) (lf 516151) (lf 516151)) (node (lf 106389051217826615441096736) (lf 1004410480989077554) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17249050849) (lf 936838887815708708) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1384593) (lf 3342661) (lf 1044938474622779448) (lf 1384593)) (node (lf 96218878664843) (lf 864776897878818844) (lf 96218878664843) (lf 96218878664843)) (node (lf 1712269) (lf 1117009263874408532) (lf 1712269) (lf 1712269)) (node (lf 7181262891) (lf 1044957722384859206) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3408249) (lf 8560280150977884684358) (lf 3422724115)) (node (lf 4362412049) (lf 8265006128515753967656) (lf 4362412049) (lf 4362412049)) (node (lf 64327135043605) (lf 860277698713649172) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 9002776796880513089548) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 1008926174237950042) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550600218) (lf 9150548925446248644652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853147) (lf 860280998456541222) (lf 14832853147) (lf 14832853147)) (node (lf 139105067049149) (lf 7674692292762348781588) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1843361) (lf 7822347307946563190800) (lf 1843361) (lf 1843361)) (node (lf 614467) (lf 7896071256936496496698) (lf 614467) (lf 614467)) (node (lf 876647) (lf 122608700391480) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 9002893903664964468772) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 990883183661088806) (lf 1335429)) (node (lf 15369314469) (lf 9298167898639304491024) (lf 15369314469) (lf 15369314469)) (node (lf 5436399685) (lf 8265096213702441074752) (lf 5436399685) (lf 5436399685)) (node (lf 7852564517) (lf 909832140706365500) (lf 7852564517) (lf 7852564517))) (node (node (lf 9887652990688889487364) (lf 3539279) (lf 1098997064119550008) (lf 9887652990688889487364)) (node (lf 4094009381) (lf 1008892085954936860) (lf 4094009381) (lf 4094009381)) (node (lf 8781650092566125297806) (lf 127556167467103) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 1044957723055947856) (lf 7449927759) (lf 7449927759))) (node (node (lf 14295408787) (lf 783715955024183312) (lf 14295408787) (lf 14295408787)) (node (lf 12685041829) (lf 9150593959243499175976) (lf 12685041829) (lf 12685041829)) (node (lf 1761367) (lf 909832138022010900) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 7969885229540465754124) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730829) (lf 7822176171160722800656) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221912093) (lf 9297996778346138517550) (lf 35738221912093) (lf 35738221912093)) (node (lf 15101305051) (lf 1004423674323501094) (lf 15101305051) (lf 15101305051)) (node (lf 115457138689183988937637950) (lf 8117540251321749930004) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1220741) (lf 3162419) (lf 7231970447087142141994) (lf 1220741)) (node (lf 127005875298439) (lf 6862963500321660567580) (lf 127005875298439) (lf 127005875298439)) (node (lf 12175256455500754599946) (lf 9298276011418640646208) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463))) (node (node (lf 11611119757) (lf 3277149) (lf 8560226102284798001212) (lf 11611119757)) (node (lf 3154468903) (lf 9150359772062875484200) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573265) (lf 105012756152332) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846332147) (lf 1098999263142862940) (lf 16846332147) (lf 16846332147))) (node (node (lf 1761431) (lf 92366493474856) (lf 1761431) (lf 1761431)) (node (lf 31339772796967) (lf 8264961094718503436332) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 1098959680724262932) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315186392) (lf 747678905762365460) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 86441664369572614215221262) (lf 9150359758868735950864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12953559213) (lf 1008901981559586862) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 936842187357421610) (lf 1826911) (lf 1826911)) (node (lf 9445859000902036996286) (lf 7305676355290286866468) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1630343) (lf 3326269) (lf 9002893911361545863218) (lf 1630343)) (node (lf 7046897705) (lf 7822239228152575868956) (lf 7046897705) (lf 7046897705)) (node (lf 14027415693) (lf 9298167932724164952142) (lf 14027415693) (lf 14027415693)) (node (lf 108807751488355205487820840) (lf 1099000917779185732) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1187857) (lf 3285391) (lf 8117540277710028996676) (lf 1187857)) (node (lf 4362461225) (lf 819747498674798632) (lf 4362461225) (lf 4362461225)) (node (lf 133055538430098) (lf 1004417075508805644) (lf 133055538430098) (lf 133055538430098)) (node (lf 16980549875) (lf 7305649320498383061004) (lf 16980549875) (lf 16980549875))) (node (node (lf 6107144219) (lf 1008911880586788928) (lf 6107144219) (lf 6107144219)) (node (lf 66524279136297) (lf 8265069181109560524844) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272277) (lf 909817291058266148) (lf 15101272277) (lf 15101272277)) (node (lf 2072701) (lf 846758097833099284) (lf 2072701) (lf 2072701))) (node (node (lf 2214830097) (lf 9150404794865009737744) (lf 2214830097) (lf 2214830097)) (node (lf 1564855) (lf 954863184077553718) (lf 1564855) (lf 1564855)) (node (lf 123709890961617) (lf 972882534818578482) (lf 123709890961617) (lf 123709890961617)) (node (lf 17248821441) (lf 1098968476816965668) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 5033271307) (lf 3342663) (lf 936856480001851448) (lf 5033271307)) (node (lf 129204227498123) (lf 8043708243428550230044) (lf 129204227498123) (lf 129204227498123)) (node (lf 1810573) (lf 981902374027870294) (lf 1810573) (lf 1810573)) (node (lf 1925291) (lf 972888583004946506) (lf 1925291) (lf 1925291))) (node (node (lf 12013707411) (lf 3506553) (lf 8117504252211544850506) (lf 12013707411)) (node (lf 11215908652483279650832) (lf 7822347321140702724136) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 16443449557) (lf 1004393986301149204) (lf 16443449557) (lf 16443449557)) (node (lf 16712130803) (lf 891789696731381772) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569869) (lf 138549404860528) (lf 51131384569869) (lf 51131384569869)) (node (lf 102816351084699) (lf 9298140892434703007788) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 122606687027238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050845) (lf 7305793440084505690132) (lf 17249050845) (lf 17249050845))) (node (node (lf 303139) (lf 9150512881256066826256) (lf 303139) (lf 303139)) (node (lf 14295801989) (lf 9298023806540972556346) (lf 14295801989) (lf 14295801989)) (node (lf 1892581) (lf 111057050353720) (lf 1892581) (lf 1892581)) (node (lf 3457297) (lf 9002902910864219226148) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 8560136018197622521894) (lf 1204363)) (node (lf 1368103) (lf 6420223628153316507676) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 8043744292016778559552) (lf 7047094343) (lf 7047094343)) (node (lf 15638241477) (lf 1004417078730031164) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3473751) (lf 7305793462074738245692) (lf 95117487743115)) (node (lf 103915460059301) (lf 1134992876326748188) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223439) (lf 860277698176778252) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 990910671653404760) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295474325) (lf 927831143100301328) (lf 14295474325) (lf 14295474325)) (node (lf 16443138213) (lf 9298275998224501112872) (lf 16443138213) (lf 16443138213)) (node (lf 103367511432038939215052822) (lf 936830092729516052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 8560226075896518934540) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 8117414157133615939724) (lf 756683909751963664) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11658630518499585654812) (lf 8043645202929371578414) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14832853149) (lf 1098969576328912934) (lf 14832853149) (lf 14832853149)) (node (lf 2105567) (lf 9003001981259928535060) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 7674728333653995716650) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 7895981168451274506268) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 954876378217087054) (lf 14698537163) (lf 14698537163)) (node (lf 16040911047) (lf 1004417079266902084) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3440993) (lf 9002983988851651575868) (lf 5301739535)) (node (lf 96218744414351) (lf 7084333443002902364200) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215445) (lf 846753702135431180) (lf 16309215445) (lf 16309215445)) (node (lf 16577880243) (lf 1099005867393450088) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 94565516541987) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407855654) (lf 7822257251347178405932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 860285396368900132) (lf 6510288981) (lf 6510288981)) (node (lf 8389615675) (lf 8560036929110215540756) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564833) (lf 7084333429808762830864) (lf 1564833) (lf 1564833)) (node (lf 12684992669) (lf 7084387493895012302902) (lf 12684992669) (lf 12684992669)) (node (lf 778319) (lf 1004423674591936554) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 7305712384087305895972) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3440961) (lf 8560226096787239862322) (lf 13355901063)) (node (lf 15637749925) (lf 8264979100320919928860) (lf 15637749925) (lf 15637749925)) (node (lf 1810635) (lf 963886876006727764) (lf 1810635) (lf 1810635)) (node (lf 1117020816129425576) (lf 1004417079401119814) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10035389081661512728588) (lf 3457393) (lf 9003002007648207601732) (lf 10035389081661512728588)) (node (lf 7583834159) (lf 8264979106917989695528) (lf 7583834159) (lf 7583834159)) (node (lf 64327672078421) (lf 990868890211549196) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980582645) (lf 9002749775282748817420) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550643867) (lf 113260637323342) (lf 12550643867) (lf 12550643867)) (node (lf 1405189058732695592) (lf 8043735273822407524396) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1794139) (lf 1004421475165995044) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 936830091722686484) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6509830161) (lf 7600923328666862616592) (lf 6509830161) (lf 6509830161)) (node (lf 8657575993) (lf 963870383332311094) (lf 8657575993) (lf 8657575993)) (node (lf 9445746397716005191888) (lf 1044940128856637490) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3219847) (lf 7969840206738331500580) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476770955) (lf 3490121) (lf 1098986069003108408) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 7896161312436369653788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100948774286038799349235726) (lf 9150593984532266614870) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2072811) (lf 1004423676739420234) (lf 2072811) (lf 2072811))) (node (node (lf 12013756563) (lf 3375485) (lf 8560280156475442823248) (lf 12013756563)) (node (lf 11289920813158002606098) (lf 7896161319033439420456) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832803989) (lf 1004400583371014164) (lf 14832803989) (lf 14832803989)) (node (lf 16577880279) (lf 1044912086343680012) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280076) (lf 6862891436130552741904) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 1116987273641852972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555816989) (lf 1004410480183771174) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664395965) (lf 8560172037099036901396) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1351843) (lf 954842293356625936) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 1008908578629353530) (lf 6912860231) (lf 6912860231)) (node (lf 1925351) (lf 118760074313784) (lf 1925351) (lf 1925351)) (node (lf 3227925) (lf 8560226089090658467876) (lf 3227925) (lf 3227925)))))))
set_option maxRecDepth 524288 in
private def p36914 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x177e2e085de8bcb17042f251c98c4e47228d2c20323491f861eb87e0a407016411e42c9847208fc32082c8900722e4401810c908f211c450c8c5114121164798844a3ff47fc365520182be06628ffc86d11d147f60f383e6a3f707b41f351f9a32a23a28fbc0610c8e10528fac0cf019600928f9c3d70dfa04d41a651f18b721f2c2e851ef85ca0b9c4f451ed83fe00e48df85f7043947ae0ec838d23d305540be51e782d2030c0ea51e58c36198a8f1c1db118e05f4405c865101505660ac87410acd47863a483808bab16e42ea51df80760fe28eec5c50b8215728edc3d7026a0d228ecc15b0049475e0ed858923ab16e43e1918d23a71c548e8c8bf11e323cc47851cf8c7a197a8c9c62d232547365798a2f071a2b8a8dac6c523692d0e5a18a7114c60e2c52340a382ba028c0cc51cb8b8a44848df87030a5d46d608184d4968746d45a8838d1685472601f82af04390e0e1ea83829067216441951c783c6070c0ce51c581f2135a8e1d1bb237d470618a802504f2059c1c251bf80aa08fa8dec5c30b8a13428ddc6450c821eda8dcc26d07010bfe0fe82fea36f0b845d251b587220e5c5fa51b381f213528d8c749070546be09a834ea35b18ec20851ab840218f411d43e587a607b41dd83e4870b0f541c251a987aa1d241c251a782be067a8d2c67d010e0a12165c3d90595468e1e981e707c54686163919f8d421a7430543e98fae0fa28cec82b0fd5466e3d187990e6d22261f7866f111246660fd807904d521b645c886ca32f452408651959172200a8b3c3eb02e6453c8b3886f100b21644025193808e08728c8c5ff0c021d52890c6472241463e30d863d22e508d63d487a5046a0b328c6c5410ba1125e2e084b70192125a8c5c7d703ea0f9a8c4c0c701d5461e3e883e6a30b1efc1f05183905620528c0d1730f9a1eda8bfc5c70b8a10522f3c7d70bcd45f603c8268906f23ec41b517b85b60bc44df45e78b8207d42f35179820613621a0c3cf068145de310821c862300948928311069945d601f821c82f716e42e9817b100f22f44818806a2e71d143a1860a843b07fc10e423d840208f2890c201224145c61e987d507d145be1e983e8a26b171c0699134a2db2184461c8c5118545ae01e80f3004945a63a0815906d9169e2e085a70bc5068e2e183d50ea61eda0d0c1a10372068a8b3c4ef01de043a8b0c613041d457e0b180248e73039c038420d841a457a39ac7390f361cd2440c253051644623eec781078d08363ee862504191f763ee862520f11f9e1298fd08fbb189c7e8803307d607dc31190970c1a1f7401b8f610fce453a3eec6271fa200cc0fb87dd0c46425c30685fd004a45843f3c86d0fce2074440516583ee0a44108516187d6453c07c8f60a2bb07b40a8482183c605423eec7dd0c4e18947e8803320f11f7602a901500ae42143ee882122af106c83c482183f218343168fd10492083a3eec057210a106c83c87dd0c5a3f423eec04900ae421440a87dd1042015480a81f90c620924112915722b30adc81a515780ae42143188055202a20543ee8821009207e41248225056a17f42fc868905052206129820e841b083483c47e18e0e05041a6420d9102422c0438081206a3bec106829322b10836440908b22ba21b43f3881d10d21f843f680811df645943068073041a025a440d15f22ca458443387dd11020fac2fb80730032106c842841108f610e4337903500fe189c77d8fd1053219bc81a807f1df621a43f087ed0c1a01cc8ab8096a2cb37fc700802d00623bec7b0915380fa454a8b1c425212945868b08623212d45861f5860d07e6136c8a78f6122c6458484251638bf6007c26b816909aa17dc00c8dff1c02104429580cd029207528b0c41b22bf186c84a515d87d618342fd801f01023bec01683f309b64574842841b212a187484b84e9212615ac26b515d89b617ec2fb801f0032104422584d6a2b7220447d8866a2af21b43f3881d22ae45663138fd0a2af035c00c801322ae4462106c0811df600b4043903503f617dc00c80dd211a45641068fd10c42425420d9085090a10428acc0d70032004c8abc24300e1455601681fb05261864106515380f645460a4814303a9453e30a803109de0fca8a6c6170421452e0ed81b70ba2203448588baa293206c400c8d71001451e44088fb0fd5451639087270f6d450e0de81bb05961eac1a7514180fe02e289fc5c10bcd44f632e913b8e4a1cb43db51399eae0c947b35137864a0c5c7aa512d8ea20e02003c007000a44b2079c0f501e6075289ac6a3092d44ce1ec82c8a263171c351849aa25f017c012512d8d5e0bfa414c5c7092d1fa63f4882890eb209c45c887491ab23ec44048718fba21c2000c007000218cc112482b91f620aa427c13703a920f63f4884e8fbf1f7c46a47e58fca20f2439c7df10e5208e41188fd1071222621c8831911220c2895c8fd10450b161ec82c491131f9c4445129904623f441651278a1a0fe241dc8fb104120be41d88eb105d1fde46088e10fed04fe09d813f0049449609e81390049448e099813100490f9e1e983e6a243018411f406b90a2242c47f406580ca01ac012511f8f421e7413782c8a23b080415f827ea23710a4853511983ee083288bc2df222b0bd44de51138f421e7c888c05900ba0752887c2df05ea272a886c1e107c1) (ReplayFast.packedGroup 6 0x3152969cc8f25a3127c62c52cf8d46034c24c5219819a4862958c12f25614b3603f91a98cee0a0a1dac3b52351199e428836e8ccb19942fb86668247033c11882ca822f045c0918024a59700d405c52b58d464ad2964c2c503960d42963c73d0ec14b1609c8348a5871204960c89311814afe05b8198a57b050429752bb826e14ba95cc2f305da2ada8c7c5d1231e1d7a916c7bd24594ade8fa82caa56b034c16552b382be0672958c6f506814abe89a91a523854a9e22381690aed4636033806d22464634012524b887e4a9a44bd24b1121203e4078896a55b05940ea52ab8fae1792954c54d0a5d4a9e3cc879d254b15dc951c1c510514a868b7879b0f3a4a4294fc80b02fd4a762cb91c0a53700f405c529984de44ca94bc1570acd4a560e28576a52708a416382c50f564a3a948c22905964a3e0e5834ea51b191c0308412a51712f4209528984da470e06991c2a50f1fcc437517d806e45f40125285a31e1742941c6430825487e3a3921ea50304d40a8527f8a260fe293ec0c301d549ee23b85e4a4f322ac45e45ad8f9e16b293bc7a5246549660aa9258a4eb056c0ae8024a4e7058c0ea5259872a49628c3c1f1230d223e455888ea353057c8d452718dfe1eda35fc6bf0f6d469e0f391a6a4df1e74165526d90c2230c2ea526b805a026a934c26d246607148d4526790f610b28d0c395234149962c592638f7a174a930c7d123f5497e13687990f3a0e140e29232a4bb1e941c2525b82aa496639f836ea4af19dc14052558c520fe2775c2991dd5213e2e2884ea4a7239c42e525190fa2302927c11b02260092926c4c50049234644a88d0a497227428f524982c2487a923c7990f3a15dc8d284c523ea44ca922c7cf0b5247ba921c2c505961a74142524183de178a91fd125069d02a60608482813f02a404f8024a47b14e491dc3fd24731bd4097851ea3431cfc2c587bd234148de09a834ca40f1a4490352358e9a058c1898386a46709b4899480b9016241a918c055047948be2318828a45b46842e9522b8c7a08f22d6c1e90b5a1792914c5a90bc9489e31d8492a44b05842bb522382ae1614910c73d0ad1487e21f8576a43b1df428a521b83c6047c0cd52198886022290bc43f2269485621f921382d61d4c2bb5211816203aa907c0c901d548360639132a417201c0bf5209a2da174a903c0bf0901481634883fd090547be0f984b90bc9479e1fe842ca3af45f403851d582ae46ba8e5c5fb0b2e13428e1c6a3226547062ab85e2a37312e489f51af8e7a159a8d0c761231f239c45e43e987a60fa28c6c11702a146160f3916ea2fb014402981d4a2f707b48b75167836e23428b2c7bd0b1617428b0c20523810c461eb8310a29716e48a542c984020b228a6c54123a9450e1eb91aea26f0f648d0510d8402470a0bdc1db02f524462a091d6921f08048e5490d8f864632485c2e323dd24262e191e682b316ec0ac488980f22222481c3d923712406179917a91fb08048c748fb87964612479c03122cd23ae337917c91c306fc8a148c5805e453245cc61722c922b60fb91608e7300d439c48818c262202432c323226d0bee0fe82fa841307dc104426b83f609aa134c1fb04d110f61f7843c8ba716e42e94343879e0d0a113c1f9044d088e0fc8222844b07e4112443987de10e219fc3cf067d083e0fb820e841707dc105421183ee0842180c1fd06010bf60fe82fc880b0f2c88643e187960f821f9c3eb07e50fb61f684048ad316ec2b444818b7e1202407c865101d218e43288629093219442441b7918a06da44cc8c5113120264628808912b231444a487f918a22b23fcc8c50ff12166462887e90af216442b481f90b2207a3f9c8590fe5210642c88408fe322e43f848df91c2237a449c8e1112521f6470887c913b23cc44e487b91e621ea473c903120122ae48188aa919b242c46647e392161f8a454c90b1151226e485889a911b242c446485192162142421c90b1085235e46b88e6916f235c45b48a791ae229a42ac8d710a9213646b884c916b23ac45a488591d6221241ac8eb10691fb647587ec914b23f4452484b91fa212a409c8fb10251f6e47d87da8f2f243c3cb48d192221e5a467c90d0f2d233648487968beb233c2fa48cb919a17d2464c8cb0be9204e46485f4902323442fa41b7902206da407c813036d203640781b68fc720340db400f8fc6003a3edc7db001d0db61e6836c86df0f341b745678b76159a28cc5bd0a3114762de851c8a3716f428d451f8b7a147a23fc5bf08fd120e2df8482886f0fbc21b443b87de10ea21ac3ef086917462dc85d08b9b16e42e645cf8b72173a8f8c1e123e147b612c91eca3c30f548f043e983ea0fa28dfc201237d46c61ea91b0a33319bc8cc4235819e08d28bcc6c522f1453e1f5914e8b4f07a42d35169879a45a2893c61f224d44b61ea912c858f0f6416342cd87b20b3224dc5c7093509fe101827e8507080c141428184060a0224ac5c70929124e2e384928933171c24c434b87ae0d2a1a7c3d7069d0d461eb8350870f0f541c3438187aa0e021bfc3d506fd08fe100823e8477080411d424184020902142c20305094476041911c8473080411c452f8b8a14ba1a4c3d706910d361eb834ca23f032c88f4315840a0c52143c203050d0f8e1e983e28bc717042f145778b8615da2f0c5c10bc1)) (q (ReplayFast.packedGroup 6 0xf4c5398471107e34ec30c8d7b0f4206fc1e98d930b0e29b423385e4a6c720fc69d935d0c2e367459e8105037e071c1e9877b0efa06743458a38a6bb20fc69d8b3d005e0f4c108881d103621549ae8d9d26ea4d8c9b79377074235e41e083c314714dde3be8d7902ea1dec6c95363a32a4d8a9bac83f1a762cf40178211103a46549b28757021a4dbe9ae936f1b394dce9a38d6ea6e3136c30e84e526d6363a9b7c4db167a4dbc6c784e5266635ea9b7c4db26db18749b5c72b26d31ae43765367a3be35ea9aec83f1a762cf40178211103a21b48ca914f1af64da49b34d718d5e4d746b8536989b64cca9b3cb3d26c74d8c9b2c0ef26c235c29b1c83f1a7600bc086536187aa0f5c9afc10323f14d761ea83d70d5a040c18a4b3d99ea20fc69d8b3d26b70a249a6828b1add2cf69ad8b3d064e367441f8d3b0c2e35d4108881b109a4d74128835ea6bb2cf41938d9d1aea1c449aac14d1b1d2cf659e93551ae14d6e41f8d3b005600cc65284751af54d561ea83d701ee47e63628314a24f01148934b3d9af24d2441f8d3b07aa0f6459e91f9055219dc6528287005601cc9ab881d0fe24d529abc83f1a7608241288d74a6ab20fc69d802b2692026c04b817701ba364c9a8c46b1b114d3e104934ba68a025a8fccd79167a4d2441f8d3b1ade0d8c9a584751af618640198211102a20ac8fc482f80060014135882f06014d2e41f82b2967b4d241ea83d326a22cf29a4c83f1a760a24148934ea3f346642318d86907f4d2c41f803f22ee35d48fc9349064a4d4e1ee8d78a69347e46cc8d750f421ebc6ce87310e1e4d249a583d926a60b44174806f13954d4e596806f05ba26da9a4d1c9107d47e641f803f269647e410e862b269147e69a583d907a601bc8fc8b2513560b845a751f99b324d2c41f91491ade35d43d087af07b20f4c1468d79064a3674398870f13d60b4c5d2514987aa0f648a4483f907e32949a5934d051e35ba41fcca526a60c8c67a8029064a367418b8d711aea47e49ab93551b32183c41f84db09de35ec9acc0470c5a0fe29aad35323f24d5c652832319ea00a41928d9d062e35c46ba862126b24d5441f5357864a36746ba934b07ae0f4c5a88b310e1e0d5c6cc825f155147e66529353064633d401483171ae203bc1928d9d0d5e1e843d7870b0e624d5c8fc9359864a36749a586151af6097c8c95357864a1e843d787310c4236741918cf526ab136c2778d7b008e0fe29a9cca51aea4d2c1ea81bf038e0f5c1e98d7926a64d541948cf5033205c451a8a3714720d541c78b430dbe29229aad34b194a35e49a98d75037e071c1e9935519ea06640b883dd14714d566ce934b1aea1e843d7804326ae3664398870f26a94d5e9a5917784be45da9aac3d507a604745a15353852a4d3a9a8c363269f35bc9a6c3d507b2495a9a5c2132392084c9a5934d055a35e241fc6af01de200c1aa91f890070bfc401883ea3f304348fc86caa69b35d467a8ca5037e071c1ec83d3071205c41ee8199144a293416d8a6ea6970c8c6bc831d1ae235d419483d50f420f5c3d783d307ba4d2c1518d6f06c62efc1ab8bf5029a1cca9a5c3231af20c746b8821307aa0f4c56e8363054635ba9a4cd751b3a1e843d783d31b321cc412b870f15e54d1e03a809aa68b1fb440c527f808a49fa423c84725fd452603f827e915b04348a488aca68700bc0869149041d4d062ac81510a261cca99fc52123654cf6314850b23bd49fe314927ea677084436588d710354ce602283f8a66f18a48ef53358d5e1b2a999c61f23bd4cc635c91c4a65f04940a8532d87ae0f64995c05504710f361e6873f11994afe0de81c5257d4ca61018201058d4c9e99384ad093e27c2993ca070946311235fc6c30d7d4c9639f8760a6470c3435c8330a53300948fa9298a64300bc104531fa2660b2c138822d0c154c760f781370bc61e6c297531b8de214f438a5319837a20a298bc1711f314b0e0ef80bf2586175298ac0af03ca067a3c4c0bf113e226c44988bb09061e24980531383da0f8a897c1d525ce44ba36ec7cd0dba1cca8c7c7bd231d4c463e98732a61f030c0628024a61b05740ad930b80d2018c012530983de48a63e79228a60f055439f836ca55707d495553058fa6168c2f153038f964c060ef84ad0ba94bfe37a812f06854bf60f89170a4b70e74132925aa5f70e741ca8b40a5f3162c0bf52f782c60a120bdc10502f52c1e2c58b06a5eb44940128305069945ae03f820322d54bb62c2858318d94b4625592d094f712ac24f8a7aa417482c2e852e180de4b823c7c78f0d55199e0aa83950e7e199a970d2e3018e1e7416581f125c24bb41f152f383b616248a6c6c922994bc687590d708364412855d0ab2146106c85e52ed87a607c43cf92e700aa1e643cd820307720e8c1db92ed00d2009495389090b3604dc09a92f109a94bb6973805525da075409b813509b24bc630091bea5df17fc2fb868c948329045bb857f149129062be858b14814bb6042828502da17fc07f9237047d4bae12882572009455e84a915721094ba63788718a5cf040407e81d4a5cb48dc09a831902a14b8e0f8916ea5c344cc96fc79d22dd4b7633b8284a30f0eec8c352db8772468a96cc15f075a066262cc3d502be07524fbc9f7094612bc62c49f7943212844fb52d782c211142bb52d58942) (q (ReplayFast.packedGroup 6 0x11c473293890a1e0f541ec883f054e0a1c03980970136037474681771c35399672083f12726353a720cd4f0a1e4e8c7208289107e39941458caa9ccb0a646a74e5b99860a4c6d44e41a712353c735861304224e8c9c48d4f1cd6184c2878d3b07ae0f6440e886d1c820fcc212841b00aa396c120860109b6143c69d87a9038e115423585771cca13ac8e28d109c8320743f8850f1cd634ec7178cc32722025c04d80dd1c7611ac72381731a1605342108e40a74739ac2878d3b274a4e8c71753a784a644629d2ce6b0a1e34ec212841b08de396a9c4c50f1cd6353c01580331a764e247178cc3274711bc20f8e3aa713143c7358d4f005634ec23a84671992107c6694e9389b603bc0864e6b9cd6353c9ca80330056393423a8ce29cd74e24287932d04864e5469d8e6b1a9e08249d18ce308ea11bc72684171d254e8e9ca93a31b8201d46a7802b2712081c40a881d11aa1fc4436809701360374749846708aa11ac9bb8e4d1d023abc1f9866f0b0610ea9d1d3890a1e0f5c1ec8055048217fc9ca932d0486353c1ea883f054e0a1c1548e2900e6338c0158209103a1fc404b809b01ba4e6e0bb8e9308d63aba9c4d3950a1e353c144828b107e37026a7c50f2736353c9c484751a914e8616982e917454e7e1aa89d4a73b05346ae4d4f8a1e4e246a74d558fd6235421c4d4fa7364e542878d3b0f6607440df8d671a9e352464f846708b612646ac8d5508fa03ac35480dd13e94e6e9ca850f1a764e246b3841b1a9d4e4e2878289107e0a64145939308ea32aa9ccc6b909a94e5e30e850b07f14e561eb850f07b209748d5539385120a2c41f8da8a6d70cac198861d0efe4daa9c8c07500ee36a46c38e34a71f0acc33b8286a71b1cac32e483f87aa0f5c1ec8281107e09fa9c5c2a326994e2612c932ca6ef4ddc30986111a914dde72686191acd4dc655182dd15514dbe199832d26cf0f541eb935d81ee0c529adc2f505c22e6a9abc35317b14d5627784eb1ad235849a9c6b92693188c3bd86ec9d47235c3654d9d8d7203e428284d49af30f541eb83d9047208ec00d8d789b3301fc1434d9380ea025a6c4c5ff0481361e1ea83d90cfb19f404382869b0320541054d7b8cde10e268ece8d02e634726bcc601062935c630b820e915b03bc4564d6f8f6612740e8849919c63324667847d0d5227d269dc3d707b233d63238061048132966528cf51d521c3c7514cf58e261c4475d4ca59bfe381c3868e0a907f17fc00c82408a1f143c6bd883f1a763294015936e994b33d46c4850f1af611d422d8ca51b0e01dc6b78d71103a1fc46bac0dd012d35c665293571adf20fc69d935d052635ba67ac50f08ce35ea287d3531b26360467a850f1ae213a46cc4d71907e34ec01986191b0233d428783f310de21ac40f88d7041e08449a48d79064e35d46ce83591ae21b2a9a9d37708d636246c08cf508464d526cccd9d064e4d4c6ba4d8f80ee4d8a6c0d35b1b0236742778d7b0c4a4d6c26d8d811b3a13bc9b34d81a6b6136c6c093891b2536069b88d8f0bee18743148d991af6106c6c093818a424de602b8412a6e3363c9bc881511aa4d6c26d8105107e0f541ec93811af61ae49b0832b0efe4dc46cc841b1b02148426884d50abe15ac00f801b1b0e104c2ff82871ade4e0e03c866f08754e069ad84db23bd363e9ad84db1b1e13949c1536580ee026a9add365107e34ec017935b1b26465c9bcd381107e34ec017937904214e0641f8d3b07aa0f4c144934926ba35e46b78293194a4dee3c08197078d4d6e41f8d3b005e143c0fb935b1b3a185c9bd938111894dee9ad8d9d1ae220fc69d861726ca00bc40e881b232a235c9bd535b907e34ec017850f167a35ec30c935b103a08449c0c2e3041d4d6e41f8d3b0c3200bc9a8c86d07e52cf6314850123bd143e41f8d3b0a1e3664309935b167a00bc9b28211103a46540868b3d270236749a88d9309b64e262759383a66e35ea9c0d3511b2620fc69d850f1b32184c9ad8b3d005e084440d88d7103a46549b28d7109da4dee08786cd0eae4e029a8d35126f64e0c6ce883f1a76143c6cc861326b62cf40178211103a46549b284ef02194e0e9c18d7926a24e1e0cb83d507a64e163bf937ea6e7136c0865351a6a235ec2388ca5270635e441f8d3b0a1e3664309935b167a00bc108881d0fe204140df81c707a6364c0cd817314720a9c9b95351994a4e0c6bc9385077e143c6cc8b3d270e05cc6c9842526a14e1e2878d99107e34ec12983d304c228929c2c83f1a76143c6cc861326b62cf40178211103a1fc49c18d79270a35bc1ea83d310da453c9a38d9d02de1df41e35385a69a4e0c1538d78a70720fc59e810507124df69b0832aa6f711cc6bd5363903a1fc404d535b907e4d6c69d450f907e34ec9ad850ea6bb0a249a6450f967a20fc69d810526ba186430b8d7b1b3a4d8c9bd850f270606fc0e3937ca7070f4c2808a688a1f06fc0e383d308e6143c5a38a69077e06629bdc83f1a764dec9ae538182de0f541e9817302ea32946bc937f85620f1a9b1d35d26c620fc69d937b8c3235ec59e937b08e2364a9bdc83f1a7618646bd817326df11d46525363907e34ec9ae86191af62cf408281bf038e4d8c9b7937b26fb11d40cd537b907e34ec9ae93798c324dde2388d7aa6eb0664239819ca6df20fc69d86191af6) (ReplayFast.packedGroup 6 0x2a0267cc75302d60e12677c20103fe0982674c5b90b0e1b2448691d10e3133761d791b0999f4b9c27b84d499931f4c8f74c9f809e0892417c077012d17d675185f48fcb09cc0b3837e8bdb1f942f6820b102a20ac41b8c9e8fcb0bf441787e510360822658c245223132ae8958816993f0bf417d85f3001a09aa64cc81d10da1dfe019861907e501263bf80490326186401984db27452f0e30c939497131f141f088410e31208e15883d507a64dea3bfc04903264d842878dcb1986342c2f8850f048a03bc0178bc31ca61dfc70788231ad20822411c0ef09b620748ca810f02ea13f4723477f805e03bc287877f044501260c993610a1e4df40248dcb1986342c5e0802f01de36a45c48823056e088a5e1c6170d5e083c17f88371029208e28782471bd5088e5e18815041e17b42f482ff1046088a5e1c83b106e4ed25c4d3611b9617c4287477f978234722f8c3371bd5099664f8da8832f07340df815080934df40c993610a1e07340df80330c32065c6588c9901de09946558cb7066e091c1078815107620dc17f85f10d5a089c024804f199205441ea83d90a42104c26a85ff003e0a1a132c265196e143c1eb83d9066e0adc5c442678fc6216a132c0ef0c3200cc27584e509de337466c8ce90d7232dc2878337048e083c40a883b106e235417f82fb0be617c4111822704ce01240278cc90a42103c268847b0abe15ac21e8cce832f0f541e98265032e33f427584ef1bb62f0c6f2419784ca33bc67c819709d613a426e8d2f1a6a1dfc691419784ca33bc67c8d1109ca13bc0cb8eb51d5e3a743bfc61d0d721cac3be86ec832f33bc30c80331d1a083c40a882b0662065c28781f9043e0f541eb83d907a61dfc1e38289056e23ac68b8e0704c20cdc55d4d1789ca4dac2308e769a23143c69493871a6a09142718d230c3200cc287820f26aa20542f7862f0c6a23546888521081a104c23d801b09a6157c2b58d1700f210f267cd14919f14d5630c803307d6143c0fc86af041e2054409866f08c2345a67cc50f0c66092430c80331a020cdc1078815107633e28a4c50f0492186401984eb09de083c40a883b2292065c28786331c82380a8a4c3d507a60ac41e3877d07a60f541e387811d69390619b8cf9856e088a677cbc107aa0f4c67c84eb09de36ec6e18bc3832e4e12132c2651782368c5e18da50a1e0f5c1ec83d3066e2e245e382d116692f0e30c803319dd2f06152914884cb0cc45e08cfd0c3200cc677850f04ca0cdc6804bc18c3200cc1ea83d31c8203bc158877d178509961ea83d707b22f045c482651669390630c80330a1e39046e253518c3200cc1084d998c32334e0198cd29ad30a2414891491b51356619b835c9a7b0adc5254cef8512334e6a782109083218c47c4811860221044084c9f856e143a0c9d3611a92064c6a14bc3878e05bc52bc10f100221ac1f948038c2a00c43ee886f07e51f7607793b28b974d444744193993e172c401819309b634fc2878337043e0f541eb83d907a6295c67784eb09ca35846ae819726d60f1c6b382a50fb9295e1938d591ad1200e69f850f066e0f541eb83d31a8e0cac07c8a57100634f252bc03d0a1e0f5c1e9820300fe009412583dd00ce2b3a0c9c1931a7e143c19b8a571a8e34fc1ea83d7065a1b7c5e1836319a634f252bcd99064e1b7c52b4d999ad20cc46acc4e327392f662fc8bbf8c0a1bb252bc4db19de13bc27584e51ad235846ae8a570efe0caa52bc6b91a7e143c19b821f07ae0f64376936b0bf2359c6cc87dd849e34f413082b71575064e38584db03264d5467741939a7e0f541e98a571ad213a46b08193065a0ac43ee4a5799a634f4287833707aa0f5c1e983271a8e200e1b183dd177d1ff607780311005172e69f87fd19de143c19b8c9f1ab24dfc52b849d1ad21e840df83d70f5e13fc27c8d610bca357439987110b962f9252bc7a107ae1ebc52b814d1ad21ccc6ae871117b135661eb83d907a6356407381252771295e1ea83d707a6295a9dccb8913a20b745e3537f87aa0f5c1e9850514af2f1c5e08327023a351c1c68a568ffb34fc64f937f0ff94ede31d93808ffb143c19b824b006203bc08281cd037e0f5c08687fb0ffa054441d883710960bfc1ad85f10d5e088c6b482dd09ee27429bfcd3f006203bc287833704964dfc0b780ad021e45243fd8d3d107620dc15b93b5844617c417f537f9a7e0414287833707aa0f5c1ec83d319a634f415b8b8906560cc4374937ea767201408653af854245229d2c3dd0a1e092c1ec83d3056e4ebc9d253b1907608929d7c213157d4eb6398870f16854eae086880110d6453a9d4cdeb274b143c1ec83d31ccb0a3473253a387e621bc40f939580663a341074db5806636d29c9cd4f22314e2630d865c9d1b09142874e6b934a2c9417a8b2a9ccb0adc1ee8b249b330f541ec8d989c83091c6dacd4f041d36be38786ca9adf1ab43654d4fa6a2207268ec2b71b51334e1ea83d90cee3662287ce4108ea390473593950a1e34ec3d981d1037e0f641e9846708b612640758d1d1992334c6678d6f0d5211f460682dd175534760e88e4108ce116c2388e652712353c73586130a1e0f5c1ec8201038e4cb402a803b0486090488c85ff103a1fc47468089004a36bc6c9934701ba03e468e4daf9cd6143c69d8daf083e36d2746ce4108ce)))) (q (q (ReplayFast.packedGroup 6 0x2c5424f8afa99af44cc1204caf8b8a171c6e891f71ae5142e285879f0f5a4cdc9d14ca98b8a171c6fa91f71aed2d0e2e285c71951232e2828d28910b203c0848c9d1aea11d468743ef910a11dc1f748c98842106c722488587de203c68b8471198d1f7e3198e408c6335bc54f43ef901e0fbc3188c9d08de3482318c3290c620c8c08487a70f3e07040e487ad0f061f7c157846f063a387c74d8dfd07060f9c39887590e1e30145c1838b186d1f7e68b8cc708ce335a318cce108de3a421f7c80f195e327423191c9055e346c1218dad19f62d0c318807907dd18c669c81090f4e1e7c0e081c90f5a0c5c0ce8d09070a340c1f393ac87df042469c860f19f619bc0fd83ef0c62073c3cf85c10b8a1eb42e38cff0d5e232c46488850fbe10e423e8d1523ee33dc1a88d030e621c3c19b865709562f925a1c80f193a36b415781090f4e1e7c0e081c9063e0c941c3819d1a12340c1f38d1d09ee1b946938713168536b615786270f4e072433b807f050a3acc1c1831f1b593ace33b807f050a0ebc3464dad8cee1e9c3cf8dac995f189c3d3879f064632bc33b82a3065236b63c1868c995f45fc6d691ff064607243d3838502121e7c3d68329063a1cc43c18475195e33046768cb51d6632ea8ffc47519c145fe21281089b5b0c8c0e487a7070a04243cf87ad1b5a392c7098329063a395c39887831b9e37bc759c75906c61c3c602480f821210cc407845508b645fc75951d18afe261a8bfc45b08aa04248bf8a7d1c7d45fe22d845508be042453e808b038207246a68e4b0646384c0cf817701ba022c08481d3038203ac3548986852b0a548a4c17701353ace69084251a1d38e627e8d1c9aeb4dec20d8d149adf32342bf8c90901f00ac08484330b86171c14c85f5103a1fc433a845508b6113c53e80731aea38fa2fac02b0c260a649d344338866203c2fa4be387e64a1c04d42fd906e0bf253ec41b084a4dec72f480f89fe34a22fac4330bea203c687841b0211203e2328109083e3482219c1090866203c2fa841b1a1d18c62e285c70c6618c467b91f71a29203e08484671a42107c2fad37b1a29100e2e285c309ea100a219d3930865158e4078480886705347598e6f02121e7c3d6872f14fa38e472b8e450e1a158c6bf84331afe073c2e287ad0b8645e46e7835117c60cdc6f744338c6607e438684df0c1e0fbc6948d6908661ab42fa45639c8a17142e391f7084238ca2b0c5630ac2459a53ece6f1d66042453e8d6f0e1e1c347004ead8b8a171c6c891f71cc529f653e81089b4317142e38da123ee39ca6b7cd6f14fb109c75644338b82171c2198c550afe047c53e4d698b8a170c6b44d6f805a184427483f310d6235c6b74ebf8afa1b3a6b7c4e90c2217142e180f91ade1362759c1091a523acc7258c6d084e3a82759c1090a1a3a842108ea7a6f639a274bc0451d1b18941fc4e6f9cde3472742c6770d1939be28281cf038213dc0a84e518c2600ac1084de3a3a21c72699c61523fe0fca673c89d101931b627c8d28951317e414248f380ae45fa201c4d3237a00542fd83f8821304246738403151223cc63684f71d4d31b69bd8c6c951323cc0848ce708ea04947288ebf09b617142e18d330062453c8bc886f0fba378a479c10919ce17142e184d3237a006c300917f1cde11d42378e51082e3a5a201c4751ca104264798d1d264e394401691491d0a3a34759807707de2a242e285c309b645e42828de31a6607f4077817302121fec3ed937b080639ba993c5011a393a369ca93271a661dec27e802922923a1403b85c10b8616d4746846b02de3a5c08887fb0ffe200446a87ed10d602541f985eb094610e2993c77b0b82170c288932691e723cc7599385273a34a29d1c73123b94e7609293859d7e17142e18d3300524e749c2917909f6378c72880ef27554e166998029273a17142e184d301da11c49c2539d89de4e562388e508fdf026c3f78801022123ce75f88f3024a34a29c9c5031a5123ce69988f31ca218949c948f391e64d546f15393839e07040a8938789ea477a636c4191cdd2a1e2e085c3150e319c2bf8c6ca293115422d8e971ca2105c8a45385a75639429bfc03127554df600c80b8a6f717142e38d10a6ab17142e19178a29339bc2e285c30b8e103420785ff0032113a751c0332725391e1a6834f060e2a36117860a9513391c2e085c50b863acc5448c751d462a2c2c28a8d19013a8e8a481c91d452a268a481c915123a8e90d80af1d464d52544ceb315122a368a481250f4e1e7c3748a8d00d201bc3c183c10b8a170c342821d26d745e41984a8d8b82171c75184bb1d2d2a2654485c50b862a328a4d1491c8e3acc6948d3309da13ac75f93371ca14d562378e969c8f11ac7235327823a16d28a4d3270b86171462d85c118ba07040e48eb30afe29fc8a48d2908de066a8a4c5c50b8231742e3914918714c9e2e285c71872170462e846b2293127c74b4a8d98f615fc5464a898b8a170c2be858b15113a8e2e085c70b8a4c9a746c4ef1a3a3afa723ce970b8217142e38e47188a128463e4e479d2e12ac2e285c7093e311a6edc2b7044935a607c84d89a6b17142e180ed01de32d436284d89a5317142e18ccc9a2f345c6734d1d8d7246f2666c0f909a532a666691f71951345e2e285c708363334688c057081d33f65438a818afa) (ReplayFast.packedGroup 6 0x26b2a37cb3105ea269aa36c843068551ae0ec839b11f522ae455885ca8d317ec3d987b10f5604dc68d852f0a9a4b9c26b5467a856500c55a546583e612e40754d8190763602a31c02b268a364aa30c02b01324d169a29118a8bf1e74971545d82ae4a7c963545b9a2e291aa2cc5a9170150262ab9408a84f13bc6cc53e9a84e0b9c9f4542792f20bb450e53e1a7ce509c55a89b505b22caa97dc90b27c22ad497d89b4a8af1044a2ac0cf05894f26a1c80612791514e1d18284a8a30dc41e3544f98de30641aa8bd6a89b0bac17689e0a8970bac17689eaa893058c032544786e20cc2a22caf106aa2b5aa21cbbb05a62862a20c9a105da2c6a9d0d3a105d60bb416a89bea87f017411f53d7a7ae0b8c1738c32a87b2ef41698a1a830f01f40c3543b94320ba4619542f8c9e2b229f3d42f05da0b54173898c92174f9c48582eb05da264aa15d42b05d60b541738abea85750ac57882d1158d50e6030823ca86f303424f8c2ca80f032ca03543585d230342538c2ca8670f84420871ca8631bcc6745411838a5044162542fa85e267c16789c8a85f0b4c1728ac6a85b017c2938412a7434e844f482d1139150ae17182cf17454f9e9f3890b133d50a67bf8f9d1f41504e3ce9412a6fb00449be4187830e02e2a13d42705b60bcc4d24225a2520892a13c98b05c22a8aa12c4191fe1508e0f0926ca84312240308410a5ff217c42292fea83f0c6c1a6541d8aa24aea933d2671121506e1fe91e70a3e226c43c541980de4fcaa0bd40f05e22d141fe8b48a81f503c5555415a4a21752a09c1f3237150461ba80852485503e1fe8aaea81b218c1f0540b96620bc455254098b4635caa03c07f058950161fe851ea5734ae44db5403a8060b7c1788aa2a8072aa416d8b24a80307842a2926ca7ff26bc17a8b46a7fb195455a516da3e245b4202526d8f9649b420253fb96a20bc455b53f98bae12ea9fbcb5127eb0bd44db4b2d85c22cb29f9d3f305c20b7c4d553f3964a0bd44d253f196a60bd44dc53ef824a0cca9f6c5451bc7378c2ea53eb8452450a9f4c2f312f50276379871c813302740018098a35b015c8d653e785d20b9457853e5894e2d629f1c1eb01d54f869f089ab05e2262a9f0c2f305ea2aa29efc15f07054f7606382c4918323049edc8df0d554f6616e8b2aa7af2c6c1758af2a7ab0b0435253c5a78a2ad29e9c1e503314f4602b8410a79f109478053cd963a0e6457853cb8d5e03bc18053c98d46460a9e3c48923054f163278ab6a78703bc5a152fb85de2d3a3eec7dd10dd333e5c08b41199e0e3c8fe8b4e999f291497d8b808a17142c66753058aaa4c1294cd32925314c7e8cf931e9b5f183c6d74caf8af632ba3efc24d0fbd10ce0978432852b01d414a4ce98f7233a23c4c4a30f1122b601788aca587129c96152f983b64be2886d32d221947fe31b91fe9c83076c72053c1805e083a9dfc02d07e54e8e2ac932ea5db15fc9765205894248128eac58323a924362dc890ca67f09749d1531d8aa24c72983c395260d13e627c933ea5af167c96b526583b6499290fc59d243d49262cf924891d707ec47544058f9610128bbc03922ed36b62598daca59b0aa496653bd820a0fba998c50526610f963e883e4a7770a5c145903ca77306e40e280eaa76b0a5c145903aa767107c2128fe699a718642758cd2a75b490c13f53a78886033424a52bd8e0e4af29d1c61d0e56473a9cec6370c721eda0fbc1f70fb64e5640a82089ab3091c6ac4ce98a8233a29c9c6f306814e161368cf8a6e701fc03d9132a64f07a42f052d38caa193c49a52ad80be103a943c1c30376066a629d1cd250e128c2578c52a50f47344f984a1142547fe338861b0c15473625684ab093e27d28c1c63f082145fe02d81d49f3b13a42778f9ca1e7106c2128ff09d673acc20d841722053ace879842521d13ab62e380c903a93916100864722e539062bf85d09c3f16e42de8c7e9c2b1a6c3054dad8b2e10fc6d0d24b0bca06e40de85770f4a20a26bbc0bf095235d634884829ae707d43eb85e29adf1aec3764d6980fe0a1268dc1eb12124c2c2e192ac9a2f1f548bd4d09896a03240f8921099fb1b9439a4caf8a66056493c85ce99530bac17a89b296871abc17f4191a64e142c4648190919717142e186b909b1231667e8a82908f096403847b583221ed42338191083e36323dac41b1afd146e0fb88c5230623aa285c4f71a3910ce423851a83234dec0c88d530c26142c72f864b08de11ac2338455168639a47198433005217d42758d4e83234dec6c28055119606442fb81cf0f5a096401c831f043a0d343da81d305460b22285d37b119612743258a7d085238cc2858eac91e720748ca810691974dec0c886010c96232c6b488849197232c08293550661232e6c28055032217dc12c8039043a32a43258d851b421e7c3d6873111961ed40e981cf0f5a0c5c14f834d0591232e387864b07de04140e081c90546232c8e48198919738540e0879f07ce1e9c0e4838504ae47320c8c19126aa32ba0c8c8f31b0a01543d881d3039e1eb417c834d047e090412182591aa644cc30981911b42232c077802f041e20748ca8d089197192c46588848323361412c8ca90f3e17043d685c70c961b1c387873106620cb4082880f168601fc0c882a52596039c72f86a925a534269b98d1c99f7)) (q (ReplayFast.packedGroup 6 0x535c5bd853916dd535e2a2853d16d5535625c90e6a9a712fc8cf53fd894602fc44b47878c9e4ff238fc20304024f7238dc71f0f0e1c6aa68c9150c154ae695c8b7ea8e751cc5d354cf8a7a225aa66c79d0f561b8c39854cb87f60ff45a481370aa614baa64c1610335531e1c7873f298b1b243af54c381aa0752a5ec1db130152ee2ce8576a55304dc95454b7893e26b209dc13b0a5d52ce0418282a96352dc1ff828b2089438e87d90cf0836438aa51c0c1112f04bc44b549b8ebe202e405817ca8e72e943648b9aa50b4a14992489787fa1bd444b5469a11e420c20d9076a8833acc870841f219550ee9f88fff048a409a9f8c253049a3ea22d0c5a124494f961b88280a6e31f0c2ea42e585ca4dc49f282e3059e26fa9f2c9ab05ae26929b8c2e513162634168899285cb4dc417282ef05b22c929b8d37105d20b4c55f527b86061f8219fd477067d49b6097851ca3c7501c9214fbda3c6174a76fcfbd051e3b7a928d3e5136947be95c82e7288140ce58d82e514313ec61d18ee3862a0cc2768cfb11da20a2c7714fb185320a3c7d84e4187462d025a5c28f1da9272e02b8494927f0b5417689ca91b3105c7f647f78956528a359c6b305da0b8459446b3938e0b544d9433f867e500c97d80c70f3a47bc35985f7067e500c35193d125f6031c46c861b0c4617f43ce868f0f561fdc1718afb162a33ec0f087cb03d651a458583fd0a72175445f88bb113a223424181b1280a1bc45a547f78d6617dc19f94030d464f4497d80c711b2189c2fe8ab516b22de40f087cb093e07aca348b6d07fa14e42ea88bf10f610b412b82531f991ace2fb833f28061a8c9e892fb018e2364313861b0c461e745788c0d0d6647bc61646b38bfa07aca348c2307fa14e43598ff304a643b2359c539093e07ac2fe87b30f621e743d581470e62075468d8c33261a30ac32a87c314de390492891e686cf165c2ef433f8c36188c3ce87ab0e620cfc49f86a311b2189c30d879d0f561fdc819943b24da0ba44fa93eb03de275435983550a6215441308367141149b6351879d0d1e1eac60689e927d607bc05f84a317961acc37985310aa2308c1fe812f112f225c241503391b20cfc3fb879d067e52f449f47f78bee24fc35193d10c4a189c30d87ab00de50ec25d8c5307fe0a5c14c87f705d2284c9f581e10a8a4e7c93647f798a630b460689e90f8602fc3fb494389061bc40d89404927f01bc9d0460d852e0a6c76d43ffa1e63ffa19fc8d9169e189c30d86230c1a17dc3ce87ab00de26d416e8b2b0d464f4419f85310e5e2dfc2a28b7903de1aca19fc7ab27d62ce43518b590f3a0cfc0f786b30ab60ffc1aa8b7e8d6744fc23585e287ff15441308b6d06cf087c1fe8432867f1eac9f58b39136a1a8c5ac84a3017e16fc0ee83cb128624fc34784bb16f21f2c98188bf11762274422888d247a120c5b683ff026e14bc0a6855304c22dfc10f82c106aa1bcc19f903324da3d7c46686b306ce03bc336881091bb162c1cd916c91b3186c311879d0f561cc446e82eb11b2500c35182f11556128497d80c70f3a1a3c9fd949b23de2aca46ec8d925f6500c06386a311ba0b9c573861b0c4617f42fb879d0d1e1eac9e881eb28d22bac42c8b4b8e624f5a42cc4a10f82193c29e86ab10b2479a46ec61b0c461e743d58731168a128455486530bee4f442fe868f27f61f0435588dd10f607aca349417169214f421648d98c36188c3ce87ab24f6236417594b111b249eca5f87c905ea0bac35185f70d1e1eac9e894710c9e1aac46e88f1297651bc1aa809d0a6214f495d89b091b3186c311879d0f561cc446c49e58b464ffa46cc5f724f652fc35193d129661e943ce868f0f561a145a582ed2896277c4f687c10c9e16fc25093eb03de1aac4e788d9079e1bcc46683cd0e7a27644f2816b0b2e15dc22a85e496971a8c34787ab28f251c44d593f727e24fac2df87c10c9e51bc35583cf0de6238c46c88cd112a1cf4a398b4b2983165c98e54bfa7424fca93dd4b30bf217dc3ce927b0d4a52f606391ee827704ec26b51efa8ca11dc8f7527b83e61e7406484b724f603aaa59c6270c36188c3ce87ab296601bca5e8731289552f617682eb13ce4e8435189df094a12ec3278fff051609841609044a977189c30d94b984520982a5bd0f3051652d6820841b207d52ce30d862300de4fcc351879d0d1e1eac62994b31952526ca5854b38f3a1a3c3d58b4d1356077ca5194b18e624fdaa57c4ab16521a8c2508b56a95b3acc86a50f3a1e63fa2a55c30319b952a62bb816509a9526e32781e12935529e4ea82e9179548263e59209080952963e385d4a947193ca4d54a18b3215da2d2c5570b4a178aa4fc1b10905519e9d093f3136a4f669ec8b4ea807519ca159403169e0b5c595549d8a8a127ca11549b8a8a523aa4cc03307e5525e198949586120f1aa49c4a1181552461bb81d4a91f1f1c46085d4a91b03fc0ea548b894212ac5ab5129856e327c89488eaa91318d41f6548782d6058c26b548582820d3aa41c88d10f136066c08c9ea903153c39b547f895626caa3ec033041d4ec69d8881490b32164471547b8a861b2438f51c18b464702a3ccb4505ea26b2a39c2f5168a51cc5a454778f3a45eaa3ac4ad0f861fdaa39c3fd1aed1fde0ef85450baa1fdc06f4c9f8c6a327aa38c4af0942) (q (ReplayFast.packedGroup 6 0x4c0444b92c31176534c61188cd25421ae42648c2b0e7a15ec3a08565186a2fcc9ef83af14de0cbc048817aa81b225ca3b81a7281a228aa7ac535183553ce6128543182553c68dd8240a9a73064a698c22a9df078c08e819d00da019c0ad815d004a07fc102832aa9db04942ae54eb83860d329dad3b51fba0a347dc54e5838a0e1aa4dc1bb2935538e2c5839d24b601ac992514b8afe055c8a554e18cf20a02a6fcc2d05d2284a8a0c03f228153663d2879d08ee1e0a9efc3ad06164f7a964d2c912460ba44ac52c985d60bb448e51ef8406080410292c8a06747bc81954218c7e5082a20c49f07fa51042ea54d78c6e1982a56c1ef2381510696080a8a7b312b4a5b401d803a1042060c0c1093e225a674d4412959233e16e89a682a7233c0a9879d22f6500c9ec806f136921060ec839b11f6210467454d58c02181435254d18772462a09ec34d069604f411e54cb82ce0a0aa4dc1cb01d550662c6949a919f054c46794192805233ea2f88cea943079406480af28f312d4075546f8ce21a32a2cc30307054ffe100820506950f361e6873f072a4f2647f875ea4a3193c38e4e158c6e197a667c6370cb91c6e327871a919f054c3ce917b297d169e34f8e14861f0b84591426785c226a20fac1e1119d054e9ff86a303ea2d642df833f1282467c187879d0f5626d405f815322f64fac5a78b390796077425f8b6d025e27945bf8355199e2de40f785570bc616942d38595170229145b9839b11f6055c1334ccf936a077492888ce93cb1e743d586d31287156439948cf8f9614ec2ea8893a9be22fa0a9c1f5136a2d8c4a181f502a61eac4f2833f128232a48cf415393ca1a8c0fa8b59017e16fc19f8941233e0c3c3d2879d0d1e1eac5bf917b27d607bc5a78b39227e0f2c1aa81dd0f8a1bcc24e889316da14dc09794df119e217c40683e102a60e24667830b0705224e0f7913f093a0f2c2f185bf257613241fd8b730906224c3cb873d28b146e6522839b170133a63dc86c90e3127960fa830f0a621a8c5ac80bf0d1e1eac9f5855116722db42518896919f0f3c37885bf0f4a1a3ca6f8891101a233c24081530aca10c4a508b72928707d419f8941233e0c3c3ce87ab1286532c18781f512861a8c5bc925116b226d405f868f0f5614c49f5855329ae2ce24a1c6a316b22de492889b5017e1a3c5b18b7f0a82077c3e185d51176223424183fb118e218c45f88f10f4a1e743d5917b27d62d3c59c8355080a1bcca728ce90e320e243258b810d8e1e0c25d847128d107d64f289430f3a07d40f991b883eb250c4f281f50d3a1a8419f87ab2792156c65453f788ce3d62654c6d5262107d60fa917093cb0c3c0378ca912861e74a37853103de4fdc2f1854313c951be4a1830f0d421a8c19f868f0f5651c432e8ca928f24fdc32793eb28de52bc20694d1135626c41aa83fd210d534617a80bf112e2d22a57d3d1283951de0979404a82f057c66e4ca987d2250e187947712862d340378ca8a827193ca72494392864ffe037830e928751dc34e86a1067e1e743d593c9128614c429f854527fe4fdc369873292870cfc350869d28ee4f2435182b5295e0c3c3ce87ab28260bd40f094a5117e2274a0b940b1286154ca65c6b90e65502e114940aa82f0ad4a3b94af28260784a5288bf11e21f1c18787ab27ee193ca7293eb28dd504ea3b86a328f21f1c3d589ab260222ec4468d77299651dc4d5868f03be1fdc9fb540b860e0d2a9fdc79d0f5653829e4d4d105ea24ec30552a1840a1b143054943935a269c91e89b091c34a8411488e0861f0cfc3ce947725f607ac1878b4f12862de49e48b7f2373156c8dc53c98d460c3c5ac947725f60cfc5a7894316f24f245b683fd0d42103455a86610f0e0d6484349438e3e467c3518b590d4219843ce868f0f56127c3e581e112862db429c83fd0baa22fc45d889d111a48f42418b390362501437894d916fd250e0f087cb0d462d6424f871f233e2ad435086610f56250c5bf878706b24fb437994db16710c3ea3b92fb067e1a8433086a3061e4f2420693fb282e0bc43298b45094253529fdc6a10d4651dc97d830f2792103419f866127f6156ca0953fba81e2aac25092fb27f61e1ca6a53c983d61e742a891b8861f538c19f86a10cc251dc3ce87ab061e0bc49e494e116a14f263519477061e0bc45a28b4d0ca60ad4a57833f0d4219849e4840d1692505ca0582511fea53a601c821ca9cf0c1c1a6540b8de215143e393ed0e3a069c47b889524094f26a3b830f05e22d342a287c70ca60ad4a5794e325f607ac06387b30f6204dc42793c928160d5c379809d27da23b40d281db108628e41a18c5902ba087c921430fa8ee0ad4a5794e3067e1a8433086a30f3a1eac5548ab3155607841878943155e14e4a5288bf113a48f4a0594d9a3e61aec39849438f3a1eac2a986b90e5d0c3e5599477155207843e486a315560ad4a5794e3067e1a8433092fb0e3e1a3c9fd87870a8a529445f88bb113a23c444694e5281604d418794d929a6503c4a18aaea9b31a8c9e4855d29b153961aa809ca9c751dc97d871f0d3a1a8419f860aa9c31b5439853c98d8a1f82187c69d0d421a8c3d593c908224f741a88019061e0a12a6fc6f5025e537644e851ca9b70c1c91b47e78fce4252a6ccab7155e503c3c3853d21d9535e44b8b6c96df) (ReplayFast.packedGroup 6 0x150c29e8a7e97932f245f2c35306b22f92ab4c26d2a455526aa482d705e22edaab3ca79071a2fe2aa2d54515dd23063e388c10ba5551eaa38af0a7ab19049ea55658c6e1884330556395522adc1aa8aa4aac311ac3c14bc9985e0d5c5e4555f95de2b541aa8b16aabb07840ed8a24aab719543298c6e9af701e46bd5559a5aa2d3a59fcb47147a0e3459f4a298af628a2aabcac315d20b7c581555585b60bc44a3555386b20d5c59855518c8208f2aa7c1d90de20d64a19554d8c6e552e30d8660aa9330b416d8ba0aa8f2b841c68a2caa8b2c5416f8ac4a88b511458d554395de28ac1c68ade8acb159429e8545161155062a791b4aa2f1b14a8b534f80ea0a4c9a7553f83fe0854012553da8d2109420f9072a9274b9c26952d5a5aa29141c58a60a86f50dc2559492aa771b7c199548f8956523aa8fc79d0f56532e36f8730a8c710fc24a52d5872e0e345a0436f8f1a0dba723d3ff1c8d2a369ff8141290a539c54652d18526518a600d1e1299646c228cc6f10a31297e600838f0736297a600cc01071a2a6a405c73f02aa202a647c3c104da0c2c8f045678e7a055c2c285669017202c3b04c0581625192550d2d125aa323a531caa1071e0e6c5314aa195420e346024ee39dc60ccaa82c6712a3e1eac8a1822f27fe05eca6d9504aa3f05ec75982132a3d54e625f860aaa6f25fc4f6552d8386072c0449122aa2354b417a9510aa6b1b242a08587231d54ce10181ff056554c60278226824f049c0d055058d12182a4bfc97f13020e544ec5503aa0a540aa7ac7c529e925fe1c7839b12fd54be2a88150aa574d6ca958c18aa5b544416e8bbcaa570b745d649c193822782a94d08f0e1a4242a93d08d2a4b43f438790fa938327fc16f89c0aa470eac1c25501aa0227b2a90c6870c15547e130805506215436473875aaa0b543417a9504aa3b0984a8dc0670481378e3e186f10a76378aa8cc2df12f9545e08184d6aa1b54345e55515876e47ea771c3ab1dc5544e1708a4ca9d70c0ca758382aa2330d41708ba6aa1f1bcc1aa9432a913013ca445503939e540c4ea550d85c22e1aa85c1df0f8612b49f655098f8a1f044f4550792460b7c48e550585ba2e2aa81c2df137554064e682df143553f62f1846d227d53eea8094fb138546de8db94fcaa03540c17082dd184546de8db82f52a01540e5ce82f5176153f6a7e8a12a9f7278c16f8a08a36f30b416e8bb6a21f53ec8878c3305ba2eea887d10f236d53eea7d8a18aa030b845d054ff8b361362a7ec9c705be279aa7dd10f13d553e615b897ca9ef3cc40158ecaa9eb1ee461854f384260982942c58b250953c61d583030fc951e60649478a9bf09cc044544982ce5122a69c1f3019212dc0755415a82a10b2a67c7c507c1529e5368bf1072a30c2a4fc63f08292ee616f8bb8a93b032424a54778f861f1461654338f8a50ca5efc6f10de62f7aa1ac679050d29465288a6ca81b07cc89f53d78c3e333a961c63f08192c362fb8b0ca48730d4537839517e54106a79853d29e93ace30d8cce94a3294454b4b0d8bf21a92528c2df14a121f66128c0f112e2f32188c7b30f4a1ec43ce94f083eb01f403d81d482f707d40bd81530f3a45ec48542e380b610420fac17b02a60cfc3d987b10f3a07ac18883db05c60bac0348063043a21f435180c70e3e460c9eb919f161a03ac7598b0b03ea44fc0a381d500fa4b9c98541f585c60bac3518afb07fa1eac58a8cfb03ea3fc456b828b20820b048a14eb383d61ecc42784cd00fa4c2a586c33f0e3e054c1ed919f0f8a0bac17186a315f6031c34e86a100d20874347849d01ce2c34585853d09722c540f085d5117e22ec44e888d0a3d2c360f587b30f56213c266930b2542021476892372889147e37883fd293e147a188c1eb02f60cfc3d987a50f621e743d58b0d00d2018c43e80c70e3e467ca3280e7227e051c0ea807d004a0c440b1910d2485385632a8af0961b05ec586815305ce21f435180c70e3e517c9eb8ae715de07ac3d9868f0fee21640ed8aeb144a4c3442742838cf20a0a586c17b067e01a410e887d0e3e517c8cf87ab02f6054c9eb8af1067e38543d287b10f3a1954a6d8bcb221a0d5c80c82451fa921f60bd879d25c6500a3a0c0c72805159658b8539161910ae04281d482f7054c21582eb00de0ba450c87ab0f3a45ec9d093eb13aa1bcc1aa87c50d4627d40bd833f2592467c35087a50d1e333c2b294af1412103429e83fd281a42148438557084a477c839442b80de1e748bd81530e82512c3d593a127d60bb44e786f30f821a8c4ef817b0d420cfc66794af0942193c4f1840d0a7a0ff4a3b90e721da227c44d85570bae21f4476944d21de10ac27487148e8305ec3d581530f3a45ec03793a127d630cca5389e927421a8c60680bf0d421a3c3d594af0946533c611417b867e054c3ce917b00de4b249d0919f0f564fac35187a502f60ba41758a1913aa27d4a6f8355293a15961cb838b130e4f7c4ed417b8f3a45ec037815302f60bb44f393a10d46277c252944b067e4b248cf86a1199e12ec2a2864f21f615944f1840d07fa439a2b2c6a10d461e748bd854d289a4f448ef814d21a63e4c35c84ef1d6505ee3ce917b00de27a40a993a10d46303405f943518661eac9f594a70de60f3c61685b90f860cfc964919f0d3a1a843d2868f0a8a))))) (q (q (q (ReplayFast.packedGroup 6 0x439446881a107724fcca32944d00da4beaacbc675089d5136a2692faaa13190c3db54d1a73a1972a26c06724ea180c2fe865d19dd4fce0f485ab086607149cfc11d033526369cf82f505be26329cfcabf05c2264a8ecd28d05961a8c96150e58fa6156c2f14b5389664b3a4fad329004a47d402a82ca93c72bcc4d082f5163527561228251203123ce10082cc91a30efc08e81a08b5b12cc89a451fab2e3e4a28cc02f11e6083a219c11d086611d45a94433a9a20fa4ade855b016e02bc05280b303d2170428c8433038607140bd95c5136a24548ec93f2886714642d594d12b7a156c2ab89e30a3e16b405b84b307d2154429880af014a02cc0f490e50c5627d4a2688d104c2286450493a1043e08a41fe89d506aa10ca4fac9f505d626b2872c14d033a0f0c19286ed00ce432a28cc51f05ea14624f1c61d0cba180437689df878653ba28fd5bd0ab605342d684690966127436383e90aa214c405790e513be27a44f189eb0d221bc4a84864f0e2a23dc45088950a3d16b6a6883e92b7a155c2a8855b016e02bc05280b30b5607a42f285ad0f360474a778325063648dc0a38067267a432c37685f70c3a5474ae0939f21ca56ec4ef539fa73e513617582f511a14e7eade81e901660294a68855b0aae16b408e85ab29de0c9403390cb0dda17dc2f2879b063648dc30e855126f24cf4057851928d24e7c50c50cb8c124c8c0124bbf8c462efc34647f5ab52124a28cc1dd2b7a15442ad8531016e022c86582e9094602fc5bf8b6d07fa037c28c889d0fe94396a2683e92b7a154405b80af014a02cc2d581e90b82570c6118b4f12b2448c9d095c12b56303425183fd2b9a11bc87255cdab9a11bc7c155cd89d611bc86255c78d721342ae1c3e92b7a156c05b80af2b7e193c5a986c70f82571cae150f18c021972865c0b7014a02cc17482dd12822cac5ac91232b812d4ea6883e92b7a156c05b80af0b5651345a990cb2b7e571c4f495090c9e53bcae183c30d9227b2865cb53015e02dcade94d107d216aca26855b02f6154405280b303d2170446882eb27425714a778a191412034c1e18d1113ea432c50d48d1815e02dcade855b2b960f2ca6883e90aa2029405985ab03d217044da8915136226dc9f9912329de16f437895c123b20f0c1d689ad017626e44d48691240a1cfc4684b53816e56f4a6885ab289a15442ad80a501662d4c17a82e905ba25045b68b2b16fe53bc89183c32b822e046888b5921971b241fe90ca96a702bc05b95bd29a20fa42d5944d0ab605ec2a880a5016607a42e095bf2b8e43c45a787c10c9e53bcae183c30d922d4a878d3a12b8a0bb4a7780d3184630341e18d1107fa30d436490cba1e23e2427590caa89b0fa4ade8557016e02bc8f1d1e3289a0bd41748b62a3c7478c4f055cb8f921f14ae4ca1905d22dfa8f1c9ff05d626ba8ecc3d918b207548ec91e2ab8f02eca6883e92b7a156c05b80af014a02cc0f485c102f6571449d89ab169e4fcc89180bf2b822d12ae2d2c92742448c1ec82cb03aa476611591d8ab8307a42e095c0ab870fa4ade8551016e02bc05280b303d21704ae1893b16924fcc891931b11ee225490295c11689570e1f495bd0aa202dc05780a5016607a42e092c927420bb489189e3263623dc44a920513be570625980d318b24abaa26cb47289a3062aded4d10b5607a42f187d32b7956fe5a8944b18650076301801cab7b1e7405280b3023a054403381cb026204d4891953f0406180c10085fd059a1974a8e55bb93d2278c4f588598d222162adcc60105c556de28a86d909b156d619995b3865656c635d8314ab5f01c402880570931534605b80af29a24beaad6c69127f956ae961928d081a4ab420785ff00b6316414282ccab53104c02d8828ab4f015c03855a5960a193c58155a383ae0e74048945cab4319cc34643c5878a16cc08e959f816e06820c8c191021104460f7855b02171f4c89f400582220014085559d8c76198250fca1f145a0b7c512559b84ae0934808538d8c6e4e32511c38f144556661db918aab2f3de420d8f8297d7299c5f583951821529e5128af5072a2b7254fc38f153d297e52f94a6ab2b1f1c3de8c34ab2732146488585152d56465888b190b0a28aa514c58914515516aa49544aa7b092c12b901eaa4741dc213908ea8d351a4a9e907d082e421aa7ac24b04ae409a564cac905be2bca9eac2732a4519e633c93d4a9cf1f0ca7a54778f8251daa6dc70129cd502e380940a8b4b07bc2d240a98d3202a2a42c70129b54f7e3a693de8b431d1c2d054398e0e521296bc647287120463a792d68ac316ec2b045638b7e158a0fec1fd1021547e345951eab1f049428a558da9364cba550caa106b250daa8fc06f2a9a547aac5c32b0efa0cc2ac4c63f0c15561e847901304923f3a80bd027048e3ffa7d6c24f04aa3eb27e9d017213209247e95585807255c2ac1c6372b03187c330557faafe431421090d2aaff109c20c90e6991f323c8cf50a3a17a1094851557d80ae460aabdc419084e108c87346a58c6e1a92abcc7cb15e555de60b8a690afe3052abac417084a42ba5c8c0552aa122d62c78869916a21a2527cb9117360e34527552382ce548a04ac173021e003404a5573806200cc79755718c4e0872ab7c2d705e22eb2a8fd51f02f555b61aa8ad0aad7150c29e8c5e94ff) (ReplayFast.packedGroup 6 0x366c294896f0b7e31344b086572bd61e742d38c85097e12bc6318a0b1c1201bca6b4e098b7616e43978ea50a86321a6cdc5b90b7616fc62685bd18ea258424e8d9b09321eac95d4d9b8b7216ec4b785bf189a16f463a89612bd612740e595d90a5e1eac37f849318f7110430549618b7e16ec2de85b9093a258463d8d9b18ea3134290949d1c1157b6414912f8192382650584af1909366e24e8d372bd6195c4b08c7b2bda581cb0484db0b72366c29084c9092652742d38de1924212bc4b94d9b8b7a16e424e8d9b1b4352746d04d9b8b7216f42ae91b523e62f74946912f0c76378470483371b3544be2de85b912d615bc2db849d0826004400c805b10521ecc63e912f095e07ac503560989b64ce49db9295892612543d29294ac0f16fc2dc8c7b0b7a311469b95ed2c0e315c364855318a9581e63d95ed12c2195caf58d370b3a16e42df85a10b7a311426d85310f2606a490985532c1a31541f28c0b2ace543ca198bd306b250e457c822f0cb9580e25e8c3cabdb31ec2dd85b92bda580c63d95ed0b7e16e4b04849d12c257b4b0395feac17166c4b15607abda12f4af58c7b2bda16e44b184c90b4d57b663d85bd0b7231742de85b918f612744b085bf188a57ac66488290192368650384af18f933262de85b912d616fc62285bb18ea130c2d34c959b5a312a63dd5ed0aa234dc64a85970b7616f463c85a30b52316c3648c7a992b15446648961093a368424e85510cae57ac69b85bf0b7a32542df85bd189216dc26d93390d92581c6254c4f8b7e16ec62755ff8a42124a649c9fb095e31923a5c74b0e9e182a4b0c45f0cae57ac69b85bf0b7a16e4aff843f12c23114b058c931892155499c8c38992757fc21f85bd12c216fc24e85b9188a324c69b560b8b7e16f44b095ff087e582c624849d0b723114af58d370b6e581c62586c91929582e2de85b90b7e3114af6c49d0221324e6498c958aae30e2649c5bd0b7216fc62286c92612312a4b0d60b0b7e57fc21f8c930a9e2584b0784470996199403289f69927583cb0595ff087e111422f95eb0b7e16dc2dc895d18aa1cb46498c952bd9324e2df85b92bfe10fcb058c550a9630f4b07872d12ba1114af58d370b6e13a48ef8c932bdb15cc26495ecac1f582caff843f08be195caf58d37097a58342df854f26723102b05d5ff087e117c32b95eb1a6e582c25e85512c1b16fc2dc93391879582eaff843f0aa21c2c332806f18a558262a68c3cac0f48a43e78747037e5342affc45f1992154422f8cc90cae57ac69b85bb0b7257fc2a6933918c5581673684171c9d580e2a68c62abff16e42dd95ff0b7e3134af5849d190a333c32e84af0c76282cb00c0c9093157fe22f855319914ce675884e909da393c99c8d30999316ec2de8cc918ed57de0f785e4999316f42dd849d0b7231d469b8cc918f257dc2ab8c5aabef16ec2dc85bd18ea1b249848c7a999316ec2dc85bd18ea33242578a04abe3333c32e863b093157b69ce860a98a318e437f860a989f313c3648c508caf57b469b85bb0b7a16e424e95f12bee118c212841f1c6200d402b85210cae4e0468886030c7e20a403d80250aae131463a55fd807e02e2afbc49d2bda57dc23c95f11a6e109427986572bf3107c71855f7884a34dcaf695f12bee107cafc8e30abf717d46a555f98b7616f42dc85211a2210fc62d855718e957de22f84251c9213b4686841f1c6257d627c8601270157ce2748e9eabe357b421484251c8557b6af585bb0b7210a423a847108b657b466d8e9f1cf2577444388b723be136c2c881730a063492af6d5eb270d37360b9888711a722dc2c8404180820fe221ec6750c1501e62df85bb00f219bc21e46578c1e1aa46f6870f04ae57c432b88d3106e4e0429086010c8e46d426a8d7d1b9a03b4af655f18c5e4e02af5c6252bd557762df85bb2bb957be27f91c4abdb0cdc5a155eb8bee186caf584250846105c75293811cd957ae30d85f71c9e107c2148e312702390aaf4c14d1a1902060408024abcf01fc01255e380f6020441453c184aa4f02aeec077086d34de69b8e55084a108c20b8ebd1d564edc7384d37abba34dc01d95e2abcb05cc2c855e38b7e16ec2dc862508ea0fe4675847108b6136c75b8e8702e601dc2c895e1886e22c646a88b0abbb577472a80452bc23af430f850307f15786af095dd1caa011421483f90a1a3aaaaf0d5dd0c4a3952aefc0f90049310e2a88c42abbb108c0a68eaaabb70a8c8d452098ade135c26986ff257532c630c8cb08bdb154c9f942fd848e0cdc10485ed102a17cc17e511183c24822423c03900aa211a791c0612bb53bbe0f785e09dbf3b7c14c828b1ddd3c5e88882409e1f3c3c78b841b1e45576e3238410abb31c0c29755d78bfe17e4331533b8c2e4ceaaeac6c10d7a1edaae9c6ff0d821eda035c7b90e7e4964035875eaba31adc35a87b6ab9f075c1ce809102fd38061c187530e9a134236ec5590db937fe7008dff03a9573637c86f70c1557161098332aa431a04a9051858faa4612ae1c22925260a8c13055c1826a07bc37e91f302a20c8498855bd83e61f5c8b755bb8dfa4faaad5c7c72b55112e225849aab57077c25885d4a89b14ac02f8412a7e71bec29749c18bee17ec09d84d7003610424c6c98d158e267c16e8af0886754ac4e041e9886607a42d5811d0336)) (q (ReplayFast.packedGroup 6 0x16e46318595151625bc032849d0b4e12640e584410c1613dcaec45958b2a0192545c657091a16ec09d85b918c6019436c8657091a57ac2dc85bb12de169c2dc848d0cae16ec24e95ec891b1d3c32b813b00ca16e424e843f252a1ae425e84070a42258c24692a50c461d2a246c0650d36562464a848c92d710fc952474f8e9e04ec32b85b90b7a31744b585bb18ea019424e8bdd098610fc31185a725462a2a5eec5bb0b7216f463a843f0b7616e42de8c7500ca127494a84f70a0218ec2054a8b8e96182c2248576920f4c8401780ef232d1d3e32b85bd0b7204ec62e85bb0b3631d232bc6570b461d3c09d85bb0b7a36b462d474f9b5a195c3a785a301ae04ec2dd8c928e9f195c032849d0e9e141c2ec474f827616ec24e8551281a36b44fd4657893a57da09dc49d0276195cafb417f86aa210209dc17f0e16136c032813b0d72283a32bc17f0e16136c9a98064827716ec2dc85bd027631d4032859d0b7616e42de8c750e8e136c21f86b9295112460b58753070505fe24885bd027616e432b8a8b1c3e019436f8c810b1a1d3c0bf839b23f630820bfc13b0922387c2dc85bd0cae2a2c03286df1902163436a896b0dc6169c2dd8c750d8e1e440d781a90f1612743af8905101210fc0bf882901920374503474f8b7a16e403286df19021b1c3c881af03521e2c1c4831b0ebe47cc48288ff120e2f74404885110c605fc3a78c21076e0e8c5b58bfd2b9e496c50392e1175d1d3e0d4878b0b7a16e41f080dd06a6281c0378b088caf12442dc813b0b7a387c24e811d230a308432b83bf075a2dac95782d1175d195e0f185bb0b7216f463a81610b3e0672248cdad027616ec2de849d0cad04ee248813b0e9e16ec2dc912e8e9f04ec0de849d0aa244fa248c13b03a216dc03284912ba203240e285b9093a10fc6d6921f0926101c69b86fb0f6e1d3c3118de10c1534de26d8065141f188c37644918276072c26d80650f561a7c34d84910a5e1ae4507872b192a24f2507c13b0922019435c81c509b6487c37685958c52283a09dc13b0b2a148424e9462988f17f430486ec8b2b127409d83670b2a20a424a8551188d325631483f9002e182a623c69b00ca16ec2dc896f0c4656222cac367093a252409d84db00ca165426b8521004612642d38a0f8c3a24f24b0c61d0dd9252634f8407093124f6b0284252bf10d9e35c8064827701941b389490d721eac34d84db00ca04ec49e862907f2005cac4493d80ca24f424685a692930d9c26d8065093a20a424c86b9080e165449e848d18f524f62dd85b9093a17644b745958c520fe400b8c7a887b188c21e4367893a283c24b80650d721a6c34f83670c15125e0328629091b1874205c40b1c8610a4727440b884a108c7524367893a0d9c21f852b09290d9e00b86a30f661eac26d85b9093a14bc24683f91b5a25cc4a484af124207ac756856f08f202c416a893c80cb12744b0806508160d9c032840b0b2e125c24e896100ca102c2ca84bd1c121e6469b85bf0bc206e40f985771b3630fc25789ee892f12744b08065081616543cd84bd1c1257ac1fc8597002217840dd852f092e10424f8c6010c06101c6274595881601942df85bd0b2a27c43e98dad189127c624e896108160d9c0324595881601944b08d370b7e16f424e8da10b2a1b244f885df227e16640de8a0f189527c669b85950d92102c03285bf0b7a1f3c64a4595893a258420580650b7e16f47048c390b2a17840f98c47095e27c2704c40b1b5a01926d0c40b00ca258424e879d06cd05960b280249b37366c27184df0ad639226cdce4309d215ac74f4cc98f9a1cca205c06512c257ac2df85bd0b72102c6228cc91b36322a664c5b90b7e102c2de8c451992125e03295eb0c76125c6cdc4bd23bd332620593d0989f169c24984990892072c264d5d90c15102e032840b099212f44b095eb093a313c64583f9087e005c646c5a70925322e6458e43082e3982645c41d084638c2627c065087e102c2038065099212f4af5849d189e0fe400b85a70e9620a40e284710aed313e24b849d226a102c203852912c257ac5088829037a03242dc865d22e246da508c79d0e66333a205c065087e28442058497187718ec9bc4a118b7a16e424e8da08817019421f95eb093a102c94a84fb23bd102e032843f0b7a16e44b595eb093a102c209801100b60fe4664882888171a7c2058829019a477c01d924c941f10fc4144657822231e2085c7cf0b52177a032c06512c2127408584d38b463bba24bc9610cae283a085c0650216258432b95eb1a6e16dc24e84d3281a49140f9879d0f421f4c2f092e71422135c24b860108b21974507cea50846393a269c06512c234dc2dd849d09a6177c3e987cf1875134e0328961093a134c2ecc1ef227d134e03285a90216258432b95eb1a6e16ec2db849d0f3a1e843e985d91422283c9738499105212bc269840718ca197499c410b92c234dc2dd849d037a1784085913f0f9e168c50880c91877283c2578c6519161b246464a118b7e16ec6278c3a941f27ec50786c9142101962df85bb0b72313489785bf0b7616e4626849d1c1220a42de8c751b36101c4b789610cae57ac69b84410886182c25f84cd18c64ce42dc85bb190a1984257806514154ce699c8ea508b2138c72740658b7216ec4b780649c1316ec2dc85bd18ea) (q (ReplayFast.packedGroup 6 0xf241328da907b2013471a828f11d62a8c416882b055a44ac40a8d49000222021e4c2a7269901369c8808b0a1e39341268e0f07aa07441e481bf07b20f4c2188d871b5209941478aa3157a2afc1568d49005622043b98815103a013c026804b10561fc471782690cd6263406b80eb0126127424281d902aa158c56045e99b0e022c6a48e5b00564e4428785e9009e38bc4218dea8bd336a42878265048a17a2421cd8704ca143c1ea83d707b246b42428e3b108624f406e89bb066e4d7c6e5493d88c6330a421c06f102318ecaa542218d32528a0d2c5450f8619541ab8221013a4fb447681a528d91ffe36f8cc88fdb074c2e081c10b8e1ffa087c10f093a210c6b281d30b8207042e387ed0212097c8e487ff81d6314a3f6c10f083e3a9a087ce9108ce392c0878a7502111e4e151957083f707ec03a87da821f043c22a8e7e821f119c7258963127a210c6b285c10b8a11bc6708077021e34b41948eb91c0a185440893bf10d6235c365870b0e2253b4750410f92c61e4c08793ab1d71043e3c988431aca0c947138171021e1ffc3f6809b051245da49ec8431aca119c72587b10f4e074c3cf81c1039200b40188ce11a5a45dc073832906460c748b782a1108e3ae471383831b7e44cc6cb8125023a24f415b8a4e93e317142e3840a9087210c725847513e129d620d8ea693e327c4725884392c6210c6cc49f193e2074c0e0849d01d617042e38c5293e3119c748496389b624f468e8eb8927b138c2778ea118da34b2434c2b70ee5210e421828b1b7d210e3d881d30b8a171c14c8ce1259a0b2c23a846f23ee392c74884171cd11e4e077879290231abc3c9d3551bb91dce03a85e98ee617ac2f48225844a09a23b9d1190dc220542f7882b04d11b869d891188da707bc0a846578b16076c8c745b78b064a5a168c6e10da6182a0d9c32702a104ee0ed920a80cb16f42dd85bf027606cc1688c4303660b442a8849d0366165c2db82d10276019408892ab0b7a16fc6048c390a621e4c62481ef261207a42f28c4b14ea1e6c1cd817f0b1a2f447128135283d16de16885570365102e31d840c86cf1ae428086ec85a30b44032416582d20592040c035010106ce2de85b90b7e04ec62281b3081614841b3440babd6477c2dc813b0b7e16f462285bb097a31320d9c06503660b4659e83668367019499e85bf0b7204ec03282d10d7257ac2de8c450a9a154c37683e51816315429885bb189a1b1c3c981a903661e2c49e864b0e2a23b4421840b28660e24ab3816b236252ac17c834117a5102e09d85bf0b7257ac2de8c4506aa0d645e98af90e0e19fc54643678276102c8d68c8a85a304ec2df85bb0b7231342cf836700ca04ec2df85bb0b7231341688bf90b6e0eb40d045b78ea60584193832107050b462de85b90b7e04ec622895d00ca16ec62686b92bd62044305870302c216dc32b8327033e4c540df81e713e6302c3b98c570ee21d1c34587b716ae467c1684773871e037465f465783c6066a2d0c8690b2114ae7128e1109d6341a24bc325063e0e0a226c74b087a15da1b3c065027616fc2dd85b9189a1ae4af5895d0b7a311440880a5016e02cc3058b5708c616849129213097a132c14286ed004a461411a8c0b05a30b445d441afa53e1d7a09dc963092e127409d89f10cae11341b3879d0f3201942dc924b087e49243b9859b092620a4376852b038a06f406487d5151606bc64884af142d2a2e63484af13f906be2dc8657027628143cc80650d8e1e440d781a90f162a2c0828321064e50641c18a5e9517258c0a84a05952e12bc4c249f192c6113409d879d00ca127421f8829037a072c6ce815092c711341b3813b0f3a019424e8729249610fc3b9850709261bb44a4c5f72701195e6d6844d8cae113238bc25d0cc9134e2ab849d09a511362dd85bd0b7231d4226894917c21786a8b87e0889b16e42dd849d0276178438b849712de16f463a870b0f3a1e6c03281372576101c20493310a021304a9c81510816575c0de806d1052113401247178b7216ec2de8c750a9a1c5a3a7c1f107c51c5e2dc85bb0276178438b879b12922f843a78c2906b22c449f58bb300de0b74505474f8276178438583670e9e01924a4c5b90b7604ec2f087170e160d9c032835518521d3e3e88a0e8e2f178438b88ef11ce195c09d80650d8e1e442dd878b0b723214257874f14161f446848c8916e252843ae839d151d1c5e03286c70f261e2c38c84290e2d1d3e2f0870b027601943b887d88caf04ec2dd85bd0fae195c60f8c77095e281406482eb180a2da232bc13b0f9e1784385836700ca195c37685490a02322c20584070cb9195e2a884968bc30d9c09d849d0cae04ec2f083670f3a01942dd85b9093a25bc6438729190a125c2578a0b0192252463d88288caf17842a8813703de3bbcaf781508bc316ec2de85b918ea1f4c63c45958b4607cc2f0448d8ebe494ca674449855a352a09dc0650d7212343a78657027601942dc849d0b2a112428389632bd6169c21f95fe8893125c24e874f0b2a123432b813b0b6e16e4b0585a713e2313c3a5860b089220a40e885290f6d16562468657027601942dd85b909fa318a246c0650e9e16542038a8b0cae16e42dd848d12de04ec63186d908821bac30545958b7604ec2dc8657091a318c03286d90cae1d3c24685bb0276) (ReplayFast.packedGroup 6 0xbcc17a8ae8994b3e0426f8f7c98f3080c02b80352bcd0d4637e835098db31e46618c6d09c6329263ccc791987330c125824d20f9330eacd902298f331b463c84e5194b40ac12b901498f3329412b901b06523cda636c24b049a31e24eac9d504ae31b24eaccc313aa3eba661c24b18d931e663c909509ca3d9263cc32918f1329679f8329205d2e6eab78b9b05b63062647c28f191d32561658c93867e51ba647c02d191d0a0633b8280991f03746c9490192023e9c1268fec9203094c12290229047181441142d992020b6464749e9837a0b2a16cc2d905ae27a2647c9c905de2e8a645c3b7262532066b7832a98f7456480a4c79a12a138c84e4c7784b2087260fc2010c8e307c8904c6d93aa3e8c1268fd498b753fc28a49d584a6275262ac24d2025313e7ea870d1fad312e35c843c931f264c1aa898e9893188c6b74c4385360132140d2dd0502020c1654c2188ee067260fd4db0c152fa60f692e526252f1606382ca978702fc29c9205258256aa52dc677055235a24f6c1df26e1268e2ab8eee911f193c70a4869826a50fa411c271226d1f6e315821c8b6f18042fd865c8ad74654002443b84520b2a17ec6fd22850af639b87350f424cc40b281d4852b0c0c8f942118de214f4928404b8b0a5172005c00b13460bd457a400b85e20bcc4f64007800e4d846eb400780960004238850f037e071c0e681d1001635741088dff066e1ebc3d083290e663aa40038e210f520f541eb83d31d3a1e0c3ac8be9179e2f141ac838d15b653bc52d4211801635740038e21037e071c69182951d3a06740ba8210852b012c00084731a46001c71081bf038e33640cc8171001635740038e210423143c1ea83d9271636e41b18d3c8017002c14a802b19b1002e0df80071c4208446dc836300160a2428781cd03a2071c17e42118016084401582a919b108461ec83d50cfa39dc0058289000e388402580010a1e4b3466c8245041220743f8819708e23a720cbc0772291002e00580071c42065c28783d507b20d8c15b8b22832f0a44005d34d1b71001e1088d5d0a1e06fc0e381cd03a2065c6ff8247066e0c9c7548617009600042b5820b08762054158883719b2001c5a1800b057915ae1e4828b1b7110ee3d787a10e660f5c59d8ca50603049499942bd8512143c1e488691b710a560258475000108460e681bf06460542025c19700964e2c6dc83231c4207340e881bf038e4e946ff404b87e2208c14a804b064e0122025c295079236e46ae82931046012c74e8cd3064e348a025cd5d052a0f246dc82930c3200cc108881d10da1fc440a88d5105601d441193611bae0fac28781f9064e348c07787db009e012c60f866f277e46644758d7b0876364c9a3836b057a128c241888f0b6d0a564118d5d26c2375c019861907aa0f647108bc3053a0a54108881d0fe20c046dc8677050e01cc04b80dd08d63a22180c29d0422205441b882b00ea0d8c13591990be639dc18086b909fa15ac07684d6978735749b08dd71c4200cc28781cd03a206fc0e383d919b24b346dc836305220bf617e8dfe852b3a746ae8823006618643d481c7053a0844669881d1a461fc499882950aee361c6dc48239aba4d84754882317860cb260fc45f1ced2f0e9b08dd71d5200cc30c850f039a07440df81c7079236e41498211102a20dc6ff8337048e2d0c0058868917313a49df48239aba00cc30c8cd9117238844118e9d178613a46a748b987b24b346dc93611bae00cc14888b906c62054415919908c639da605d3af009130262e2927097fb18042fd866297c31afc18a4bdd8d0e323a5e9c39526490dce1b9831497a30eac9c24bb38c324efa5d4c0372bbd2e460e183828ad3174c93c8568971b1f548fd4b85876e0f8a5b4d2ef23c92a2e1d183e294eb031c9ee913303aa1a84a1f442b84fe020c2154a4f8dfa1cda268c56d09a1292e3d58b91069d258e85390a1083e427a49ec4a10d22225a479c6590cb6182a440d59708f1210e623832c905b075407c930e90331864309907c8ee717fc2fc865c8cd7080c47945ab8b564c9a2f8d2bd25ae50e22f4c3d70272523437e834c8ac70c141a44265a4ea0662049c48523590136014817101350006000804d269a4ea46d4404d80020e240df81c707b20f4c04982a3055e36a41328cc3009a372c18e8d0b033205c452683dd1bd5013628783d507ae0f640264093812609941548cc30512143c6a482450056082440e87f107aa0f64132867d1c6a01dc04b80011bd60f7428783d707a60b849b08dcb066e2f2a049c50f1a920914000821f07aa1e841eb87af07b20f4c2b18da90cfa19dc1548e35050e330c03b80931bd60f745c38abf066e09846e5832126ce053430087332711024e015850f048a0a241c483d5037e0f641e98d0b014605c41048a4d1496024c17a8a528127206441a881d0fe20bdc1c680928ac7143c1ea83d707b24d846e5804d86c617c45c240019c1e0f241328da90a1e0f641e98001009a45dc6a4824505162a8c0378e6a809b0f241328da90a1e0a2415882ad198635242f4802b048a38d4475882b272900060008e0f07920994287821f04c24d846e58e4d0a1e1e841eb87af07b20c946f587311ca60cdc3878b8c8003143c726824d1c1e0f241328da907b2000466191c9056235241458aa28003143c726824d1c1e)))) (q (q (ReplayFast.packedGroup 6 0x39ac1c1409d8f860272908c213077e0cca907c63d04ba46fa905c521251947f62a593f28e471c8c39487b6885b4a342169142a3d31be43244dd7807601c26aec5830b1a16246444cd99e0a42d40b98f6e931b0b644c64cc3839603340688dd68d3333646618d5d132d030634c80c0a3b3097433051d58ab657028ccc6f524d9465e24d84baa31f1f34a654cab9d12212e6558ea4902f212c40b51838f4a1e0a8acc6fd069d45261d391fca2630c0c91b512f87464c4a28ec51d035646ba38cc6f306aa1c6287ec7a30f052b2639f81e115914396a8f8bc4a19319541ab950a8b4b1f3c2d2503387560c0c195502f8d325102815c3ad2565406e1ca91e89faf02dc6a44fafaa1a22f27d5c7d30bc53e9e21490c89183129434888c09f4704941954f8f83c606647bec1c302a13c1e0ec815702f93bbe39e87bf0ebd3ae60e487b69d530c9c8354ea784a2092c7d54ea58c3251f2751ce9d1fd53a868718417084a43b274ecff3083640125c8c6191d450d2e181834b06921e8c5c84e918c324462744c6352a6117462c581db0f7a14cc8ea92790ba139fea8f920c9acb07b409a8d65069939de1d1918a9cd706e41f34e698faa5452730d1a124c9396e1f2868c9ca707bc9824e4d83de43923c4c3fd247a14e43c44e4b81a644c271dc1e3023a067271ac73d23aa1ee436488a92791056e0ad811982320672717c60d1fbd389e89092b49c43511c1994e1f83c6316270ac1e32991307e60f8b170a862c0260fc5450a7e2c12564c38f2a692afe2a2853f1835105694692b51a210af615e8ac900ae105495a80d3238608049468647224221a42168abf00e200dc70a92fb04e2307c15386230665385602b82bd082a4ad410080d3251a448421691c3157e01c4009927b19164b7220ac2bd15924dec02b8d1108223c8c8c185ff19f60b1c0e281bd0196031c20a8e151916514c9894e15a5f609b41ec91d7006e37ac00a86010bee0c54704854d06560cc41e086ec9c1304dc0a84deb826e372e2a981509aeb0bd45774a299452564255fc3d903d601a455f884e9593015c01c95a7018e2b2467dd2b523060b2a564c3d900ae00e4ad380c723b207ac42781ff1e4644848e1842d157f021497a48918eee1dac3db488f8c46353a416c6e30e690af615e882d27c2322c16c482d857a4f8415e8c8b131910b6321870726f102a693380a8834b1bcc0d242bd885a12d415e476f82ce537a2d5c7c70c9e1514a0a42bd885a0af496b81eb019203ac2d581eb019203ac8bd879d245d16ae0588da0885b16ac0348dcb057a4b5c02b83fb003a344420885f70ede038c987882d19f62bc455f8ac915ce128444780a9112221ec216854309822ba267dc057082245ec3e88c6d99164bba602d0cf21fa13bc7c748798aa2179a416c0691c12387c43c95490aa213048ef882d173521e632a85c919f6409c125908e8edf015c20886432306344400e85ab1b960af496b937b07f631b43b78e15180a33ec70f94771bd6151432a81a7085a21e44468d75174602a46064d7585b635d45cc4e1f98660b6c5d24c058bee01a4704476f8ede30146d04e158bee01a4aa28e0993aa3786645821c98db015c2088d11003a16ac15e92d726f60fec636852103d60f4c09b8d1b0c024b9c26b8b1b826e4cba3b7c3d303d61f5c8c585510bc62c6c3b787b698db36845788abf15922b9c44784a10152224443d842d0a8a382258dc13700d207ac3db884f1a3646446f0915e8b572c6c25c85aa905b31b44ea45ab905a0f6c17882bd05ae2eec32a83590f8a2c6c0f58e151a22154489f8eef0b561f3c5298bbd28d6217c478947b0b462e6a70ac3db057a4b5c6d08b1b01923012416c2bd07b636fc96b8da1163601a40f5937b097202c460293b92936534c0e88d110aa220b40a84b1b87b607ac15e92d707f63684aa281e10f9602c458d8e15159215142ea94151176193c4468ac7015251e457d4b1b893a483c67d4ac995922c6a70ac7cb03c20bc416b8bbb1bd7151432a94149b970af431d91e4857b372c15e84b523590af602b8deb007207fc7028dcb01c603a49bd82bc9c1f12e4aa24e09980a55126f5cdeb1c0a372c07180e926f6015c0348d171b7e0af615e84b51a210af62a98137057a0542702c6430df64de26f5d2d713a9378642787b702ce46426e5cd171b960324a0181eb2421372e6e585531a21372e97e81eb00ae372c07580c9003a377607580c32936375e5d4815099f7551424f943709562eac16b8cfa9b9702c4a014dbf926a24a416f892c9413266457582f5141136e633886730f6d36866d094029b5307d4a6149e993d20f9a6d0d2fb02f62f1220ad2b52872527c20a82cb0c864a3a504cc2316160bbc5044d9d8d121a0c3054d9b8b6a22026cbc2bf24e64b726c3d033257135a650d82ef18692fa65f481ed1acb1e6c8b74d5d85e22782616c2ef1859353e8cf860b0cee44ca6a4c3bf03410d161a294908aeb15bc2ba84789a7b3e3c06e8eca980719c433b920c953f3f7c14c8f0694c3490c54f8a610736300a54fc38d153d34de4c382dd14a534b635c84d69a471eac3ce87368db71b4436d860a9a170ef48d14d09a00a1c3c8034d07a6e64b2a0f9c1f301d52866220882893c7278c50c82f305e227aa50cca1905de30ca670d5bf2b92512c9fa4cd993fe2c0c1778c189987) (q (ReplayFast.packedGroup 6 0x1e7c5b38a81150e1a2c2e085c3150615fc5af8c6505d645ecabb4a8396ce2a0454387a70f3e15e43c185c118d21a2c5b085c107760bac60b4a8196ce17042e18d2715022a0a693c5c10b86162c2c28c628807100c6934b679a3a40bc08e8b6705121e7c2e085c50f5a170c2ae873122ee4daa201cd3909d2100c6874d2789be349a864c53d18b9413635691bca05f070408e81cf02a12dde39591dc96cf40bc2e08b6716ee41342c083bf07862df2826cb77205e17042e183bf16e12dde5b3902f0b860efc1e18b7696cf40bc2e18b67077e2d7a5b3d02f209a43241df8b66a1930f0c817504da05e17042be83bf16c12dde2c3857b16ed40be2bc81c91c75405e00c80709cd74d546e749438f321e8c4a1495b8f561e7434f869b124a1cca4a2d4b90452502c10a82170272467c95b436b9cd653ac1a6879906d524ee33f86852b99249637186d50c15245606680d1022d181e18a831b19f1129e19d84a70c0e24941dd83c11229181e253802105a60b74303833b076e0f044ad46078676251449d44a78eae17f4303868d06760edc2534fbd8df61cca19ec20504020cf27d9c1e32436047c7be48ab8b0a22aa48ad2c912293c6620c8f189f47186c346405f80be45fa777c5852b453bae0b587530756516275cc16b0ea646d41c141e583ca02bc2d8927503353a6606880249d2b077ca9a4e91870e075415f92029d1f02bc9e948ab82ae46bc455946a9d1744d47914e7580ae375a2b4c15703b615a272eca4d14aa299c1108a6a9c7b1e7c3ce821f0a1e0754889813522464dcc1204e1d8f561e743984dfb8c7a080430e8727228a574433d860a9b7f18f48ec4db78c7e542243ac635009e0adc1f68875193d362e327931a8ec70e6ca3592530ec524fe49f94429ab7356c1458eea9ab73ee41478ed88d831b042b684d89a3f1abc99d49458776251266ac5a3134532c60e38eb886a3081410083509233076c48c49178bf6245a654c39b1ddd25de37990c887670ecc93442118f8208424bac033196125ce30e938c818314e4060444f8fa6113a4b8c0331d21134636084d086e703fc1b9496d8e8e52ea45cc6151171158e30993c0827304e42b1495f8f9656524acc0651a3d255e0328e3c92ab019474a495380ca3a3a4a8c0651b15253e0328dfa929b01946db492d80ca356a495c06519a924a60328e749247019474c492180ca397248fc0651d15247615a802123e90256014809490170e54405491b83b63ef248cc7bd2509245e30092a0922700ac9a748438f8a504a3f1c539205d1f1e3de94e28c131efca6345eda76643ca285c6b90a15158637b8ca8894f008425382dd05c22562253d507004112960648828880b047cacf433b880a0cec01082df05ba01bc491433b880a0cec010806f12b20b8448e448380ca3872202c33b06db10141b6895900420ad4aaa440580420ad46df436d85ae00821b5c1bb07cd0da62fe86030cc10cee5c6833a8043245c100820327ba008219ed1db12550cee10281ff07ca3e8c4214339826e17b2011c1bd22dd008648b8023004212ec48b833d06721c7c2528369094e248a19cc33d122e0dac102820104061c7c99482c50f561a3c3ce87a5124602ec0e281bd23de0e1c8b787c7123a0ce41758914867324740f0891b123216e4202833b0782249419c83bf12250ce639f81e1079e16e40aa92650b1622ec88888510fc60ce41b6433b879e08141008203209a40ec19d901c880b0e24494891e86d70dac7d989170402080c99482c50f3a06f4202892d07ce17f430383b707761a32202c91706d64ca43d591ef0f3a10148bd894c880b245c19e836b080a120c1018201058a072c99487a50f621e7401183d90bfa33bc8d694d10f1217b44aa4483a652080c1008481858a06f496f4405a652080c10082c5037a1e74011916f12a50dae19e8fb3122e0dac17a836107b60da449a8405071e18243458976880b02fc0ef80230402080c99482c50f561a3c3d281c5039647bc4a7840506aa33bc4ba91ad0bda1e244b644058f960f2c2029111284621842bc8531112a120c24083fb086214bc2bb896d12e21bd4097856086d7245c17a82050402080c99482c50f4a53944a843698046257a19ec021122e25cc10082030e3e4ca416289210f3a06f417a916f12ad0cee1b4836b06760cf48b34fb3922e008c38f8fb3202e129449184a712bd405e2fe8603048607fc100866128753ece48b871f004225cc179892092bb25740ff82012b0e07fc100901692bb07fc10093f0894b008448b802312ba1294490495d8042245c01184b10952257248fc91d12360e3448944a5894a247a335d01504924252304c94112b20e2c4a845df8b060562227c5a30aaa177a011c0d30d4619aa010c9172652080c10082c5037a1e7495a8609004600843038fb32382113c2cb85e30aa213528e0c9172652080410182c5037a3ecc0e287a50c12008c8e0857709ad470648b93290402080c16281bd1f661824011859709ad3ece3ce91c09dcb3b4c1478fb292970a2c14c8ee4928f1d1c3c14929816e54ca48bd22f128e252c17882f5125201bc48b523d840a08048ed4eef8b0a3bba917cc8b07ca48962fe86070d19487e10281ff23c304941984785840a080c1d791e08ecb01f4075409f83d6018c985809f24f91d8e3b287850ec539ae3d1879b0746) (ReplayFast.packedGroup 6 0x6040ea4be18df6154c3994b778fc233d25a1c6d9111d0d1607480e3026a47cc0ea8d1b0bd20d14986808502d92a6604281d48caf1cfc1ca86569527079c0af83a703312a1e15393e491fb186c47e95a0950743c4376410982123a4202fc10900bd29f60848dfa94eb04246db472382121c8a535c1091b2d299e0848da894a304246dc49f18212387a448c10911210d16084834491d3042489d442b821210aa472c10917c1232e0848a748bd304242f448c98212524a456c1092ba5221608494d083eb04240fa483982125752407c1092ba11ff60848f168ff704248eb47ed821245423eec10927391afe08486be8f6f042462c47b5821245aa3d8c10925cd1eb6084917c8f3f04248dd45c7821244322e2c1092301170e08491448b8304248a943e7821244f2079c10901e5089e08487b683ab04240ea41d38f7253120d7c1550e7e06ba0e4d5cd0e650706084805f0821064608482010ece1dc433f91bb0c15043e1b8830319ad0426087849d0b8204240c8810f0b82171c8d684170846053473141918b82064408785c7110a46b420b8d14821329f408441918b82043c2e285c30b8e105c21284231a22398c08482271ce613bc40191791ba1043e0e481c10322043c3cf87ad03a6477471c873083a707040c884f3021d07261f38191021e070427981c8839f13bc9bf41c98b82072469081c1044e3a6c2778dfd039e1eb49aa8dd5069a41343fe920f066e36320e4c14d03831ec40e481d3039e07046ff87b11cde17041f885c70b8a344473188c902121e7c3d687330cca17142e1825f04ba357c6c887b5066e45e46ec47b58b82091c65547b18b8210643d88109084e17023d8c191021e171c8d6846b1cbd1b2e02a825d2455198e1cd91108b830644087847107ce170232fd34b1ca117060c8810f08ee1fb471f456b8c0217ec33043ef8a7231821f3c19108d6043a175c62316bd089e0c8810f0a0e2dda0c8c2270b82089c1f7819102120f9c124861305d6136c9a180ed11950fbe113810907ce184c17584db07de15ac12a865f115a36d4735465f844e170669388848ad70fbc113810907ce184c17584db1bde3834019949910de207c1298d7087df4dec4f882271a4e2214175810907ce184c26d82550ac620748ca800502e611d454343e78cbe089c2b593bd039e070436587ad039e089c32f8191043e0d3c2b583ef277a198c2bc87b103a61e7c2e085c5038207242e38def064a0f9c0ce8e13059605d452883dd14aa29ac52680c114cd197e113856b07de4ef4331810905d6136c0e787ad0cbe37bc72b9355069a373c357832f1b5e23944748837232a4f0c002833702e61ed466382ab23d9197e11387ad0f3e1cc408482eb09b617042e1937b0cbe2a0c40787dd0ff6183c38786cf0b0a162c64347dd901e2a0c32f937b0fba1fee41c8cec8fbb0bac11383ef0212136c307870f000a1b3c3fd8759106e1f72407ca830cbe4dec17582270f5a1e7c39883ef277a042426d85790b8207040e485c3011605cc0cd8467101e183c3878a931d7e2a62407ce73101e3a6a541d37b13e337d440784671bf9203e113841f0211197e9bd822707de0424474919513e2203c6fa865f197611a420f8dfc8cbf17142e180290cbe45e46e349f191d2465411383ef0b8a170c4f88ced0052197c8bc8de693e34dec41cce73044e0424234841f1d35203e474919511ca20dc175822707de136c002817302ea1f7623a822707de04243d881d3039e1eb46608317069a32d49e183370f6a47b402a8259053e44cc11c456b8cc6089c08482eb09b635146a687dd1ada11d45418ca3101e05cc6d7856b11d11f7617581cf0382144c365d33d02a1198e11381090cc600c41f786ca8cc7089c08486630d974dec20d8d528cc7089c1f781090c220bac26d83f310de20149aa937b0cbe106c6e8465f9d260baa113cc9905d613d4175812513e23474113883900624d5417584db0cbe379c3ee83f30c3235b48bb82ad065d197e9aa82eb09b617142e18615229e21ac46b8803168603b426c86010d5a17ec365870b0cc6197c1218db51a812d0e17584db26fd20e60e787ad26aa0d3490782eb09b6340c69c8cff19ee185419b8839293222e46798d29193920e635785c50b86219c435883b106e235c7448b430d96090c076870b17fa1362113c1cf0f5a34749aa834d1a1e395c6e780ef1bde27c49078d7f0c6a013c19b8b43107244ac12582269a5345dc155832e9a3b326427b82ea93e332644f88d1d1aa634a4395825f0cc934a64f88e3305d6136c7398d271a2a4d544018dd09a4f053464c4d1d93e238cc17584db0c3236d44f88df5039e17143d685c3048e361490791790699197e12f865e9933073c17581c1265d2d9e31e866096bf19dc3be82a70d192a0e3578a82950f0bac26d8d3526852a0e9aa8d409503193c3298a2e94ef184401883f28f4f3264752440386b24d5a175cd1d16ce17042e182eb08062a043d38a77150616246424a838b82170c24f8a8e94ef15ec2c18a968f4f1e9c2c185c10b86171c53b858918992a0617584030b82170c2e38a810b0616242508c4c95030bac2018b6709421e9e2e085c30b8e29e42bd8a76880734a43d384ed08051e9e69c8e9b09d6119c72b42eb96ce15e43d3879f0b82170c5408a870f061a2c5418a85147a0bac1dd95769507))) (q (ReplayFast.packedGroup 6 0x252e22d8e8a90971b6419942979aaa0a2442580c7052e252c664460d8c1a1a32664c33b1991252e6aa894b10960a5c160807f07b20cec144803501ca27d4535d12314d50a5e6aa884b018e252c33b833b05120a5c30d88fd8d1a1834a8f82ca8c1b0f64160863d13e10a5e6aa884b018e0a6414b833b05123c243068c9505961e743d2833f02f6467c368878308d611c49e78f048c1b0a5c14c860d1e110c4e189860a9097252c6aa8289109623f408cc07f14b60cec965815f08ee0464664cc9505961a140bd919f0da2536208cc035037a046448e49f18cba1716ae685c491fb0a2419d884b1296296c03f8d55057e00d4965912313e1212e14c82971aaa23f495a8cc91096014c780484b852e0a6477082451aaa4ad415a91ad1e06212c64f49e9aa9a242c3e889e89993355447e92b5129619dc14c829705123c246648f010c4a1a342338f0518a648a40de841f059655f47814cc9852e0a6478488fd04c2374247ec94b0cee0a6414b8d5507b20cec14482c10c1a3c2430d88fd0c7a1a3432e88e92b9a29f4664460d85320a5c6aa860d1e02119c22d8f05226a3c8c20f8f028c1b35546e8822d05320a5c20d84271e064e043064dd185320a5c20d82bd1e05373e185832c9b8f1dc4407494b852e0a2c4a58475206e35548e1846f276a10949dd8417235a40e26dcd46f0c821b6ca6c428d9dca0a3414d8ece9b6f3f8c14d8edc9b6b07c40754da98836109c7ed8da91c5d36be2338fd89aab35546c84da98c8e50b26cbd31328cd364698993a09ae3249470e4c21a4ea30826aac74f00de50aa54fc14f028e0752306c60d153d34f693a81d49a4f03dc01249cb80a2272a5abc3d5061207d40124821a24620824fbc9ab134e0d544db46dd96ae27da280c33328a20cc2227c76d0fb9014e23884672666268c69386dd271218e475986cf1ae2116c238847508ce014c121850122ee113c8d68c531b22355469e8b6fa5762dba6c8c1051ab60a049a68749044e1de43b883328dbb349c33f8d71094e4ccc30f95cd0db9349e6b885010d9e187c693946f0d1a19dc6c6c2c728cd349e30f92ef1a2e197244dc1bf03a203aa029c89b00a51a5697e866480a7140434a86cf00a2349c029844f020a4ccc6c685590cc936360a881ed05c92126424935e9b0b09449904d6da6be0cc268fc1351a3d140699985011ad935fe887853d29f535b601d844f020a11d422d8d410d06097c03784a726661b3c30f91e106664a843628103054e0eac31c952d069e0c526aac4f5266534f678d90f921ea3fec014817300ee4d8c1044d21876e1d3a68fd159069e18e432e4bab9756339a5abd3d909462d5a4fbd4b7136520be3d485768d9f18f412e9580889f00ec99991ad089e1b3c233882f13ee14342899097083a42224fbcf5b1ece4e5c20e8f60905f3d7c28990908d9f113c99986cf08ce140c7af46cf889e46b499986cf105e116c7ae482f8a1a20bc20e845b210120be22d908a8d9f113c6a0825f235a4ccc3678fcd1e52143420e8fd08d9f350412186170bd6113c367912708ea3b0a367cd410486185c2f5844f235a11d477b841d1df5113e9998125089d13ee14c84fa889f119c99984f5089d17ae14c86ce89f71b3c2f584fa8d9f03740159345105d13ee06e80771aaa20ba227cd71266646b459e84fb1f0a3e0c7c4844f0e2227da27dd33309f62cf46a0825d04be090c3678f9b1e623e5c79e8617009e18d423a8d3d1d9653dc6b6829922321b84a308815103a0ad40bb883b0fe23dc4744882f066e3e2c7a983710cf91b3e23a8d4104be1b3c20e8f2e8d9f1b3c14c841d1d911b3e99984fb167a350412e8243083a1b3a227c44f18a51b3e26d8f3b1a423e44764804f0c6a185c388802b22321b8468f881b056a0adc7a888d71e8e1b3c3ac8a871edd35c60378d409adb3b2c9688f48950f19dc543482f805620ba6afc7af0f421cca6a9ccd518a53536a8f83c69a8b3f4412290149a831a540318d358d2a014402a8d349a733f3c12290129a6b349c694c6651a2e2632693d583059534862818f9483f7364c0fd87ea9333092c1288fa8932b26541fe8998975750dcaa282d705e2127e24f8baa9a3b128424f8c909a2b128453c4d0f824a0cba655c3dd179d1fbe03b817300521fba4a1c74b0aed23b61be828691473934332489b80c61a52424d21322f11a5e0b2844701111a5634a93330dca199234acdd7266600ecac08603024a079431c863d0c0207ac332855905fa4e8c4a186dd0e66448c3ea80a10d2e45dc6768331078e0dc434a4697a246028409893d5062a0cbc198829f0d2b526c228952c8c9b059c8af436588ea03aa1a0d57f21c507f60f18063261a075406180e1249e066a078c6f10f8a225c655923b06aa04bc34b86951146226c424886311da0d04a6792e90e3a1abc07883650c9a07f2681c3d7026a075267fccf92a2d33de08a8121123933ce0f580c703a933b62ac81250dca0ccc8bb873499cf339c25584a1133a580457c4ce7962a267c24f960115f50dae18183a306d5335e13c816724ba44ca663c6251a9d33063e785990bc532ee294856d0ade089c02f93c6996b1f3c2d485e2995716fc1e7853d025e339c91d4ca38b1a074a64ec1ef026e54ba64cc91d0599017602e805903a9321e27e95c698c3476c62cd43923691f6e01c87da8303) (q (ReplayFast.packedGroup 6 0x1db434292dd25f6364400c82811d37089c3cf8701047d1ed614488e10f6a3254063890a8f6b238415e87b5051204646db83d9057e3a6c2338a9f1bf53a6e02a82bf11c20af43da8289023236dc1ec93e3153e375c6fd47b58f6a046452d837105123a1431183308f6b0a2403f811914b60eb494d80c7192a0c9c97782c1018e01fc1ec818f0f692d2e5a58fb4851f3b5c1478fb69d2719cc3a6860a831f00440c74e9198121c0c3054e8b93a60d544f34e739cc63a72735c605050937ee6fd8e63053239ac78584211e2539be7f484291fd939ae2138f189cc7398c7f384211fd9398e21384191fe927464f08a0106aa274272fd45f2419395e36d8e1c9ca31ec426a4e3d9c7a38fe71f84eb09da41fa71fd07b09de426a71ed1391eb229ae2748f6291c323841448a6a9c7313bc27690d69c67139427384e121bd29ae15a8021007209645354e2f870e0ebcad047018e0a1c043054375856a00841ec827906ea448c0ea4e1f806a061c8bd81ed1c79384e0b285769c1b18a437291de9bff0a146dcc6050629341e492833091c30ad401082891b7237fc130833f11c127a625d8ce891c308ac11683e911c2046414492db13d2341c6f34dffa5c236e61448261045a38340378dff0c4a11d42338db90222379a6ffc06f1c1a09841158229045a0a2415a8021067e04644f491c322663c8c0de81cb19ee05442ad8dff1bcd27a670989e89c1b09841158229045a0a2415a8021067e0464037806d1c1a189423a846723be33546f38e131d09383614482b500420cfc70681190ef20f643b6822705120f0c6838e132266379c48e8cf7193a4c8c3844e13875e1de41ec8db7057e4b743f6801f11ca562a706c289056a008419f811913d2470c8998f23037a072c48e8cf702a237fc6f3855703d22efca4b4dffa3860a24683846f03d2314ca5849e9856a00841ec86771b6e0afc74289e90fda17ec198810f062a007c96e4dfd9e2a3c3420d8f1e9bf73c3c14c8ea29beb1c241134def85020b1a6f3d1c318a612ec6ad47b581ca296c3da810f066137667dd828f1db937565d48d6c9b8f3fac79884eb200536e615a802107b219dc16088fc9b6f0dd404292dc842b1db43bc822682330a2408c82152b0936be1ec912319e536a634e919f27be0a126c8d51f28dd085608c828922ee08526aac08301a93326537839117e5085610a806f1b21149e2938cc921861c4485e4cc98e1e1c4c85f4bb583c6066250dca1b214e108484f4a1b8832109c857496392c655d485b841b215125cea5a9044851b5734398414b828a052c0ea421585120cec08c8217051a08544b9825902311c361f191fb037a49ba293d07120de1c34835404b8116149c23b92a71392012c5da49c98a4e012c3e3c98713b6284c50d87c713912ed61698bbd14a63bbc5da45278a4e33241698bbd073a294a664c987073a286a610c07d017129ae19f897385964adc0e282c712960a041848cdc9297189c74248fd8b8a1a321a3c21f0a1e1afc1a38a510c15012e17682d512fa273402589c48a4f0bb416a897d073a273219fc33f05190a6e0b181d4851b05ec9fd919e831f006c4fa4119851a3554144818f0536501c293811928a906760e281bd03390a5e30d8dbe831f01541468d5505120a5c9b9818f0a4d209e3d187990e61149e01a833b0172078c9278c20831f4dcc01a89f507b20cec14480e514d648320c4c18f031207521f3c1bd02b50a6e0638cc8852f0cec19f817b0ce236e2146c29705120a3433b882708ce0a6c76a833b1aaa0f9c063894b0c1a36dc1ec80e9084e106c7178ed7057a105429388fd03a90a6e1448297051a19dc413833b1aaa0f9c063894b0c1a0a6c6db494b86763254165879d0f4a05ec35086db2ac10a6e14b829b104e119c7ec83e701d23554063828d07b20cec144841b1b523f6c0ea82bd11fb0214a2492dc904f0a5c413861b07ce3554063828d0cee0cec14488fc904f0f9c6aa80c7052e36dc4138ed9084a107c76a8ed700ae252c67d4827852e36dc14d8dd48d9f015c7918cfa87cf0a5c14686771aaa0f6419d8289104e0a6c6d7861b0d9e1a342338ed50c1a4ad425d87cf07ce3b6c20c91ad1dad0f9e30d867708d61a344b982810e921f741f349738f4a25cc3c146cf852e209c14d8d551b5e371c76a80530d9e4ad26e3c297104e0a6c76c8daf051a3554144833b0c1a4ad48d684171dad27a61ec89e89b5f36bc14b882705363b746aa84671daa109c20d8e2f1dae148420a4daf852e209c14d8edd1aaa3b64212841f08523b5476b8e2f0c4a477c2a6841493d3188c4478dc70d19209e14b828d0cee35541448daf256a3e946ec861b1bce1a3425d846708d627a43e78fd91fc2090c41391ad1fb5209e14b861b051a19dc144868d1da635541ec82b50832327c717882710da22e47f2872b0ece22126f3c2971bb235546d792b51fba46b40298fdb082e3f626eccdd9052e3f8c2338fd908363f6c02b8d551b5e4ad420782971fc6109c2908e2e9bb30a5c7f18dd59aaa36bc95a8fdd084a107c2148fd91fb638bc31291df00ae15342074daf852e0a346aa833b051236bc306c61b0cee18326d7c2971fc637546ec8fdb083636ba6ecc2971fc6375432382971b5e0a5c21393811c5d375614b8fdd084a107c2148fd91fb638bc31291df0a9a4a326e8c1e3109d) (ReplayFast.packedGroup 6 0x329675f8e3319493b060f180a310413afe86b90db09da3dea753d35f04ea4a82201c403178e0d5c60d45ed89c617b2750cf1101ba4342748d0b9214213bc7b7437386620dcc1994e5d8026405a161c2c31ff538be57583fd15cd387ea7387bd186d38561a693ff224937ee7ee8253216d37c612b90b69b43094c847448d8f7212326b2d3ff247d2c16582956d15d1351636d873286270cec189838481ff03fc0ea4beb800210646f84ad185662fac9c74ac38496143a060caff15ee2b440608ac298ab4324635441d883a41dc20c908296a32d442874bef86764c3a5f5c37906552956538835714a9246651183910f8e557c48c8acc945f2fac5178e5d072a1ef40ed8b8f0fc62fba572c11502a1132609b84c925750936807824d20dd2b8e62a908e89931ebc2644a2395ca288a566cadd159a0d545714d3983b2543ca1986f115a52b96a53839b071a2b92518c4172049288e5188a231449324e184837e984f0c2c1c04c11a86a0064188431384ea0c4c1c14c038f6256da1f7c53f0a8a0fba360c6c10a291cee3de873b1f5e174a5fbd1ad067103a607480e303a92f3e748822696df0e5448c486990d207ac02e8cf304792d7e10087a30e02171a16ad5cd05aa1d9c1134b51848a350a4ccc9991a712cee7538d4494ff29fc29f854316f52c7e3d884d6960f058c9854a958a622dba548d55316a20d4c59d4a7387aa29ca32fc02b0cbd0e7693a839c883b108c20e90728f3f143c3cf4a7f96ca15145b0417b806a05ec0124a738c9a2a7a0cfc33b033e068401b9274905f071c4174a65960e289a52ec1c3011244921bdc37b01fe0c52517cc11179e309c0608ba6921716242c38a30915b203c3764341868222b475090c7083e4362456d57b083a3e9a264c8ad099123f60188ec091c3108c8b147c7945e28841aa8a248b2b15ec54a444f8e624cf439b439d8c9a0f1a1ccc5f70c021bb2079d123004a03cc0a840e581ca10742118fe6858750947f4411982320b0c52e839314e50e5e357900087232b6c57a8355163d0e2e31c870885870e2c1cc8a6482330e5c1ce839117ed012e2ca82c311c20a2408c804b089e242c9f387d522de06f4aa691328b2b0b0c47082890232012c227890b0faa4f9c1ec861b094e19dc74295cd0f8d0b0e025861b11c2129c08c828922ee097453f941115221964033806d05860b1c16291370f561e7464980cb0efa1ccc0a690ca85870f6433b8595058623f25a5ce4d08d60442548c3d9093d29fe02588e102320a24a3383d31a2e127a1d4ce8524ae0ea4a3349c98e0248da022c045024a3a3248dc15512350b0e1618a9e8f871f0c8e99300927f167c70a410f8662043c1e3427f803e09fa470c04b02320a24037861b089e4bf4a1583d918061a343bc876d0fba1982227c61b16d2473c3bc8da107a6113a46cc0850509113e2278b688f8f1db4aa682268e5f186c14c444f889e4792387c7c30f723242318c61d0ed222122f6ce331f3d165633b8e8516be57343bc8732893f186c9c492ef0ef21db4442438786060f1a173c6310b1615f454842cf8f561e74399429b89721652145c74d0ea223ca140c63b2bb1061e182930e81cb3fac20b8ff280970464144828100960a2c01a80e505ca061c1e981ed0ff505ee891829a81cb012c1449585051611d414092cd01c2039c06b82bd08ee50ac95594b108c61254072817b19ce0b9c167849f176d0396145804b01ca0a048b8942a8517012c140828927c217b40f5804b0512561415e8281023237ec145846729360e1a2f6c1eb00960a24ac282bd050204640a3828b070f46a46db934d0186075216ad5cd0e5d0a3e20f908485172724145828f083e119c6ad404b85020a24025806f1a2e519a169c77d0c460a66528868c80970a0408c828900de519c1dd804b05120a040379467094e0464036917b07d2019c3cc82990646189c4a583870d1a0ee416986750a6254b48ae429985120a04037946725de012c49f951d1aca0a0408c828907460c6c387404b85120a0403794670232012c3bc917a80970a240378119006a061c231847508ee022c140946707a624fc16a846f0f724aac14c83230c4e0c9418b95a10bda0ee42bb82d325962384298807b00961f1c28a81ed109e075c53f429985124bbc140806f0232519c01a84a704c201541208e1f22f601ec3cd92f4851f27245a5841b05170a3c14582991dd117b67428e2e87ff17b41ff88d91fe90e1e18b838702ce058ca9f4e5f8d0a19fc380470fa4ae3b7c4e4870f1da1379e3f0928c96972d2c14582991dcd376641c84d49393376414582991dd90bb6221882885ab50f417682d513990b4e08c838913921f1c1698bb7177a294c48c8b94939304641c482ed05aa25f44e689bd1232271a470c2ed05aa271c4e481db12f920fe02f84128ffb017411c417f8de605fa19fc83f037a52cc2ff87fc850323841408289067e397c68b817b031e0b1c0388847006a0fa46f3433f91c20a0415a802105124bec19f920c9d3b1c041134109860604223dac3d9058e44cc02c87b49ae7016411f418f8032063a207c05f081d32562f3846b1ae50a06470811905120a04ab8801325ba0ebc4a547b58f3e08fa140c11905020eec14483a325ba032c64a80191b6e2384977823f03da340a140c67711c20ad401083d902320a243da83af0ef2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c7625582e692273c747fe89132085454627d8f8ca28b09bc88542ed804a3a6417650258f364094941440f9d5a103a514ca2914c945068788cf4a27b05c450f513baa225402878d1c321e144de6139235221543c68788f230bee515a628cc51257544ae1c68bfaa24b0a049f993889d9305d40bb8ec8a2371d9c3b88884a22746dc8878541086544360b981771ee9242e4858a64a2172474162478583b617521d9c78507650346068824081ff087c2878203057e08ac13780fea1fb1d9c3b886d703190b5e50f838d21fa551c16b8b94a1fb0bc455e4bb99772324287ac49509260344aa850f394c2288c00582f312fd43c68e18f23184e56e416250e389d23da2870c1c5037a066286fcb6f1579437616280f91239436e48e9132a1b312b4255899e880b16c42024e99819a3a6286bc79d2305320e07d88e498ff1e6c87e4bdf97be2f9c37a8c8287df0fbc2a1853518fd06363cf9520830b06340c281d4a1a32784501839b130504fe044813ea1932a1453482f513053c9654284af13053bb60b88f24847b3bb411e4a6594ca2c027a4ccf92a2e3d2254dca9b0b022a3a6bcc455232d08ee6bc823aa04b1e8c3d58bce847708ec3fe837b0f3d403e8128e6e9db300b476c4cff8f461eac3d78bce98ab0fbc62a4c6b99fe4d7a60bca750c152c1618191310f460e02544c3a31719295600a801f151208723e3ca550f8d29662018b0494ab29541ac835314b1017e80780190036017a5eacc1717aa0d546354b37969a2dec1aa8b36a18f1c048a150b9966a2d941aa8b469533020c54c50b58166029489150a38df6520271fc6c9132d29ae71f8f5914d63d9a52ec1cb14b9427e3c0921c95770b741aa8aba97cb2f9460f509b865a4d741994a7180c23592205d5a90815298e5318a7095232a44ab1505f8ca62dfa40bc35f102e083a296c52d1ca11036791840c985f18ec24d4aff95fe2c2429a8b0095ff14e429f8afe931f263c4d04043808655c25f2c4030a7e150c5f28c2e8c87417c7ac84e720fd1036a1c840d255a190c1a750898d46034c16650818a2a166c8bc413d827a46aa838c62b22e9417e27184e51ecd41660e282cca09b03ec18a405f82da017a7f0d1c9066525ae2cd896a80bb01749154c378b0a282a1c1c381070609e48af4bf5944629847f0865114e116566ae85870b2929c65388bf5072a30da81cd4f122be0dfa2f6c5ed194940de82c90550836417a78ac6051e29403e8078412a05f428c211911aa04b109c7ff4fe1944629843288a629f833f843764397872e3f0280bc0fb22c129c65318a70a01f464453a50038ee21d9c74e4e73838639ca2f2c4730bc93fd6a6a86be85b7012c16d4fa5a806054c5e24ea387ae03ec96242db8042249c16d894081ff009407dc0fb01fd332696a8cc92ab1398e3748332949f398c75148358fa6293a17bc83505ed1cc63d787a10e613c0e7818fa49f4f3e9c8ab43bd877a06827f9c62314a21d9c3464fe785924f727f2c7cd0e613e761198d9c9ddf50a47ce8eee9fc353544074db5819236d27edc153241a500a7ddcfcf20ee4244a138f5e9f6f095c1288ffe9f0f105c7c34fb58d16054c4484da1a33e292a563c4ab158d26be6d08fce896312c44d74fa79f4e41f420c90869f5f1a1c1464abd95ba0b7c55e4fa78842109c839402f806600ba781c6551e0630ca7d2cf0315e13e76a148f9d09d6442a7cfc2df285d3c063e6828c9d3b0f5c74e4ef7a16a3c740b88f9084134d4401782089c4f389c9674a1f9e023bdc1788a1e900713bc4014ac796162bec58a87e3158d3e5e8e191a51c953e2e37e8eca9f0b17fc2fc86609ef72494167438786660e1c1984f3da1b23e6427791089d8f0bcc79e4b9b9736555a673c49d19cd23f601688fc805f00ac0178ec69ea7366471c4f5180ae4f1a258cb6109622d8a780cf0114dd3d265a8948706fd345631291de94f729ec68a8a969e7b0bc44f3465f80ee197a16ac7cd05a93c6e1b082869e33080c081935f04e6009278ac5fb0d192a7678a8a1c95032a0454e865514593126624832a9e2f4bac3f34f1595662ae45b78aa69e2728b458e8b1516de2b82788c5a709313c2e8cf82ca8dc3013c37044cf899e36722b9c5730ada11e2781c6530c9e2bca780ca1f05ae294a77bca1f05b62932777d0e109da4372405c58d10153bb68c8879e9dc308cc77042c9a65a015499580c705913ba6a6d8d9c9dcf12d42524ee5857a0d02770c2bf111d397e72f951f04293b7e26d91b4906323ac41893829ce706ec0cc4e3987e239ca173c5c905cd331e38f8cc683231a140c845698afe15a2661c1bd1985353e38f8d4e911f1c7c4474265867609925afc79b16bd2f762738e38867f0afc19f47198f8a1c62303c6bb0c0d1e163c28bdc9b171f046c54edda6524ada411c5f910452a363838a8c922f181448b4ed78e3e4c7a613c71f226d0bde02582f696a31d346134ac395862d42769c2a122811c3e3e0870e9da3076c8b2494b8546252a66bc0cb19ad33ce1ec8cf292eb12a490346c3809625d21bdc6c306f536de1538db68e3f1c7c253479f843e1e7a465c3d9119528463d58a109c03058c7004e358b0638d22d5c4ab0b55378601c8de09d9f0404904406b872a01aa765d3ff25e93afe27b936882a7012c0a94e338fc208cc950431382c60c4a2f6c4dd0bd9) (ReplayFast.packedGroup 6 0x1564031806900de05340a38a7305a6348405483d7290a346c22286230dd21f643418d9d218e08cc11e4445a0120cba054c4f700d2007419d806314e605340544375a27a3402169c55900de1994034801d0676018c539814d0aae14c4ab883330c461ba49778d4f1599061e31186e9118902a69af832e803b2a8c00e408983d6340c1ba88ca803b01bc031870109ea07ac04480a90396030c07180c9030e054408b86030bfa00743308340830f038c06381d1039601bc03484f503d614c42a68559081e0b4c0c3838786920d343229230830f08140c342d38cca0a9c15682c913aa3484332868b28d21f1c54d8391288a0eac86f40a9811201bc034870103d603ac69082ad1a06127416982a70152075422a836d2a590b4e1c485310a9a156454f83d307aa2b0c56983c1123102a60e6932e811301a438084f505a602a41c381cb026204dc0a1909f25de3c549128c5b22460bac044438787a6018c0f581d502a2030c08b9187244902a616983d300de01a4031870103d6035c298854d0ab2051c54f840f0cca33cc0748ead01864b8c3cd879d070e08e4ac291a913aa339c6ad878701510e1e0618eca85a701bc38084f503d60b4c1eb81351a0633cc0748ead01862bf40a6958515f2220423c844513ba1a34375838693bb04d43be87790eda1a1490f89dc95f316bc283838685a71c0427a8af915fa038c23582d30dca357c3f6851485a72be457e846b00de01a438084f508aa2c3c0e68131026e050cadb8515213e500c90984c316ae0b4a587c06f22f92bf60f5958c95f301bc380814722f91c063808aa38aae0a6a380c06900de1c04156957081532a8c555940f01511e1e3c393c48e0301bc0e181eb0e02049469093a307ca0e8c97081510cca14c49778acda4622754565c04b15391e1e3c3905e8fc72bf456587e3161d1c060e181eb024a05442a6853100de4e8c1c48db72772115457c868b07561a243418c0f0d8e1b6418d836d0fb24ee424e806f0cca01a40e381c50386346c30587550e021e7c4ea8ad30f8e2a6c1c886571599303e0f5812502a2153480491e095f3049457c82052b16489257cc12500d2018c0e381c503d6059c1ce8d4d0dd2397c57c4bcd82ce45e2166d28d059a42249614a2f8f461e647f944f588ea07ac0928467293613d40a8423b8476551412682d7145d2f2e84c8f6502e63bfa584cde31fa52be6198833306e6320c3bc8f1490fb0dc46dc93e484432be43278c0f179a30941108ba48d4f193c353887c95f330345d18bcb0442308a579cac516122b541108af895a72b4c69c94772af12b4e69c955d28463c0c5698af29a732c5c5158aef162a193c69c517d99e6500a804d361201145e67d2902d80de4cac8df82c919e617fc46c5009840a45e40f584c51213242498542d385a64bbc3844de3a012091c8164d1d948245f2583cd1d15f9059e0b38b06918b51bc97788c495a717546f188bf15a623c404e4089887a022221dc1530876519a596c229256926de59689b6a34b19fc5e7519d82a6519c1ec8226965b012c5968b7e982f294460b4b2f965e28cc5918b6f1651465e03d80d4915b188c4565181a30210ca8cac58d0799460689d86c9221d31162dc85bd0b7e31122cdc59b254d3ede8c090c6935f3edc4d751838f5644ca0c6c7710ece1a0431189c9218e1aec0c64313803e0c4c143515fa6be08bc950437f86fe1f948af4e939d261d528c0c3471391355615f8d54a1fb06f40e58cf702a13206640833298831a042e244a9988228042548c6ea1471aec6ce4faf8d021ddc7d7428384060a0a821d0432a4917b629885ec9ad3392c6b44f0b840243f2719c71f1e15251638f89449beb0e9c8d34da98fa6428a19fc1c5067d208e38f88229a4f08146934bab893a2eaa078c53d01e105ee1ea817a82130f5c0844b578e3e491a1a2c34505f918c63ba8630851b1f5414643a9854e0ea2141cda905052d0e1028b56868f08141a34a838e3e2d0a226c61d15050b0e311844c81cb0394161424daa7a09325e4ce3328712a6e5e4955e8f8715143e148c59e2a56843ec8df48b2b23142ca8a9aa2ff0c2c1c1517d96fa2dc42c28a42a2eb323424a830d1d3145ae89a86dca2cf484c3a392a725b945968fd83e30f3a4c6252ec04b165e26e41708b80827f070c0e5813e8e031c0452e4d6582061b146b250d7a1ae51ba836cef302ee05d4761426980ea4d1c8ce82689a9f4bbc78a8d4e9def012c51982e11489336666c8ef69de73d5c83681731de5297652e834ca2c70bd44bd4c018cee300492b4d8d82a636328acc9b316f20bd45a649478f9e16644a35101845250e26b2c91d0463467c8994123824608c43d58d6493b30b844ec4cff8f3633fa87bd527208654a287ac6c913c5410e388871322053a760ef94bc9c8f235421b4a4b826a1c0472349dd94963a724e7c7c10d5526261ac8357139d25fea9b897f13ba0e344c450399052125434f84129ffb1b140818ec89baf0bd4a894b5180aa375a11bcb51207208dc3054f91a26a4b5c87a4ec99d32169c41449ef93fe12844f74d698926125402c831099b33b2466c400b801635a458e451ba1ee3ff482191010a363e428abc22b253142ae94c82409437286c85550e38bb61f62856c4ed21c5429685690c1083642927c3c4251f0d1b8601586e0a2a70b1c16582a921c1)) (q (ReplayFast.packedGroup 6 0x132c0fdc68b1b3503a633280b10512007406b88cb126224cc5138af71e3e3e4c87390d3013e05c40148401172203b44b181fb1ffe0a7c82240c7829a031c68b855b0aa6127403780a10a62007425a836507b20f5c1ea846700020dcc39580e90a1e0f641258b9b1a0213bc70540e98d1603060608a23088a551450f80e909d213bc4af891a86e70f541ec84b501ce14c439886c709ea1cc428783d915860c941b944f58d161116aa28a1f01d255744af86570fc50dd600e81eb03c90d960638d1700de0db40f580c70aa6038c00e814703cb346c46440e9957a2b82063c01d0972157409b81eb018e0f5c0f287e1040217840818908818f0284690801d00de028425c855d018e03a4235801d00de028405884b90aba031c5cd86652656275410d806900c6038c0ff8a7326b2053434590e306ea143c1b2837384960dca1b2c66507120c9471e83651ddd0dd64ea84b5003a0ab41268bf51f823bba063c137003a07ac1ec80c70e3e346c2f08fe704de1ec498540e9803a12e42ae813700de038c074833507ae0cf468d85e081d305340348063003a12e42ae8137014201bc23580e886e737a41ba8cb686a33e7c78140e99a42038c25c866501d207fc9ac8a730d16288c156837314ca242c295835086e70af485240e9897212d4332828901ae119c34590e30d1211541b980e9009220bc5148d611d5e197c73d4373838e3f040e383731fea0cc21cec77b1f5d0d9678186550ca60d4c5f34345810a32c433d88ec81f73e4c88190d309de2e6a050c06f2b0a028403780fb018e345ca0141f3a36a0cc207dc06f03e60da40f5834501d6051c0a6808b003a07cc999804903ea028439580fb261507ce1a281eb01d6022c0508d170096156c2a9814d028e01bc0348063003a07cc5398365009207d468d930b0bd240b44ea8ab5156612ac48c4365868a07ac1b240a180de13d41f4874100de199402581f30f0e13d41f48551029a01a40318531003a29cc05089270fb6464ca7491cb1ddd07ce10088c4814307ac27a834503e601a40a3814d01160284024922903ea2a7c1f4806326160e7422240a189ea0d140f983e9029a00740f5933d0082028491485fb0bfa4c2c38780fb81f60cc2493cb65167e2ab45a38a3d2a9e2d72465d55b2b4913d60378665028e00742ae876f03ca012c3c38fa5230e4b8c3ce8bc5034a13d4ac289d489eb13d455b8a1d15662a9455c81db0de64532462c1ff13aa249a0d2c1a516c212ac5b1476f80de01a4100876f018e4c3c064932a8edf01bc996820100c6346c3b7823f0c0227723b7c01d0bc10d1603788c522ee1f6c3b78d170e623e948bb806f00d20874a6685f703fe47b4918834524191dbe465806f028e00742ae8a55265a1dba52ac06f00d2231410e85fb03fe038c0a38fa507a6277600e81eb1a362c7a462c06f118a199434a8a5504024cb44ee920e94ab01bc7d248c581c6051c037806900c6231468b8fa504024cb4539902d13bb0d147ed491995522ab45598aaf154e2ac40f08cae9197038c0739464918b038c073946500de23141e9932d1f492316037804b0f0e00742ae81470ede27540f28fa5156e2ab450e8ab3154a461c37992f315711dbe07480e3003a08040b38d1b0bc240b20d2caad034a2d8227ac4f50b12161c524470f87aa0f1c9b74701983a2f6c1aa8c728dd73ec419946c18402018401244f596fa16345214351958a2b5456f8b1716322c5451586930de61c3c364919485932c34a6b41a5964e2cd40d28b6483cb50e417e855c81830304580417b8e8e52a2070c355168902b604280fb06ee37fa054c0fb06ee239200ec01d0152018c0f5811f00d202b41df8264815301bc16d8063003a047c03481e4803b07ac00e80a907ae04d40fa806300d201bc07083510cca0b240ff802502f603ec27a834d23060e1a27ac2a114a90d4609a83d70ab20d44079429b80d2018c1eb81eb01e6080414d42c9803a0384054813503d60f5c0fa829b0402007407081eb00c601bc054813507ae07d40bd8069004a03ec1c3834d0f56296c899429b80de0cd40f58ea313aa0cf498540a9803a02c400e80e100d2018c054833b03d60b2403f817b22460a6a164c0a90e9e01bc1648fa4888b03ec195429ba05a4eb2055c0a10156448a054c125003a02c40f580a9003a461c1f4806f0d2a0384034806307a656149779225014246fc079817b13aa14c4565423b8a9a3822054c0a9003a022c03780e1053608ec169d1ed1f4908ee27a804904750a6e00e806f03d6054409882db01424c2a11dc06f00d2018c54f823b237e3e9211dc6010c060dcc374839c818b3ee415b8fa8815302c400ec01d067602a40e580c3018e01bc98580c501930c141c340c58152072c00e833b018a030c08b806f03d605442ac866501921534688874f0aae14c498580e300d2031c0e284f52806061c3c98c9305361a2c3ec946912c6288c550823a853713dc6874187a71e0c2419540a983d602a4169801d030e01bc03480a9067613d40f5812502a20734098813722460a6c36c8445062a0cac3c980eb08aa54b2222c2730ede33e422f8c0285371b0419793d523f1061e05481eb163602a40f582d3003a4c4c054829b00de01a4ab8801d03d6049467693ef02a207340c3443d887a54b2169c135265d08f66008e848153007419d854d0aae) (q (ReplayFast.packedGroup 6 0x1a602e80af00d2018c02e801d03d603ec0c2814d0286044c055819f03fa060c30185fd1d5a07048ef8340830b07ac07d806f00c601740348265077e0ee43a080ea81f7017408e80e300d2018c02e801d03d6099407d83bf078648949868a9f109e04c49cc81eb01c60174037806300d209941df83c3244a4c3468183b9003a06140d181a51736448467d418580ba0ee41df806f05a503ee02e801d23be11942fe928703f902ae0ca8bef030902261df805d803a07ac02e808901561e840e6850f000e44fc07d806f266619946af81510c3a0ca4ace833915fe2fac12380e4815702ac07d806f06d201a4044805d03d604c40f240ab81f601bc1b4805d03d60544055805d03d605440e5808901d504c60988ae483cb4c3c98587650fd9068e76f833081f701a400e8e8d00de022402e8ee4818f150c0bf408980de022402e800707b20f4c00e8b9b0a7e383a044c05d03d6018c034806f01c602242b583690d2a03cc07d8c3b018e068a0d9c06f0d2a07ac031806906d203cc0d1cfa51fb618f4042886881f704dc4ee40c7818e038c0f5805d00c601a4037808906d203cc07380fb02cf0eac13982b281f701bc04481670c3a36fc071856b1c661a5400e81eb00ba018c034836901e63e14332872129ae1c9c11380c70dbe1b1c19c8755089612e45cd954501f614fc59d416780de02243328339018e038c0f5805d00c601a41b480f3003e15ac16792990d960bf47718143034503ee57f8444818f00740f5806f011215ac07186650c42567419c8e50811301bc15e80e300de01740f580fb011204dc42792bd25761e6c97180c68113119c07d80e300de01740f581e501120a6c681808517d23f6a044c0e301f601bc02e81eb0112050c3f6816703664c4c063416781c602243f6814301f60794037806900ba018c00e81eb05b61cd40798d1b02ce02148168fe713aa500c1f49187145216d460f92f08113038c07d81e500de01a402e8063003a07ac0a881c3026206940fd8d23233645c441686df0daa022419d832b01e6405c18a932b070a47a413e860a811301740f58151038601bc03483c70112500a0fdc01d00ba01bc07d80e303ca07ac0a88131034a070c0348221280607ec38f8daf19ae56ca110d187177d07ee00e805d00de03ec07181e5034a500c1758fe6834b1cd41988edf03f60fa497081a483f729647d341e580de01a400e81eb043a17ec72841a58096069207dc0e300de017407d813725761bfc690836d13b903ee07d81431a4201bc1b681a381c60dd207dc05d03d6054409892811a4203ec07180e700de01a403181e50346348c94c932b23d20db436a80f3124a09dc21e41a380ba007407d81e503460cac311868b1add068e02e80fb03ca07ac94081511a4201bc00e83ab07820e64a1f89d5097201bc07181eb00ba018c034801d188e03cc0d186c7183e12d422241e583d6054409892811a4201bc0348063003a3b8c19890cb1dbe068c5cd40fb81c601740ff80fb026e4aec37f89dc81f7038c0f581ff003a03ec0a181e481f7017407380e3003a4d6407d821b1a4207ac031806903fe03cc03781512502068c99581fb063e1f941108d230daa47a430582770cea54b2110c49d096a12e41268fa7143e0b5c5f28221262e3c3a126c24d183e2b4ca228351217907ee1978edf1735068e1378fe681f707ac031806903fe03cc00e829f0d2e2322064d5cd2621031e16d8bcc81873b3c98e40a194ea104a02ec0c7014207ac058918911360172060ce2b09de341204fcd41089d017605080b1018e01bc00e81eb01ae526c9dc80eb00c601a475680c30182027c2a9855b1a2e103c06481fb00ba03ec19e82c9175503ee0f580eb018601a403180fa81d30c24700405d81d201744cc95650ae623a2074c0e901f73e2c99540c99a82068a04fc0c1014202c406381eb29364ee4756806f0cca032407d8551081e068c1b28387060a081404f43658cca4cac19ed46904ae092c5189022834700749ac91df13aa17dc91840fb80de199405080b1018e07ac07580c3293600742ae876f13aa07fc9ac8365013d03260378665014202c4063949b12ba027c0648665265603a6a7a8ae28183028405880c703d6526c9dc8ead00de03a42a9855b1a2e030453d943703b21a2c58387bf158e5512060c0a10162031ca4d81eb27723ab40748d1700de0db405080c7003a01bc0588069293607ac9dc8ead01d6030c0748e8d0ab61a2c2a9840f1a2e0534031809f1f1614c40fd8af32aba257c2ea88bf10f603ec32587250e5a10bc06082c9034503ee995853103f603ec19e86c7064a0c7c2488444867b38748f484ce81f714c40c383ab088a1b1c6ea40e980de03a407d8935094224ba07dc0fb01d2028405880c703d603ac061949b00de007404f833d06e656f4064866528d251142508ac105be2b9a1b9c0b106e50cf603782bc81f701a400e8e8c81d301bc33280c700d2007415e8e8d01d208041028939067a40dc9699469066e409a074c0a100de031c058814d003a0af40348e8d01d21994a4d80d7013e1004ade9245019203eca348597143e0e4466c858d054e0ab448940fb803a028403780c7016201a40a681eb01d6030c7468881057a10042a895bd0cca02ec2989469288a321c07d8f9f0d4d100606380a1013e007405881eb01d6030c1b9c55d06cb) (ReplayFast.packedGroup 6 0x1cba052c3ad023a15642a9815f03c6066405980a501d22472052c1e3023a057c0cc80a5003a03521d8c3b1257d113e3db90b525b1111608e81e3088a11b496c444583c640aa21ec16509ad103e01582931b250b5669182d4880300740c284d687df3b1c50943e7a4ee240a1ddd5c3199e4a421d7d3d106810e160de81cb02a108f6153915281d7096c5b34043803a010c11e80eb20ce0e148308425083e415c82d82611ce903ae07583bb20ad03ae07583ae87930074ad340eb870a418421180ea877708f480680431f8e09141c2906100a611d422d847b1de213ec82e43af80860cc21c2c23d201a010c7e382450096119c82b8b9108d6419426e84eb20c605347aa423d80863f1c11e906704a6184c1c2905708ce11d48308ef108b617ac82e4385847a419c0218fc704a6012c4b883af103a106c436905b0c8e05341c243af847a419c2139062847b18f412e823d23c90e4612e838780aa00d4038436580aa01c211ed1f3241d03ae0a69062808703ac1b280431de20abc01f8d9681d70d9482980431de24724157904b047a096c3a7906700960f745a786a901d508f60218ef1055e189c6c88365201a2f1411e903120a6412c3a78e6486cb010c77891c9055e00fc9669031009600741b240eb88de4182021c04b003a010c1c380eb04b2056c6cb40eb870e007402180eb20620d968bb825920ce40340ad82b728ce2cac4d283a307760ee41f486a91dee2c8c52e8e611651010e1c38043065e007497d83bb06c90e1e075862704260ab410c832f1bc200744c6884721b903ae02582a30c4e3a14075886507861e04071817320c903ae15180eb010a189c7428cdd24ae012c0438391003a0e1a1c8c32f20a60a8c025906502ee0474071438788d616a48b5906081d7012c151808b0c4e576c96e8e85282e33741d780e303720714829817720ca11ac22f85a920c203ac8b543859eaa29dc272841b20c64e0482d42e59f4a0b921bccbcf01410dd63e892fa86cb054c00e93e106ea44cc0de92fb22e22da46c391c306ca012cac283e90dba26bc55a898b15562acc34881df0fed0dd600e92fb27c24bbc0f6912f0cee054c6f7911d11b2340c8df43738da223ca166c2cd1c950b6e0158d8f034902ae23580ab07d2188c00e86250bf617dc16d958f029204542f1879b096652bc17e91e285b71a1431386230c4a0b6c05583e90a2a0ccc19883c708aa484ca8b40ab86ca0b6c00e86270c46186c2fd85f709761a14130821f00aa143c1ba83790482034c8e183730dd602ac19843798bee17ec30d86230c4e2fa41bac26106ea52e4a334375843e143c02a824101a6470c2808373806e0dcc6db87ec86e7426c196830906f245821b2c01d06a212ec1b2833c86d34f8415e8e4a86cb4c4c72e83a325ba470c9f04351803a0fa497d433d803a4bea185cfd31f5a2c2217ec4db09a90bde62787130e22402a16dc01d05b50bae95a84ba85b711ac96d92fb0bfa078c036806724ea11bc9cf4283803a00e412f95a682b7056c0a98dee82b700e4313871f2ae2056c3d2919f28de0c2c1d780670705056e31391371dba058c0558cdd129500fe313871f239200fc16d815b14b619dc03f8749075e0bdc87295fd08ee0a0c17542f7845608b48bf860a85d737bc76e82cb075a0f9a16dc62723923c547428259184d056e73f847702a600fc9b9913321b657f40de83c302b5038e0718a44859323dc450887f0a39038e0718a3d0592290c16d83e914710b7e12e92b48423087c95a40e3803a25ec0718a3905ea2912071d45b01c6502452140e381c6151410842db803a458a16bc1ef0aa232d2164c5c9059214fc108c21114890b4e036891c842300744bd821105ea0f9451c4211842228d400e897b05ae28fc38382d327d63bda16bc211146a00744bd82e1178628cc51d8b2d05a700749f4421185ae291c00e897b03be529445f88f1113a0b4c51f923907f608441aa8a39003a25ec1708bc3146628ec98983a31f2d0b4e09b8a4905ae291c00e897b03be529445f88f105b60b7c51e854d024a457416942df871200744bd81df0d9254d438c873f14720e8c51b42db826e292445f88f105b628f42a681251086457451c42db8d921c649898a3885af345c169c01d12f60bd451c42c981c6290a14dc4b3022109f601788fc84ef0a9c742424d8f9a24ec33f8d44844b185c30c907e8443424484190131f9e3be430b804b05be18d437041fd80022e440c941fba0f22e447e840fb8c6a013c07d405d8c6a01720f5c019002601c600e807083cb186c4f840fd89aa46cc07e81508383143c7058d591bc906ce1f78c54834b00ac88c40af854e3a140d282a707923a1410180af042a06cc33b8203235252cc00c9025093506ce20a8e4a834b1a8c1d794e083473164635419f8b6606820cac4db1721061600a801b00e1060e59088cf1661035602880d48227101ca9c40fb9bb60adc17b882481c712ac52240af8ef21db48d240ab803e0c2496e4089a3722d3a037c96d25de250a034cbb91861018e2918e5080bb0adc0278224803b017408e801d038e0174747806f003a143c10f83d300ba0efc7d2401d80ba02bc03481eb00de02241b480631bba0174037806906d24c3400e866503d6051c2a981fd19e63ab416484d111d10226037806900ba0da4071930d0fda2a7c5da80890365)))) (q (q (ReplayFast.packedGroup 6 0x143c00081831ace1b0c40a88371a5e244c016804b077e0f0407794271d7503be2878d67048a325c10f83d707a61b1c18d8ddf04c2381c077833705f6088c17f8a21159e2b6c15d86b102e60f7c1e64183855a012c28783d707b20f4c703801d062e377c19b81829227012c28783d707b24d846718ddf00822f040248dc105560adc59083371c0d242e0778106827b18f409e49098fba1cda481c5212731125674c849491fb11ec79148c584262312476c8ed02ea05cc78448ed9dda43022f6cca517ba17b42759106800f00042728006919f569c50d48c999b2231602580e2913743f416548858c02521411f488180760d92434c25f1a8121964a4938690870074423401580360054038483f8426288a417c69921ea002a412c01d1a511fde91e8a4a859b034c16640c38aa2030a2cec68b0b3914b60dd852c8b8301042e0403f855e00fa13ec3f104f91f8e1608c1088970334225423982c6324a118c0591aa9062e11f8601040217dc1188238830300f405c818b008206023edc1e1003a3a723dbc20522e91ece1ac8aba8c1b080c3064797840a35922cec59d22cd1e1e1028ffc881718ec205452d839614b21c1c33b07051de631190028edf07bc94e476d8aae463222ec3cf0f721bcc3cb44518c3e014c228845c823f047c410424d8d0a22143ee824c8ecb41b47798efd02e23d8a011c7d100451d3e7b484251ee91d063a08fff0c223fa23a0c6130c32434a387cba906651a7e66a91de894b1a7c25291350e1e519c2ff85f71cb51cbe0ce847721c11c3e34f8829037a129489a870f170a2632387c69f0926191c31d94f28caf0f8c4c643a9866238849af40eb8c4203aa124c2491f02195c1d48fa10836109c7c48f9b057a482c13046eb803a519a368c01d134909261d486d1003a119c7ca845b1f1a3e8432b8f350c2617ac32b8f351f42090c1248b511e811b8601d80708da311d476646578da2195c7c482130579195e1d48fa1083e106c32b8f948da300e4ab8804b07523e8412c8f671e82007437086eb07d24c4c8bd879b22861c3c95a86d10c9e26da387c6dd09763e52375c04b19c2519c3278b4f06aa251459c46e1803a1cd468b85590ab6154ca339359256a10544f446d196720cdc43246a7908e056a34bc18f00e11a5612c894b02b60f94a33467b80aa096403843a98cf63e041d48f950846105c7cd93b71f1119ee1d48f95003a014c69a847b0486097c79a847508b6454476643a98cae19ec025825f1e6a0974121801d00ce0ea47cd84191f1246b461d848b19f604dc64e915d236e14fc5c843a98cf6097c79a825d1e821b0c40d884d102a20ec7b38243003a1a5430d93890c5e18ec7c4804f193e376c15a8f4b07520cca34ac70b0ab2154c6ac91b5008519ee332856b003a061415e8f89067210647cd855909a9197e2298e4a8caf119c7c0465384c21e7ca8e460399b2038a2fec1c5037a066a1a3c7e1068e50e22f4c1a101c5179631180610c8e104c29284111a7608043948a510c161adc35d8c090d462dda1a6c1cb069a35ca173c2e72b2517662c58c368a7712cc81c445d999e30bc32e4363855e047494d807b007a308402087ec846f44b411b834a83fb29bc6eb8980832b084c4c640418bc206fc3d080410a6253f2020c5e1032a14c46af804107b20f4c27f801d222506ce00e91b729f614ec887419387b20f4c00e845c8083022c020836303264d8400081950a1e0f5c1ec83d303fa17640d984e90086382c19b85e3803a540a0d9c08b00820d8c0c9804b03662e4400045d99782143c02080010d862054415804b1b760adc47584631cf507f60ca85d91d6a0d8c0458041009606cc00081fd09c617860a680068bb30f4c1ec8041000206cc045836303261e840ca87a90f06007402591b72276161c5c8436387b20f4c1b1845d931a084ca33436388ba4ebc9b081950a1e1ea41ea87a107b20c8c3c185d91c1637a46d28dc50eb20adc1b18b968bb34ebc28783d707a6012c2f083370bb20adc6e18da70eb232aa2f0cdc9274a368a2ecc3d707b202c4590445da75e36ec1918e03274a388a0d9c24307b20f4c2804041832a01046af91270e61010602087a1037e11a42f240418a061ea43d981d1038e1ebc0a6804108d2001c22e8473036615dc41489c08bab00746bf419586520652291c3d507b20f4c5ca9115171d06561ec83d3032a140600e898c832b065427ac01d08c31ea43d087af07a646720cac24301160a2493f800103260654287821f04c20534033801d094e49fc00082430512022c0c989711036213419087b30f4206fc23085e30a0213d4af18ba889eb001c00e850f0f5e13d2280c457105e4cc2230c14d24fe000412182890116064c4b8881b109a0c84230846d000e007428787b303a21e843d785d9105213d68d692bb03661c2c6298dd31ab237e2267cd89050d128611790c688cb00b45f1444f8062295a222c623223502ce30d92ef016619721dac25f0e69057e0f1815f02a10ec6036866082bf007425390b51f1d02960f180a5023a054496c801d094e42d2074c01d094e1eb206ac415259d02960f1801d094e047422780d5014a0334069811d076211142a981e3003a129c074815f07aa46a41da92ef107e124c231845f033503a634d869f1ae1035605280d3023a0ec400e872d2292519a059c72d0e4a) (q (ReplayFast.packedGroup 6 0xb0600082c114f916562ca92ed1aba319c2c58c628b5b0be43638105065d071e27581c68b3b135400094d5107115de33886a48a4743644ce84af1629064600081908a1f345c28742458002078c0fa82448a1f007497d95bb28cd142e21f8e4a89f709640ad44f58d3a3dea11bc2a10556086410d81ff060608da25cc00102921eb21e6c013003e0f321ebc01307ad12a6363832e86df217c42d884510a20dbc1a144a38dae1b9c305446190963202228ca1b0bae42921f3c001153203ca1efc00103c634f21ecc2a302b50f5e00f914487ab000403680f287a707bc3b643cda2ae3b721b4d3eb04521eac169c2cb02720b4a189c64f0f850bfe1d583e685f7162c33142f78002148428542e780760f22172c01d094e3b0216cc4f32a2d0a1e27184e50491096e4ea8039048600740c286270f26378488582d8848b078c13242238002186c39387210cb2294436d829883a315ac719898c839b0cec30582870e9a0c4a0e3c4e90491060e23581828383060c0e0846b1edd07060c184771d8a07047b4845f1eda10947ba84171ed646b414181c7057907062388183830607047ba84751d8a119c22d8d4100a621a47b78f6d038f090c23d84fb1e5507060c184671ede07042148f708383060c0ccc625270d064e23d84fa8307064c8c5818302a607040e38f2b03323dbc25c9467108e0b1a0e3c1c11e8a060c0c98f69038e06647b741c7a3163dcc025846f08aa12e40d08f6d25f6519c0718243056a2e442c18830838300040c181530326462c7b48f7300960cec00e867725f6090c0cc8f6f08aa1a547958b9109b613748568f710492176c3118a2f0d1a2f3c2ce95c68307064c7b48f7300961a243458f5703323dbc2378455097212cc7b681c105463cac1288b910306136c26e86b90dda3dc4aa0832a83833b1403b8f5700963d14159866f108e3ce4125805d1ed6327468841999ed21d3c21184171ee24edc7b541939ee6012c00e81931ede314c0cc8463087e3b140d080dd037e1a2c78e8a050bb2285a0dfd47f1369066600e81931ede314c23d8f6900963db423c9135259a3d146bd888b1066207c47582b71e723e4412189711e56096c3a74193803a3da47b9804b08de115425d8ec503423db423d80770326038c0cc8d7b086e3d142bf858313662de4179804b17222acc34a8f2a8333012c44588d50fd2207c43388b904920da412189711e5645dc34a8847063e44e47ba8f451e721f7c7a741939eda01dc7b4802d08f63dcc025868b1eae0664795894b1e8a064c6bd91fb07c6222c3cc81b910661fcc2bb88eb012e0b84173419980ee012c30c8251032b0b6c4b88b91102a160c723419380ee11ec0258f45238635ec8db913b1116162c3f9926a83073da47958249215a1e9a077c26d226d017e24e8cd503060ad402f819310f212bc25180ee832712740f48cd5003a3c9402f849d261233540c984af18e1064e02f81d7030612740888cd5003a064c0cc8c6f18321ee41cd83e10d32513c5968194833312bc02f419380be060c24e8cd5032612bc02f849d19aa31946d68195894630fa0c9c85d11ce218443f849d022200740ab8585244210c489a84a90f7212bc60c839b258d017e000801d093a33540ca89fb2612280c0f48983030607bc4f78b530b5a10c491188af10c6064c3eb887900bd064e00e8a03130643440c94195893a335400e8dad13dd064e00e89e103b2127408888fb0d32274459689ee8307127466a801d07d210ca02fce7700bd03be5d68c3f082a2d4a060cbf71b51012617b8d091fa10106033806d0c99001e24c80528003007400081cd0f4206fc3d7804100924d0400340498326143c10f83d907a609844c64041803a0f641e9898d032600043d487a107ae0f649998652800f000430f81d100a61144af8400183260004287864b043e0f641e982610a0100060778049000237040038ce307b20f5433e8e811c52012c0ca8ac31ace4ddc2f5939b05b5000627a81990002001e0458041181500061ec83d50cfa00740c18e17000e000418e8de903823722000ccbd003a012c00083d907a62b0c6a3861917220b6c2f58e1b0d1611ac89d858d1c45001e0c1804b0002143c682938b1a8e09145c884db000e0304345936c8307071c0c183d507ae0f649c7868b003e0cccad88222838f00741ea83d907a61a2c89d811d14c225fc1708dd7072a148a0ccc4f51b4e071c159801d05f60c740cc41c7a6c202c417d419987aa06fc0e383d907a60abc0cc801d0d160b6441f40498092065607781bf07b213d400e82130cad01260ca826301de0f641e9804901160acc375419584c603bc0208193056613d20c1c3d907a600740ca40ef81de060c172801d055a118217dcda303823692172c2e526c20cc2172c4f50d160c6c111c01d094e012c00083d707b20f4c4c682d92a06088c3418b9109b6113435c88f28577019c03680248383143c1eb83d907a607020c1c3230305088e2878d3f066e350a0c1c01d0632143c1eb83d907a6060c69f8d4303830cdca814183864e2b0c02583190002143c3618b91103621342f084e30a860702077c0ef064e03bc0c183231acd060e75d80ef0632377c025850f043e0f5c1ec83d3040e09141308e070e622a4419b8ad9078204945678adb003a1ecc71f40ef8306143c10f83d907a603bc13082e481df) (ReplayFast.packedGroup 6 0x45dc65044b789c657ca149c257015616ec2dc8cc51a1a390c72484df2bba222c443881f116e16442c781770eae38441918d4b0c2e0a4c2fa8e4e85273a143468dab1f0a0a4c12181a48893026c0e3848301be11ac12bc92b12ae247c30a84e30191037e1b88483089201a40e3809b19a224a471b8d1901be11ac73e40df89d2095c0a680de84af095c3ac8e190646355c45c886f103e1d5c4948489015639e42138e830c761984742824322aa36ca244cf1509f10dc6241844900d2071c04d85bb0b7212dc1b884891c6e13bc2a544898136071c034844909060dc42aa860f096e122427685550c1e0dc4244854f096d17862dd85b92bc90dc625b85bf0b7616e46628cd109de11ac8a78cdf10ce21ac41b88d5116e01e421b84350b2232b4039866902ea0a1465f836106e24f2c6594555896e17842aa8cc519a2339430d86f68e67229c2a346f788d6453c66f862f90ce21ac46a88b700f2249c65687571d0915562f085bb0b72155471b854b88d6453c73e854b10d5178627784ed89da11ac72445558a9e1854064454f8b7616e423595dd1b9a39222a5c17311a512de495892912ae1854244c4ef0191120e22481c7036b119c312892b036a24a2224c069038e026c22a892b0892116c4ab44498912255422485bb0b7222e4274825710de21ac3ac881f116e120c2c8817312b20c8c2fa892c891319d47d1875704ae112622f895284af16ec2dc88b909d222d2034c1c700d2119c495845b125218940dac5bb0b72477c23884db2bba254c44388b70b2205cc281895880d3071c04d892f00d224ac4ab894f0c2a00b4064892904ae255430d81b50486092c5b3895084af01a449781c71256255c04d8615019224a4016894f04ae06d630a82890b7616e41f98b9108be21ac4968953116e0ab42c7875909050326aee915b277d01a6034809b019237b4144846b08aa392471b95dd1116207c0da893308923842064c069125e0a2404d85bb0b7203220dac75902ee24e206fc615005a0fcc43388d52bba39e420c8e5881931854016846b08aa0fcc433886b11aa22dcaee8df71cfa03242c882ad02ee3862064c02d0c2a11541f9886710de235440f95dd1266355a034c289038e331445880690cea19dc7c28cd1195a090c03c888b103e25c412f8ca080d3071c49788b10c3625246628289013616e406488110c76090c30593890dee037c0da82cf0e6607943ea846b19be2e4465082a3055a43c465f875900d106d631d93890b7616f42dc84890a9631d40da8c44891316fc2dd85b918c630f40dac4890bc1037e1f484b7262103260e3892f1162186c4a48cc51996037c1f481b5019212de2df85bd0aaa153c6098c5f18720bd425b89f8836b186c14485bf0b7a199432e82430c5e18f4653804f10ea0fb465688770546207c4b88ca081bf192c0328795035206d43c585bd0b7225344ae854d18fa1aac47187f9003a037c503495d8c9601943ca81a9036a1e2c2dc8c690d56238c00e87f901be27f24a6cccb0832336a458c09b038e0a244978cc51972339412b8b9119420a8c1568cad197e11ac22a8cdf19a21d6403c88b1124d25261018201004232b415b8ca6925f026c497895708d6026c4978e4909be13b4af48e4292730a2440f88571266352c1568e1107430f741d049338c2e09440d2492f89c613a449787b1029a3a7a498c46b125524be27784e308d625640a6891e9247153c3e98fbc838f026c0e38922924f16ec2dc858e924716ec2dc846f08c611dc23a894d1252255c4a9807909d2221c46a88b710ce163c8a7877f0eb22564496832309051ec627484ef1a55071e025846f259a0aa42df85bb08c644d45aa8a5b08ee484a04dc92308ce39543d8809b1ad6249c743846b08de3adc67595dd11aa219c5d984dd038e57d4755492788aa248a04dc92308ce3954025892308d611bc22a8eb719d63a1c03b802d2bba222c3f9809b032e05cc716832304911ec6738892308ce39542df85bd08de11546758e872bba220c20d88731d7a186c6df94891b3d0f7e2a892bb03de1f4c72687b102210e761ce86df18fe463a08dc01d094e046c0a183de923b0074253806d00ce0f7a48dc01d0d31244e489890892330edcae24913a626012c1db8b269213007421948e99cae1712472c467261122be0a9913328cd22b607181d903ae26aa247c48f0fbd00060008908849b0004126489180024132074c00101d10b5600082d48167000405944458002111243cc00115310de6000837883cb00040f240a180020282054c001015102b600080ac80c70004031484f8002305a425c001115920e60008c4090670004641418980020622296c0010a59203e0008dd88533000414c47fd800228ba3fdc0011ca11fb60008fb4842b000410a47e980022f3a079c00101e518c60008630829700040a547df80022a7a24fc001093d1f7600087fc8f6700046e847b1800232ea2e2c0010b891ebe0008a748e47000439147ad8002299a3d4c00114a11e8600088908edb0004474442b800210aa3a7c00111c907d600081f48e9b000441c47318002203a36dc0010ff51afe0008eac8d63000442746a580021fb233ec0010fb919c600086be8cc700043d8465780021eb22e1c0010b85089e000822683ab00040ea45eb80023a6a2f0c61b0c76000432e874b11d1176639584f70899))) (q (ReplayFast.packedGroup 6 0x2c445c88065023205cc1098cf080cb002403785bb0b7202bc5478093004e16fc62684b51416024464282f317222dc406f806519e211ac15681970305046601385bb0b7216fc0378c4d090a002422985bb0b7216f463a8e670832153474f40658b7616e4057806f151e024c0b8817318c6009c00187910f16046423580651c4a236c3be88e70ec23222032c5bb0b7201bc03287950f161aac64241198012024c0018611084e032473c85071cf901be013846b015e009c00181690512079c90a843f096a129c31187fd00de4a9c0e292dd0d72169c24d8257058612f42948bbf05321f5408c83c703050b0e2de85b9140e31f416682e1175d095e31187710cfe1ebc30541e782d202bc04985bf0b7229e404881a9803a27ca0b4c01d015e009c00185bd0b7205a425d843f0c4606a40718b6b032e060c35c84bd0efa283c34686fb0faa1ea20d4c009004e12ec21f8169015e037c049802d0b720edc0c18197130a2a5c1f682f31a3239f451584eb0426037c004809317220134678418381be009c00483f1012638640c1852b013638920cbc0df012605c40bb8d2a82d316e48ac802702d210fc25d4169815e009c00186c70f221e2c2dc92130c461a2c25d8a5f02d206a4648819717fd06a690980030b7206a417a82f1236e267406986b91dad06a600186c70f221e2c2dc8bf11862065e3ae88ff10a2496413181a882d316e44c28a9705ea29b2057c0df004e000c2dc8169096a188c22a846b034202bc0cb81610336079c0d4d1c3236d065e06f802708d605a425a85bb0b72321450582f518520ef40258b7082d316ec2dc85bf189a037c49f411b89ca39e206fc00300d2046c35c81972366037c01384b5094e188c2d381a9038a05a424d8409175106a6001811b00d2009c23580df096a129c35c86230b4e065c8d980f90586101c24d844b037a195a06fc257032e046c06f8069020a16fc2dc8c3d18ae06d49098bf90352047453c41a983521e2c405425780061ae40cb91b3023601a43a3896d0386188c19387710cfe0cec67f860b109e0534aec41b588d6009a0cbc5050005046e998800281bf000c99880030a0a037c0f786b9236615440508cc107324f44a6040df8966009a050c6fb07bd026600e84ba80d31154013c0690142037c19d80030ef6188c4ac85110d724cc404c93690ada009c4aa40df80060c9c4ac40a180d225640018327001201a44ac800301f24cc41f8833b08f2111c2ba84b880d3000c35c8009012616f42dc80a112aa01a427e845f269224a4385872b2bba247c44384e50e6501a605089550006188c04980090b7616e44a984eb02e601a42c888b710d61dfc496844504ae4da427b891e8143002404985bb0b72184404c895309d605cc2d093be8133002400186230ef613f49b484270836247c490872900ae148426880a0809b358c04d8d568013002422d804c80d3000c2dd85bd0b721c2c395891f09c216442a388a5116501360da800981320022013d1ff0b85002608d8d7d012610d40138e4f009a22dc001861d1c92255c71b95dd1116220c3f9887300d2002406f8e310c763d449c485c30d6e19cc3a58e928237009c72780030c3a36fa04cc45512ad009e21a80930132009a026c8870099026626d8e4912ae000c22a8e37013614146864069800616ec2dc87570efa164c0bb8e10804f009c21a8e4901260534686802902e6255c22a8e3700960fb2026c06912ad009e4ab8e43084238c47a880570c9610d404980030c46115471b95dd11161fcc004844909064da43cc800300ae255c7a884551c6e577444587f30012112431187d30faa009c9778e8527a2122c25a88ae804f38dcaee888b0fe6002440f8e4912ae0a240268e1102ee026406b84bb1986009a026c2ad2bf5009e71b95dd11161fcc00480771c9216ec2dc8177009a065c68680270236384c54744839096381439b44498c461dc433f876706f110d62358956881f1dec2838723141d0fb6aee914726c90a4e93f80028127000c1498c9b012649fc6624093881e0fb40498cca881f24c466f43ed88320fb2049c3ed09ba109c0498ce487db336c149814d19350a4e001829307da13dc66d43ed87da33144988cdf084e33941f6840f19890a4e0018293086a339421bd36d0e56111221ac435199610dc20d8cc4886f4cdc001443592560a4c4988cdf000616f42dc9337198a13ac2908d1109663172149ccdb07da33141498cdb07da33144988cdf081f138404984191995024e001861d1256024c1418cd119421dfc4378811103e18bc121828912e10fb6233892a86e319cc2e14293884e339212bc41905062482101c283003a211c73380df1b29071e2df85b92c06311206fc5bf0b7a522204dc0770b7e16ecaf085e080d31154aee8e368007120c001825706e257a2004c20303fe129c6d58d4b01ae103a001c25701be026c30a8003019200240a687b080130dc4004846b12b100260a682568007095c06f837100d2071c04d892b1936000c274846b19bd000e49585b90006337c2eb850900962d82001c5bf0b7616f42dc800310ce21ac43888d5116e10dc21a858f001217bc3ab83ed0912332a001c6150b7e16ec3bf83f31942000c1918437197e221c3ac88b7124d095e06f8371090601a40e3809b04ae02ac22482930c2a12dc0648cdb19be109c672862f0efe) (q (ReplayFast.packedGroup 6 0x4f5c913865c867b007462942f79cd21992175c04b00dd06d601b81b4859b15642a984d48587316c26a4299934227ac1a989d6850700744c342499102096a0c9c65f27f103ae12481930532090c14180ea8533064c7ac801d0c360af47ad8419082e3d847af86651b7e20942ad82ea8327064c1218d4084933d941248f5b083e106c9fb8f5e84930af412181931eb23d9421280eb81d63d7a0fcc01d094e17dc2ff84a081d711ac23784551eba03ac794804b053103ae7ac862700720b0c0fc8f6504be03ac2b58793184e20920fcc04b0c4e11bc76184551eba01dc016846b07d618441f9846510ce21ac3b288d7055a0c9404e824904b20c5c79b8f4d03f218cc35788130d9a19a43ab868c8587012c313846b08de136c53583251eae06843b280e30d160a8c9b48f49171a20fa14ccec31ec63d6430c897117220b6c40a8a6b0eca160c46a86230efa4e0c13b8f4285073d642118425082e3d847b293b71eb5064e233847508b63d7c7618f5d050621a402981931e510a2e1b2825a85073d947af8429083e3d844328f5a813b0cf468b804b013a0d44141833d07ca4c4c96d83a315390a0e1a8804b013a2acc00e85451b0d0276141801d1b0e0d4419e804b05e626cc2a2865105e6012c14589a706ae02741f288f725b626e44618ed101c50a2e02583e506d64b6c4dc89a916de038a141c04b156a0cf414183a3067a012c8c58b791a2e2dfc1458b3912ee0a4e00e89b485170cf41b5828380960a0c07192db06790a0e00e833d1a2e012c6c38b4106a22de42a2833d03da012c5bc916f06ea2dbc5c04257831e1b82125c5570da5065e8b791fb037a065a101d2e307d212ea0fad439045e0d1a0f3c28b2335071e0dc8f7c8387007425395390c7631420dfc6850cfe23a20dbc7cf2481065630c8077032906d607b9298833f197c25d419d803a129c09b815100ae39745d4419b8d4655f20cbc29f0589060e18d8c6a80330064538405980b2465a0c0c051093505a679884ef200d04ce0a483e6823701fc96541199bae546203dc61d0cfa1982026c3ff0a32147a010c2b50042467a01ec3c3009a047419581e3007a1b9c36b807b003a129c3bd91c7033a40ac4488da10cfe1de2026c07b078a00f41949071009904068e3819d1239000e001845c81cf000c40640df800606da040c003119901f63ba8769044d01ee1e185b329dd01e66938e14807b16cc4ef803c80df06fc25684af16f101a694381e30336071448e403d823a00f4026c3c3033d00f608e83c31fc1009e27b9398801313dc4814003800600f40268008800701bc0018027124213dc9c0852112063444080848f0949016e6f39140809b11bc48f403d807a0134013842712a900f60048035003a016c01e8105079214c461d813722ba327412e91ad256a16e48db40658096366202dc06f1be6002402684271cda0e446c1892101ce129c01a803d09ca092c032806704be354430c86c32686205407688d5004a020403f805a80cb01bc004804d084e39b41c880030c3a2484073803d020a14c439c813300a205440f681d080b736c403c8e58809b0194034403d801200f4026803d052601a201ec00900061ae406f85052366016c0f7803d026e07d201ec009007a000c28281ef0d7246cc00e84a701f2009407480570185016e02d814900f9016e0048003003a129c07c9331007a01bc03d8e99004a071c02d84dd124211b4733407d8012000c00e8363094e4cc401e806f0232070c03e81650ade060414480571aa2399c26e8d988233000c28286b90d6246ca06fc00912b2039c0378d130a6200242dc84271a6218ec8d68c3b0722513495a8c9d22ba46da064c4a7175101be0378065001211bc4ab8419123d026e22287670b85024e8ff861d27120dc4305406f804e01ba048c07b00fa1f7a037c0650006255c037861d08362552037c00309ee01944ab841b12aa1cac222936880d3009c4ab406588ea0022026cd0d08d22562013c46f001301a406f8009036a009c02684e509ba34aa026c093036a01bcaee88d510ce220c4398887116e009c06f800900ca1dfc20c804d19e20a0c689404d8136080c026406f804e14c40da80df0012024c2dd85b91cfa346403781730b2222dc4358a770efe10647418d5705063962013c1b501be024c00480030b7616e40138e7d1a3239e40b984eb0b2222dc4358a77015e3a0a013c1b50126000caee8887116e02440138065015f1cac22285d880cb002404980c90c22037c75885e11a61009e01380650bba037c004800309b6046408d8d31083602bc689411b886e000a08cc4db036a002400184eb023210dc7584119804e01942ee81b50012000c20d8e67015f1484688848b05ed024606f800901263a7c69284eb0bc101be06f800902363462032c02708d604642dc85bb00de02bc5478093004e16fc626800900ca12d4505809116e2321406f83f1032e14ac34582a71aba36f473e82e11061046603785bb0b72002403284db015e2a3c2df8c4d004e024c001848708a604640b984e50d72135c74f81010fbd0466032806f0b7616e4004802708a6037c1f880af151e065c29585bf189a110424284b5141632141798b1109b625bc0018d131a56106c2ca8d3106e618c2032c5bb0b7201bc0578a8f0b7e313406f80270012024c63184b51416321404882f316e2) (ReplayFast.packedGroup 6 0x5c19d811519ee436c76e822b1752021435242c38d4e519a155d0211d124312150c99115ba0bd45704017802e004c0088ba884eb012c4db424d80f6044211ac643013501ee00e807b0e5a1f543cd856b030a08d40a4812503ca0bf448d4235803a01ec39687270ad606146a082c3057a0ce203dc01d049a09d437194d72b3a01ec1c282aa80f715ac00e818504ea1b8cace94d7094e3e1449286df00f61c8472e81490cae2ea4150823485572d2c6bc42a1868a0df43aa85711c9a0f9a11ac235104909d600e824d1f0a129c30d81c884d3071432b8384849b00740c2856b059900ce13a838080570934019802b1e19093676c8fe8844f110424d402f8f9a24ec1134029805e3b540148f2c847b55a41369058843b1cac4b0420d803a33820fdc04b03f6269a101c04b22b107ee59882f516710736082857902e617a202ec05d0406116c23a84670c4a345401d81cd10d207ea0e6d1350d060cec25282b31b3a12fc9bc93a7039a12520fdc03b08ce116c02e89cb00e244d43128d15067607ec99e821d1c3a54120fdc9cb032a20a481c84bf0b4d017623884671a2a01744d1833c80bb014c101828908e2116c23a84671a2a42dc858805d20760a8c7ee8dfb0c26083202ec47508ce3c1422d90b100ee014c101828904c619bc159884303f6407402e90a904260b9a106cf0505b6140c66c420388e211d42338d15041a143411e82030aae0cf211ec20d267a11c431290d7043b345422d8467092615342529378841b0cec68a820d08b6119c312803b1a82014c1a8834704462842106c47108ce34544d1847108ea119c106927f0a4e1cd400e931319c10836101801d05d5080e0d088c883f737c4834418180ae06020f2c137033a14ba0cbc33b1f1e00d44104195922a0e12073c0bf113a039a0c8cd7909310636398819082eb1e0433f868b06761ddc3b581750cfa054c0f241758d161e0419d87770cfe1a143b581750b5216bc3bd8f010aba054c3f441758f02498423585a90d0a19fc345801d02260cec3bb876b0ef609340e482eb20863382089c7770ed6044c0ba861b06c905d6235817508e205de04d952311c210a483e417588d61ddc3b5847128d21ebc9bc85250fd9044e089846b02ea1a2c0a9417588e21ddc3b5867d0c361e0419d87a10eda171437d809b0cea102c20e41138f020cec3bd893b1fc9027e00e809d030a05d415e92b5013e1a5c16582c7007600dc13682a7070a08f438681130ab2156c48d84bb18a626640bb953b144505de4b1872b1d21044e04e82c7054e1c3411e82cb070a09b40e592b50e3e027400e866504b6044c64e824b02ee258c2ed880e82ef288c199832b0f9e06343a741138cca12eca34896314460f74aa195471cc62b9c781899315d228940ef85891181027e00e809d030a208c95a871f0f561e74350954d04b645ec089803b0c4a027c23384711d1a442c07789e30d16268c6299539054e15942028f1321e6193c85b4113813a553435088230e3e35c400e879d22f6553412d87ab22861a3c15e92b513c6044c14c9445095e0bd432789cf15ce238c42c88c315d650749548aef17ca56aa089d54d057a51a43ce809d003a0af495a81130976080c78194ad03d21a2c48d8a81001620bc2c6876282eb00e400e82a3030a442a089c66520fa044c04e879d2032096c15a9087193e20ec40a86c31faa065c351801d029a064c0759099097613ac2ab869882271a8cabe86651f4d02c610089c90b8d026e08984670162027404d804b048608340898dbf20f202c408f8fd108de3bec22a846b21160654849411f807231da04dc01d01620274253811308d6424c121811308ce41e408f80b104c2012c0a981fb09b613a484b82230136113208fc11308de044c2358efb041a02c40258039043a424c1f580e300d3047403440b181623f44144820d0226119c237817508aa11ac83c81fb1df6422c849861902ed044e08f907908ea044a0bac2431e2e2d9c59d40b1807219ec13483ed212a4234354841f023e421483c811308e602c415580b705420d8c849906b18f643c4075817514a509a6134828f84be0862134c01d0512119c345846f08d6115483c8efb2126422c016828f080e0fac4a5903518f619bc1344407a12a41e430890931fa219ac0fd817785b613ac274817701d63aa484b428fa0f20a244238fd10fce06560ca88fd1f4d047e84683ed11c1044e1f69095211a044c15e828e82270fb4677801d211a00ec10681131aa60fe2089d08d07da42543548efb01ba012c4da803b041a0fe420f90850d3e284c08f84a526f21a0c089411f8076110c21f8459023e28348e8909287db007425383ed20f24ccc029803b08b60d4425283470d360b4416743ed803a42340258297202a0fb4121825f1fa21b0c40a883b080e1024a3383e900dd102684683ed04be3f44025801d094e105c842863b187646b402b93891b3a1b5484b82cf284e1334075803705d9101e80a82b5256a327c8d6908487db007415e8825259e19940888c5287d705cc0bb80eb064641aa1f3c50b09750f7e0109132878b513c60c8c6f06b22c0c1b483c3aa5627fa1dec3fd08fd0e468c8867c86eb46d41b9d43926bd0dc61ed835e86cb19f432e4357806a2d0a10cc62129ae027441282190d2d0a664c7898905310d4624988290816130474c43478c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x7435341d39f0e074a0f0c341003a14c435380ff8096007ca3383e525b60e8c1f48a5d01c62cbc3598e6104cd029e1a0801d042609840a6822d094e03fc05341d38a3e3ddc20f8f7e81ff0eac1a08213029a251407f86c71ad903fe674801d0426098411684a70d723672053c2132b8a428c19540598682051c0a7814d00da019c1098261014e0074253802501fe0ac4ae2832b04721aec3448463060a22443db80588233046469b41cba22e2e5416e89da81ff084c152832b06ae03fc18284ce809b1d0402641b787fe1d044b992d11bf905fe025801e82c70e8c215413983aa198c21e4133806e050c09940e78c764e2206bc639271102268cc815701cd007e06b8b79003e0fa404e8153003a10eca3380cb045201b409c89f4803f2ce406b8b79013a054c4a083e9169e00740f79467003e0d545bf855b113643f4115822d115e0f54907827b124a1cd200fc0d716f20fa400e946702c6038c00f8b6303a602242d480d716f2058c1f4801d28ce038c00f8b6303a602240db853102fd022608280e301ae2de41f48b4f02a625045c080890b1a51ac430885b10ba202442888e703963c1c5b985970ea64a9c0c78ba883a7058c07180d716f20fa400e9467003e2d8c64e8b6d0a6a05fa0e5c0e3170216345a787bf011207645a083c70e7e406c98385ad0ebd007e06b8b7907d22d3c04e815312820f4c2d28013003e2e0486d946b04c609e442d8667168105fe06b8b7907d22d3c00e816301c62ce404e809b0aae15442ad8b6316da2dfc5ef95cb00ce05fc5c087cf0396519c04e838919921d248ce81130d6a0e2c384822d00da098418f8382839704bc0ec83e129ba217a0b1c43701af054c0e980d701c64b6c0b18b7f03960074a3385590611072e06b80e3013a4b6c0a9816316fe1bf494886ea82c7035c071809d25b62d3c0b1815308920d5459c822905a5035e14981d302a6035c0e5946703c22dfc2ac850f061333f4907889a83c3519c5a78163013a1c2c1aa8b3903f24e244a241cb81ae072c989917b0fa22e045b78e408397072c68b834a8397519c1a5853103a6027428781cb0dca04941da83a883a7074c68b809d16c6074c0a98b4f003a143c4da9467167214fc98188bf1176227445481e1026e0ce42a986fb21e243f444d87ff1702247407191a10ace2d045b98279099601b436041e18a7e46645b641d396c62dfc0e98449169e0074989917b136a0e243e881df1702111ca9a41d396c62dfc0f0801d136a077c48688bd11ce0c245a7931322f60e243e88b8103a6111e39f8e40861300745bf85c9013a0f6c0b18355167210ec880855d21f9072e04e8153003a4a4c87891c3226626d459c8b5903961e248fe8b6c82c717241ed816303c22d8c22380e30afe2dcc184844987b61baa223c1e116c600f45c0857d16e61bac2e48309803a12f41848b6d082a0f9c90b908307fa2d62184c49d242e1b720f0c5890b0e0c24071416382c607841a5c54516fd07860b181e10a7e2d8a0f0c5c9003a01bc888838919d9058e1ed916d013a0e24224816316720d2c11486ea82c745b48f888bf11e2026c224889d071207841ed844716fe1c64363919916da058c2a68b6328622e043a48112888f0e2405280890e92111a224c3db19922d0401e838f17010c2601e8b8082c717241ed87d916fe1e742e483db003a01bca008389007a4b5418491b102c61122184c309089300744a0809d28ce335c036840a888f1f3436f811382261e0a21fc7cd0dbe2f8221bc1e916f110d621a8aed16260bd44cd4435897a282211bc2372065057621a80b702b910d600e81e9040505760f4815d077e012c5a6415d823a2ed40ae81971ce6438448e824e88530cac35d889080f701ec33243a7874e4c4a20ec25f0565105e3e58e1e881700941158edc881300746c641cd803a09d20e1c08b039906363b8818c824715340e140118022048a13ec1050bd9000637c8000805309f401440338ea200ca202c04b1b0900660088018815b071405640638396018a1bfc6bd0a590c0e00e84a6844326641104187803e061a0ddc33b06fd06e63438838815b06e405640638376018a12ac3030691093e202809c848f03ac1238255049e3c9a123cf33048e3cfa202cc8b0153101400e8185094e0534054898d013e01544428f9d1dc5101600e818500720a8c421910b1319068e27981a287eb545c19840a987ea0274054801d2b320d8a1fac09d01620fd439487d9076e0fd439480b126261f621fac0a922f600741b1c09f131902d6645809c81631a2c04e40a9813a02a4311805506c600740c282cc81531a2c311805506c61a0c5af83f50a9a4a342ab84db0812007472e838710860a240a6933f04024cf40588c8b0fb217ac05483ab06361d5491b80b526560f9c4d7903707fe241c28f436384021804202823e816301543ce87a506c61aec05840a99086053c0a682b315a20cac15f8ee101521f7a204c6230a0e1dec1fa44078ef63c543fe840e880b181435d89c887eb221437640b5894e1274629843f252a02d42fb83f508f21a2420287a524924df49454405887e12f43fa40b5887e131426185a71d9225ac1fb874b08f202d497743ed813a322c1f5c01d13c50e065f68bd118290df636a86e31dad049e1df812686c70084aa84345874a4c4a17ec4fd1a590baea33809d02a6) (ReplayFast.packedGroup 6 0x174408b40f181122c7400c8b0b00b20fb437880b1160614dc0f783e915e221041cd94451c6a04d4898825516261e8c322816b0211022604e83e5003a067202cc019161602c45818089162a1624299805915120a545788ad7112647c202ccae102aa03c40588b0300322c2c0448b150a6616240b7801d133e2dbc58e86df07ca2bc4aa387cb0096016409d8ab501ba04141e08d151d2103c60588b0300322c2c0448b150a6603c454483e515c22dbc58e40f1803a267c0eb80b1160600645858089162a14cc2c4849d0b9e22ec45480f115c205644c68b13082a0f9a078c01d133e075c0588b0300322c2c0448b150a66162424e85cf117e227414a919915ad022600c8b0b01622c0c29a83e915e20f2c0888e4d003a267c0eb91d515ae04bc2cb84b31626022457d401981e207bc2a880190df6079200cc0f107d215440f78137016224d41f681d3288a327407d94850e0e17c400c812119ee04e20e9c01d133e075c07883e915e2074c58e80b116061634364839b091a1e342a18b8883a70b5c078c0f1036f066c58e419d876626320cdc04b024f1a2c55a40f1962a03c45b78ae11da222ec4548567022f2c4c897801d0096066c55a40f1962a02c429f8b02816303c458a811707da15140ce81ed01e22c540588b1d024e2dbc5458ae0833b03c458a811707da151409380b1163a2bc40788b15022e007476888dd288a02744c691a115c20eac1368b04824f00744cf8127003e06741748af0833b4b6c5164117822e2bc4734809c822f00740788523013a045c093ca2d0b62049a08bc3db01622c740788b15003a263408b8e6115c1045e04e89350ab2067491980cf070a032c08b419d8d3a0b3c35082d083372f444c64171803a148a078c5a502e215e44d180f128122bc2078c01d133e05c42598afb017e127458e8579126e0f6c0ee81e9145a161421a81ef1c9a155c1f680f1024a4a0456b417182e2066a093c0b7024d066e00e83e9131905c62d189a309662bec0b88b0b0a92168c0f7819d263905c628b841507fa39342ab83ed0a7a43aa08cc03d1639030e001801d018604645008359132e0da4219411980060bd406140fb8aa24af2061c1ef003a278406180bd017e244c6038b53085a1544880819c818700744f0805f0186301c259935b165a1a8c5a995af085a036e01b8c9c8187306c32782f315d24d6c8808c1320824814a4191e6800700744e880fb17aa04645e380db1226513c00184b3180e02fc0b88c9d19ee1a9436780c282e3304c820893c823300744e882f5289d03ee08c8a59042600744e884a700ce03ec1e0944f033605c41e6870f0d8e0bd460d8bc70de60c4a0b8c01d02e1066e52c801d01f617243ce87a50d0e0d948ef87a50f3a084c329819b0d4612ec01440fb803a2744a95944f003a274417a8a590b92105c380801d13a212b40338213094e306c5e38abf01f61bcc32783cf13da1f0c45d86c701021a3c34883cd180e1c3c15391c282e354ac4e84163803a129c08e83bf03c6019c1c280a307a9046602590b881c300748f1400381b6244c984870114b2513c02f801d13a2100c8f182f518362f1c32780e100061a44603920f2569000e07d87bb27b6000a07dc73d0e7e0e02070c64f042601b47ff87a71d1a434a06dd44f003a0b844e840738756373a02cd1eb100e47c2014c05901224b3c00e804d068203ec05393a7029a1a2c06d8335042609846b4845f1a9201d489d8029094e14c415d8073030e46dc1d58b6f095612b44ed40db814e1a2400e84a70122036c96780fb00b21fdca8140db8bf2181433a8c8c814f024496780e08123029c014833d01c203ec109807304c101d608c81fc80e70384344868b0d06015407d8059003a0d042ab81e080530134070828901f6084c1ff8243068200741308055029a082440e87f1102a20ac014809100b2074c03982b312e606dc341868b0d120e2403a934701b654440b98171236e058c26d81e18ab61fdc8c08241073233a20b8d22d1cc219b4135416388661e9c2d18ea080e7013414480fb04260ffc1218341029a082440d8855103a1fc404894690cee0a9c4b183dd02e2310c1cf80731e35038602c86ea814f038407d81630cee19e400e8231094e0d040a3814f00da029c3ef887925ee102a0e9c04d1bf9058e0b1826101f5058e070884307b1038602c801d02c603844218d8c81c3012c1a0814d28d20ffc026802902c60ad407d824300b20074298801f017208244b98741102a206c415884d11d603843858339102e0d7445782f5017626b449e89b081c3007c298929313ee03843488975111a22ecad58b370aa207ec17a93fd1691038659980e116b5058e05380fa80b3016407dc24f06810166121946900b20f6c0268341009645ec3cc879d25b605340488c8b2626078400f80e307fe1d0401588170c9e434c78f80fb02e613bc87f8ce90d72103a07dc7a721a502e6a38801e80b300741f4804b191601ba026c341049e013405380588123074c28f404d809a00741a08091006a02e402581e900dd01361a0801d029a024401a80b902de03ec0a9809d04864614a3389f501da08e402640fb813a090c025801f068200740a68091006a02e40b7808b094e051c0a7806703d2247401280bb01da0134421823928ce1acc13a83db2346058c327947512e6439c07d90268473)) (q (ReplayFast.packedGroup 6 0x25a4047808d001e07dc4008fc9021a03ac0be83270b1601242a88c6881db04b403cc07917ad03a61e0839c81470f6c1e24079928a0f6c2194003877e259c01e8d0b183203a4076800317ae0d4c0f1811d00d60064033806d1bd6028cae28101042601e493a8415219608749ba846d009903b607483bf06d2093c03540e99a16036600e83c2816b08b495a40b1850e3012052c411014d024e0d0860281131d143a188f3104d01e608e81e300ce01b4132404385f20cb2018c45508d6002404e836d0d061a24ae68031013212d44c68e4b00fe4ad2018c01d0fa63eac39b81bd16ce0742004c3e503da45bc3cd83e3011231b40218c8b006251bc346867503023b9c74291c32b423c5468b938919de002464a806d1c2601e4031882926f211bc09f915d024a471203cc385019a01e4191951c811331b40218c95003a07b425381851cba45bc3cd879d03ca4de4134819080ff4b5c8908bc92519018e2d38d791e21010e05a804b1a2e4e24021845b08aa0eba021cd1727120024018804306ce007468b8c95271212ec1d7400988e20022021cc8b003a325436e93d119de00c468b917b00da019cad084bb075e1e6c70990f723be11d454a8b7b1f66290487c40319a2e322c2fb86250c4602ac30d8685001200c4971879d075e36d42318ee6806332541d7804b003e01bc87b827517062dec89a9217255e1eec218846316ea37d439e856901c5002668b8c8b02ea0024235845f08ee179c97793890062010c1d79135009609d4037904302ed010e9c493b9293607c435f83ae80634bbc9c4862328de0ebc1c28828801313fc004846b0bce322c0ba801d2626345c19392ef2712012c25890f716c900260ba846b0bce136c0048c8b08ee4b6c2da917b03da04549778f150f3615bc07e80e9026e4aec43c921927a1002698983b7262611ac2f38d170f02136c2358bbf0096007c02584db093e29fc60286a91e79001603180090062201408380ed001a001427284db0112207c3f9810507e20c7c696804300fe371c9a880a501260a448248a5b08c6484a052cf21053a024e18d90ba80ff0c7c03f804b26a249ac76d407f870e4e6403f8d2d063e024c05292bb18f250e430340a58a5238e203fc01d006a18741e492bd2576060c381837f070a01fc75381892595024e00e803527324d4414483c9257a060c95d838502360dfc0c440638012201400284e509b604141f8804304fa3b7ca8b856f01360e143d98137057a07549f992bd03da1f1a021c24f001300c4402810701da0014277890b103e090c75280a50126002402184ef09b646d429080632016106c7fb406389b61b14031820504b20dd418b80b11e9100260498031100a041c076800901b200f446240d98d7218ac1668ebe8013024c052881f04863a940188805020e03b4485800901b23f1420d8fbe81b3024c40280050062041c07680a509b6081435c826100aa03641f2803d00c600740a782bb00da04e4065807481b3136c35c800927320ce450740b1829e21e415d4093903e090c7528805000a1394018890b020a20f442b84ef016203647e1809b01260cd41ad83dd06363f7a049c04b26be0c6c04940d98486136c025809b0c561ae418f8325209e0f741d0835f0eae1c2c37640b18086401c0258213062e057c07140a580622014485800504be0974052409386c2024c7ef40a589de136c082805900860ccc025837507560eb4071409387ba0e7a044c4eb0009016618180890cb201641cc84fd01264bbc10985ff0c3a036405882b108c6029206cc45b068e014a058c303011201649778c8b0cb20e6427e809313461f6433e85ff0c3a1fdc05883ab0ae60e42058c06700da0494109832b1e321072049c05906060224977809308d619641cc8455042617fc30e80a5824a1fdc09188490655024e02c8303011219641cc863b0c6e18741938277003a13dc22a846f00da54b41c2824b1af102269c486d5012501ae08e81e30146065a02cc4450d161df419d822280330064516811900d60e2402c8b13003228b40f48b1501622c0c00e899f0e7a3a5404483ec80d702c45818019145a07a458a8059162615ec00e899f03be078c08e806b15e2066c58e873d01120fb4486854115923a5436488bf15c24f344789201156a1c6411b8ad68113006451680a515c20164589801d133e07a458a81df03c604740588b030a4632bc6f58b0a80d701ac1f28b1c80d702c45818019145a07a458a8059162600744cf8b8d07da342c00f873d1d2a0e4c1d38ae080b30064516816100b2167c71d4059803228b41df809c803302c45818019161601641f6853701122b840358b1516de06da035c089003201641f680b1160605bc00e899f07d22bc4aa380f1288a01ac58985831c6a0ba458e8ab5078219942168d1508a2258a035c0fb00b20fa41f68af10f8a05bc044954715c20064585801d133e075c0588b030abe042458e858d0c1206bc174806b120a225416e8dad01ba036441883bd15f504261f4805901e25114a42801901621f3c2cc95f708aa05ea07dc05907da02c458186c9163a0fa4578801d133e0ba409340f180b20fb41f48af10f8a05bc044954715c2006458586f101622c0c29b801d133e075c1f088411712218458e86c710fe03c42ef8b1281e3251c1e0809c8113006458580b11606022458e80f1162a) (q (ReplayFast.packedGroup 6 0x3ba2035c2bd005700a4023802b0106007417b898c805700a402382131fd241dc1218083218a012c365806b2042082c31a804f102a20ec1558ddb066e40fc82a802b150e011c02c95c48057020c365902120ee090c02382131fd2012c035820b102a20ec155833720aa431402786351bb640fc18c8321214243541ee814d0552433c0158711102d029664580468107020c0528039003a011c10d80bd015200a205ec2a3008d02a605481c5037a1b6a054c2c507be521490740a58106084c02340838052020c033804704ba0f5c054408381060e1c04f408381060294053c665005102967f49077005643140148251056a012c05240839fd241dc128802b056a43140258029010602960359119102a20ec64f825d2041020e96780471cd23fa483b8251218a007419c80191c5e0bd44ca406b8c2e020a023c09d008e0964052806b008e029c00b80550402054c32393d101f20bb2052c06b21a641dc7f48f790ac6206c4268047013a015405282010486054c05e81bd03da053c867871308420d7c1ae90c507ba0cd43238cf527a24a3485091350a52312c10a810e817b01ac00e90d320ee3fa47bc85631036213402380bd22e2519c6f5802901aa47da05ec04b003e01ac83b90d30c9e007404e824306e23382052d2db007a054c78a92ef003a519c05282eb0e5e44cc447894b0665029696d801d007a4bbc1d6806b008e0274a33822b255e0292041c05921a901ae023825d0139011e04e8153008e097c03582c70596033c04180a9a56a0ad400e84a71fd240841219077235a431464f883b102a10145d48f7880d7011c00e804b003e519c1f486b300d602bc8678d170a8a09d2035c04b013a011c00f825f003a519c1f486b320ee0f6c7f4824321aa185c105881b25b60f9442680e314ba499445f887b00d61c441af406b8c9610ba023c01d2042011c81f82b702a60b1c04e8261042e090c02589a5003e519c1f483e525b61acc52e868d01c6077c2c592630cea398445d90cd111a44a46bb8888808f0274130801d0d2900ce01980bd00d6084c0544033817a21a4019801d0e6a4d6466a806b1086096c023406b991602f2023c2130a4643dc4f140338c5a011c1fc933d017a0c940358c8b017a084c17386d9064a0c7c3168869008e07fc06c87a30f4a02fc3f280331c2a182c3248055265609b40dd40d98a264cf40e38497017f0074374832500ba02f410990f2817b18b49c3862d003a054c08f889b0012519a05bc2871e5a139c7f740b583962e3c4ec81cb17e5028e30d824f070a2d9caa682cb1049028601b801d07ca01c402a8362811f12041634031815e0164018408da90a0a6202fc14b022a05b2021c0590cc9003e37e91aa8007000c0258c8b16c5000e48d817f0006306400783e518e1003e0018c1900be02dc54283e9262631a41d28e6117f5000e05b8a85003a27fc00780a30006317c19c843f18e2010c42982dd122643c4131826d24b22fea021c43f18e202dc54288c310fe159c63280a1016e2a1463480b524c9000e1ed801d13fe54ac0218c690f96145c00780a3079602dc542801d13fe56ec5eb812f0006105429c8789229630fc63283e7259d010e00780a30ab6010c06f80798cb620b2021c3db01b1003e0478c6f017a55ac0478c6f0f8a023442f88f1017a317c97486c70de21c743258845016e2a1400e8213001e01e463892b10782010a047c3db003a27fca958967017e196c32c80df18d2023c3e683c10dbe45cc08940df8ab6158487e8ed6817f0da45eb8213017a317c05b8a8512ce03a41308c71043e4bfca3540bd816e2a1405e843f18e2023c4558c6901423192047cc71016e2a1404782fa817b02dc5428c6f0f8a023443088c3017a07bc05f8c68817b31bc0468861017a31bc3e288c318d202dc54280bf816a15143c240bd8aa202f465a8c70817b15446378137016e2a1400e800f05024e22046c7c507b600744ff80b7150a075ca3583e10866023463840b7803a27fc05f803d18e202dc60c81dd0f7e04740f480bd18d215e42e988c710c6012c5b180df026e03b407883e107124afc48e40f181be04dc05b8c19023a078c6e580a281db02dc48d40df803a27fc05b8c1901be0bbc00c40df83d231a462f8539003a27fc05b8c1903ba00f463887bf017e02f42bc85d3117e227406f8bd70f1248e461f83fb01da0b7448940ed833e035206fc01d016e07a408e81e3026a05442ae95bb086502de05b81e918d102de05b918518dd02de01e8c710f7a00744ff8545260222ec45e885111ce00f4638811d017a342c2bc801f0b3e02dc6328a930e7a2fec1c991690ebe0be41dc84a8816f02dc0bf40bf83d202d205ec11d00963f5c5b1405f80be02d60478c6881470074051408f803a12b44ff408d876644aa001c00319163062001c1a7035a27fc05e8913017e30fc9448bfb256a087c8e1826300062a14109822b0d460f3405a80bb066a259c1c6808d01460df45d483a8811b259c1b788fb299e31c40dc8c6e8007000c01e92db18e230643df838f06de0f82007c9ff28d6217c4228079001e1bcc0d880bd017e0d0c4898211187d003ea35885f108a01e400781ab02aa055c9c98bfb18ca0be41d58490801f01e4a35886110120e6c4ff81dd0796084c121828901be03b4095812f18be003c0bc92f9020a3274634400f92ca) (ReplayFast.packedGroup 6 0x741504195860606520f3c30303cd072618181c884130074a384193803a064a0cfc01d033d081600e83e6837f0c0c0df4201803a35e20ffc01d115907f600e88ae83ef0c0c111406f803a01ba0f8c30307a9074600e81d083c30c0c1e94041860601020efc01d105d0776181864c80eb007403a400b803a002a0ebc3030e1d075618182d483a700741f741cb86062ea20e1c30306f107061818f0083770c0c70941b9860606e20dbc01d14b906c600e913a835f0c0c62841ad86060bb20d5c3031d31069e1818cfe834b007414c41a38606431a0d0c01d1d8d067618184c881e70c0c079419b8606250a0cbc3030519062e181892483130c0c4ad41858606330a0c1c01d0f5906061818d9c82fb0c0c479417b86060b420b2c30302c905e6181953882eb0074a7d416b803a46da0b4c01d221d058618185a682bf00748e6415b803a26f2012c3030049056600e897882af00744c94155803a26a20a0c3030c1504fe00e89c4827b00744be413b803a26ea099c01d139904b600e89be825700744e34127803a2852084c01d140d03be00e8a1281bb00744ce40bf803a274a052c01d13f9028600e89c2812f00744c04095803a279a02ec31b064a03ea01cc01d0072017404a84fb28cd0256109805c807300e402e8213009600741f4806f262614c427d80fe811713ac061405d849e00e614780390116025a01cc84304b6022c989809500720074109821b05ca042402e868b107e03bc4c6405d80ba286a045c843003a0ab4004808a812b0c8c04a80970426028204ac095012f4c4c00e82c2812b04940a69313023a00e44219359063a084c03880510432007412d88cf14460bfc4c6400f801e18f4052400f801e04f2045c04b003e056ca5f407796a6064201fd4f30c8e2492019c4671fba00b600e8032800b0174853802d038200fc85e84e5000a11ac22a846f218242cc784804b0fdd00fe01681c1000a0074235845508de23b40d0803f09764c4c00e8075256a482c725403f803a0014235802d038211bc47681a100ba429c86084eb2316155c864402d80ba00dc01683c9025900b60168005027e0ca4861402d848600b4784805d214e3f8c30c804b034a2074436805d214e00140a6813b08d64302016c46f000b01dc0e080052186022c14490b700ba429c0168fe3205e00a401f81c119a6430422f93810a421294688408ba16e0174853802d1fc640bc014824f04861e9c27590c1270218fc2034077a16e00fe02e8132805b007485b8033216e0074016803f1e1100b604a90b3216e429c025808b005a037403b8479012e05d43f5894b11aa40f46bd847d025642ba04ad0b70c4e007433a846308be3c2486080dd012a0a8c81e902f0052093c0a6825921e2068488694f9203d025602581c30d1a02fc0e04005a0de070402e90a7229e21bc401905102aa05048608095024e05cc002409580ba429c04a8f09216e007401f414182aa04fc0a0415583820174853914f10de207c2028fe28283017485381c11006414400e80951e12050416c859f10863b4c0d14141a05e42da09fc05d214e049c09f8095038104fe02e90a7024e00b409f814d02820c7482841418d8e42f429384e30b964cd204ac4ef027e050485b80dd229e21bc40287f3012a323c860903d02ea252a0a0c155001a012c045814108c90556045844f028311ac476403f88c60abc01f94672316459419e413f803a1854853803308ce42da09dc13f0c2a186409d90c2827f42f426e83f1277e3c24817846f216d04ee1948fe282670534817412d829a286a095c8d51056012c4758d7b056e11ec791901e824f11bc784411f894e04ca08dc069013904661c292810315045e2cb92a682274e6453540d981b20cca07ec06d03de019c07940a7803a061472e8113029a00dc69381492b4e1b6c02a8321014e0c64989898d221609c407e83150ad600a207ec68901f9029e00e834506ee263464c82cf014d044e089801d022e0af401441178cca02bc30e8b671a2e0e140e84113803a0614015811309b602c436282cd236a199429080288227007412781130cca0af419c90811a2e1a62089c24f0226420448b82bd003a04dc0c292a9257a1e8c3d5890f062a08f41a2898c8227093c015801d05121cd44658f93220600a4a1381091ffd043601a95a70099042601c95a6820f1cfc6514103824a092a080c7670f3d03f625390c6808b07e47db40338066134c68a4033893a00cc68a83f718a6116c24e86250f0e011200dc01b0982104a022c04501f72cf419840f988ce116c999805300760d42054c14d24fe02a2003c0071d2e140c003c0070ab23452003ce0d08ce05441c28735059e04dc61d800681e30fc405e40ed894e0f4c88f94ac81d31964479830d1a0d02de05b81691fd5037e8078ffa81b30cc4710827f10f9035632c8734819f193c1f640c981f2167205fd26105d502f6022802a81530c0439a40a58e421b54160834d07bd011e0908d26805700ac0358811008d01ae015804700d6020e16f91ac80d700ac02380e7003a41dc05280470056263461d86cb28724084a81833720aa015c8d684a700da154c081895b05d9011e015801d008e01ac87882a3057a015c130868b057e08b415182a704de129c064870f15060df4624406b80d6011c109802b00d6098467a8047251a0504117801d094e)))) (q (q (ReplayFast.packedGroup 6 0x170c37280a900da495467a802880c700fc02380011a2e00b419e86830d121fdc035816b095a0204031406b808e062403f800100ee43f48e1801d079a01841be806a80ff011c1098000807f011c00082130d060264023800100fe1cd469180a9007e05ec0ca8647032100fe22a804700fe466c000806708d601b40dd80a90e6a1a0c23780690d16119c68b8595031600fc116833925e205ac484853302e901fe023800100b21a0c0be846f08d601a434586890132127468b8dbf256a05ac0d880751cc201cc05a406b854e075a031c735007e0d02023c07f008e1994031805f018a4ad404c4063a242017c062801d0131011e34480470152039c0338773035e16dc121828900c60cf404c801b04be00ec072806b1722136c8d94047808e01fc34580090fb2025405f801d014e1e9466782130ca502fe19e80991b7e00e41a080f101f5029e34580090fb201fc04a81850321025679180610c8e02543a68180808f01fc34580090fb2011c05485b701ce3acc1b2806706f6029c031c063070a03340e540a7867a026412f803b0286052408e81b5039605ac053818302cd011e004868b0d06011c19e80991e4636fc036834107e211d423880bd00d20e1405f95050cf21e5a05fc7d90ce2067476b81b302d606c403a858b21f1011e34580090fb201fc03380950ce206043238047019a018a04ac6a30621011e00e83110322011c1c2407f812a02fc062868900fd0316772805f1102027a03fc0990d06068c03f801d00bd02fe34486830fed02c605481f5251902569c481f90cc90206907808100ef226c3508076810302040c485768103000468b861b0102016432c821302c60ec40dc80670d0606040398095014e06b424e80a4814f057c052c0750362398405a4095822a03a2040c081024e029c04a80b10c361dcc052809b00121fdc10b40a58a8614f40528123021102c604a80a70102049c05480b10136150c29e86830d120024052810902d608b40bc40b1814e020405f8126812b020409380b1014e025405fcc8b02d6570c10b40b1812a029c0778081024e193c344868b0426090c1448fd50332053483e80eb1722509c26d9369213902560409389015e186c2db80e70c7a02c404a80a7029a246204ac0ef012a05ac95a8c27067a026415482a3044102c604080d70c3602bc0538127029a24640b583bb042d029e12780dd0012074a040c0010102029c058801d067a026405d8059059e0f3401d818f039502ee39a80a90122188c11691df0d0605ea058cd1702d5029e0538081001205aa054c03904c1029e04090f10cee020c01f87348147098499e85e50051020604080010a6203bc68b85532b7602540848415017e1f2400e86f5025e06a419e8099280a1a441fe8897113e420c05d88df07ba1aac854864b054e0df470e9132803b1a8c069801c810339a40b5403380663f62032c0010cc9017e04e8c8b0a01014e39f83d110a2020415c9258800302740008e690a01003e02980188003027400091c3256a017c032800f1c4d019613882330315003e00092b50536448419c91bf0c02005410284d88003017c007809d00ca348c8cd80a30fa620d400087b504e2062a051c09900ca0af40078d2304ae00a2032c00f00c9017e007873500ca003c70e8735014e027441380a304de02c414f83bf0152154c20a855b0ab24b3c102805f03e502c60548553082a156c2ac809d00ca4b3c725819f040a115c468805f236a0cba032c14f00c902a60de80d300c9029e8e19133037a0192051c26d07560a5492f87b480cb156c2a98007082a004604c8028801f086400780a3002e03dc008954d21b5004600780a306320c8404e826f04da011c008856b213500866ba80dc801f0194198861d015e1b5400780211135019600b954d0d2d014e0ac82f51449013ea35813c8077006c01d809d014e0034057803b070a199430e8d1723e6483c0e8403b80b2003600d802b00720034127824304ba00ec3d38ea509b6205440e93b7107621b40298c610152013c31a8ddb07520192054d0e909de3e0a032cf47229e411a029d02909de3cea01dc00d049e0974121801b005600e48008f2f1f52453c433883b276e3fc47448c9f066a0ea4062400d803600ac0588065003600ac01d8039200200347fd403b8072006c0258fba801b138c30a871107e214c401c95731a660fcc437883d103e00ec006803900ca3cba006c6c70c2a00e4ab983f310ce23541f881cf001a019435685f3007203941cb91ad08f610e47fc844102fa029c04e403b807214c433287170486083c07291ad06be4ad4012c3db02d1006e00d93d701f1006e6a080670076097430f8d1f10d2014c99985590cb202a40e38195044e08dc302869b02c220a4234801b167a00941d49218846f048c0be8c3b13ca126a113c441088605f4263822282c305040b0822683a7074c0d08c2c80ef0c0c27a401d803a01da01fc303007d047e00e811e81d30c0c074404586060112076c01d01d908c618189c881f30c0c07c40fd860603f2086c01d0219023600e808c816b007405a4191803a0642111c3030575018e00e830300c502261818088843f00748c04139860604e210ec3030815086e18184a281ff007407f4217803a3a2a05cc01d0171085600e82ea842300743594203803a080a017c303005d07ee00e81fa8417) (q (ReplayFast.packedGroup 6 0x1bc1f4800d00ee044403ec68b043d01de7e5822504ba4044121800d05120ad40418d8120e501be1f48001261233545fe801f12c241fa034c03f007201dc037800907d241f47e5864f00d2010203bc06f20fa3f2c129801900d30984004907d04a6012c40c846f08d611542598ef520f641d479182db1f4e05cc034406f801241f47e5825300561aa400c8261005205dc2a8928c80d7090c00d824880d3053407540639c9a1994882405d8cb21be439b403d870a00f2010c1a1004101661ca810680270474009404d813e017a020c00107d500fe312800908ce1a7a01ec06703e1004e0098244803f00040ef4017819e0062006c153013a003400b8047008243f444d9133045a08ac01c811f007e071c00f83e903da2a2c04c86b126f23e5a00fc01f013a005c0a98041113608ac87e9133023e00e41168047001a251401e83310666388408781e303d21f64419403d803e005c020800d013a054c44d822b21fa44cc08f8945001200e487e81e903de03f413c83c70851007e04e801702a6010444d822d21fa44cc023800d128a012c01e83e501c6007c10681fb0c9e1bcc02686c704361ba413d80e101fa2444101404d813a005c020800d0072054c44d822b21fa44cc08f894507510106004809d002e054c0209133007233dc0658223264601b487882c7045a012c00f8047001a25141f481e90aa2155c10687090c9e01340a0805924aa0cc419988e52929016607080290bae188c777404d8bf2477c01485db0f5101060238017013a00344a2800903de15442ab80a900ce08b419f8059028e1f7c0268879008239ac384404d808e005c04e800d128a054c01c87df008202b446c832b066201f45ec40479696002200bc0110dd50036025801f008e0fa49898d17001a0734108806f0a8a03fa006c00d02a6027412e889a801b0274023800d002e097404740178a62011c1f281ed07d2012c00f8211036e4b6c54580e316de012c1878154801b011c0f68a8b008e07b40a9809d001a005c0a288790856045410e400d807202740a98047001a45ec3cd92910d96450a006c0af0662011c1f48d1703da012c00f80d9009a034ca458099001901362db8890808f01340234059802e04740a5808501ea05940ee816c809b1bac069804b003e08240268cf7070a00ec2ad8098809b0274375815304ba0b1c065825f0ee60a140268385015e3882026ccf70dd5011e0fe86eb02a61834165403f813a012c05494b900aa01b4023803f00de02e40f780d3238644d404380f2808f179c004403f8096007c10681fb0c9e423c87d83550a8614f42a28b4921722d34017c125193900b62598008804707a4004401d81b60f22008c3e90013008c01680111f4619dc059800925de186c330825d0811004601680230022007404e80a9005e482c39a402f9e46188c2f28e850012470c375401d802200fc054920b003a00b401192ef00220b8c06980090dd50076008802d004600fc0548f23005e00243ec8047003a188c025820d00de43da023c0a9284202ac6a78046805f004401f920b01510076346946f1431004600e802d08de11ac08d8010803b0044016809d005211d423880688023012c008846f08ea0132008c02d00de00740118f1525de00bc0088cc7037a001a017c02d0dd62e34004853101fd0076016806f003e038c011801d013a02a411481cd036e0844375864f1cc215140ed948f06d61a4c591401d805a01bc01192ef013a054c054801d013202441f8845b0c4a11c405e8e850126017401782b51a9e07140cd8d1d0072146a017c02d2a36027200ec01d01a20642011c059005e00b424f926101ce012c10a802300de026401d4059805a012c037803f0152016433f8685005e00f40318023013202440cc800921ee0832031c0550096007c0a983fb1c8a070c3e8820d040607fc2d54023805a054c00e819100461baa02cc02d02a60632017c03f0f9a00bc05486850cfe06fc08081c0805f00fc01681f70112054c017403f813a00b601c8063007e00b412780a9029a01641994063805a018c01c803f075601ac054814d00b235b2035c24f007d00b601f824f00c600e4016803f0332053438b806b0302191c1168077065601fc0c382b3062a09cc111407f88de013203bc06b030208b4345803f0a620eac1df83b700ea02d40b58b6f036101ae01c802d0d12015438b803f029a066434580630c02090423082a721e20042031c06300d608bc039c6830d120604183823080d7018c341868904620c1c0c0823300bd018e8a194850e0a0602023c0a9016233d2016c001005a00fc023814d007d011e10987250e5a1ea40be80590d8a0cc2016c047093a00b40318028808f1a0c05480471c3a19040c540478d121a0c054803f008e2e348b88197055a06f42f282010145011e0238559007d011e345803f0a6234540238063002200a40b581b1013211ac237820112be161c2e6814d007222f42fe88e70fb601d45e980b5242a0fd4363873b0e45018e054920b007d011e01f8d15015224249058011803a004201fc047000200fc34387cd0d02075402c81c8807f00fc023800100c601dc0358f2304ba02ea031c063008e00040b1803f1a2e05ac0d880751cc202d414a81e700e60164691808080e7011c0008d1700c605ac0d8816300ea398405a807f01aa01cc0c040818002) (ReplayFast.packedGroup 6 0xeac05486890d06457a027c039009d01462118050804f0ad4013400f801e02da033c00f01bd0076041801c80cb0ad405a406383260072024c00f0091017e1eb801c80bb0ad403a4059856a06c202ac00f01c901460078e6e809f003c527404da56a0072025c2b50bc500f615a8908806f0ad40b44035801e3f32019c00f1f9500ae0078fd48053003c8024025801e3faa010c00f201500660078fde802f003c0194015802e0102007c03f001a003c00c814d024a050c02380e7224a16dc8d9400f803200dc007807100aa0132007c019029a04940a4814300fa02a4341887900121a240078015004211ac0144021a4821e6408b8ccc803300fc0068009008e0064103807b193a07cc34493688033002464e81ef2b320a2401284db0aae168ca568b91026256dc940879900564a9c0f08001000e0692007d28d151a4502005c01902e20084007820b1cc2002a018c373210100be64e807b093a335422681f2804f0ccc006816b24220eac1e080a4804b00941218207004e0154004807b049e07bc09881eb0396071c94087dd047e17dc977827704da56d2013c02500aa090c004824f03de07ac0e58118804b090c032825a803b00741f4802512260494018402589b6009c012801d00f62e9c5d185c9005e00d45d29473007a2e746c588f7113201a42c684f0807b009400e85c9007a05bc034403d804a00d45d2807b09b651cc0178ba7149a163409b801d0aa207bc0128ba30c9e136c013807b174e1eec02f806700da00f447b87150dde1bcca0e8b87081a536c0c28138807b22642784035805e00743e98025174604b402f855b23aa0a6c0338b8700ba2e6420895ad06722e72017c01d004a150c29a8ba5173a0a6c0604027804a0074013805f005e01445d2402f804a007403d8ba7006a244c364802717461724034803d0b1a15445ce8d8b11ee23bc450887f11ce01fc02c8b9f005e0eac75c403d804a2e8c09684af006a244c2a1864f020a007402f81ef25022e1c64e838502a2019c01e86f3173a04a4a0d8b99088614ea01ac1050063009400e80311ca62e92018c025003a1724034807b174e00c45cf85851746193c38585570b4600d429e8c9d173900d6882801b00861452018c01d00be1dbc3cc859b03c1007600e802500222e82012c025003a0f6c0b5402580f600c40f48035004a0bd4099403580620bd409e4025804a012c2ab81ef024a4a0464e803103b20e6c031813b0142193c01a404b9226012c364803100d6150c17a871b11f207a4431804e80d7244c2a18355006201ac17a813a80d7244c02586c900620f6c0f482f5001a01d41ee806b11de239c02c8ca902b63bac09f406b8062193c0f7891300961b243e48d8b0e2a02843778551193a1f849728321217d012e03d83db03610096012801d00620bd4025805f0da20144095406385ea00c6018807b177900c602f8031171607e4039817e8063018c00e8bbb176e0d5401889130aae040c04d81370a7a2ec2031c17f00be0024028c7d30ab601742b080790d060502018c0c7003a294c0f48bb6805f02d400e8b930fae54540258b22804f012c592401d8b92002200ac1a70a5d001e17782f50031000e0de813103550006004800100a215442ab802f000e0fc40f4801500723c0c3328003003a018c0138387021a00c4123808b0615018e2a885d700524a3412d402780c6009c777406394d2030c5e54051805e001c64e801500723c0c332804b00a241048028f99284e4e64884405189b600e4332804b19aa12cc6888f52805f199400e80370515001e017801d007207bc02887d3000e4754126919b0b8e2402028c01d00d63c0c33280391fda0074128802a805f007401c814f0aae156c2a8802b0cca3c0c01782511fd900be8ef86e10bf601443fd4003805e30ac6d68c0d0b2e01ec61a81e91c9a29bc3328f0300c615442ab8c2300060ff42c68d1121dd018e0178c2b0b2e39347818665186607a45378dad181a01ec61a8063000612f4611853d07fa344487640638b1a150c031402f80de3c0c619807b186a07a45378585005e000c2ab81ef295a168c3cd80630a7a0794611406f805e394c001402f800201ec61a85810abe30cc78187b90d92150c0178c2326361bc4164402f8cca15448829109002a0bf200ec01d00f62bd200ec157003212bc020870b1e060024017801d15d607a4512808115d2155c03740818f821b242c6931b11de23d447388df0f1e1d6a00ec009003a0202017c0410a8614f4574802f15d501be0ab8019095e01043858f030cca43ec2598e2f00de43b2040c551026e14bc98e86ff0b2e168c20040178e16005a03fc6f10a6e147203ec067039501ee345800c802f195400b40778186000a007c00f00ee29bc177828280ef0bcc178809680df105402f406982ba293201ac53d2a1d00c622b8031006a0f2404c8e4b00bd00c601a83c900f600ac1f8846d0062155c7d34031a63a005401583f107d2246c089814d1f4d00ae0048069007200fc037802b00fe01ec040803120fe01bc01584b3001a0fa403b890900fa08d449187d301910206018907f00de00ac00685d70ab6228c1f4807700f901fe01f803900d200c42d185572b1d00c6037802b001a02bc1f4809b03de32d40188665089a03b4092823b0ba901be24e806f19aa02bc0858111089901be24e8cd520fe))) (q (ReplayFast.packedGroup 4 0x53402483ec8013000c023866519160024024804080130ccc00180470cca0efc1e08c8b075600040208015004200ac00f83590aae002a001c07b0426000c0048047001e0494226400f808e000c00d800f0012053438b8143065a00a402a80d7224a1154235834f1091000e004814d0242004493f82610642013c0308f2300b6000c08f4011801e002400980170022009200bc005084e005a009c14d00320074008c143029a011c02b804903ae004c2e08c8b02ce298a007c011001e0a5c012c009029a007601f804e802300240a1804707120c641df83ab076e0d24008805f00f90046032803700b20174025873f0f721bcc02988ff1946049401e400f801e191c94680610012048418c83ab00b61f843f181152155003e02380e701510026109800f004a011c01d802f0011003e02380250086009400d8027001e0cc419980470e2e00441d58031003a00f4026809900ee00cc04d8419006900760138047004a1c5c198801b06660eac0188011001e00f400e4027804a02bc198804700221a2c8718029004e011c3b980090c363acc22a8045193a2122013c49d0bae009c0314029808e039a012c06b00d200b401286290d3e0022012c06700a200a42128024805b00fc054806b009e00b4791406b815201a40238f0b0c463afa034c3330662) (q (ReplayFast.packedGroup 1 0x11c0018665001e00240158c8b0046000402083dd000e0d6400281a5011a0f041d581350016040c507400f8006322c00a40098072011c00186650012) (ReplayFast.packedGroup 0 0xd0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36914 : (runProg 6 (evenMask 217) (s36914,get4 s36914 0) p36914).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h76 h88 h90 h92 h100 h102 h105 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u41 := (R u105 Z2083 105)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s36914 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,Z7277,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4887,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1772 36),Z5704,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2531 113),(R Z6476 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3661,(R Z7652 u92 92),(R u65 Z227 65)⟩,⟨Z1071,Z5173,Z1071,Z1071⟩,⟨Z2001,Z5859,Z2001,Z2001⟩,⟨(R u118 Z2788 118),Z6618,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z3874,Z7829,(R u105 (R u65 Z450 65) 105)⟩,⟨(R Z1260 u26 26),Z5294,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u105 Z2170 105),(R Z6122 u92 92),(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨(R u127 Z3057 127),Z6982,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z702,Z4757,Z702,Z702⟩,⟨Z1495,(R Z5416 u120 120),Z1495,Z1495⟩,⟨Z2354,Z6258,Z2354,Z2354⟩,⟨(R u118 Z3223 118),Z7136,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7355,(R u65 Z29 65)⟩,⟨Z922,Z5060,Z922,Z922⟩,⟨(R u36 Z1826 36),Z5739,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2571 113),Z6514,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3722,Z7690,(R u102 Z277 102)⟩,⟨Z1108,Z5192,Z1108,Z1108⟩,⟨(R u36 Z2036 36),Z6035,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u127 Z2850 127),Z6676,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4034,(R u90 (R u76 Z499 76) 90),(R u90 (R u76 Z499 76) 90)⟩,⟨(R u90 Z1324 90),Z5314,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u105 Z2217 105),Z6144,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3099,Z7027,Z3099,Z3099⟩⟩,⟨⟨Z722,Z4782,Z722,Z722⟩,⟨(R Z1526 u26 26),Z5460,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2384,Z6292,Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z7171,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,Z7454,(R u65 Z68 65)⟩,⟨Z969,Z5083,Z969,Z969⟩,⟨(R u102 Z1900 102),Z5821,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2633 113),Z6550,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,Z7727,(R u15 Z320 15)⟩,⟨Z1168,Z5214,Z1168,Z1168⟩,⟨(R u105 Z2113 105),Z6060,(R u105 Z2113 105),(R u105 Z2113 105)⟩,⟨(R u113 (R u105 Z2955 105) 113),Z6884,(R u113 (R u105 Z2955 105) 113),(R u113 (R u105 Z2955 105) 113)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4302 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1364,(R Z5360 u120 120),Z1364,Z1364⟩,⟨Z2254,Z6184,Z2254,Z2254⟩,⟨(R u63 Z3140 63),Z7067,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4806,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u90 Z1544 90),Z5591,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6338,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z7220,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7617,(R u65 Z130 65)⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5135 u120 120),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u102 Z1959 102),Z5841,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6583,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z380 68),Z3830,Z7767,(R u68 Z380 68)⟩,⟨(R u24 Z1192 24),(R Z5255 u120 120),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2149,Z6088,Z2149,Z2149⟩,⟨Z3005,Z6921,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z648 79),Z4642,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,Z5399,Z1447,Z1447⟩,⟨Z2303,Z6218,Z2303,Z2303⟩,⟨(R Z3201 u54 54),(R Z7113 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z768 15),Z4852,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1629,Z5643,Z1629,Z1629⟩,⟨Z2502,Z6439,Z2502,Z2502⟩,⟨Z3322,Z7244,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3456,Z7287,(R u1 Z8 1)⟩,⟨(R Z885 u26 26),(R Z4891 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1809,Z5726,Z1809,Z1809⟩,⟨(R u113 Z2538 113),(R Z6483 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z244,Z3668,(R Z7659 u92 92),Z244⟩,⟨Z1076,Z5178,Z1076,Z1076⟩,⟨Z2009,Z5865,Z2009,Z2009⟩,⟨(R u118 (R u102 Z2798 102) 118),Z6634,(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R Z481 u12 12),Z3880,Z7847,(R Z481 u12 12)⟩,⟨(R u90 Z1267 90),Z5299,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2175,Z6128,Z2175,Z2175⟩,⟨Z3068,Z6989,Z3068,Z3068⟩⟩,⟨⟨Z706,Z4767,Z706,Z706⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨Z2361,Z6266,Z2361,Z2361⟩,⟨(R u63 Z3234 63),Z7144,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7382,(R u1 Z40 1)⟩,⟨Z948,Z5068,Z948,Z948⟩,⟨(R u36 Z1835 36),Z5743,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2575 113),Z6522,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z285,Z3733,Z7698,Z285⟩,⟨(R u118 Z1112 118),Z5197,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2040,Z6040,Z2040,Z2040⟩,⟨(R u24 Z2878 24),Z6686,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨(R u90 Z1334 90),Z5323,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u105 Z2229 105),Z6154,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3109,(R Z7041 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z730 15),Z4787,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1530,Z5484,Z1530,Z1530⟩,⟨(R u102 Z2388 102),Z6310,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3256 127),Z7181,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z7479,Z88⟩,⟨Z974,Z5087,Z974,Z974⟩,⟨Z1911,Z5826,Z1911,Z1911⟩,⟨Z2645,Z6555,Z2645,Z2645⟩⟩,⟨⟨(R u79 Z335 79),Z3765,Z7738,(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z5220,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u105 Z2121 105),Z6066,(R u105 Z2121 105),(R u105 Z2121 105)⟩,⟨Z2977,Z6894,Z2977,Z2977⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4354,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨(R Z1388 u92 92),Z5367,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,Z6194,Z2269,Z2269⟩,⟨(R u127 Z3154 127),Z7077,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4810 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1553,Z5604,Z1553,Z1553⟩,⟨Z2454,Z6406,Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R Z7227 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3635,(R Z7636 u92 92),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1046,Z5141,Z1046,Z1046⟩,⟨(R u102 Z1963 102),(R Z5847 u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2700,Z6588,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z397 68),Z3848,Z7781,(R u68 Z397 68)⟩,⟨(R u24 Z1196 24),Z5261,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2153,Z6098,Z2153,Z2153⟩,⟨(R u90 Z3010 90),Z6937,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4663 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1464,Z5403,Z1464,Z1464⟩,⟨Z2319,Z6230,Z2319,Z2319⟩,⟨Z3210,Z7118,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z788 79),(R Z4856 u120 120),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5652,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2509 49),(R Z6450 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3328,Z7250,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R Z7333 u92 92),(R u65 Z19 65)⟩,⟨(R Z889 u26 26),Z4897,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z1814 u97 97) u100 100),Z5731,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u49 Z2544 49),Z6495,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z261,Z3683,(R Z7672 u92 92),Z261⟩,⟨Z1081,(R Z5184 u120 120),Z1081,Z1081⟩,⟨Z2022,(R Z5870 u120 120),Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z6640,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3885,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1277,Z5303,Z1277,Z1277⟩,⟨Z2181,Z6134,Z2181,Z2181⟩,⟨Z3087,Z6997,Z3087,Z3087⟩⟩,⟨⟨Z714,Z4772,Z714,Z714⟩,⟨Z1508,Z5447,Z1508,Z1508⟩,⟨(R Z2370 u38 38),Z6276,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3239 63),Z7154,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7422,(R u1 Z44 1)⟩,⟨Z960,Z5072,Z960,Z960⟩,⟨Z1871,Z5749,Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6535,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3742,Z7705,(R u102 Z289 102)⟩,⟨(R u118 Z1122 118),Z5203,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2050,Z6050,Z2050,Z2050⟩,⟨(R u49 Z2927 49),Z6691,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4226,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5341,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2242,Z6159,Z2242,Z2242⟩,⟨(R Z3119 u92 92),Z7048,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u15 Z735 15),Z4793,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1534,(R Z5496 u120 120),Z1534,Z1534⟩,⟨(R u102 Z2392 102),Z6315,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u127 Z3260 127),(R Z7190 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,Z7585,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z981 24),Z5098,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u102 Z1951 102),Z5831,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2665,Z6560,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z344 79),Z3774,Z7750,(R u79 Z344 79)⟩,⟨(R u24 Z1184 24),Z5240,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6071,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,⟨Z2992,(R Z6905 u92 92),Z2992,Z2992⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4502 u120 120),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1393,Z5371,Z1393,Z1393⟩,⟨(R u76 Z2275 76),Z6199,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3165 127),Z7100,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4831,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5626,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2477,Z6416,Z2477,Z2477⟩,⟨(R u127 Z3294 127),(R Z7233 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3642,(R Z7642 u92 92),(R (R u68 Z190 68) u100 100)⟩,⟨Z1053,Z5146,Z1053,Z1053⟩,⟨(R u118 (R u102 Z1967 102) 118),(R Z5851 u120 120),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6599,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u1 Z423 1),Z3860,Z7793,(R u1 Z423 1)⟩,⟨(R u24 Z1200 24),(R Z5265 u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R Z2159 u41 41),Z6103,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R u63 Z3024 63),Z6970,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z688,(R Z4698 u120 120),Z688,Z688⟩,⟨Z1478,Z5408,Z1478,Z1478⟩,⟨Z2331,Z6242,Z2331,Z2331⟩,⟨(R u118 Z3214 118),Z7123,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z792 79),Z4877,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1712,Z5659,Z1712,Z1712⟩,⟨(R u49 Z2515 49),(R Z6458 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,Z7258,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z7340 u92 92),(R u65 Z24 65)⟩,⟨(R u90 Z907 90),(R Z4901 u120 120),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u36 Z1820 36),(R Z5735 u120 120),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2551 49),Z6503,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z271 u38 38),Z3713,(R Z7682 u92 92),(R Z271 u38 38)⟩,⟨(R u24 Z1088 24),Z5188,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2028,Z6030,Z2028,Z2028⟩,⟨(R u63 Z2826 63),Z6651,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u90 Z491 90),Z3998,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1320 90),Z5309,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2210 u41 41),Z6139,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3094,Z7006,Z3094,Z3094⟩⟩,⟨⟨Z718,Z4778,Z718,Z718⟩,⟨Z1515,Z5456,Z1515,Z1515⟩,⟨Z2377,Z6282,Z2377,Z2377⟩,⟨(R u127 Z3248 127),Z7164,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3555,Z7435,(R u68 (R u65 Z64 65) 68)⟩,⟨Z964,Z5077,Z964,Z964⟩,⟨(R Z1894 u38 38),Z5817,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z294,Z3756,Z7717,Z294⟩,⟨(R u24 Z1133 24),Z5207,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u102 Z2071 102),(R Z6055 u92 92),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 (R u105 Z2946 105) 113),Z6700,(R u113 (R u105 Z2946 105) 113),(R u113 (R u105 Z2946 105) 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4246,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1344,(R Z5349 u120 120),Z1344,Z1344⟩,⟨(R u36 Z2247 36),Z6168,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3123 u92 92),Z7057,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u79 Z742 79),Z4798,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u90 Z1538 90),Z5505,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6330,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z7195,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7598,(R u65 Z126 65)⟩,⟨(R u68 Z999 68),Z5125,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 Z1955 102),(R Z5835 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2682,Z6571,Z2682,Z2682⟩⟩,⟨⟨(R u24 Z356 24),Z3826,Z7760,(R u24 Z356 24)⟩,⟨(R u24 Z1188 24),Z5245,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u105 (R Z2135 u97 97) 105),Z6082,(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,⟨(R u90 Z3001 90),Z6910,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4542 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1412,(R Z5394 u120 120),Z1412,Z1412⟩,⟨(R u76 Z2284 76),Z6206,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3196,(R Z7108 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z761 15),Z4838,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5636,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2496,Z6432,Z2496,Z2496⟩,⟨(R Z3316 u120 120),Z7238,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3652,(R Z7647 u92 92),(R u1 Z213 1)⟩,⟨Z1063,Z5168,Z1063,Z1063⟩,⟨(R u102 Z1972 102),Z5855,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u113 Z2739 113),Z6611,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u105 (R u65 Z441 65) 105),Z3864,Z7823,(R u105 (R u65 Z441 65) 105)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨(R u105 Z2166 105),Z6110,(R u105 Z2166 105),(R u105 Z2166 105)⟩,⟨(R u127 Z3049 127),(R Z6975 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z692,Z4751,Z692,Z692⟩,⟨Z1491,(R Z5412 u120 120),Z1491,Z1491⟩,⟨Z2348,Z6250,Z2348,Z2348⟩,⟨(R u118 Z3218 118),Z7130,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4883,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1762 u97 97) u100 100),Z5683,(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2526 113),(R Z6466 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3397,Z7265,Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,Z7283,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4888,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1774 36),(R Z5706 u120 120),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2533 113),(R Z6478 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3663,(R Z7653 u92 92),(R u65 Z232 65)⟩,⟨Z1072,Z5174,Z1072,Z1072⟩,⟨Z2002,(R Z5860 u120 120),Z2002,Z2002⟩,⟨(R u118 (R u102 Z2789 102) 118),Z6619,(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨(R u105 (R u65 Z452 65) 105),Z3875,Z7831,(R u105 (R u65 Z452 65) 105)⟩,⟨(R u90 Z1262 90),(R Z5295 u120 120),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u105 Z2171 105),(R Z6124 u92 92),(R u105 Z2171 105),(R u105 Z2171 105)⟩,⟨(R u127 Z3061 127),Z6983,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z703,Z4761,Z703,Z703⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2355,Z6259,Z2355,Z2355⟩,⟨Z3226,Z7138,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7359,(R u65 Z31 65)⟩,⟨Z939,Z5061,Z939,Z939⟩,⟨(R u36 Z1829 36),(R Z5740 u120 120),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6518,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z281,Z3724,Z7692,Z281⟩,⟨(R u118 Z1109 118),Z5193,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u36 Z2037 36),Z6036,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u127 Z2852 127),Z6678,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4038 u120 120),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u90 Z1331 90),Z5315,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u105 Z2219 105),Z6150,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3100,Z7028,Z3100,Z3100⟩⟩,⟨⟨Z723,Z4783,Z723,Z723⟩,⟨(R u90 Z1527 90),(R Z5461 u120 120),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u102 Z2385 102),Z6298,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3253 127),(R Z7176 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,Z7470,(R u65 Z69 65)⟩,⟨Z970,Z5084,Z970,Z970⟩,⟨(R u102 Z1901 102),Z5823,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2634 113),Z6551,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,Z7731,(R u79 Z328 79)⟩,⟨Z1171,Z5215,Z1171,Z1171⟩,⟨(R u105 Z2115 105),Z6062,(R u105 Z2115 105),(R u105 Z2115 105)⟩,⟨(R u113 Z2956 113),(R Z6889 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),(R Z4303 u120 120),(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1366,Z5361,Z1366,Z1366⟩,⟨(R u36 Z2256 36),(R Z6186 u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3151 127),(R Z7070 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4807,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1545 90),Z5596,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6346,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7222,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z172 68) 76),Z3619,Z7626,(R u76 (R u68 Z172 68) 76)⟩,⟨Z1023,Z5136,Z1023,Z1023⟩,⟨(R u118 (R u102 Z1960 102) 118),Z5843,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R Z2697 u100 100),Z6584,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u68 Z386 68),Z3831,Z7777,(R u68 Z386 68)⟩,⟨(R u24 Z1193 24),Z5256,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2150,Z6090,Z2150,Z2150⟩,⟨(R u90 Z3006 90),(R Z6934 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z656 79),Z4658,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,(R Z5400 u120 120),Z1452,Z1452⟩,⟨Z2304,Z6219,Z2304,Z2304⟩,⟨(R Z3202 u54 54),(R Z7114 u92 92),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4853,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5645,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2503,Z6440,Z2503,Z2503⟩,⟨Z3323,Z7245,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3458,Z7291,(R u1 Z9 1)⟩,⟨(R Z886 u26 26),Z4894,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1810,Z5728,Z1810,Z1810⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6490 u92 92),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩⟩,⟨⟨Z247,Z3670,(R Z7662 u92 92),Z247⟩,⟨(R u24 Z1077 24),Z5179,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2010,(R Z5866 u120 120),Z2010,Z2010⟩,⟨(R u118 (R u102 Z2799 102) 118),Z6635,(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3881,Z7850,(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1268 90),(R Z5300 u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2176,Z6130,Z2176,Z2176⟩,⟨Z3071,Z6992,Z3071,Z3071⟩⟩,⟨⟨Z708,Z4768,Z708,Z708⟩,⟨Z1502,(R Z5440 u120 120),Z1502,Z1502⟩,⟨Z2364,Z6267,Z2364,Z2364⟩,⟨(R u63 Z3235 63),Z7147,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7389,(R u1 Z41 1)⟩,⟨Z949,Z5069,Z949,Z949⟩,⟨(R u36 Z1839 36),(R Z5744 u120 120),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2576 113),Z6530,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3735,Z7700,(R u102 Z286 102)⟩,⟨Z1119,Z5200,Z1119,Z1119⟩,⟨(R u36 Z2047 36),Z6042,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2880 u54 54),Z6687,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u15 Z524 15),Z4202,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5324 u120 120),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨(R u105 Z2230 105),Z6155,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3111,Z7042,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z731 15),Z4788,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u90 Z1531 90),(R Z5485 u120 120),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u102 Z2389 102),Z6311,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3257 127),Z7183,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,(R Z7577 u92 92),(R u1 Z100 1)⟩,⟨(R u24 Z975 24),Z5090,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1912,Z5827,Z1912,Z1912⟩,⟨Z2647,Z6556,Z2647,Z2647⟩⟩,⟨⟨(R u79 Z340 79),Z3767,Z7740,(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),Z5221,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u105 Z2122 105),Z6067,(R u105 Z2122 105),(R u105 Z2122 105)⟩,⟨(R Z2989 u26 26),Z6896,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4358 u120 120),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1389 u92 92),Z5368,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2271,Z6195,Z2271,Z2271⟩,⟨(R u127 Z3162 127),Z7081,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4811,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5605 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2465,Z6410,Z2465,Z2465⟩,⟨(R u63 Z3274 63),(R Z7228 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3637,(R Z7638 u92 92),(R u68 Z179 68)⟩,⟨Z1048,Z5142,Z1048,Z1048⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5848,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u49 Z2713 49),Z6590,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z403 u88 88),Z3854,Z7787,(R Z403 u88 88)⟩,⟨(R u24 Z1197 24),Z5262,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2154,Z6099,Z2154,Z2154⟩,⟨(R u90 Z3011 90),Z6939,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z660 79),Z4678,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1465,Z5404,Z1465,Z1465⟩,⟨(R u105 Z2326 105),Z6231,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨(R u118 Z3211 118),Z7119,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4857,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5655,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R Z6454 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z7252,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R Z7336 u92 92),(R u65 Z20 65)⟩,⟨(R u90 Z901 90),(R Z4898 u120 120),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5732,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u49 Z2545 49),Z6496,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z268,Z3684,(R Z7678 u92 92),Z268⟩,⟨Z1082,Z5185,Z1082,Z1082⟩,⟨Z2024,Z5915,Z2024,Z2024⟩,⟨(R u63 Z2815 63),Z6642,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3978,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1280,(R Z5304 u120 120),Z1280,Z1280⟩,⟨Z2182,Z6135,Z2182,Z2182⟩,⟨Z3091,Z6998,Z3091,Z3091⟩⟩,⟨⟨Z715,Z4773,Z715,Z715⟩,⟨Z1509,Z5450,Z1509,Z1509⟩,⟨(R Z2372 u38 38),Z6278,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3242 63),Z7155,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R Z7427 u92 92),(R u1 Z45 1)⟩,⟨Z961,Z5073,Z961,Z961⟩,⟨Z1885,(R Z5750 u120 120),Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3743,Z7709,(R u102 Z291 102)⟩,⟨(R Z1123 u88 88),Z5204,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u102 Z2058 102),Z6051,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2930 49),Z6692,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4227,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5344,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2243,Z6160,Z2243,Z2243⟩,⟨(R Z3120 u92 92),Z7050,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z737 15),Z4795,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1535,Z5499,Z1535,Z1535⟩,⟨(R u102 Z2394 102),Z6319,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3261 127),Z7191,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,Z7587,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z983 24),(R Z5099 u120 120),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u102 Z1952 102),(R Z5832 u120 120),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u36 Z2666 36),Z6566,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z346 79),Z3793,Z7751,(R u79 Z346 79)⟩,⟨(R u24 Z1185 24),Z5241,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u105 (R Z2131 u97 97) 105),Z6074,(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,⟨Z2994,Z6906,Z2994,Z2994⟩⟩,⟨⟨Z618,Z4522,Z618,Z618⟩,⟨Z1399,Z5372,Z1399,Z1399⟩,⟨(R u76 Z2278 76),Z6200,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3166 127),Z7102,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4834,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5628,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2478,Z6422,Z2478,Z2478⟩,⟨(R u127 Z3296 127),(R Z7234 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z194,Z3644,(R Z7643 u92 92),Z194⟩,⟨Z1057,Z5147,Z1057,Z1057⟩,⟨(R u102 Z1968 102),Z5852,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6600,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7795,(R u65 Z434 65)⟩,⟨(R u24 Z1201 24),Z5266,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u105 Z2163 105),Z6104,(R u105 Z2163 105),(R u105 Z2163 105)⟩,⟨(R u63 Z3025 63),(R Z6971 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z689,(R Z4710 u120 120),Z689,Z689⟩,⟨Z1479,(R Z5409 u120 120),Z1479,Z1479⟩,⟨(R u105 Z2338 105),Z6244,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3215,Z7124,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z793 79),Z4879,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1737 u38 38),(R Z5660 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2518 49),(R Z6459 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,Z7260,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z7342 u92 92),(R u65 Z25 65)⟩,⟨(R u90 Z908 90),(R Z4902 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u36 Z1821 36),Z5736,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6506,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R Z272 u38 38),Z3716,(R Z7684 u92 92),(R Z272 u38 38)⟩,⟨(R u24 Z1090 24),Z5189,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2029,Z6031,Z2029,Z2029⟩,⟨(R u127 Z2846 127),Z6652,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4002,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u90 Z1321 90),(R Z5310 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2211 u41 41),Z6140,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3095,Z7017,Z3095,Z3095⟩⟩,⟨⟨Z719,Z4779,Z719,Z719⟩,⟨Z1516,Z5457,Z1516,Z1516⟩,⟨(R u102 Z2379 102),Z6283,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3249 127),Z7166,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3557,Z7437,(R u68 (R u65 Z65 65) 68)⟩,⟨Z965,Z5080,Z965,Z965⟩,⟨(R Z1896 u38 38),Z5818,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2623 113),Z6542,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z300,Z3758,Z7723,Z300⟩,⟨(R u24 Z1136 24),Z5209,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z6056 u92 92),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2947 113),Z6706,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4270,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1355,Z5350,Z1355,Z1355⟩,⟨Z2248,Z6170,Z2248,Z2248⟩,⟨Z3124,Z7061,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z743 79),Z4800,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u90 Z1539 90),(R Z5506 u120 120),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6334,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z7199,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7604,(R u65 Z127 65)⟩,⟨Z1000,Z5126,Z1000,Z1000⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5838,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2688,Z6574,Z2688,Z2688⟩⟩,⟨⟨(R u24 Z367 24),Z3827,Z7762,(R u24 Z367 24)⟩,⟨(R u24 Z1189 24),Z5246,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2136,Z6083,Z2136,Z2136⟩,⟨Z3002,Z6912,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z645 79),Z4550,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5395,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u76 Z2287 76),Z6207,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R Z3198 u54 54),(R Z7109 u92 92),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4846 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1606,Z5637,Z1606,Z1606⟩,⟨Z2497,Z6434,Z2497,Z2497⟩,⟨Z3317,Z7239,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3654,(R Z7648 u92 92),(R u65 Z221 65)⟩,⟨Z1065,(R Z5169 u120 120),Z1065,Z1065⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R u113 Z2744 113),Z6614,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7824,(R u65 Z446 65)⟩,⟨(R Z1256 u26 26),(R Z5289 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u105 Z2167 105),Z6112,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨(R u127 Z3050 127),(R Z6977 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z693,Z4752,Z693,Z693⟩,⟨Z1492,Z5413,Z1492,Z1492⟩,⟨Z2349,Z6254,Z2349,Z2349⟩,⟨(R u118 Z3220 118),Z7132,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4884,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R Z5690 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2527 113),(R Z6467 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7273,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,Z7284,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4889,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1791,Z5707,Z1791,Z1791⟩,⟨(R u113 Z2534 113),(R Z6480 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3665,(R Z7655 u92 92),(R u65 Z237 65)⟩,⟨Z1074,(R Z5175 u120 120),Z1074,Z1074⟩,⟨Z2004,(R Z5863 u120 120),Z2004,Z2004⟩,⟨(R u118 (R u102 Z2796 102) 118),Z6620,(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨Z459,Z3878,Z7843,Z459⟩,⟨(R u90 Z1264 90),Z5296,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u105 Z2172 105),Z6126,(R u105 Z2172 105),(R u105 Z2172 105)⟩,⟨(R u127 Z3062 127),Z6985,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨Z1497,Z5431,Z1497,Z1497⟩,⟨Z2358,Z6260,Z2358,Z2358⟩,⟨(R u63 Z3232 63),Z7140,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3501,Z7367,(R (R u65 Z34 65) u97 97)⟩,⟨Z940,Z5062,Z940,Z940⟩,⟨(R u36 Z1830 36),Z5741,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6519,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u102 Z282 102),Z3726,Z7693,(R u102 Z282 102)⟩,⟨Z1110,Z5195,Z1110,Z1110⟩,⟨Z2038,Z6038,Z2038,Z2038⟩,⟨(R Z2855 u120 120),Z6679,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),Z4046,(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨(R u90 Z1332 90),Z5316,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2223,Z6151,Z2223,Z2223⟩,⟨Z3105,Z7031,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z727 15),Z4784,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1528,Z5462,Z1528,Z1528⟩,⟨Z2386,(R Z6302 u92 92),Z2386,Z2386⟩,⟨(R u127 Z3254 127),Z7177,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7471,(R u65 Z70 65)⟩,⟨(R u24 Z971 24),(R Z5085 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1905 102),Z5824,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2635 113),Z6552,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3763,Z7734,(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),Z5218,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u105 Z2116 105),Z6063,(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨(R u113 (R u105 Z2958 105) 113),Z6890,(R u113 (R u105 Z2958 105) 113),(R u113 (R u105 Z2958 105) 113)⟩⟩,⟨⟨(R u76 Z595 76),Z4310,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1381,Z5365,Z1381,Z1381⟩,⟨(R u36 Z2259 36),(R Z6188 u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3152 127),Z7071,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4808,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1546,Z5597,Z1546,Z1546⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z7224,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3620,Z7629,(R u68 Z173 68)⟩,⟨Z1025,Z5137,Z1025,Z1025⟩,⟨(R u102 Z1961 102),(R Z5844 u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6586,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z390 68),Z3842,Z7778,(R u68 Z390 68)⟩,⟨(R u24 Z1194 24),Z5257,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2151,Z6091,Z2151,Z2151⟩,⟨(R u90 Z3007 90),Z6935,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4661 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1453,Z5401,Z1453,Z1453⟩,⟨Z2315,Z6220,Z2315,Z2315⟩,⟨(R Z3203 u54 54),(R Z7115 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z786 79),Z4854,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1655 u92 92),Z5648,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2504,Z6446,Z2504,Z2504⟩,⟨Z3324,Z7247,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,Z7331,(R u1 Z12 1)⟩,⟨Z887,(R Z4895 u120 120),Z887,Z887⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z5729 u120 120),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2541,(R Z6492 u92 92),Z2541,Z2541⟩⟩,⟨⟨Z249,Z3680,(R Z7668 u92 92),Z249⟩,⟨(R u24 Z1078 24),Z5182,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2015,(R Z5867 u120 120),Z2015,Z2015⟩,⟨(R (R u118 Z2801 118) u120 120),Z6638,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3883,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1271 90),Z5301,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2177,Z6131,Z2177,Z2177⟩,⟨Z3085,Z6994,Z3085,Z3085⟩⟩,⟨⟨Z710,Z4769,Z710,Z710⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨Z2367,Z6268,Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7151,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z7392,(R u1 Z42 1)⟩,⟨Z950,(R Z5070 u120 120),Z950,Z950⟩,⟨(R u36 (R Z1843 u4 4) 36),(R Z5747 u120 120),(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2577 113),Z6531,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z287,Z3739,Z7701,Z287⟩,⟨(R u118 Z1120 118),Z5201,(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨(R u36 Z2048 36),Z6043,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,Z6688,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z529 15),Z4210,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R u90 Z1336 90) u92 92),Z5325,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R u105 Z2231 105),Z6156,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3114,Z7043,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z732 15),Z4791,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u90 Z1532 90),(R Z5491 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2390,Z6312,Z2390,Z2390⟩,⟨(R u127 Z3258 127),Z7184,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,Z7581,(R u1 Z102 1)⟩,⟨(R u24 Z977 24),Z5091,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1913,Z5828,Z1913,Z1913⟩,⟨(R u36 Z2661 36),Z6558,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3769,Z7741,(R u79 Z341 79)⟩,⟨Z1181,Z5235,Z1181,Z1181⟩,⟨(R u105 Z2125 105),Z6068,(R u105 Z2125 105),(R u105 Z2125 105)⟩,⟨(R Z2990 u26 26),Z6900,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u76 (R u68 Z606 68) 76),Z4426,(R u76 (R u68 Z606 68) 76),(R u76 (R u68 Z606 68) 76)⟩,⟨(R Z1390 u92 92),Z5369,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2272 76),Z6196,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 Z3163 127),(R Z7095 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4812,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5606,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2475,Z6411,Z2475,Z2475⟩,⟨(R u127 Z3291 127),(R Z7229 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3639,(R Z7639 u92 92),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1051,Z5144,Z1051,Z1051⟩,⟨(R u102 Z1965 102),Z5849,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2718 49),Z6591,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z406,Z3858,Z7788,Z406⟩,⟨(R u24 Z1198 24),Z5263,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2155,Z6100,Z2155,Z2155⟩,⟨Z3012,Z6943,Z3012,Z3012⟩⟩,⟨⟨Z669,(R Z4682 u120 120),Z669,Z669⟩,⟨Z1470,(R Z5405 u120 120),Z1470,Z1470⟩,⟨(R u105 Z2327 105),Z6232,(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨(R u118 Z3212 118),Z7120,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4858,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5656,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6455 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,Z7254,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R Z7338 u92 92),(R u65 Z21 65)⟩,⟨(R u90 Z904 90),Z4899,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1817 u97 97),Z5733,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2549 49),Z6500,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3686,(R Z7679 u92 92),(R Z269 u38 38)⟩,⟨Z1084,Z5186,Z1084,Z1084⟩,⟨Z2025,Z5939,Z2025,Z2025⟩,⟨(R u63 Z2820 63),Z6643,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z3986,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1287,(R Z5307 u120 120),Z1287,Z1287⟩,⟨Z2188,Z6136,Z2188,Z2188⟩,⟨Z3092,Z7002,Z3092,Z3092⟩⟩,⟨⟨Z716,Z4776,Z716,Z716⟩,⟨Z1510,(R Z5451 u120 120),Z1510,Z1510⟩,⟨Z2375,Z6279,Z2375,Z2375⟩,⟨(R u63 Z3244 63),Z7157,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3547,(R Z7429 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨Z962,Z5075,Z962,Z962⟩,⟨(R Z1892 u38 38),(R Z5751 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2610 49),Z6538,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3745,Z7714,(R u102 Z292 102)⟩,⟨Z1129,(R Z5205 u120 120),Z1129,Z1129⟩,⟨(R u102 Z2060 102),Z6052,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2940 113),Z6698,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4242 u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1341,Z5345,Z1341,Z1341⟩,⟨(R u36 Z2244 36),Z6166,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3121 u92 92),Z7052,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4796 u120 120),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1536,(R Z5500 u120 120),Z1536,Z1536⟩,⟨Z2397,Z6322,Z2397,Z2397⟩,⟨(R u127 Z3262 127),Z7192,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3602,Z7590,(R u68 (R u65 Z117 65) 68)⟩,⟨Z985,Z5116,Z985,Z985⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5833,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R u36 Z2667 36),Z6567,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z349,Z3794,Z7753,Z349⟩,⟨(R u24 Z1186 24),Z5243,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u105 (R Z2133 u97 97) 105),Z6075,(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,⟨(R u90 Z2995 90),Z6907,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4530,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1401,Z5392,Z1401,Z1401⟩,⟨Z2280,Z6202,Z2280,Z2280⟩,⟨Z3175,Z7106,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z757 79),(R Z4835 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5634,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2479,Z6424,Z2479,Z2479⟩,⟨(R u127 Z3297 127),(R Z7235 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3649,(R Z7644 u92 92),(R u1 Z200 1)⟩,⟨Z1058,Z5166,Z1058,Z1058⟩,⟨(R u118 (R u102 Z1969 102) 118),Z5853,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6603,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3862,Z7798,(R u65 Z437 65)⟩,⟨(R u24 Z1202 24),Z5267,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u105 Z2164 105),Z6106,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨(R u63 Z3037 63),(R Z6972 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z690,(R Z4722 u120 120),Z690,Z690⟩,⟨Z1481,Z5410,Z1481,Z1481⟩,⟨(R u105 Z2339 105),(R Z6246 u92 92),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3216,Z7125,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z794 79),(R Z4880 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1755 102),Z5661,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2524 49),(R Z6460 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3394,Z7262,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z7346,(R u65 Z26 65)⟩,⟨Z913,Z5057,Z913,Z913⟩,⟨(R u36 Z1823 36),Z5737,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2569 113),Z6507,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3719,(R Z7686 u92 92),(R Z273 u38 38)⟩,⟨Z1093,(R Z5190 u120 120),Z1093,Z1093⟩,⟨Z2030,Z6032,Z2030,Z2030⟩,⟨(R u127 Z2847 127),Z6674,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4006,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨(R u90 Z1322 90),(R Z5311 u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2212 u41 41),Z6142,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3096,Z7018,Z3096,Z3096⟩⟩,⟨⟨Z720,Z4780,Z720,Z720⟩,⟨Z1520,Z5458,Z1520,Z1520⟩,⟨(R u102 Z2382 102),Z6290,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3250 127),Z7167,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,Z7441,(R u65 Z66 65)⟩,⟨Z966,Z5081,Z966,Z966⟩,⟨Z1897,Z5819,Z1897,Z1897⟩,⟨(R u113 Z2624 113),Z6543,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,Z7724,(R u15 Z308 15)⟩,⟨Z1142,Z5210,Z1142,Z1142⟩,⟨(R u105 Z2110 105),Z6058,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R u113 (R u105 Z2952 105) 113),Z6707,(R u113 (R u105 Z2952 105) 113),(R u113 (R u105 Z2952 105) 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4298,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1356,Z5352,Z1356,Z1356⟩,⟨(R u36 Z2250 36),Z6174,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3127 63),Z7063,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4801,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1540,(R Z5507 u120 120),Z1540,Z1540⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6335,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),Z7201,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7611,(R u65 Z128 65)⟩,⟨(R u68 Z1006 68),Z5127,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1957 102),Z5839,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6575,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z3828,Z7763,(R u24 Z369 24)⟩,⟨(R u24 Z1190 24),Z5247,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2147,Z6086,Z2147,Z2147⟩,⟨Z3003,Z6914,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z646 79),Z4634,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5397,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R Z2289 u100 100),Z6214,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3199 u54 54),(R Z7110 u92 92),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u15 Z766 15),Z4848,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u24 Z1617 24),Z5639,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2498,Z6436,Z2498,Z2498⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3656,(R Z7649 u92 92),(R u65 Z225 65)⟩,⟨Z1069,Z5170,Z1069,Z1069⟩,⟨Z1978,(R Z5857 u120 120),Z1978,Z1978⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z3868,Z7826,(R u105 (R u65 Z447 65) 105)⟩,⟨(R Z1257 u26 26),Z5291,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u105 Z2168 105),Z6118,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨(R u127 Z3051 127),(R Z6978 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z694,Z4753,Z694,Z694⟩,⟨Z1493,Z5414,Z1493,Z1493⟩,⟨Z2351,Z6255,Z2351,Z2351⟩,⟨(R u118 Z3221 118),Z7133,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4885,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1770 36),Z5694,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2529 113),(R Z6468 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3413,Z7274,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3452,Z7286,(R u1 Z6 1)⟩,⟨Z864,Z4890,Z864,Z864⟩,⟨Z1808,Z5725,Z1808,Z1808⟩,⟨(R u113 Z2536 113),(R Z6482 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3666,(R Z7657 u92 92),(R u65 Z239 65)⟩,⟨Z1075,Z5177,Z1075,Z1075⟩,⟨Z2007,Z5864,Z2007,Z2007⟩,⟨(R u118 Z2797 118),Z6627,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3879,Z7845,(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1265 90),Z5297,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2174,Z6127,Z2174,Z2174⟩,⟨(R u127 Z3063 127),Z6987,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z705,(R Z4765 u120 120),Z705,Z705⟩,⟨Z1499,Z5432,Z1499,Z1499⟩,⟨Z2360,Z6262,Z2360,Z2360⟩,⟨(R u63 Z3233 63),Z7142,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z7380,Z35⟩,⟨Z941,Z5066,Z941,Z941⟩,⟨(R u36 Z1832 36),Z5742,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6520,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u102 Z283 102),Z3729,Z7694,(R u102 Z283 102)⟩,⟨(R u118 Z1111 118),Z5196,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2039,Z6039,Z2039,Z2039⟩,⟨(R u24 Z2866 24),Z6680,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u90 Z504 90),Z4190,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u90 Z1333 90),Z5320,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2224,Z6152,Z2224,Z2224⟩,⟨Z3108,Z7037,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z728 15),Z4786,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1529,Z5463,Z1529,Z1529⟩,⟨Z2387,Z6306,Z2387,Z2387⟩,⟨(R u127 Z3255 127),Z7178,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3578,Z7473,(R u65 Z71 65)⟩,⟨Z972,Z5086,Z972,Z972⟩,⟨(R u102 Z1906 102),(R Z5825 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2636 113),Z6554,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,Z7736,(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R Z5219 u120 120),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u105 Z2119 105),Z6064,(R u105 Z2119 105),(R u105 Z2119 105)⟩,⟨Z2965,Z6891,Z2965,Z2965⟩⟩,⟨⟨(R u76 (R u68 Z600 68) 76),Z4326,(R u76 (R u68 Z600 68) 76),(R u76 (R u68 Z600 68) 76)⟩,⟨Z1382,Z5366,Z1382,Z1382⟩,⟨(R Z2265 u12 12),Z6190,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3153 127),Z7075,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4809,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1550,Z5601,Z1550,Z1550⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6404 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z7226,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3632,Z7631,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1037,Z5140,Z1037,Z1037⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5846,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨(R (R Z2699 u100 100) u120 120),Z6587,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z392 68),Z3847,Z7779,(R u68 Z392 68)⟩,⟨(R u24 Z1195 24),Z5260,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2152,Z6092,Z2152,Z2152⟩,⟨(R u90 Z3009 90),Z6936,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4662 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1454,Z5402,Z1454,Z1454⟩,⟨(R Z2318 u41 41),Z6222,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u118 Z3208 118),(R Z7117 u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z787 79),Z4855,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),(R Z5650 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2505,Z6448,Z2505,Z2505⟩,⟨Z3326,Z7248,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z7332 u92 92),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z4896,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5730,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u49 Z2543 49),Z6494,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z258,Z3682,(R Z7670 u92 92),Z258⟩,⟨(R u24 Z1079 24),Z5183,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2016,(R Z5869 u120 120),Z2016,Z2016⟩,⟨Z2806,Z6639,Z2806,Z2806⟩⟩,⟨⟨(R Z484 u26 26),Z3884,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1274,Z5302,Z1274,Z1274⟩,⟨Z2179,Z6132,Z2179,Z2179⟩,⟨Z3086,Z6996,Z3086,Z3086⟩⟩,⟨⟨Z712,Z4771,Z712,Z712⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨(R Z2369 u38 38),Z6274,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),Z7153,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7396,(R u1 Z43 1)⟩,⟨Z952,Z5071,Z952,Z952⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5748,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2594,Z6534,Z2594,Z2594⟩⟩,⟨⟨(R u102 Z288 102),Z3741,Z7702,(R u102 Z288 102)⟩,⟨(R u118 Z1121 118),Z5202,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u36 Z2049 36),Z6044,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2921 49),Z6690,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z531 15),Z4222,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5326,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2240,Z6158,Z2240,Z2240⟩,⟨Z3118,Z7046,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z734 15),Z4792,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u90 Z1533 90),Z5495,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u102 Z2391 102),Z6314,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3259 127),Z7185,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3587,Z7583,(R u1 Z104 1)⟩,⟨Z979,Z5095,Z979,Z979⟩,⟨(R Z1923 u97 97),Z5830,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u36 Z2664 36),Z6559,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3771,Z7749,(R u79 Z343 79)⟩,⟨(R u24 Z1183 24),Z5236,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u105 Z2128 105),Z6070,(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨(R Z2991 u26 26),Z6902,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 (R u68 Z609 68) 76),(R Z4458 u120 120),(R u76 (R u68 Z609 68) 76),(R u76 (R u68 Z609 68) 76)⟩,⟨(R Z1392 u92 92),(R Z5370 u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,Z6198,Z2274,Z2274⟩,⟨(R u127 Z3164 127),Z7096,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4827,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5607,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2476,Z6412,Z2476,Z2476⟩,⟨(R u127 Z3293 127),(R Z7231 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z184 68) 76),Z3641,(R Z7640 u92 92),(R u76 (R u68 Z184 68) 76)⟩,⟨Z1052,(R Z5145 u120 120),Z1052,Z1052⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z5850 u120 120),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R u49 Z2719 49),Z6592,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3859,Z7791,(R u1 Z414 1)⟩,⟨(R u24 Z1199 24),Z5264,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2156,Z6102,Z2156,Z2156⟩,⟨Z3018,Z6945,Z3018,Z3018⟩⟩,⟨⟨Z671,Z4694,Z671,Z671⟩,⟨Z1471,Z5406,Z1471,Z1471⟩,⟨(R u105 Z2328 105),Z6234,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3213,Z7121,Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4876,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5657,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R Z6456 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3376,Z7256,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R Z7339 u92 92),(R u65 Z22 65)⟩,⟨(R u90 Z905 90),Z4900,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1819 36),Z5734,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2550 49),Z6502,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3688,(R Z7681 u92 92),(R Z270 u38 38)⟩,⟨(R u24 Z1087 24),(R Z5187 u120 120),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2027,Z5943,Z2027,Z2027⟩,⟨(R u63 Z2823 63),Z6644,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u76 Z489 76),Z3990,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u90 Z1319 90),Z5308,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2189,Z6138,Z2189,Z2189⟩,⟨Z3093,Z7004,Z3093,Z3093⟩⟩,⟨⟨Z717,Z4777,Z717,Z717⟩,⟨Z1514,Z5453,Z1514,Z1514⟩,⟨(R u102 Z2376 102),Z6280,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3247 63),Z7163,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3553,Z7434,(R u68 (R u65 Z63 65) 68)⟩,⟨Z963,Z5076,Z963,Z963⟩,⟨(R Z1893 u38 38),Z5752,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3746,Z7715,(R u102 Z293 102)⟩,⟨(R u24 Z1130 24),Z5206,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2065,(R Z6054 u92 92),Z2065,Z2065⟩,⟨(R u113 Z2943 113),Z6699,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4243 u120 120),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1343,Z5348,Z1343,Z1343⟩,⟨Z2245,Z6167,Z2245,Z2245⟩,⟨(R Z3122 u92 92),(R Z7056 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u15 Z741 15),Z4797,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u90 Z1537 90),(R Z5503 u120 120),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2401,Z6323,Z2401,Z2401⟩,⟨(R u127 Z3263 127),Z7193,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3604,Z7596,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z988 24),Z5120,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u102 Z1954 102),Z5834,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2669,Z6568,Z2669,Z2669⟩⟩,⟨⟨Z353,Z3823,Z7759,Z353⟩,⟨(R u24 Z1187 24),(R Z5244 u120 120),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6076,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R u90 Z2998 90),Z6908,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4538,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1403,Z5393,Z1403,Z1403⟩,⟨(R u76 Z2281 76),Z6203,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3177,(R Z7107 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z760 15),Z4836,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5635 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2491,Z6430,Z2491,Z2491⟩,⟨(R u127 Z3300 127),(R Z7237 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3651,(R Z7645 u92 92),(R u1 Z201 1)⟩,⟨Z1059,Z5167,Z1059,Z1059⟩,⟨(R u118 (R u102 Z1970 102) 118),(R Z5854 u120 120),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6610,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7799,(R u65 Z440 65)⟩,⟨(R u24 Z1203 24),Z5285,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u105 Z2165 105),Z6108,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨(R u127 Z3045 127),(R Z6973 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z691,(R Z4726 u120 120),Z691,Z691⟩,⟨Z1490,Z5411,Z1490,Z1490⟩,⟨Z2345,(R Z6248 u92 92),Z2345,Z2345⟩,⟨(R u118 Z3217 118),Z7128,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4881,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1756 102),Z5662,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2525 113),(R Z6463 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3395,Z7264,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z7350,(R u65 Z28 65)⟩,⟨Z917,Z5058,Z917,Z917⟩,⟨(R u36 Z1824 36),Z5738,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2570 113),Z6508,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z276,Z3721,Z7688,Z276⟩,⟨Z1107,(R Z5191 u120 120),Z1107,Z1107⟩,⟨(R u36 Z2035 36),Z6034,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u127 Z2849 127),Z6675,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z498 76),Z4018,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u90 Z1323 90),Z5312,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2214,Z6143,Z2214,Z2214⟩,⟨Z3097,Z7019,Z3097,Z3097⟩⟩,⟨⟨Z721,(R Z4781 u120 120),Z721,Z721⟩,⟨(R Z1521 u26 26),Z5459,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u102 Z2383 102),Z6291,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3251 127),Z7169,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,Z7446,(R u65 Z67 65)⟩,⟨Z967,Z5082,Z967,Z967⟩,⟨(R u102 Z1899 102),(R Z5820 u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2632 113),Z6544,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,Z7726,(R u15 Z309 15)⟩,⟨Z1167,Z5211,Z1167,Z1167⟩,⟨(R u105 Z2112 105),Z6059,(R u105 Z2112 105),(R u105 Z2112 105)⟩,⟨(R u113 Z2953 113),Z6708,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4301 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1363,Z5356,Z1363,Z1363⟩,⟨(R u36 Z2253 36),Z6182,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3128 63),Z7065,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4802,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u90 Z1543 90),Z5587,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6336,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z7218,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3616,Z7615,(R u65 Z129 65)⟩,⟨(R u68 Z1012 68),Z5134,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z5840 u120 120),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R Z2695 u120 120),Z6576,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z375 u4 4),Z3829,Z7765,(R Z375 u4 4)⟩,⟨(R u24 Z1191 24),Z5254,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2148,Z6087,Z2148,Z2148⟩,⟨(R u90 Z3004 90),Z6916,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4638 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5398,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2295,Z6216,Z2295,Z2295⟩,⟨Z3200,(R Z7111 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z767 15),Z4851,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u24 Z1624 24),(R Z5640 u120 120),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2501,Z6438,Z2501,Z2501⟩,⟨Z3320,Z7243,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3658,(R Z7651 u92 92),(R u65 Z226 65)⟩,⟨Z1070,Z5172,Z1070,Z1070⟩,⟨Z1999,Z5858,Z1999,Z1999⟩,⟨(R u118 (R u102 Z2787 102) 118),Z6616,(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,Z7827,(R u65 Z449 65)⟩,⟨(R Z1259 u26 26),Z5292,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u105 Z2169 105),Z6120,(R u105 Z2169 105),(R u105 Z2169 105)⟩,⟨(R u127 Z3056 127),(R Z6979 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z695,Z4756,Z695,Z695⟩,⟨Z1494,(R Z5415 u120 120),Z1494,Z1494⟩,⟨Z2352,Z6256,Z2352,Z2352⟩,⟨Z3222,Z7134,Z3222,Z3222⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4886 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1771 36),(R Z5702 u120 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2530 113),(R Z6474 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3415,Z7275,Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36914 ok36914)
