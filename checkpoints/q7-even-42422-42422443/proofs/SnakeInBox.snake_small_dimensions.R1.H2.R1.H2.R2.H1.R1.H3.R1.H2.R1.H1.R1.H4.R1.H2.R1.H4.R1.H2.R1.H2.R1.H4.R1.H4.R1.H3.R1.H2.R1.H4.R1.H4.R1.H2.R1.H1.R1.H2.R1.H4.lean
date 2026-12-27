import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s23372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117015865977405536) (lf 57349) (lf 57349)) (node (lf 3825639445) (lf 123151745286196) (lf 3825639445) (lf 3825639445)) (node (lf 794653) (lf 6980100184) (lf 794653) (lf 794653)) (node (lf 3260709) (lf 945870276863344720) (lf 3260709) (lf 3260709))) (node (node (lf 1155085) (lf 963883575726948368) (lf 1155085) (lf 1155085)) (node (lf 16980091037) (lf 1008916275210747976) (lf 16980091037) (lf 16980091037)) (node (lf 108807751488355205487820872) (lf 1098955282677825548) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277145)) (node (node (lf 10330573015638421454868) (lf 8043744270026546003992) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1663051) (lf 1062972117002059788) (lf 1663051) (lf 1663051)) (node (lf 16980549875) (lf 936856480001851430) (lf 16980549875) (lf 16980549875)) (lf 119859854393360)) (node (node (lf 1318945) (lf 100059182432302) (lf 1318945) (lf 1318945)) (node (lf 123159329751240) (lf 114355585286200) (lf 123159329751240) (lf 123159329751240)) (node (lf 1139548161054703804) (lf 115454627168312) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 117660831105076))) (node (node (node (lf 1335435) (lf 1116976278524854288) (lf 1335435) (lf 1335435)) (node (lf 135252682399922) (lf 119854284357684) (lf 135252682399922) (lf 135252682399922)) (node (lf 140752589668560) (lf 6936642381429482881036) (lf 140752589668560) (lf 140752589668560)) (lf 3391797)) (node (node (lf 1225023081257508876) (lf 702645108243398680) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 614467) (lf 1117005965339525198) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 882786895388934164) (lf 1941613) (lf 1941613)) (lf 3342691)) (node (node (lf 14698127515) (lf 927827290380156956) (lf 14698127515) (lf 14698127515)) (node (lf 5033730061) (lf 945837291984273428) (lf 5033730061) (lf 5033730061)) (node (lf 16577781975) (lf 97862440910898) (lf 16577781975) (lf 16577781975)) (lf 963859940656201752)) (node (node (lf 1466531) (lf 102262098051118) (lf 1466531) (lf 1466531)) (node (lf 8929206034056095482002) (lf 936856481008582724) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2105535) (lf 891816087292264508) (lf 2105535) (lf 2105535)) (lf 1116999922186387510))) (node (node (node (lf 13221601413) (lf 119852807602192) (lf 13221601413) (lf 13221601413)) (node (lf 33539064487979) (lf 1008908577555349562) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 846753699786588172) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 29139004497941) (lf 837753097467363352) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217785703672605851654) (lf 666609717040283660) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856946281) (lf 7305793440084505690132) (lf 62129856946281) (lf 62129856946281)) (lf 3342709)) (node (node (lf 88521223348365) (lf 1116978477548339228) (lf 88521223348365) (lf 88521223348365)) (node (lf 100949364644900102929465358) (lf 6980100134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181909238) (lf 1098976173398753330) (lf 17181909238) (lf 17181909238)) (lf 900827138327379996)) (node (node (lf 1400973) (lf 1117005965339246638) (lf 1400973) (lf 1400973)) (node (lf 999917328870719638) (lf 108864469794886) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8657969249) (lf 891820484265033796) (lf 8657969249) (lf 8657969249)) (lf 136350381572160))) (node (node (node (lf 1646745) (lf 100059853537296) (lf 1646745) (lf 1646745)) (node (lf 1548349) (lf 1135026961187029056) (lf 1548349) (lf 1548349)) (node (lf 893029) (lf 7453367388276404027404) (lf 893029) (lf 893029)) (lf 3162443)) (node (node (lf 5838675991) (lf 900803493190172696) (lf 5838675991) (lf 5838675991)) (node (lf 1646665) (lf 909804096918732812) (lf 1646665) (lf 1646665)) (node (lf 16443662515) (lf 81370840498196) (lf 16443662515) (lf 16443662515)) (lf 3506559)) (node (node (lf 188431) (lf 7896107269240841109532) (lf 188431) (lf 188431)) (node (lf 7583965263) (lf 846774592856358962) (lf 7583965263) (lf 7583965263)) (node (lf 2072701) (lf 1098986069003108408) (lf 2072701) (lf 2072701)) (lf 109962102112302)) (node (node (lf 11289920815357093109778) (lf 100059853537332) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1794139) (lf 1098989372571549770) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 9003074065242245660740) (lf 3457297) (lf 3457297)) (lf 1008923977362178134)))) (node (node (node (node (lf 155659) (lf 138549404860528) (lf 155659) (lf 155659)) (node (lf 7852171285) (lf 963880277192015924) (lf 7852171285) (lf 7852171285)) (node (lf 1826911) (lf 134153237332056) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1098992666073038928) (lf 3309863) (lf 3309863))) (node (node (lf 85771370446980) (lf 981902372551442448) (lf 85771370446980) (lf 85771370446980)) (node (lf 516155) (lf 1135017065582559304) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 1098959680723795988) (lf 7315742795) (lf 7315742795)) (lf 3293533)) (node (node (lf 10330573028833030774804) (lf 9298122867041077215256) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 120410416439435) (lf 105013292875796) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135043461982863588) (lf 1099008059235991590) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 136350381572112)) (node (node (lf 6509830173) (lf 119852807651374) (lf 6509830173) (lf 6509830173)) (node (lf 123159329751240) (lf 882810542942093372) (lf 123159329751240) (lf 123159329751240)) (node (lf 1056863) (lf 134148203937848) (lf 1056863) (lf 1056863)) (lf 10939662388))) (node (node (node (lf 7158066364012550996100) (lf 85766202163216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772813337) (lf 1117015860944044084) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 666609716570521612) (lf 843877) (lf 843877)) (lf 3506487)) (node (node (lf 3422740499) (lf 7895909108658213191704) (lf 3422740499) (lf 3422740499)) (node (lf 1663171) (lf 9298140915524447191126) (lf 1663171) (lf 1663171)) (node (lf 8389533805) (lf 81369766494228) (lf 8389533805) (lf 8389533805)) (lf 3342697)) (node (node (lf 14698111115) (lf 85769423536156) (lf 14698111115) (lf 14698111115)) (node (lf 663621) (lf 81370840555540) (lf 663621) (lf 663621)) (node (lf 66528306077785) (lf 7231970451485188653106) (lf 66528306077785) (lf 66528306077785)) (lf 1008913529116033048)) (node (node (lf 160535408967684) (lf 113254932676654) (lf 160535408967684) (lf 160535408967684)) (node (lf 16443285653) (lf 107764958167108) (lf 16443285653) (lf 16443285653)) (node (lf 2023663) (lf 7748569363040101335100) (lf 2023663) (lf 2023663)) (lf 1008908582051905594))) (node (node (node (lf 4765048839) (lf 138546786975760) (lf 4765048839) (lf 4765048839)) (node (lf 67623924949035) (lf 9298059835337991585850) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 945832893065134092) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 10182836931262867980292) (lf 963853888912785432) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 127007486189767) (lf 860285394758287372) (lf 127007486189767) (lf 127007486189767)) (node (lf 13577312605488510992464) (lf 882786897804951572) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3506553)) (node (node (lf 6936696433977169445004) (lf 9297978754052024352796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912858300559) (lf 134148203995174) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389615675) (lf 936852081955274808) (lf 8389615675) (lf 8389615675)) (lf 981891931620196380)) (node (node (lf 1941693) (lf 1117010363385823278) (lf 1941693) (lf 1941693)) (node (lf 53332287348809) (lf 1098987168514957382) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249050849) (lf 909834883848290372) (lf 17249050849) (lf 17249050849)) (lf 1008916280780783688))) (node (node (node (lf 2885902347) (lf 1008908577555300368) (lf 2885902347) (lf 2885902347)) (node (lf 33539064504349) (lf 136347495825472) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 891789699013197836) (lf 16443613413) (lf 16443613413)) (lf 3490127)) (node (node (lf 10268893319) (lf 1008889885857677336) (lf 10268893319) (lf 10268893319)) (node (lf 48933703852103) (lf 1004417075508805644) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224480056519836713138) (lf 1098959680724336660) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 136350381572163)) (node (node (lf 1319063) (lf 9150485866255372320796) (lf 1319063) (lf 1319063)) (node (lf 62127843434513) (lf 105015306551346) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566525) (lf 1062958370958917688) (lf 8389566525) (lf 8389566525)) (lf 123151745310766)) (node (node (lf 837769598262853778) (lf 100063074762804) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126021967331868874) (lf 114355585351760) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293461) (lf 936857581124190278) (lf 3293461) (lf 3293461)) (lf 1135024764781297750)))) (node (node (node (node (lf 1204357) (lf 83566373568528) (lf 1204357) (lf 1204357)) (node (lf 31339772698647) (lf 113257214492724) (lf 31339772698647) (lf 31339772698647)) (node (lf 778319) (lf 134153237332072) (lf 778319) (lf 778319)) (node (lf 3244331) (lf 9003074072938827055186) (lf 3244331) (lf 3244331))) (node (node (lf 13892706443) (lf 1135024762163740688) (lf 13892706443) (lf 13892706443)) (node (lf 1564855) (lf 963883577471844430) (lf 1564855) (lf 1564855)) (node (lf 16846266603) (lf 7231925398996240449556) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 1269787) (lf 9150593950447406153752) (lf 1269787) (lf 1269787)) (node (lf 1053955576127045770) (lf 105013293023252) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896951) (lf 93464394399786) (lf 7986896951) (lf 7986896951)) (lf 107212584632344)) (node (node (lf 4362346513) (lf 138546787024942) (lf 4362346513) (lf 4362346513)) (node (lf 12470404365078690807826) (lf 105015977639996) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 974959) (lf 7674728343549600366652) (lf 974959) (lf 974959)) (lf 138551552344116))) (node (node (node (lf 4630618117) (lf 1008892084880637968) (lf 4630618117) (lf 4630618117)) (node (lf 66524279136281) (lf 1135043453861691444) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 846753699786440716) (lf 942187) (lf 942187)) (lf 3391803)) (node (node (lf 12013707411) (lf 837753097467314200) (lf 12013707411) (lf 12013707411)) (node (lf 15369576645) (lf 1117010363386036310) (lf 15369576645) (lf 15369576645)) (node (lf 138554371817700) (lf 7231970434992514236436) (lf 138554371817700) (lf 138554371817700)) (lf 3457393)) (node (node (lf 33537050976269) (lf 837755296490618908) (lf 33537050976269) (lf 33537050976269)) (node (lf 663565) (lf 105015306240038) (lf 663565) (lf 663565)) (node (lf 113643749955258445950943288) (lf 7674728338052042227762) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 1134996726496591896)) (node (node (lf 1324114369164140550) (lf 7516717102) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 16376168596) (lf 1062972120760156228) (lf 16376168596) (lf 16376168596)) (node (lf 9445859000902036996286) (lf 9002947960054632546364) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1116999922454822970))) (node (node (node (lf 13355835527) (lf 109955995041808) (lf 13355835527) (lf 13355835527)) (node (lf 103916399648939) (lf 1117002666804314176) (lf 103916399648939) (lf 103916399648939)) (node (lf 8929278100447367282850) (lf 1098955282677432332) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)) (node (node (lf 10537312403) (lf 1116976278525083672) (lf 10537312403) (lf 10537312403)) (node (lf 127008023109831) (lf 846753702135431180) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990771) (lf 891794097059708948) (lf 1990771) (lf 1990771)) (lf 3391869)) (node (node (lf 846763051944411276) (lf 9297996768450533867548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 131405532717199) (lf 1004411579963850794) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980599019) (lf 1098981670956531768) (lf 16980599019) (lf 16980599019)) (lf 1116982328255512604)) (node (node (lf 61026049810471) (lf 1135026961187029038) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106505241) (lf 111057050468426) (lf 48934106505241) (lf 48934106505241)) (node (lf 3195139) (lf 936856481612562500) (lf 3195139) (lf 3195139)) (lf 981897979403911246))) (node (node (node (lf 11476770955) (lf 136347495432208) (lf 11476770955) (lf 11476770955)) (node (lf 68723839311925) (lf 8043744296414825070664) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 8707773006888699510796) (lf 7047274567) (lf 7047274567)) (lf 3227987)) (node (node (lf 14429642899) (lf 7896107267041817853976) (lf 14429642899) (lf 14429642899)) (node (lf 57729796874309) (lf 105012756414476) (lf 57729796874309) (lf 57729796874309)) (node (lf 13724936103172250681444) (lf 1098976173398310950) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 10939170832)) (node (node (lf 1269911) (lf 8265105201110486532124) (lf 1269911) (lf 1269911)) (node (lf 7584096337) (lf 1098983324385181746) (lf 7584096337) (lf 7584096337)) (node (lf 139105067245757) (lf 111057654333496) (lf 139105067245757) (lf 139105067245757)) (lf 136352529055790)) (node (node (lf 8929061901273685835922) (lf 900822184887795764) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 1062972121565462608) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 1098987168515031110) (lf 3490077) (lf 3490077)) (lf 119857707090010)))) (node (node (node (node (lf 1204359) (lf 963853888912556048) (lf 1204359) (lf 1204359)) (node (lf 65424633258007) (lf 117655261069364) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023)) (node (lf 3506479) (lf 1099008059235991656) (lf 3506479) (lf 3506479))) (node (node (lf 10035389081661512728588) (lf 123152819290128) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11806492703664705601568) (lf 9150566958536455831630) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 801722104512135188) (lf 16846250187) (lf 16846250187)) (lf 3539297)) (node (node (lf 6107389979) (lf 85765397004316) (lf 6107389979) (lf 6107389979)) (node (lf 663627) (lf 891794096455729172) (lf 663627) (lf 663627)) (node (lf 16712130775) (lf 9003074050948594499626) (lf 16712130775) (lf 16712130775)) (lf 878301993096364056)) (node (node (lf 15100813469) (lf 900822184887795758) (lf 15100813469) (lf 15100813469)) (node (lf 16309215443) (lf 891820484734795844) (lf 16309215443) (lf 16309215443)) (node (lf 2105595) (lf 9002893916859104002108) (lf 2105595) (lf 2105595)) (lf 981884785264377910))) (node (node (node (lf 1155205) (lf 4295344144) (lf 1155205) (lf 1155205)) (node (lf 66524816023577) (lf 1135007169977516086) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990885) (lf 6936777489418304241676) (lf 1990885) (lf 1990885)) (lf 3277117)) (node (node (lf 12013756563) (lf 83570400280600) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 9298276025712291807322) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 846758099712180244) (lf 7584210991) (lf 7584210991)) (lf 3178869)) (node (node (lf 85835946946058649289785356) (lf 963856087936040988) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 7315431437) (lf 107758515421222) (lf 7315431437) (lf 7315431437)) (node (lf 113643749955257345633878072) (lf 9002902918560800620594) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 819744752848519196)) (node (node (lf 12550758539) (lf 1008916274136809518) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215052822) (lf 1004413780866187334) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067521) (lf 1062952873401057340) (lf 8658067521) (lf 8658067521)) (lf 117658683621440))) (node (node (node (lf 1646727) (lf 123151745187856) (lf 1646727) (lf 1646727)) (node (lf 9224227824150620029098) (lf 981902372551442496) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 846753701665669132) (lf 7047258181) (lf 7047258181)) (lf 3227975)) (node (node (lf 10537312389) (lf 8264961083723387158552) (lf 10537312389) (lf 10537312389)) (node (lf 7896134315035445444742) (lf 891817738975625228) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7718199347) (lf 9002920916466635718676) (lf 7718199347) (lf 7718199347)) (lf 3383707)) (node (node (lf 270351) (lf 85769423683612) (lf 270351) (lf 270351)) (node (lf 8781650092566125265038) (lf 1098983323848310826) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846315707) (lf 945863679390810168) (lf 16846315707) (lf 16846315707)) (lf 10939170862)) (node (node (lf 32439284441139) (lf 136347495825454) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769369) (lf 122609103339594) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 107759119564868) (lf 3318163) (lf 3318163)) (lf 1117005970372755534))) (node (node (node (lf 11476885643) (lf 1008916274136809488) (lf 11476885643) (lf 11476885643)) (node (lf 11658900736126696718364) (lf 9298122893429356281928) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911047) (lf 8707800028486463782924) (lf 16040911047) (lf 16040911047)) (lf 3424599)) (node (node (lf 7896026202252887867526) (lf 9298059816646293913624) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13490512069) (lf 76972794044428) (lf 13490512069) (lf 13490512069)) (node (lf 13724936101522781798452) (lf 5906038822) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 109962102112272)) (node (node (lf 1237135) (lf 1008892085954936860) (lf 1237135) (lf 1237135)) (node (lf 53331750363153) (lf 107764957872184) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153060609606975724) (lf 114355115524152) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 10939269172)) (node (node (lf 3557187605) (lf 109955995140148) (lf 3557187605) (lf 3557187605)) (node (lf 1024091) (lf 115455701016658) (lf 1024091) (lf 1024091)) (node (lf 3522847) (lf 9002947967751213940810) (lf 3522847) (lf 3522847)) (lf 1135026965952036954))))) (node (node (node (node (node (lf 90117) (lf 1135030262339436640) (lf 90117) (lf 90117)) (node (lf 7852204085) (lf 7516717108) (lf 7852204085) (lf 7852204085)) (node (lf 8389402653) (lf 129755190755416) (lf 8389402653) (lf 8389402653)) (node (lf 3309861) (lf 9002956978249003581520) (lf 3309861) (lf 3309861))) (node (node (lf 1946296333) (lf 1008919572671741968) (lf 1946296333) (lf 1946296333)) (node (lf 138551150198940) (lf 9150593976835685220424) (lf 138551150198940) (lf 138551150198940)) (node (lf 13282160193960349040712) (lf 9003074034455920082956) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178845)) (node (node (lf 84628054252200188107210772) (lf 8265105198911463276568) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 6107553867) (lf 1098983321835044876) (lf 6107553867) (lf 6107553867)) (node (lf 16980582645) (lf 114356189265958) (lf 16980582645) (lf 16980582645)) (lf 123156241842192)) (node (node (lf 2214830105) (lf 4295393326) (lf 2214830105) (lf 2214830105)) (node (lf 123159329751240) (lf 12818513976) (lf 123159329751240) (lf 123159329751240)) (node (lf 1153060609204256956) (lf 1062964968028782648) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 119859854393396))) (node (node (node (lf 1597579) (lf 1134990677302771728) (lf 1597579) (lf 1597579)) (node (lf 1107989974220161174) (lf 1117012562409111604) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709957996704) (lf 7231790286609372577804) (lf 123709957996704) (lf 123709957996704)) (lf 3424565)) (node (node (lf 1204243) (lf 6715317487938654404632) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 8265123247394833252438) (lf 680003) (lf 680003)) (node (lf 68727060930667) (lf 891794094777892884) (lf 68727060930667) (lf 68727060930667)) (lf 3178857)) (node (node (lf 12550627475) (lf 963856087935991836) (lf 12550627475) (lf 12550627475)) (node (lf 893003) (lf 105013293285396) (lf 893003) (lf 893003)) (node (lf 16577781943) (lf 97863514652722) (lf 16577781943) (lf 16577781943)) (lf 963877532842246168)) (node (node (lf 19596214276) (lf 1116994970222805038) (lf 19596214276) (lf 19596214276)) (node (lf 16443400389) (lf 945863686705791044) (lf 16443400389) (lf 16443400389)) (node (lf 2056439) (lf 8707755018878469062716) (lf 2056439) (lf 2056439)) (lf 1135007172595253302))) (node (node (node (lf 13221666949) (lf 123151745138704) (lf 13221666949) (lf 13221666949)) (node (lf 67624059232307) (lf 102262098100282) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892547) (lf 882782497342423052) (lf 1892547) (lf 1892547)) (lf 3473729)) (node (node (lf 10182728842672787832836) (lf 83567179104280) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 98531217821732469624815622) (lf 76972189597708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 70926084186217) (lf 7453367392674450538516) (lf 70926084186217) (lf 70926084186217)) (lf 3252619)) (node (node (lf 103914654638229) (lf 1134992876326256668) (lf 103914654638229) (lf 103914654638229)) (node (lf 100949364644900102929432590) (lf 129749620613158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17181909236) (lf 9003074055346641010738) (lf 17181909236) (lf 17181909236)) (lf 927831143905607708)) (node (node (lf 1941675) (lf 1135020364117164078) (lf 1941675) (lf 1941675)) (node (lf 1108007568553951382) (lf 108858631249990) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8657969217) (lf 891820485338775620) (lf 8657969217) (lf 8657969217)) (lf 138549404860480))) (node (node (node (lf 109961364422788) (lf 981884780365135888) (lf 109961364422788) (lf 109961364422788)) (node (lf 35738222026805) (lf 123152819290176) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564549) (lf 7674728317161321299980) (lf 7852564549) (lf 7852564549)) (lf 3244363)) (node (node (lf 5838659591) (lf 927825091357048856) (lf 5838659591) (lf 5838659591)) (node (lf 44535120453701) (lf 1004413776973873164) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577880243) (lf 1062930883168370708) (lf 16577880243) (lf 16577880243)) (lf 3539327)) (node (node (lf 778263) (lf 8043681221830785957916) (lf 778263) (lf 778263)) (node (lf 5436465169) (lf 882810542271004722) (lf 5436465169) (lf 5436465169)) (node (lf 68727732084845) (lf 936857579513495608) (lf 68727732084845) (lf 68727732084845)) (lf 117658683621422)) (node (node (lf 102816619585683) (lf 900819985864507444) (lf 102816619585683) (lf 102816619585683)) (node (lf 6107586635) (lf 1098989367538212938) (lf 6107586635) (lf 6107586635)) (node (lf 3490065) (lf 909835982286176326) (lf 3490065) (lf 3490065)) (lf 117658683834454)))) (node (node (node (node (lf 9518817189505810874372) (lf 1135043456478969976) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 93091568025198314593337364) (lf 1008916274136809524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794719) (lf 134148203995224) (lf 794719) (lf 794719)) (node (lf 3326247) (lf 1098992666073170000) (lf 3326247) (lf 3326247))) (node (node (lf 3154255887) (lf 1008923970718318608) (lf 3154255887) (lf 3154255887)) (node (lf 516151) (lf 9298276015816687157320) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 765693304271880212) (lf 7315742763) (lf 7315742763)) (lf 3342685)) (node (node (lf 10268893333) (lf 9150566928849641881624) (lf 10268893333) (lf 10268893333)) (node (lf 129207314768011) (lf 860280997248581652) (lf 129207314768011) (lf 129207314768011)) (node (lf 2023543) (lf 801734195918815274) (lf 2023543) (lf 2023543)) (lf 138549404860432)) (node (node (lf 2214797329) (lf 123151745187886) (lf 2214797329) (lf 2214797329)) (node (lf 15034097864) (lf 882808887433527356) (lf 15034097864) (lf 15034097864)) (node (lf 1007735) (lf 129749620686904) (lf 1007735) (lf 1007735)) (lf 136350381572148))) (node (node (node (lf 1089541) (lf 900805692213133328) (lf 1089541) (lf 1089541)) (node (lf 66524279136309) (lf 1135030259721961524) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 666609717644263436) (lf 876645) (lf 876645)) (lf 3522871)) (node (node (lf 5570453523) (lf 9150287705672744402968) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 1008923971792142422) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 81370840236052) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3244397)) (node (node (lf 14698373275) (lf 1116978477548290076) (lf 14698373275) (lf 14698373275)) (node (lf 7315529797) (lf 1062954525352886292) (lf 7315529797) (lf 7315529797)) (node (lf 66528306077753) (lf 7674692309255023198258) (lf 66528306077753) (lf 66528306077753)) (lf 89620399128600)) (node (node (lf 160535408967684) (lf 117653516058670) (lf 160535408967684) (lf 160535408967684)) (node (lf 16376283332) (lf 107759119622212) (lf 16376283332) (lf 16376283332)) (node (lf 2023647) (lf 936852082492309564) (lf 2023647) (lf 2023647)) (lf 1008913531397734458))) (node (node (node (lf 1171591) (lf 100059182432272) (lf 1171591) (lf 1171591)) (node (lf 67623924883483) (lf 9298167921729048674362) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925283) (lf 76971719983116) (lf 1925283) (lf 1925283)) (lf 3178821)) (node (node (lf 10182836931263069331460) (lf 981868287690702872) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 113812943986823) (lf 801717705861644300) (lf 113812943986823) (lf 113812943986823)) (node (lf 13577380161132323242064) (lf 8707745989688981749780) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539321)) (node (node (lf 720662262378037388) (lf 837755296893321244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 114912858267791) (lf 882810541734133802) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255332411) (lf 103359999082552) (lf 8255332411) (lf 8255332411)) (lf 1008895937198424092)) (node (node (lf 1941645) (lf 1135024762163740718) (lf 1941645) (lf 1941645)) (node (lf 66526963769431) (lf 936859779543466058) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249018081) (lf 8707773037675025088580) (lf 17249018081) (lf 17249018081)) (lf 1117002671837872200))) (node (node (node (lf 5033517067) (lf 117653516058640) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860085) (lf 1135043453861691456) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 7674755338759085572108) (lf 15906676933) (lf 15906676933)) (lf 3539279)) (node (node (lf 12282175639) (lf 83570400428056) (lf 12282175639) (lf 12282175639)) (node (lf 57729796874311) (lf 945860934504169484) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007157) (lf 9003074038853966594068) (lf 2007157) (lf 2007157)) (lf 89620398407696)) (node (node (lf 1319055) (lf 9298059818845317169180) (lf 1319055) (lf 1319055)) (node (lf 6510223433) (lf 97862910935090) (lf 6510223433) (lf 6510223433)) (node (lf 8389500989) (lf 1098987168514752568) (lf 8389500989) (lf 8389500989)) (lf 123158389325870)) (node (node (lf 1089973376620322978) (lf 1116992771199516724) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999919527894007962) (lf 114362027933776) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424537) (lf 9002947965552190685254) (lf 3424537) (lf 3424537)) (lf 1135024766928781398)))) (node (node (node (node (lf 1335429) (lf 819738698689216528) (lf 1335429) (lf 1335429)) (node (lf 65424767508519) (lf 1117005965339246644) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843423) (lf 134148204068959) (lf 1843423) (lf 1843423)) (node (lf 3260715) (lf 129749620686936) (lf 3260715) (lf 3260715))) (node (node (lf 13892706439) (lf 1008926169741606928) (lf 13892706439) (lf 13892706439)) (node (lf 11806208975238779568160) (lf 9150548944137946316878) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726091) (lf 7305712375291212873748) (lf 15906726091) (lf 15906726091)) (lf 3473761)) (node (node (lf 3959660571) (lf 9298167903037351002136) (lf 3959660571) (lf 3959660571)) (node (lf 1053962173196812426) (lf 860290892853379092) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986667575) (lf 1098971775351849002) (lf 7986667575) (lf 7986667575)) (lf 89620398637080)) (node (node (lf 6509830161) (lf 100059853537326) (lf 6509830161) (lf 6509830161)) (node (lf 12470512451469747699730) (lf 105015977771068) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 974943) (lf 7748515319844572790844) (lf 974943) (lf 974943)) (lf 837769597188259894))) (node (node (node (lf 172037) (lf 1134992876326060048) (lf 172037) (lf 172037)) (node (lf 35737953542169) (lf 900819985864589366) (lf 35737953542169) (lf 35737953542169)) (node (lf 13060808272824844976194) (lf 936825693676027916) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3522875)) (node (node (lf 14161191059) (lf 83567179055128) (lf 14161191059) (lf 14161191059)) (node (lf 13490495621) (lf 1008926170815397978) (lf 13490495621) (lf 13490495621)) (node (lf 7584211051) (lf 7305757411287486660628) (lf 7584211051) (lf 7584211051)) (lf 3482023)) (node (node (lf 1946329101) (lf 85766202359836) (lf 1946329101) (lf 1946329101)) (node (lf 7315529741) (lf 12818251814) (lf 7315529741) (lf 7315529741)) (node (lf 113643749955258445950812216) (lf 882803389405626418) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1135014318682636312)) (node (node (lf 1400875) (lf 136347495432238) (lf 1400875) (lf 1400875)) (node (lf 1761367) (lf 1098986074036666436) (lf 1761367) (lf 1761367)) (node (lf 2105473) (lf 103361073053756) (lf 2105473) (lf 2105473)) (lf 1135009371618508858))) (node (node (node (lf 13355901063) (lf 113254932578320) (lf 13355901063) (lf 13355901063)) (node (lf 103916399648923) (lf 1135017065582231616) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 7231970430594467725324) (lf 1876069) (lf 1876069)) (lf 3342661)) (node (node (lf 86321931657349) (lf 1134990677303001112) (lf 86321931657349) (lf 86321931657349)) (node (lf 118211393151111) (lf 882810539720867852) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679251) (lf 9002902902068126203924) (lf 7852679251) (lf 7852679251)) (lf 3416479)) (node (node (lf 846764701413179532) (lf 900805692213428252) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8781650092566125297862) (lf 945860936517435434) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980599003) (lf 891820483057057848) (lf 16980599003) (lf 16980599003)) (lf 1116999920441557020)) (node (node (lf 11142328850567594852366) (lf 123152819290158) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882073) (lf 122609103208522) (lf 66526426882073) (lf 66526426882073)) (node (lf 3219847) (lf 8707800059272789360708) (lf 3219847) (lf 3219847)) (lf 1008919577168183374))) (node (node (node (lf 13624254603) (lf 138546787123216) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311901) (lf 8265105225299742343240) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 7748569336651822268428) (lf 7047274535) (lf 7047274535)) (lf 3277139)) (node (node (lf 12282159239) (lf 8265042148516679974936) (lf 12282159239) (lf 12282159239)) (node (lf 57730333745221) (lf 76972190007308) (lf 57730333745221) (lf 57730333745221)) (node (lf 112434676557187077582389300) (lf 103358120001574) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 100066497314832)) (node (node (lf 1269903) (lf 9150548916650155622428) (lf 1269903) (lf 1269903)) (node (lf 6510223377) (lf 105015977410616) (lf 6510223377) (lf 6510223377)) (node (lf 141304224719085) (lf 1062960569982206008) (lf 141304224719085) (lf 141304224719085)) (lf 138549404860462)) (node (node (lf 3825639475) (lf 1008908577555300404) (lf 3825639475) (lf 3825639475)) (node (lf 794715) (lf 1098992666073096272) (lf 794715) (lf 794715)) (node (lf 3359007) (lf 9003074066341757288518) (lf 3359007) (lf 3359007)) (lf 1117012565295038554)))) (node (node (node (node (lf 1335431) (lf 981868287690473488) (lf 1335431) (lf 1335431)) (node (lf 65424633159703) (lf 1117010363385823284) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 666609713215078412) (lf 1843297) (lf 1843297)) (lf 3162419)) (node (node (lf 1225023080250851340) (lf 1117015860944044048) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11806492703664705568800) (lf 9298140911126400680014) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250155) (lf 8707664924895688933396) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 10537361555) (lf 837755296490569756) (lf 10537361555) (lf 10537361555)) (node (lf 7315529803) (lf 1004413777510744084) (lf 7315529803) (lf 7315529803)) (node (lf 16712130743) (lf 846774590507515954) (lf 16712130743) (lf 16712130743)) (lf 878304192119652376)) (node (node (lf 15100813465) (lf 927843783054671918) (lf 15100813465) (lf 15100813465)) (node (lf 14430134419) (lf 909834889686761540) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 7453376421863937851452) (lf 2105591) (lf 2105591)) (lf 1008913531129298998))) (node (node (node (lf 1220741) (lf 109955994992656) (lf 1220741) (lf 1220741)) (node (lf 11511308769138242404404) (lf 9150485880549023481910) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1876163) (lf 7231925394598193938444) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 14161436819) (lf 1116976278525034520) (lf 14161436819) (lf 14161436819)) (node (lf 47834058006599) (lf 1117015860944175200) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449731119) (lf 846758100785922068) (lf 7449731119) (lf 7449731119)) (lf 3195253)) (node (node (lf 86322065875085) (lf 981870486713958428) (lf 86322065875085) (lf 86322065875085)) (node (lf 892941) (lf 115461539381286) (lf 892941) (lf 892941)) (node (lf 140754200477940) (lf 9002920932959310135346) (lf 140754200477940) (lf 140754200477940)) (lf 837759151358033948)) (node (node (lf 15772115115) (lf 109958679560238) (lf 15772115115) (lf 15772115115)) (node (lf 135804116164807) (lf 936857580520210502) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034801) (lf 1098981670956892220) (lf 8658034801) (lf 8658034801)) (lf 119857706909760))) (node (node (node (lf 1253509) (lf 7516618768) (lf 1253509) (lf 1253509)) (node (lf 9224227824150620029082) (lf 1008923970718318656) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 860261) (lf 846753702739410956) (lf 860261) (lf 860261)) (lf 3260743)) (node (node (lf 702645114753925252) (lf 9150404799263056248856) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8486430125394151096454) (lf 891789698409218060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577896691) (lf 936830092259754004) (lf 16577896691) (lf 16577896691)) (lf 3408255)) (node (node (lf 778273) (lf 1116978477548437532) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 1099000916034355242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250203) (lf 107758045659192) (lf 16846250203) (lf 16846250203)) (lf 100066497314862)) (node (node (lf 11289668611578937106450) (lf 138546787516462) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 66526426767385) (lf 1062960575552520266) (lf 66526426767385) (lf 66526426767385)) (node (lf 3350935) (lf 1098986069003272260) (lf 3350935) (lf 3350935)) (lf 1135020366734786638))) (node (node (node (lf 13624369291) (lf 109958679560208) (lf 13624369291) (lf 13624369291)) (node (lf 12685107357) (lf 8265123239698251857992) (lf 12685107357) (lf 12685107357)) (node (lf 16577781959) (lf 9002947933666353479692) (lf 16577781959) (lf 16577781959)) (lf 3473751)) (node (node (lf 1253401) (lf 8043708241229526974488) (lf 1253401) (lf 1253401)) (node (lf 14027399367) (lf 122604942589964) (lf 14027399367) (lf 14027399367)) (node (lf 13724936103172250566708) (lf 129749620293670) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 113260637044752)) (node (node (lf 1564823) (lf 9298167905236374257692) (lf 1564823) (lf 1564823)) (node (lf 62127843385361) (lf 107758515421240) (lf 62127843385361) (lf 62127843385361)) (node (lf 9445872513900345131196) (lf 114356189265976) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 109962102112308)) (node (node (lf 7852171315) (lf 113254932676660) (lf 7852171315) (lf 7852171315)) (node (lf 745501) (lf 1062972121699680338) (lf 745501) (lf 745501)) (node (lf 3178789) (lf 111057654448202) (lf 3178789) (lf 3178789)) (lf 123156241973344))))) (node (node (node (node (node (lf 155653) (lf 1135030264486920288) (lf 155653) (lf 155653)) (node (lf 4094074901) (lf 136347495432244) (lf 4094074901) (lf 4094074901)) (node (lf 1024029) (lf 129749620613208) (lf 1024029) (lf 1024029)) (node (lf 3326245) (lf 114356189331536) (lf 3326245) (lf 3326245))) (node (node (lf 10537246859) (lf 113257214492688) (lf 10537246859) (lf 10537246859)) (node (lf 1564735) (lf 9298167929425630068808) (lf 1564735) (lf 1564735)) (node (lf 13282196222757368004680) (lf 882786895388786708) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244381)) (node (node (lf 10330573028832560988180) (lf 963853890657894424) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 99740291233317385788735498) (lf 1098955282677751820) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712114405) (lf 1098992666072973350) (lf 16712114405) (lf 16712114405)) (lf 123158389325840)) (node (node (lf 2214830097) (lf 109955995041838) (lf 2214830097) (lf 2214830097)) (node (lf 14027440328) (lf 12818645048) (lf 14027440328) (lf 14027440328)) (node (lf 1056887) (lf 6980042808) (lf 1056887) (lf 1056887)) (lf 123156241842228))) (node (node (node (lf 1335443) (lf 85764994203664) (lf 1335443) (lf 1335443)) (node (lf 135252682399894) (lf 1135026961187029044) (lf 135252682399894) (lf 135252682399894)) (node (lf 140752589668512) (lf 7453151215494289850380) (lf 140752589668512) (lf 140752589668512)) (lf 3408183)) (node (node (lf 3422724115) (lf 702645109048705048) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 981902374027870294) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 909808493555810324) (lf 68727060930661) (lf 68727060930661)) (lf 3211625)) (node (node (lf 14698111123) (lf 981870486713909276) (lf 14698111123) (lf 14698111123)) (node (lf 614413) (lf 81370236518420) (lf 614413) (lf 614413)) (node (lf 16577650871) (lf 1062947375842525234) (lf 16577650871) (lf 16577650871)) (lf 981891931351760920)) (node (node (lf 19596607540) (lf 1135009369000722478) (lf 19596607540) (lf 19596607540)) (node (lf 14161584277) (lf 945863680263340100) (lf 14161584277) (lf 14161584277)) (node (lf 2056431) (lf 909830484728037436) (lf 2056431) (lf 2056431)) (lf 102265520652346))) (node (node (node (lf 1105927) (lf 7516569616) (lf 1105927) (lf 1105927)) (node (lf 33539064422427) (lf 1116994970222854202) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892515) (lf 909804095509299212) (lf 1892515) (lf 1892515)) (lf 3506497)) (node (node (lf 10182836931263069331474) (lf 900803493190074392) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 98531217821735768159698950) (lf 860280996711710732) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129722695761) (lf 7674728321559367811092) (lf 62129722695761) (lf 62129722695761)) (lf 3424633)) (node (node (lf 103914654638221) (lf 819740898383806492) (lf 103914654638221) (lf 103914654638221)) (node (lf 114912858300615) (lf 129757338239014) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056315) (lf 882808885621522488) (lf 2056315) (lf 2056315)) (lf 963877533110681628)) (node (node (lf 15906201741) (lf 1008923970718318638) (lf 15906201741) (lf 15906201741)) (node (lf 1108007568553853078) (lf 1062958370959122502) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657838145) (lf 7674755369545411149892) (lf 8657838145) (lf 8657838145)) (lf 963880284506996808))) (node (node (node (lf 1138699) (lf 1116992771199516688) (lf 1138699) (lf 1138699)) (node (lf 35738222026781) (lf 1117015860944044096) (lf 35738222026781) (lf 35738222026781)) (node (lf 958565) (lf 882782498684698636) (lf 958565) (lf 958565)) (lf 3359055)) (node (node (lf 5838921751) (lf 963853888912883736) (lf 5838921751) (lf 5838921751)) (node (lf 48933166964805) (lf 936853735249412108) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846315699) (lf 1098959680724205588) (lf 16846315699) (lf 16846315699)) (lf 100066497421366)) (node (node (lf 86441664369572614215221262) (lf 8265042150715703230492) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192783) (lf 882803389875388466) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566573) (lf 108857557303352) (lf 8389566573) (lf 8389566573)) (lf 119857706909742)) (node (node (lf 133602945163411) (lf 981884780365135924) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003407855819) (lf 1099000918181838922) (lf 138003407855819) (lf 138003407855819)) (node (lf 3522833) (lf 909835983359918150) (lf 3522833) (lf 3522833)) (lf 1117010366271782998)))) (node (node (node (node (lf 1106053) (lf 1135043458626453624) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 109958679560244) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 129749620686943) (lf 778331) (lf 778331)) (node (lf 3162411) (lf 9003074071839315427408) (lf 3162411) (lf 3162411))) (node (node (lf 5301739535) (lf 117655261069328) (lf 5301739535) (lf 5301739535)) (node (lf 516143) (lf 8043744299713359953998) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 801722101290909716) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 10805780629) (lf 9298140881439586730008) (lf 10805780629) (lf 10805780629)) (node (lf 1053962173398212802) (lf 1004396185324437524) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147479) (lf 846770192461004842) (lf 8121147479) (lf 8121147479)) (lf 138551552344080)) (node (node (lf 4362346521) (lf 7516618798) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 909830485197799484) (lf 1728595) (lf 1728595)) (node (lf 1007727) (lf 1099008059235991608) (lf 1007727) (lf 1007727)) (lf 136352529055796))) (node (node (node (lf 1409392645) (lf 963856087935844368) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558553) (lf 136347495825460) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 8707529812508821061644) (lf 942181) (lf 942181)) (lf 3277113)) (node (node (lf 10134659219) (lf 83566373748760) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 9150593984532266614870) (lf 1613893) (lf 1613893)) (node (lf 16980484331) (lf 1062930883168108564) (lf 16980484331) (lf 16980484331)) (lf 3285391)) (node (node (lf 1286173) (lf 1134992876326207516) (lf 1286173) (lf 1286173)) (node (lf 5436383245) (lf 1062972117538930708) (lf 5436383245) (lf 5436383245)) (node (lf 66528305946681) (lf 8707709977384637136946) (lf 66528305946681) (lf 66528305946681)) (lf 1116982327987077144)) (node (node (lf 30239724199943) (lf 119852807749678) (lf 30239724199943) (lf 30239724199943)) (node (lf 14094467220) (lf 1062957277017636932) (lf 14094467220) (lf 14094467220)) (node (lf 2023615) (lf 936852083566051388) (lf 2023615) (lf 2023615)) (lf 102265521045562))) (node (node (node (lf 1237127) (lf 102258474123280) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 9298276008120105762874) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 76972793724940) (lf 1990851) (lf 1990851)) (lf 3195205)) (node (node (lf 86321931657363) (lf 1008889885857579032) (lf 86321931657363) (lf 86321931657363)) (node (lf 127008023060679) (lf 105012756152332) (lf 127008023060679) (lf 127008023060679)) (node (lf 13577380161132323209296) (lf 9002893894868871446548) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3187075)) (node (node (lf 846764701413228692) (lf 837755300114546716) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 131405532717255) (lf 882798991828877354) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255135803) (lf 103361072824376) (lf 8255135803) (lf 8255135803)) (lf 1008913529384468508)) (node (node (lf 129754989936780) (lf 119854284357678) (lf 129754989936780) (lf 129754989936780)) (node (lf 53332287348761) (lf 1004417079669555274) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304157634784) (lf 7748569367438147846212) (lf 141304157634784) (lf 141304157634784)) (lf 1135017070347386952))) (node (node (node (lf 9597722763) (lf 119852807749648) (lf 9597722763) (lf 9597722763)) (node (lf 68723570860061) (lf 8043708267617806041160) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 909804096448970764) (lf 16443547845) (lf 16443547845)) (lf 3162451)) (node (node (lf 14429659287) (lf 1116976278525181976) (lf 14429659287) (lf 14429659287)) (node (lf 57730333745223) (lf 945832893937762316) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727329415221) (lf 846774590507466790) (lf 68727329415221) (lf 68727329415221)) (lf 89620666875920)) (node (node (lf 1564833) (lf 8043708243428550230044) (lf 1564833) (lf 1564833)) (node (lf 7583965257) (lf 105015306682418) (lf 7583965257) (lf 7583965257)) (node (lf 114852675792889672658419772) (lf 936859778536783928) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 10939662382)) (node (node (lf 1089971177395601554) (lf 1135007169977434164) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1126021967331868826) (lf 114356189388880) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490073) (lf 108858631192646) (lf 3490073) (lf 3490073)) (lf 1008926174237950042)))) (node (node (node (node (lf 1597573) (lf 83567178874896) (lf 1597573) (lf 1597573)) (node (lf 30239992635415) (lf 1135020364117164084) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827035) (lf 1099008064269221996) (lf 1827035) (lf 1827035)) (node (lf 3359023) (lf 134148204068952) (lf 3359023) (lf 3359023))) (node (node (lf 113259295359110) (lf 119854284357648) (lf 113259295359110) (lf 113259295359110)) (node (lf 11806492703664705601592) (lf 8265123242996786741326) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726059) (lf 7674647256766074994708) (lf 15906726059) (lf 15906726059)) (lf 3490145)) (node (node (lf 6107144219) (lf 1116976278525575192) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478159274122) (lf 882810540257738772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130803) (lf 7674728333653995716650) (lf 16712130803) (lf 16712130803)) (lf 107212584681496)) (node (node (lf 6510092321) (lf 100063074762798) (lf 6510092321) (lf 6510092321)) (node (lf 12470512453668770955282) (lf 1062952873400983612) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 909407) (lf 882808886963765308) (lf 909407) (lf 909407)) (lf 100066497396790))) (node (node (node (lf 4630683653) (lf 3490037776) (lf 4630683653) (lf 4630683653)) (node (lf 66524816023605) (lf 1008906378532094006) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892581) (lf 6567806579146423091212) (lf 1892581) (lf 1892581)) (lf 3178813)) (node (node (lf 12013723795) (lf 963853888912736280) (lf 12013723795) (lf 12013723795)) (node (lf 15369543813) (lf 9150593986731289870426) (lf 15369543813) (lf 15369543813)) (node (lf 7584211047) (lf 7453331363877431509012) (lf 7584211047) (lf 7584211047)) (lf 3506545)) (node (node (lf 4093878293) (lf 900805692213329948) (lf 4093878293) (lf 4093878293)) (node (lf 892997) (lf 103360468844582) (lf 892997) (lf 892997)) (node (lf 113643491687329514818043960) (lf 882803390479368242) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 89620667023388)) (node (node (lf 58827831894059) (lf 138546787123246) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587207) (lf 1098986069003329604) (lf 48934106587207) (lf 48934106587207)) (node (lf 8658067577) (lf 1062952873400926268) (lf 8658067577) (lf 8658067577)) (lf 109962102112320))) (node (node (node (lf 1253511) (lf 117653515960336) (lf 1253511) (lf 1253511)) (node (lf 102816351084699) (lf 981897974504865856) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 7674692288364302270476) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 10537345173) (lf 819738699360550936) (lf 10537345173) (lf 10537345173)) (node (lf 127007486173319) (lf 882782499154460684) (lf 127007486173319) (lf 127007486173319)) (node (lf 7852679219) (lf 909808495569223700) (lf 7852679219) (lf 7852679219)) (lf 3539325)) (node (node (lf 270363) (lf 963856087936139292) (lf 270363) (lf 270363)) (node (lf 8191291231262545068174) (lf 1004418177033715754) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980598971) (lf 909834881834975288) (lf 16980598971) (lf 16980598971)) (lf 1134996726765027356)) (node (node (lf 11142328850567594819598) (lf 1117015860944044078) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769417) (lf 111063493050442) (lf 66526963769417) (lf 66526963769417)) (node (lf 3285391) (lf 9002947964452679057476) (lf 3285391) (lf 3285391)) (lf 1008919579315667022))) (node (node (node (lf 11476787339) (lf 963880277192015888) (lf 11476787339) (lf 11476787339)) (node (lf 68723570810909) (lf 963880278936961096) (lf 68723570810909) (lf 68723570810909)) (node (lf 7986798631) (lf 936825694213242892) (lf 7986798631) (lf 7986798631)) (lf 3293523)) (node (node (lf 14429642887) (lf 900803495874592792) (lf 14429642887) (lf 14429642887)) (node (lf 57730333810761) (lf 122604942458892) (lf 57730333810761) (lf 57730333810761)) (node (lf 13724936103172250681396) (lf 107756703383590) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 102265520603152)) (node (node (lf 1564827) (lf 8265123215508996046876) (lf 1564827) (lf 1564827)) (node (lf 7583965201) (lf 103360468844600) (lf 7583965201) (lf 7583965201)) (node (lf 141304224719037) (lf 1098989367538040888) (lf 141304224719037) (lf 141304224719037)) (lf 100066497314868)) (node (node (lf 4094074931) (lf 102262098051124) (lf 4094074931) (lf 4094074931)) (node (lf 8389402715) (lf 115461539430482) (lf 8389402715) (lf 8389402715)) (node (lf 3473695) (lf 936859780147445834) (lf 3473695) (lf 3473695)) (lf 1117012567442522202)))) (node (node (node (node (lf 1597575) (lf 1008889885857349648) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855638) (lf 1135024762163740724) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288977) (lf 6567707499954620760076) (lf 6510288977) (lf 6510288977)) (lf 3227955)) (node (node (lf 10035389081661512728588) (lf 136347495825424) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 565315) (lf 1008919573745631310) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 9002812830075578630164) (lf 15772246187) (lf 15772246187)) (lf 3195235)) (node (node (lf 10537361547) (lf 85766202310684) (lf 10537361547) (lf 10537361547)) (node (lf 614469) (lf 936830092729516052) (lf 614469) (lf 614469)) (node (lf 16577880279) (lf 882803388063350834) (lf 16577880279) (lf 16577880279)) (lf 89620398735384)) (node (node (lf 123156108116120) (lf 963872580610506798) (lf 123156108116120) (lf 123156108116120)) (node (lf 16309248211) (lf 909834883244310596) (lf 16309248211) (lf 16309248211)) (node (lf 2105583) (lf 7674737350748855124028) (lf 2105583) (lf 2105583)) (lf 100066497790006))) (node (node (node (lf 1613957) (lf 113254932529168) (lf 1613957) (lf 1613957)) (node (lf 11511308765289750364184) (lf 9298059833138968330294) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1876131) (lf 7674647252368028483596) (lf 1876131) (lf 1876131)) (lf 3375425)) (node (node (lf 7748434236364146507923) (lf 1134990677302951960) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821735768226848834) (lf 107764958093380) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943823) (lf 8707709960891962720276) (lf 16040943823) (lf 16040943823)) (lf 3277173)) (node (node (lf 103914386186389) (lf 1008892084880834588) (lf 103914386186389) (lf 103914386186389)) (node (lf 1695823) (lf 12818513958) (lf 1695823) (lf 1695823)) (node (lf 140754200477940) (lf 9002947954557074407474) (lf 140754200477940) (lf 140754200477940)) (lf 89620667170844)) (node (node (lf 1053944578863022218) (lf 1117002666804314158) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 118211661586583) (lf 945864779774967878) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034785) (lf 9003074060844199149628) (lf 8658034785) (lf 8658034785)) (lf 123156241842240))) (node (node (node (lf 13490135173) (lf 136347495333904) (lf 13490135173) (lf 13490135173)) (node (lf 9224227824150619963546) (lf 1117010363385823296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 8707709956493916209164) (lf 7852630117) (lf 7852630117)) (lf 3293511)) (node (node (lf 1237015) (lf 837753097870065688) (lf 1237015) (lf 1237015)) (node (lf 8486466154191170060422) (lf 1004411577950584844) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846332147) (lf 8707800032884510294036) (lf 16846332147) (lf 16846332147)) (lf 3441023)) (node (node (lf 221207) (lf 1134992876326354972) (lf 221207) (lf 221207)) (node (lf 1712209) (lf 105015306289202) (lf 1712209) (lf 1712209)) (node (lf 16846250171) (lf 107759119401016) (lf 16846250171) (lf 16846250171)) (lf 102265520603182)) (node (node (lf 11289920815357227335731) (lf 1135043453861691438) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 12691900407449987498056) (lf 1062960569982378058) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3375377) (lf 1062957271447568452) (lf 3375377) (lf 3375377)) (lf 981902379597906006))) (node (node (node (lf 13624500363) (lf 1117002666804314128) (lf 13624500363) (lf 13624500363)) (node (lf 16980091067) (lf 981894677446475848) (lf 16980091067) (lf 16980091067)) (node (lf 135255904018630) (lf 945832894541742092) (lf 135255904018630) (lf 135255904018630)) (lf 3178841)) (node (node (lf 48932092846101) (lf 927825093638864920) (lf 48932092846101) (lf 48932092846101)) (node (lf 14027399365) (lf 1062954524816015372) (lf 14027399365) (lf 14027399365)) (node (lf 139104933028083) (lf 134148203675686) (lf 139104933028083) (lf 139104933028083)) (lf 117658683621392)) (node (node (lf 1564815) (lf 1116978477548830748) (lf 1564815) (lf 1564815)) (node (lf 62128917192721) (lf 108858027065400) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153060609606975676) (lf 1062963868517138488) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 113262784528436)) (node (node (lf 64324987412501) (lf 117653516058676) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389353501) (lf 1098993770618060882) (lf 8389353501) (lf 8389353501)) (node (lf 3195173) (lf 1098989367538286666) (lf 3195173) (lf 3195173)) (lf 123158389456992))))) (node (node (node (node (node (lf 155655) (lf 136350381572208) (lf 155655) (lf 155655)) (node (lf 7852236853) (lf 138546787123252) (lf 7852236853) (lf 7852236853)) (node (lf 1567320846489042972) (lf 129757338239064) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 3162407) (lf 1062963868517204048) (lf 3162407) (lf 3162407))) (node (node (lf 10537246853) (lf 1117005965339246608) (lf 10537246853) (lf 10537246853)) (node (lf 532543) (lf 1117002666804641864) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1062930883167961108) (lf 1925227) (lf 1925227)) (lf 3277149)) (node (node (lf 10330573028833030774806) (lf 9150548914451132366872) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 129207314800843) (lf 1099000914021089292) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980549861) (lf 134148204068902) (lf 16980549861) (lf 16980549861)) (lf 10939662352)) (node (node (lf 4362346525) (lf 113254932578350) (lf 4362346525) (lf 4362346525)) (node (lf 15034097870) (lf 134153237332024) (lf 15034097870) (lf 15034097870)) (node (lf 1056879) (lf 129749620555832) (lf 1056879) (lf 1056879)) (lf 123158389325876))) (node (node (node (lf 1597587) (lf 85765396856848) (lf 1597587) (lf 1597587)) (node (lf 35737953558581) (lf 123152819290164) (lf 35737953558581) (lf 35737953558581)) (node (lf 1153045214564843680) (lf 7674512144379207122956) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3424567)) (node (node (lf 5570207763) (lf 7379400274593406222360) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 9150566962934502342742) (lf 1630403) (lf 1630403)) (node (lf 7584194661) (lf 936830091722686484) (lf 7584194661) (lf 7584194661)) (lf 3260777)) (node (node (lf 12550627467) (lf 1008892084880785436) (lf 12550627467) (lf 12550627467)) (node (lf 7315480589) (lf 105013293416468) (lf 7315480589) (lf 7315480589)) (node (lf 2039929) (lf 1098976173398360114) (lf 2039929) (lf 2039929)) (lf 1008895936929988632)) (node (node (lf 19596607492) (lf 109955995140142) (lf 19596607492) (lf 19596607492)) (node (lf 16443400341) (lf 107758515585092) (lf 16443400341) (lf 16443400341)) (node (lf 2056383) (lf 909830485801779260) (lf 2056383) (lf 2056383)) (lf 981886984287633466))) (node (node (node (lf 2617434119) (lf 136347495284752) (lf 2617434119) (lf 2617434119)) (node (lf 32439015923739) (lf 1135009369000771642) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 936825693676175372) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 10182836929063844724740) (lf 927825091356950552) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 118211393167559) (lf 765688908842614796) (lf 118211393167559) (lf 118211393167559)) (node (lf 13577380161132323242088) (lf 882786896731209748) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3449251)) (node (node (lf 103914386137229) (lf 9150404801462079504412) (lf 103914386137229) (lf 103914386137229)) (node (lf 131405666967755) (lf 134153237332006) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389615707) (lf 909830483788398648) (lf 8389615707) (lf 8389615707)) (lf 981874339434151964)) (node (node (lf 1548429) (lf 117655261069358) (lf 1548429) (lf 1548429)) (node (lf 9076798001593970114710) (lf 1062972120894373958) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050873) (lf 909834882774548548) (lf 17249050873) (lf 17249050873)) (lf 1008916278633300040))) (node (node (node (lf 2885787659) (lf 981886979388424208) (lf 2885787659) (lf 2885787659)) (node (lf 68723839311931) (lf 1135030259721961536) (lf 68723839311931) (lf 68723839311931)) (node (lf 827461) (lf 8707745985290935238668) (lf 827461) (lf 827461)) (lf 3457359)) (node (node (lf 10268893331) (lf 981868287690801176) (lf 10268893331) (lf 10268893331)) (node (lf 57729259987013) (lf 936825694683004940) (lf 57729259987013) (lf 57729259987013)) (node (lf 16309182643) (lf 1062930883168501780) (lf 16309182643) (lf 16309182643)) (lf 10939293760)) (node (node (lf 1319067) (lf 900805694897848348) (lf 1319067) (lf 1319067)) (node (lf 53331750412305) (lf 891810589130145842) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727329366077) (lf 108858631045176) (lf 68727329366077) (lf 68727329366077)) (lf 123156241842222)) (node (node (lf 133603213598867) (lf 1008906378532012084) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410684874907) (lf 945870277333106768) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 936857580050448454) (lf 3277077) (lf 3277077)) (lf 1117010368419266646)))) (node (node (node (node (lf 1138821) (lf 702645106632753168) (lf 1138821) (lf 1138821)) (node (lf 31339772796967) (lf 1135017065582231604) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 129757338239080) (lf 778327) (lf 778327)) (node (lf 3195179) (lf 1098993765584797778) (lf 3195179) (lf 3195179))) (node (node (lf 5301985295) (lf 1117010363385823248) (lf 5301985295) (lf 5301985295)) (node (lf 1564859) (lf 8265105228598277226574) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 6936777493816350752788) (lf 16040960235) (lf 16040960235)) (lf 3375457)) (node (node (lf 87971199107220) (lf 1008889886931681304) (lf 87971199107220) (lf 87971199107220)) (node (lf 981897982089117834) (lf 860285395295158292) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147447) (lf 882798990016839722) (lf 8121147447) (lf 8121147447)) (lf 89620398587928)) (node (node (lf 6509830169) (lf 136347495333934) (lf 6509830169) (lf 6509830169)) (node (lf 12470512453668972421186) (lf 936852082962071612) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1007711) (lf 7305793462074738245692) (lf 1007711) (lf 1007711)) (lf 138549404860468))) (node (node (node (lf 106501) (lf 981870486713761808) (lf 106501) (lf 106501)) (node (lf 66524816023607) (lf 138546787516468) (lf 66524816023607) (lf 66524816023607)) (node (lf 942183) (lf 9002677717688710758412) (lf 942183) (lf 942183)) (lf 3359035)) (node (node (lf 10403094675) (lf 819738698689396760) (lf 10403094675) (lf 10403094675)) (node (lf 11953940559313576148996) (lf 9298167937122211463254) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16980484325) (lf 1098959680723943444) (lf 16980484325) (lf 16980484325)) (lf 3375473)) (node (node (lf 33537051025429) (lf 819740897712701468) (lf 33537051025429) (lf 33537051025429)) (node (lf 893009) (lf 1098983322371915796) (lf 893009) (lf 893009)) (node (lf 66527500640313) (lf 9002857882564526833714) (lf 66527500640313) (lf 66527500640313)) (lf 1116999920173121560)) (node (node (lf 56628540203047) (lf 123151745286190) (lf 56628540203047) (lf 56628540203047)) (node (lf 16376283284) (lf 1062957271447494724) (lf 16376283284) (lf 16376283284)) (node (lf 1958079) (lf 8707800054874742849596) (lf 1958079) (lf 1958079)) (lf 1116994973108994106))) (node (node (node (lf 1630343) (lf 4295393296) (lf 1630343) (lf 1630343)) (node (lf 94905178124558541550600218) (lf 109958679560256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1062926485121597452) (lf 1990819) (lf 1990819)) (lf 3260741)) (node (node (lf 10268876947) (lf 83570400329752) (lf 10268876947) (lf 10268876947)) (node (lf 118210990497927) (lf 860290892316508172) (lf 118210990497927) (lf 118210990497927)) (node (lf 13577380161132188991568) (lf 891794095985967124) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3219847)) (node (node (lf 846764701413228684) (lf 9150422815860589019164) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 113813078204559) (lf 1004410480452206634) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980599027) (lf 1062952873400696888) (lf 16980599027) (lf 16980599027)) (lf 89620667564060)) (node (node (lf 25841409253391) (lf 1117012562409111598) (lf 25841409253391) (lf 25841409253391)) (node (lf 66526426882121) (lf 1004418179181199434) (lf 66526426882121) (lf 66526426882121)) (node (lf 3187075) (lf 936856480538820676) (lf 3187075) (lf 3187075)) (lf 963883583041880142))) (node (node (node (lf 10403029131) (lf 123151745286160) (lf 10403029131) (lf 10403029131)) (node (lf 35738221977629) (lf 8265069196502723313736) (lf 35738221977629) (lf 35738221977629)) (node (lf 134156258156740) (lf 909804097522712588) (lf 134156258156740) (lf 134156258156740)) (lf 3195219)) (node (node (lf 12282159251) (lf 1134990677303099416) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852101) (lf 1004418175020449804) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727597867061) (lf 882803388063301670) (lf 68727597867061) (lf 68727597867061)) (lf 10939121680)) (node (node (lf 1826977) (lf 8043744272225569259548) (lf 1826977) (lf 1826977)) (node (lf 5436416017) (lf 1062972119552196658) (lf 5436416017) (lf 5436416017)) (node (lf 139105067245805) (lf 111056580591672) (lf 139105067245805) (lf 139105067245805)) (lf 136350381572142)) (node (node (lf 1089973376418857106) (lf 102258876825652) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1126021967331803290) (lf 1062963868517261392) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3522841) (lf 1098987168514900038) (lf 3522841) (lf 3522841)) (lf 1008926176385433690)))) (node (node (node (node (lf 1138823) (lf 927825091356721168) (lf 1138823) (lf 1138823)) (node (lf 65424633258023) (lf 1008923970718318644) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 1099008059235991647) (lf 1827031) (lf 1827031)) (node (lf 3457327) (lf 1099008059235991640) (lf 3457327) (lf 3457327))) (node (node (lf 1224996691971784716) (lf 1117012562409111568) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 96718788228421268288241696) (lf 981897975981359182) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 801722103438393364) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 3959644179) (lf 9298275989428408090648) (lf 3959644179) (lf 3959644179)) (node (lf 5436432453) (lf 882786897200971796) (lf 5436432453) (lf 5436432453)) (node (lf 16712130791) (lf 9002947950159027896362) (lf 16712130791) (lf 16712130791)) (lf 819744752580083736)) (node (node (lf 10805813401) (lf 102258876825646) (lf 10805813401) (lf 10805813401)) (node (lf 14698602707) (lf 1098981670956818492) (lf 14698602707) (lf 14698602707)) (node (lf 115457138689183988937637950) (lf 882808888037507132) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 963870386754863158))) (node (node (node (lf 565253) (lf 102258474074128) (lf 565253) (lf 565253)) (node (lf 66524279119897) (lf 1116992771199598646) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 801717703244398604) (lf 1925349) (lf 1925349)) (lf 3244349)) (node (node (lf 14161207443) (lf 1008889885857529880) (lf 14161207443) (lf 14161207443)) (node (lf 1026930679425286276) (lf 9298167939321234718810) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211023) (lf 7674692292762348781588) (lf 7584211023) (lf 7584211023)) (lf 3539313)) (node (node (lf 4093878285) (lf 927827290380206108) (lf 4093878285) (lf 4093878285)) (node (lf 565261) (lf 107764957872166) (lf 565261) (lf 565261)) (node (lf 113643749955258445145505848) (lf 9002893911361545863218) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 89620667072540)) (node (node (lf 1342130966965346314) (lf 981894675969933358) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 103367511432038939215151126) (lf 909835982755938374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067569) (lf 1098981670956761148) (lf 8658067569) (lf 8658067569)) (lf 113260637044800))) (node (node (node (lf 13490135175) (lf 119852807651344) (lf 13490135175) (lf 13490135175)) (node (lf 7010609527555859234970) (lf 1117005965339246656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 7748479264659274694668) (lf 7852597349) (lf 7852597349)) (lf 3211591)) (node (node (lf 10268876933) (lf 7379517368183718068248) (lf 10268876933) (lf 10268876933)) (node (lf 8486466157489772093634) (lf 1004410478438940684) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986896947) (lf 8707773011286746021908) (lf 7986896947) (lf 7986896947)) (lf 3359103)) (node (node (lf 270359) (lf 1008892084880932892) (lf 270359) (lf 270359)) (node (lf 8781650092566125297806) (lf 105014769811498) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315739) (lf 936856480001851448) (lf 16846315739) (lf 16846315739)) (lf 1135014318951071772)) (node (node (lf 1466419) (lf 1135030259721961518) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 111057654505546) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293443) (lf 945863679793578052) (lf 3293443) (lf 3293443)) (lf 113260637323342))) (node (node (node (lf 13624270987) (lf 981894675969933328) (lf 13624270987) (lf 13624270987)) (node (lf 11658900734477227950108) (lf 9150548940839411433544) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6912794663) (lf 936825695286984716) (lf 6912794663) (lf 6912794663)) (lf 3342675)) (node (node (lf 14429905047) (lf 9150485864056349065240) (lf 14429905047) (lf 14429905047)) (node (lf 114912455614661) (lf 105012756545548) (lf 114912455614661) (lf 114912455614661)) (node (lf 13724918087124272316468) (lf 114354578456614) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 10939269136)) (node (node (lf 1826971) (lf 9298140883638609985564) (lf 1826971) (lf 1826971)) (node (lf 62128917192777) (lf 122608163455032) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664527037) (lf 945870276460675128) (lf 139104664527037) (lf 139104664527037)) (lf 102265520603188)) (node (node (lf 64325524299827) (lf 1135009369000722484) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510305309) (lf 115461539561554) (lf 6510305309) (lf 6510305309)) (node (lf 3490079) (lf 8707800062571324244042) (lf 3490079) (lf 3490079)) (lf 1135026963804553306)))) (node (node (node (node (lf 1204363) (lf 83570400100368) (lf 1204363) (lf 1204363)) (node (lf 104465887019158) (lf 1008926169741606964) (lf 104465887019158) (lf 104465887019158)) (node (lf 106390194929471083827036192) (lf 666609714423037964) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3277107)) (node (node (lf 1225023081257508878) (lf 702645107840745496) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 581699) (lf 9150593980134220103758) (lf 581699) (lf 581699)) (node (lf 9224444023324234301610) (lf 846758097833099284) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923)) (node (node (lf 12550643867) (lf 900805692213280796) (lf 12550643867) (lf 12550643867)) (node (lf 7315480645) (lf 945860935041040404) (lf 7315480645) (lf 7315480645)) (node (lf 16577880247) (lf 936846584397103154) (lf 16577880247) (lf 16577880247)) (lf 927848735823216664)) (node (node (lf 1400995) (lf 1008908577555300398) (lf 1400995) (lf 1400995)) (node (lf 14698569875) (lf 1004413780731969604) (lf 14698569875) (lf 14698569875)) (node (lf 2105567) (lf 891816086218522684) (lf 2105567) (lf 2105567)) (lf 1116992774085738550))) (node (node (node (lf 10000375941) (lf 117653515911184) (lf 10000375941) (lf 10000375941)) (node (lf 1531963) (lf 900822184887844922) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 9002812825677532119052) (lf 1925351) (lf 1925351)) (lf 3408193)) (node (node (lf 1220629) (lf 819738698689445912) (lf 1220629) (lf 1220629)) (node (lf 98530627489893313900199942) (lf 860268902083624972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 9002857866071852417044) (lf 16040911055) (lf 16040911055)) (lf 3309941)) (node (node (lf 103914386186381) (lf 85769423585308) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535523139655) (lf 6376063014) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712122612) (lf 1098976173398622258) (lf 16712122612) (lf 16712122612)) (lf 900809546141335580)) (node (node (lf 1548459) (lf 1135017065582231598) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951430) (lf 108858027212870) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8658034753) (lf 7674737355146901635140) (lf 8658034753) (lf 8658034753)) (lf 10939662400))) (node (node (node (lf 1646725) (lf 138546787024912) (lf 1646725) (lf 1646725)) (node (lf 9224227823600260169882) (lf 1117012562409111616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 9002857861673805905932) (lf 7315693637) (lf 7315693637)) (lf 3342663)) (node (node (lf 3691192343) (lf 9297996766251510611992) (lf 3691192343) (lf 3691192343)) (node (lf 8486466157489704943750) (lf 909832137485139980) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443662547) (lf 9002947938064399990804) (lf 16443662547) (lf 16443662547)) (lf 3473791)) (node (node (lf 221199) (lf 7600959364060951412764) (lf 221199) (lf 221199)) (node (lf 6510223439) (lf 860290894866645042) (lf 6510223439) (lf 6510223439)) (node (lf 16846119099) (lf 1062957271447273528) (lf 16846119099) (lf 16846119099)) (lf 10939269166)) (node (node (lf 11289920813158069854226) (lf 837769590141796404) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12691792317210438467608) (lf 1062972121162809418) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3440913) (lf 1098986069003403332) (lf 3440913) (lf 3440913)) (lf 1008923975214694486))) (node (node (node (lf 7453250302387237781643) (lf 1135017065582231568) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 139100906021021) (lf 9150566955237920948296) (lf 139100906021021) (lf 139100906021021)) (node (lf 66528037642313) (lf 76972793987084) (lf 66528037642313) (lf 66528037642313)) (lf 3211609)) (node (node (lf 10330428900450345598996) (lf 9150512885654113337368) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 114362699792580) (lf 1062926485121916940) (lf 114362699792580) (lf 114362699792580)) (node (lf 16712114419) (lf 882808885621522470) (lf 16712114419) (lf 16712114419)) (lf 119857706909712)) (node (node (lf 8191210140627507527822) (lf 9298275991627431346204) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 123709085573321) (lf 114362027737144) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153060609606910140) (lf 1098992666072973368) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 117658683621428)) (node (node (lf 4094107701) (lf 119852807749684) (lf 4094107701) (lf 4094107701)) (node (lf 1024097) (lf 12818645080) (lf 1024097) (lf 1024097)) (node (lf 3227941) (lf 9003074068540780544074) (lf 3227941) (lf 3227941)) (lf 1117015863829921888))))))
set_option maxRecDepth 524288 in
private def p23372 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388a211c4130845108620984209c9f105c72741538342054a72ec2911cb93aa60818ea78d2217ae36385ea9d4b057c09c4ea3806a0aba313c6c70c4d3a8608f81489d3f04a472042af853a0aba74ec2910a3603ac1114e25824e389274dc0ed1d1d3a662aa8258883f102c20f4e97852203ac10f4e958d221b1636386c49d27166c2d185789d23047404281489d1f105c29082cd07893a36154849d08a11096209819b0b92109212dc28f04b53a2e0cd84249d13155412d4e87811607522edc47509ae085c21981b10bb61a8212ec28f04b93a16147855504b93a0e08f814e80cf019c0db4e8187b629ca73fc3d3079a0f445414c7198e239fc18e8c669cff0c8c638cc71066a318245fc8d5117e39fc4f0823913d539fe1168231140922fe46a88d1117e08bc4614e7d8b4616642a04e7b81da0f0a73cc28f09ba138412c46518d1a194273bc0a7006608247288e49018d17a634685e89ceb0df40c9808b0bc31a4c35985e1013d39ce25c828d0116074a738c5b9052d39be71c85fa9cdb0a9c20c841705bd186e366861a89fb114427e84b09cd702ec1d0421d85160872303c2870c0d079601480ef03ca088a733c073061d3996090811d061d398e31e86158db2185271ec4cd1c7a1992730c5510a9e114272fc073062139662a9857e9b0301cc1894d118aae0e741f64cf98502160263cccf91ba60cdc63c4cf9866a0cec63146958c8a183634b86948c0f065414d45e78a9a046412645cf882610922a1c043056d14fe281857c82a7139c05d81ec82a305440b381528353116c0d443bd88ee01241614045808a36121ddc03901110ece32582ae83ef150c2cd853e808b39846c4843d087610e421a8b83008a005c00f806503ee10bc21884d309aa360469083b31ab6179c6b7807d00e63444625802f1cbe17ec2e786070c1a06dc11f8cf903e208340d880491aca0be416e83bd077608922f3c3b31cb2356a1d9c3b30089176671a864a87670cdc18e8e6283ef0ecc6c381f71cc2362422981c91a9638ac30185d90ca2179c0e58c4a8bcf0ecc6c3846b1ab60a740fb845306420cb46b78d79055e0b841738385068a35922eac43b086a0bec16d43b3894239842378e591ade33e40228073189600bc03e8d1109161284730846f002e114c21d843508e6069c2fd85cf0d3610cc14f8d6505f20b6c1a283331af101167308d8908a610f421d80450bce0ecc6ad846b007a361c0148e65195200cc73385d51cbd399e26984d51b0202ec6904e659cc2362402285e7087a10ec1d98d5b007a00a40588d2109aa114c2358d87034a175630085d50d7a1aae2b284f88bcf10f421d820903f632a4690803b016200a21d9c3b300720cdc62543b39cca180c2ec86510c0217542f38037053a0114229843d087600a405183b319520abc06382e101f6018a1d9c0a30c06176432885fb0b9e19b414e8e611b12114c05880b31a42360426a8393055e0ecc3554e65806e114c0d54e2b840e06aa355c43b086a0b8417382dd1ac907160cb810e808b07140178c4b03ee361c02281c71a9507de23580371ab501163558d11038a013c6b2847119f2011400c848b000639846c48453087a10e410381a50bf6173c303860d0c3606c40db81f7041a08fc0f88d208d5707147308d8908a600dc1038d5b08d6361c73381a4838b071472f46558d861aaa0e2c019008a013c6b286551ab611ac6c385fb0b9e1a6c3038cf908e20a7c7308d8908a610f421c81b1041a0714688848b1cca10ca32ac6030bb2194414f845305ce0aba0e2c04f1aca11c42fd85cf008a195414f8e671b0e11ac0e28d5b18960b9c160833d064238ac6b74e67809e35942388cf90bf6173c30380450362083430085d50d7a39846c484531cce39a40df8d4a9cd3081c2b384f89ccf00646c4843d0872399626a81ed1a4139862368d5b006e11a46c384531cc2069a731cd6f00e6312a730c6030bb219442368d5b1cc20c7c6b74e6188da356c01b829d1b0a114c21d8435055e0cac17082e71af235941a2804f05b5397e22981a69cbb149407b82229caf01bc72b4e5b85e2361272cc46b0646361a330c6610d9a17ea72bc017001e01b40318e55821a042c0bf4e53814e0322728c465041206aa727c52501ee0f0a726c2a309a6029c1ca4e4b819239263008e478d5a179a722c041056d390e2f686970d9139062a983ec884f104c2134e2b8552127403e83108b07157412c40ad815e02b40bf45818b0216642c1460b834238aa1abc41906ad176e2ed860a9c7f182432ec68d0cb938f636c86ae9c771b343304e358b9e19520fbc00503ee38d271cc6cd0c1938de076817e8ce7175433946a5890a174e2e986a49c6b090426a81e08c3f175430f46578ba6195a30ec6cd0c0d184630e86c30c2138ce3498e318d66178207ac0f101ea00a2077c0f301de00a2717c0e901ce00a2716c55302420fb251bc08b013d0a66143829891b702c40f648d591b628dc11b822b11a928de46d8a37045223b246dc235044e08cc46d4e2b816213840f64e2982d205c40a74e27864a0cdc6aa4e23823a04841894e2182d605cc0a74e1d9c46389c7104d2b9c3a07fc0f98d2a9c4f080c0f98d2e9c4b16842cc81b904b9388e0ff8e229c433884711c20703ea349a710cd1b03f6354270fca8106e621ea70ecd1f03ea352270dc195052d) (q (ReplayFast.packedGroup 6 0x1e343c5808b09723bac509841907e63bc4511859b0b3216742808507024238b41f7830708a20e7c23e82d5005123465168a050b721b64040885d03223bf236cca2d128227ac42e8e751dca28a44c788d102de1b6273aca31128239d451481991e2139d673a89409e3b023404e46538ca60aba780c4a91df53b962e48ec09437078c014411d8236047401446d99c360fcc36c49eb90ba3b945168f01131e28b44a08a1b10ba28144f58f1c9e3f38c42fa49eb8972022c1468e1b0f1a1e2c0408087010a072c369809d095217747188a310c2a190c2e48e590afe1b0c14d8a230b461514206869d04263b7c4f54f1d943625040cc8f111dfe28c2775c6d3013a12a42ee8eeb14613c6e08f8e849de3386c1ff83f31de228c277cc19701aa043a773c59b04493a9e20f8ea70211286e77c8a31145228b442e89410f1a1e2c4c78387071610644688087010a0fcc5118e2d00b23b9a468c4b90b82064c70d815107e6288c06a8e2d11a20e9c1cb8581143612841e68e509e33166c2d1857e9e2f06f40e64ef987fe28a273aca2d0b8221740c9898f1df239d420f4f158b72099c7674f13860619941a04f119c360fe436c4f0f8a3a16c2786c4bb06813c2e2ac825b09c7138c2d84f09890a3c1e2e985fc9e0b1914306841e8937126c0de4f038aba097277cce1b1c523be41fa8167032e288c46883cd14360e5c1f685a307853be670d83f50db31b640a749419df221744a08083030a386c516840507f628c451185c90aa615fc250898f1df63c062e18a049dff17242e74efd8952263c77dc08b09721b4a761c2731d853be64a0840114513bde045809c9deb1554779c5c90afd3bc62bf855314453bbe0d98e729c6f105c71b4eed8d7a18fa775c66506820c041818a231dd3154c75f40d381a603340144ee7873e00a270dca2d1c360dd442e4e1b90ba386c1408a05032209845168eb7146212a432186b10b6e132c25c898e9dcb06445024e519ca2132a771c41f1d4e041a70dca2d1c36217276dc35d0841386e4a08edb1dc628a42e48261140a386c2104ee388022502766c5c31d99194e30286529dc338cc20f4edf81de089270dceb90c8a178c0c38e1a9dbb1b4404e4edb94622504502885d131e28b41ba826109723b662dc84a91d993b5e2af83f09dab03ac1114eaf896e3aba769c08b1d9d3b4601f80889d9f0a6475a809c9d9b3ae4765ce6909953b2607582249d8f0b242284ec581c2041a761c5b905313b060cc84269d7f04841f74ebd896e0d0275dc19701aa052a267c16101fd1326267858709913ae60c38eb78b860a6275ac5e30c893ace20b83971c593ac62e282989d5f02341a04e878d621332738c55307dd39a632386b69ca31b8c20f4e2b8bda191270dc35d01060282371c60d0d691b86368809e8dbf1b4426646dd8052033c08746d98242288a2fbc04b009a05fa005c00b0bed1a860b286a08da7027426586d18bca1ada367c2c707891b3605d84e703dd0ece23183b283cb0a440f244fd88d213f2355c45d0d551b1e2328e688d870a3474346b3850e39c234bc0331ca11a362328e2a8a7f171c29f429b850e0a6a0e9c28d03a50c1615083048cd3064451b42bd853e0af2161c29f0585075614681d48c930a1c70d4297850e0a5a14ac28705290a4e143829287270a8c1c942bf853e0afa160c29f05810b1614f82c4871f0a8c1c7439185460e421a0c411068117ce32485f28c8f192432346338c9218ca315c6490c5517be32485ee8bcb19242f241658d2e05922f8c6970be118ee34b86688bc71a5c2f145ed8d2e17b2302c63b0c09002e346800a8d131a3434446758d1a19d2358c6b30d61199e35986668c2f1acc30b46238d8e188a33cc6c70cf11af636986d08c631b4c31846218da6188234ec6d90d39175e36c85d68ccb1b64332462f8db218ba356c6ad0d791a1e35686868d031ab434046398d5a18e2316c6ad0c591a1636186848cc71b0c33146378d8618da33fc6cf0cfd1a6e366869a8cdb1b3433645978dbe165a36dc6e30b2d1b5e36d85968d431b842cb469f8dba165a34ec6d70b2d10ce34e84328d371a6c21945f98d4210ca2fbc69f086505962fb81648beb17d40b245f38bf205922ebc5f302c9002e2eb800a8ba317440054ead88ba38aa126c2890499093e144824e876f103c1db43b9881e0ee21a1c41106850e5615183949d3f105474f4e99851e3a62720c4151c813a2e2098e8a9cf7105c73d4e8d833e3a32744c28f1d11181e2e286069ccb0aa47324e678552399a735c4e71cd536061548d809d5706642e745d5809e17522f3c2890bcd397e1548e5e877b0a7c1de4543854a150a722c2a51c89344620a8d108b070a3c2c1435b88320d6a15bc2a5056d0fa620a83e8862b0aa418a430f85520c3a186c2a90619236e0d088da86ab10641aa435388320d4a1acc41906b108861488220844b0a44112425f851e097a12cc28f04b1095e147825683d306840f441ed834207b21d0c2ab07410b7615382dc878f105c1e343c5882e0f121e1c4170785087e148821e84470a4411141f1834207c20f5c1a103d507be0d081ee837b067c0de42df854e0b7a16dc2a705b50b5e15382d685b30a9c16c431185520c42189c2a906250efe20b83be8783105c1e043f1882a0fc21f6c41507d90fae20a83ea87df10541f74e238552) (ReplayFast.packedGroup 6 0xf8604581911e2906f60eb81bd08ce11945d943b38c0617a409a80c8837b06f41d983e1167a2c9c5fb8b9b006e2c2a5cdcf8518212cae01c8f7c963f103c1c94b0b84122c7c0d543e18766075c5698b1516160f8258fc4d3014e17ec30186010cda17a435683951ca60ff427c4b0b84122eca1f0c3e1038e2e221f0c033167a2e8c0d586030bd204d472943b3851e0a44788429d89521b4a0dec28f05223c445cd83e1157e0a3c14881bd16662cba0decb3d163e00dc14e8b0908e60a3c14884d303d207ac00f8447037a2c2c5f083b30d36122c0e58b2a97c30bcc59143e1973600dc59e8be1035217ec30185e90ca20f8415782f317ea19b45acc0a709a6394c1fd839487c300dc0d486030ca217a459e828f05220f845758b03014e138415780c703e20b8407d8b538022006403143e1806e06a430185e907c2070459e828f05222d4c5ac80a709c2032460a81f087c300dc0d486030bd20f847ce80a3019230560968bfc87c3180c2f48b0908e60a3c14880a7019204b41f081f117fb004400f808887c3134427083e097c32e6c01b8b0908e62cf41478291041207a40f580a3003e134422384e1037a2c0c5ac8bfd034e0f8614e85fb0cda1a6c1ca848b091a0f8460a8f8117c12e6e0eb828f05222e6c7888bb304122c525cdcb3d17460a8c5698b0908e60a3c14881e91e2207ac051801f162a13442238033037a06a45a585fb0cda1a6c1ca848b091a0f845d68f8117353e9630281a49f4711c426282eb09053e3e2978484958b2b147c78ade9f4311c42414f9f84822d2a7cec28f05222cf40f884e117f93e6e71a864b055d2ea622d8467175119ee21f84b08ccf199c33d4e4381c23d1472181029f33124c72f4f978a4e22fc5bc4f95888e14225d9c28f05222ecc5998b629f2700dc32981a69f2318140d34f8f851e3e3624e807d0379284e50984849f173c1c2414f8989161a6a7c3c43f06213e16147829116652e1e22b81fd170d3c26339865a955b116c78481a89217242c1f98910954f0ed455683f3154d3e0e1e983d91115223e4478821079a226a5ffc411011e05922e8c6570ba1204e409822f10292cde05281f9166d2e1e26a8f6e97072e0c5c38c090a562ffa5c3c52f0a5a30425c1cb83170a14a45c34f81892636027bec063002e02227b9c47105793dc602782dc9edf14a427b4e479c8e18047b14b3d851e0a4459dc0bb09ce07c232ac4930961184601e82b68957195425541e1800600140db861103c12cce27081ea93ef09944fb4b318916019a584cf7116622c240f98b32926324cc498826712852cde0638e4903512c267be8b09166e2cec59e82d4968f00cc7b94b3d966605ec0b68b3d021e14b41d48b46967705ec2d0816d0b5a043c1d4853c96133df407d8467006e06ac30185e916762c247b780c696773dc45988467006e06ac2fd866d0c06194459d4907806e241a59dcb330b4216b459e8b3b168e14f429682d496772cf47bd82d5074e0abc59d83cf1eff136405583929efb0a4459988bf1ef716842d685409ef3278c462822d13f13dde2d085ad0a793dc6147829103d607a478884e101462c245a38209006611940d586030c0217a435680c71ee203ec29388bf16653dd635686009ee7031c723860103553dc6147829103d6134427084f7168d3dbe1478291014602940f48b309edb13dc360860503553dae25c84ca9d030f4c7404f6984e21aca51fc2890a921a724f8ca3f13f2099c4f84a3f84d609c451f4f678b863b3e0c88ece89c713942714f65994e08246bf4f638066068a7b0c46d1c893d7e25c837b0999125624a84b09ebb05c41f84f0d811e3c327adc339198d3c960c9808d1e4a107a7acc12b0abe0fb27abc5c71eab140c29e4ea7831e0de47534f538b963aaa7a8ceb505353d3e089854904993d3613e8e849e97064c1b38f1c9d03038428683b69cff18c436b45f98c0a17e2483c467055d240e4818d8b0a5a3862481c5290a5e3632479c907122223cc1e78902920f39fc7408aac91e323c41eb89069e9303dc1e348f19e8e29dc1ec88f09e8f0f2c1e688f6920f0f541e489069e8b14342994f43823605224bbc3ff08020fcc4bb4f41872e0efa771c5bd031e0f647714f3f831a09c42dc8233052d3cf6147811f02fd3cee08f825c991707e46454a9f953e2aec44e836715412a7e79d837d06d22a7a79dc89b06ca221a70dc0e51c353ce61be8a829e6f3c4470e4f1b84fe3c6a758c1951d613cd679a889b06e22272744c11f1d113cd61b9837515753cce11388649e6306647414f2f832239cc2e186150c7a0a6a796c1850b6e020c78040d7819e035c0144f1f9e3e0272795c39707853ca623485089e4f00ec0314f258682199c3494f23843e147c0f74f2183b2179a77ec0e51df93c4605881e89e1703dc1e24efd881e0a2428981d9043a18ac36d4ef1872e168c1f64eeb85560aa41f54e75879a2a9a70dc51304391b7602a805b1c5e1b72518c01901b528b62cc859d14530fbc511c17306ad286e0b983ee9427174c2194a058ba619324f5c199084515762ae81bb04b9263e1478f0a928300ec2fb802891a317ac320829a90bb172421042d590ba0b541ba8a2c8f1b0b2c1aa478b8242053a36cc1b914350b56516898f11a228c436c81cb1c3621744a08a050322021c040808513d63b9451485810b8a))) (q (ReplayFast.packedGroup 6 0x14e42c285349fff0e641df4ffd831220a26f3ce051b9e0b9c6f34fdd84723f727fdc0a7162539fe2068e7e9ff316f420f4e7f851639fa081c0c10205026671880989fef059c1f64ccf998e333c1738ce0877314341dc4ff58b82107a7f9c4711559158e2b1869c9fe311dc16245ff81ee0892255c4ab0bfd3fbe0b483c49fcf02e47f34157830e09cc35941098066069a082c10902ae04127f6cabb122a0f345584a6990c208ac42748eb91d608dc5344feb807a018a7f4c5bd17b12216095825e86bf22141af88989fcf094c0f741fd831e0f6428780df0b7a07f2299c397075507f620f86910bd6189c3628fc5020607f42994fe58b6a13bc2994fe38a1e037c3504fe18b7a063c1ec841e8cbb151c34e46098c1219741de4fdf864e0d02762c3d31d893f660ca8fd89fab003c7ea4fdd831a3f72754cea9083d3f761ec8fd89fb702b406d4fd98b8a3c143244fd78a56385a5ecc3d517b2107a74ace95083d3f5600b80629fa7013c16d4fd1817207b27e7c11b0179390e1e98e4283cb11340f24fb983223ee21c0c1bd07013f360178aea968b11745a24b3780662cda753c3d71d4d3c961b38f249e5b0dd47964ed383223b4a7d4c0b91f513f2e01781a6973f00cc5cf4be588b22f927a4c4731e912ffe1468bfe9def064477b4fc981e608927a7c26d1e9d3b0e0c38ec28f1706643c546498b8a1922716c4151c593f1e7e38fc90f6609943aa4fc984ce09cc39d4fc78f4a1f0c136873c9e1714947854be183e62f827e2c50f04393f0e1cb8fc182420fb27dfc17102d2052a028c05102fd3ef61b5836f06da22627dcc2931cc61b0a5c2c0a51625076e5848b8516ae2db4120820f03b50e061c08ad29f5305dc0ba84e389c607ba391c18d02051c86390872308a13e760c38191031a203a60cc3cb18313e463f283cd0ffd3e264ea808b1135082e0ec820a9e8f12f42284f078b4a0d5a1a1c08d06d212dc1a14e2b8b3a16942bc4c198b7a3d12608c6990c8e181a5f2c2e71d4525c62098417082a25bc1f9897097a7137c1d04bcf814e2d1a5dcc4e10a112c4e0198b12973f08040d54b6f80020aba5afc65d0c052c6e58d86a896b700cc5af40c78066031a464c8c91f3a2332464c3cb07b223225aac46b1c892d3e22a8f888947040c71582968903128c2404b458aca13c2586c2251e21167e26984f6893b167c57d8b9f093a0cec5968b45161a3ec45fd4b4588e62d12586c4150832116c5868b4f090e0c325a8c01f01b52d3e1518e390d36019c26c84d3047e2dbc7db8c18961b00bc22d8f06893b167c24e8b0d093a2bec22d841508323ec4187830d16aa005c243843f054639b45a884710b5617ec34d84d3066e2d6c1d48b4e973f3e3c2cf4b1b88b63e42553cf8b034d2a0e05880da867f0cfc6074a05940a0aba53bc20305a916ae0178c108b3f2c6c7dc8b9f064a2bec5f2859f14ee14a45e9459f8b3e16ac29d4a7795f62f4c1d28bcf1f7a2a9c53b82ed1f522ee253bc413082e105453f8a8314ee3d1c1fb80d512d12a9e2098417082a0bdc5538bb89f7b0cc45e64fbb8c760d02352c6a50d753ee67dc8b1b864a2c6a7dcc3a9173f0c9419b8b9e9f6f13847dac0b103dd3eb601c8062981f012423b82c097b33a5429b4afb95f6303c1918bd89f53105c20c8fb495f73ea47d68afa9f6b013c17c82d89f670bf43084fa9981e3ea27d8c417082a1064187830d003e111c1d04c0f882a10646078e6715f5127620a8419062b01f424e83149f5f13840f74c0f86763e3c607490d87e624327d6c1cb181d3eae776856c9f530c945ec4fa7882610641c3464d87be19fc3264f219d0e0a6a371c6e3099939fe2a68e7f1e413e8e2e182949d0f3a1c3214f9d87a6285a735c2ab1cd53e3e20a84191f0b124c1864f83809e0b627bec5c91d553dbe2af812b04b93d2617984591f1d223e7c1888e9e2b115c7b746758bd219d406383d307253c1e2fd81a69cdf11840d34e538a520f72725c55307d1304622d81a696bf08140988b139c9606aa588c49306212c3e27884a909012c2e24e831295d711547d18ae59e0e069a56cc48b034e39bc0334abf8a4a3d2231bc437086a0d1416d861f802e0c420f0c1ab04ee18dc2ff41b98372049c12b41db83c210b40d285fb1c72186c0ed41e183ba078430f860103450e062d0816d15922bc42e78381074e2baa1c0c467006e0e042338037034d0e0605584d90bf6180c3368651072a0e4c15783e3076a0ca41708adf15b22b941a2838083b707740ed8431001206da1d9c1bd182200dc2338e5316162b2455f8acf03f20eca585cb0f161607d40fc8b1296172c3c233803716162c4c0d580a50c0617a432880c9018e2d7c1574b0b961e119c01b81ab0c0617a432882af16162c4405280c9018e2d7e07d8f1496232c241078b10961f119c01b8b0f16be08140d586030bd204d47be8b5c961705b40ba814d16150ece05283b30355394e60881bd08ce00dc0e38e529efb032c07e8b689ec7119c01b81aa9e2b04b41708b2a9ca72b2455f8acd014a07e40d586030bd2031c07e8af0982b2e6c2994c11837a30440e38ad298232d8c58a81f91ec62e245b18b15014a07e401983b297ef0c7c57e4395815613641ca4be1841e08f25cdc6470d952cf62df85330d96191c14d4b278b7e0a6a585c28f0522277c4f08265125d) (q (ReplayFast.packedGroup 6 0x17242be50a7805e1a32035c411081a01ac246830496870bc422982e105ea18445d34453a14a11ac229832f181a0bd460246a780820222229d08f214a429c197846b08a630142948e530d021a9c24284731685429e852846b065e3032729c40f0816394a852c329065e428e5d7833103962b52850c1cb15e5427e0e58c0ca11b00e4846509d86520cbc5d7509b89a61034207838e8cef19dc84cc6050d2d425e0398028a12b1a0432d4f738822103c7b94b97838e2e5a849c40d081e029c1c840b3816600a2848c1690781423e1988b0503960cbc60b508d80e60222845c1cb182d42262e58e8a96170a4428d85b080fb01f458550878336108a842c52107893db62328f6ca10711ac15b44db89ba136c2d85043832216fc821829aa103155412f507f8b2214da83ec5170a2a11427afc37b0b8619a43688f5ea0f70a6c0b086410bd6041a83cc4b90d853fc62568ff0a0ef14647ab44cb896e0da42654f5183223d4283ac50d07a614da839c5190a7541c616386cf02f20d627a8cf51013d0ee607083d30771041e0c58106a0db1704836506f8b221332836c19306fa107a835c2390c0d419e5c182d4a0a734840fd8d889f53172c7aac37f08413b5623d85b090cf27c44334bd38322415a524c3b117a60eb244bc4b910c521b60c8829890cf294c1318a4890c716ec82948419ea2027200dc445003520be06a814c8dc70da47b341d78aa6075c436462b8a061602144c5bb06ee1b8a0ebc55310ae154c0eb882f05023d5444b88950b861554433854f0b4a16642a28263046a0a5431e82891f523ed40a68199032e224c40d83711fb90a26420889509720a2476a886303b22d843154ed59082225425c906683af154c7aa8897112a170c2aa88670a8a168c1328eb9022618f4317824d03ae215c11a81d910c63b5440d84a31cba2222834c0810399419e5ba8e5d0d3a14344444f558b32168c7aa4f058b7e065430383d51e093b2e0cd85cb084d032e2e18ecb052903160658005018941960b8817900fd41066ab82f31af540a62de9028a04b062c8204fff8b7640927adc51d1ffd3a262ab8f5a873314741cc45ff8a4a17fa13fc27f1d1119d605386749e030dd4780432d865a419419583331885419662383391aad0cb66be8d5f065a313a831c3370652311a7c8c7271f221cb2393d0630e4e0f4c3ef506387b20f2c3904de99bd236fc1768dd09bd30bcc1728de8a0c30b9417982ef1bd1417e1638f0aa0bb06947ba84faa0b716942d483c720b305c41f64c6b863a31aa827d04f14c939a67349050a0af3adc734ce6920953a7e74f8b108ca73d8c23380370ca5415622d8e189bbb116c23084671bb913e626984f886d70dac1b687fa9feb11840d54e878b863a1c75c49479fea251a815c18d047241427fac23920551b8e7fa847f0dc5414e23f84cca0a3170c14d504f94b60f4c474504d878a23c2825c5c3099541262e08e509fa30654526c5c5083e1a5475844c78b86131c4bfce691d6d251e4a3822d1155253e4bf826704e6253a4bfc97f04ca293274ac25d1fa20962319c5bd07963a5460c462b8512143c11581d90db618ac3198fc502ba09326e5c1211d7531c6638832506760cdc6e54fbb9f761912439cb9b1fc904161ed81048daf21cc13a884e8c63076436b86311e9d411e02481b089470f4c251504582d2173a4aec26904d62572814c5bf20512a761b18a9ca0872e6c7a25041831a060c414503f9af614a46bf503d9af240ee704852b1c09123e24784b0a05f327c0fc8d1a9dc7065420f409987b216f420f8ee30d26058404c4ff1895e11427f7d02f11c13cce7998fef10e208dc40a4fef846608d44104f3385aa213c11c881094d33ccc53488709e673ccc11a822f10953cce79982d490cb3fbc213486180923fc2409c865102608e4118886090cb21c4410822d10c92f660c985bd06f22f62419c83304e209cc4134833906609bc42f50018b5240047a35039879a272281bc3d907a62712447c0fb111d40d605983aaa0671b347db83aca063004c0108088a05f08dc4fc502d82d20892815c8a5045e228a814c5b514cd39be0178e6ea04f35946c282e71ab53fb61348a449997362c62683391ab9243e2df8296920b3fb46658905121d332e1ec83d3155524161e5890494870c84665495989c207b24a6c94d1406290c1348958a04b16f42df8a62a047293c543823911e9254673583ae91e724ec49e83f5128523ae4758a0291e323c447941e59f9207922c2cce30b091f2e131826f04e22542251c0e109451f2611c823511891f163e587c920460f2c3e247cb8f962002811c3d50f9128ee11a8a3a8f971f9c1e487ca8f931f841e787c8a04309bc131894ea03f24641398990929b253449f826513e9253613782631299407613782711259406e037806d02fd386e0ec8e1a9563406c55883c9150d406e1ea83cb14e94066740838d1eb1405e15582a5075522160cf81a10f7622143d2501581ba088a809c04d01f1006e00d82daa023061c1378296a01f08cc16a500d82720cc41928f0ca017142470e4c1584723cfc2778c14a01305c47205007871a3a02802c03f01b5400e0d08220a0030b1c7ff4f47897e3d1a7adc39d1f81128e0c680c104de128a671c2ab054e0efa614c59d0b5215022c2c0f507890e661cc8e7a8a73338c7ad8c288a6b) (ReplayFast.packedGroup 6 0x134473b820901f63e5c7b644099f3e2e221f3c2ad065231e21e3c18d032220721b5c46b0ca90d3e0cd810e862f41b434a9050824b04840cc814c81e3141427f84508177049405d835d214a03c40adc42302ce0e8c18b40f1882203c4206835d024a295405d84eb0b1e056c2c4908713d6108447d896d0b96172454c8a97069e2a6a18bc3ed0b321082185c39720b23caa092c31701e21044206840b152a1f543e9840f151e0c2c1b582cd0aae0b3c1cb812505660fb4094c1290a650496207840b082203c4547836b081a2a541cb830b059e1f543e983c702520494014803b07590f1e207840b082203c4547836b081a2a541cb83170faa1f4c18582cd0aae0fb21cec039212d0c2e18b8411081603c4185851d14dd0c2e20580f108220c5c3ea87d3081e2a3c2068a95073a0acc185439d86ba0bfa1a8c3e70ad90c5e05d846d105903c6078835106ba0b2c18b836b88163ef41ce4351862e1b521a7c23904e60d3c7d5890e862f0c5c07885c90b3202ec1ae8a2d08460c1c0b3859507da0e8c84e4317862e22221a7c0bb09d6164c0ad8589098a0f1a18bc0f1081a0d74165887681e31f7c76d840d08160c5c1a787df01760d7407884df154903c61ae840d1db6102c18b87ef0fda1f7c1a88f4706b205e407880bb154a42141d1830921390d4605d840d08160d742368a9305fe29ea078cedb0816103418b87ed0fde1f7c05d835d01e20d4476b835309be3d1a1a8c40b062e3b6c20687df069f0b1c35d43178fbe0d7418b839714450c5e3ef8edb062e05cc1a88ef1069d0c5e18387df1db602ec205835d062e10242d284dd06b20b1c1b582a901761144184846d213910261ae87df08120b1c1ac839720b5102620480bb0fbe19fc1ae8317060e0aa4448845108da1f8a448c013087a0adc3f1467f89be0fb40b881750cfe136a3f1c7df017610241cb83ed02e205d433f84db0fc620b6234909c8fc71f7c1ae8359058e0c5c18382a91db6102c1b584508fbf3b6c36ac40f08162d9a2cac4690961131e2ab8451060e0fba229c4dd09be3f021f8c12b0abe096a1f3c6d50c8e0a621f2c5190d9d0f1e14d8b9b0a610e7643c837515010d3e0be817908120d742d8839d054e0b441a782c708160dac0788556873b0f1c1f28352862f12fc168835886130aa423490ac81e302ec234846d073a2f7418b8bae81770d7405d842101e202ec263835d0b360c221cec31b06562e72184c5951e550b2e2ce859b20e103c6208840f01e22a441ba888081e303c405d84c708a60d7442e9017084227ac2118a2d02ce05ac1838d1106b2103c165836f06ea29d43f18ec68597103c4488405105903c605d835d0b3a108205dc0f101760eaa078c0bb07e2131c2298409081e102c1ae82ab01e20e5c3ef839f073a3d1c1a9835906120f9c0b5817d12820ec2078c2ab07e203c42638453081e102c1ae82c705921f7c2ab839d1e8e11441838a2881770fc407884c708a6103c205835d054a02ec50d82c705961f7c1cf839d056600a47a3830901220d5a50dc2a5081e102c1cb87df073e0e741598f4714360d6418490b0817703c405d908f05c2103c17c8bc317f2426c3378657077a2d021f8c0f1098e114c208840f08162a3c3e987d507e22acc1cb82b306160b342ab83e895670fc4208840b0faa1f4c2078a8f01e2131c229839705660c2c16782cd0aae0fb403d8533824a00a21f8c4c7081610442078533151d0c2e1cb8f5b1e820f042d1852102e203d4228830b07e114763088a9281e3102c20880f114de114c30890a081e3131c07883970a392a4e5498ba705c62efa549c2e905de2e6228ec40f081629cc207840b152503c6207840b1686131c1ae8aa501e216a42d2834d1eba0f0a078c4c706ba14740bc8357061203c455282d3054e02ec229908f17f2426c339864f0c2202ec847840b21422eac3e38463055e00ac014451d86ba2a9416882a7098e114c20583c30b4614745598357060e114400982b721421f1a559c173069e0fc2552c3c1077e05e42d483589127172c76d4889881e10345528375111116560b48422898f1034207835d11262acc263885d1551131e1ae8893081e10345598a590176423c2ca815b154a27ac4b782730aca131a559cab306ba224c85582c708221034859885d153542ce2088ab306ba224c85582c7081a27ac202896ca157104420689eb2146109c77f859b0b3a0f140bc835912da101454d50a382d20f142cd8420a14302ec8504877a14621dc53e50a386de0db444a50a198020bbc5d54ab3881a2acc1b6887786ea21da559c40d14fa0dbc44a489388161034449837515653b5e1a983550b5205e41e34e538ff60dd43814a1b86a60d542d28a1a94470fa41f585a514452ef60958ed68aaf155c2ad8450970f11942b4820709f12d9e445837515552d0e5398a9386de222a35dcab314f60dec449467f8b520d341e3436b86d61f1a05dc32f1686428c85583312142423c229861105f200f4152835d0a52394c33e867f1c6a2ef435d8f73074a2b6c58c8b8716ce068405d84e721662a4c1cb8f8106322eda859cf4706a60d6403990b1812600a2549c411081e102c5498a8f215f172c2104bbd9c6a19b47b9909b177942b62498450a15730148518b4308a6423c207840b0a520f7433e8e351ee62f1417c8610a1470ca485150a98aa6)))) (q (q (ReplayFast.packedGroup 6 0x338c2cd85cf152616a4154817906b61c4420885a307d203742858abf07b216f438c87250e2a1c6c145854d03b23f1431384bb0d3d10ee15382ab05e20f040b48ce30b36173c06e85a315262a5455f8027054a005439488010f3608c41d583ad09d602fc305843b100a036c3c3827f0f5607647e286250c42082c130857f039638a221dc2ab054a0bc454a83ab089a10ec2b0850885e30bc4380844921121ff438082f10892422454788050f0e1aec221874d0a6a103c226802705520aac2f685b70e3e2ef41f487ab03de151474e879b0a2618c238fc2f10892422454784430ead1126178844900c21f12380c5350886113421d82a505560f2c38087530756142454d83f70fe91c0629a83c908860bc438080610e811c0680b85030a6a0f2417884030e0114d622182f1054a0aac3a283ab08921f8429a850308061faa29ac4430e8a0bc422487e105560a941d5844d0876142454d83f70fb9112615582a50756113421d8b4a8887110c1784159896e0562221c2a5055603541d642f185e2110c3f08abd1efa2d0a221cabd08861d247be8ad28887291c15282ab07563d4c281853485e30a94155841b0756110c1e6871f157a140c523873307ea0bc2221c2ab054a0eac226843b0892110c39083d90fce2af42818a470fd60fd43ee47498e520f4c400471f87960f3439747118faa1f3c38f470d86b60e1a0a4c19702921c160b8810e8e0301843e646c985ea370a35dc28d0ed517e62e184cc8bdb12e43b544bb89761c42244c3750d750f8e5ff877085e31c941e687ee85c7146c11042bb8c3a11da128c11f04ad037e6cf82e71b6502666f382e305e237b2011c461091217e40d5401d80460b84226801d054a005415382a90556018c04c8dc11b8e375c1f183ab075a035408583c11ab6037c0ff81f31b2a34cc7f38fb71dd609443a48f4d080a1fe206fc2a705520aac3c187811dd60fa415d81730b4a0d6c3be409980460a9c154831d1bc60b9c6fd4023804627dc3c88a4701020a9415580df07fe0fcc3fc870106e6064c1d583ad0a0603544068725046e026206fca4701be1c143808f7d07f21c3206fc791148e037c5a18535900a0fe43f740df948e0a9415482ab1efa1fbc1d583ad09d6140c05f80d510021ca406f818b020208dc2f686c90a6a116c7c98dc707c6375a3c8ca470f060fe41f987911efa1e1a4fbc2a505522c52195c32b1ab51f2e4fb87ca8047008c15280150552022458acb151b8e0c946324b4b884a42242844b43a02e113421d8b239ea6142258ac31d066e31b2406c3ff07e6203454d87f4961f168c2cc853c88ef11dc8234af181162ace0c9809c952f020404e47d986ba421a3abca9715661d5a3e7c3d9079a1f6454a87ce81bf0a9c15580df01c21e6c55f87e095a7113421d82a5055614241d54ab39566201255ec027054a005415580db07592ace1fb87f895370aa41558e4a953312dc8244a97952e0ff420187ee952f1d341fa8748952b1464671428987aa0a22549c2a7055603b41e04a8f8a06405a52ac17102d20532523c1211dd528b67d786cd01723902514c1971e7927de13985928f97164c3e589f6944735fc0ff8db08dc7081c37148c5918a0f6c1ea88cc918b282c1ec88c494370d1458849e987aa08d47ec49df84f63a824b6c225129711ec2928f7092630ce41908bda91f711ec28c8f7091bb119c7c948d1840607fc6db4891886e3e52444c5cb1d8121de513837310b5212e7eb8e12905b23bc13588dc8fdb09d452347e38a36088a195cd790656361a3efc08312651f4e0768519078513c60c98ff8876f0d0433383b689030dd47b54433876a11c414f852909a61f4c00382c30cb638d432b86ad0d4610cc24084f08c6f18dc1a282b7001a003c7c382da8fa7134c238845d076a14a41c9866f0cda174c35c8b0e8dc71b8c0fc82051a5d1b8e65f81f519391b6e28d8ec88dab3ad404d46bb830a020c77d469584ca3ae233fc22d1cd117ce03088108b1f163c5c885f30392300a2f9c58f17220cec0e38af08b1f05b40ba82610b1e2c8c0a681350cfe17cc13085a7051e16840b689191266173c2bf893d094206542e2894d06e212e4728467f8b1e081459145f38b1e2c8c130828f02da05d40a681350b2724c43e5895d1295163e2c780a90752163c054859318120a3c1488f1116d207d45c384651f4a1b022c9c3a517e9163e19a8c03066e072c578458b83b2346a20bc4171e1d0a762db829c83e310e4258415986d2415a059c25303e1028601d80b28137026c0ac80a08a6f16ec32086430d8a1ac483785368a97023437145338b16093228ec1211cb2072c0a744dd8a36150226bc3d7083d11d60c688d088130cc41978c6685bb116c0d2428589260c4a121c19f0399077e233845b1ab9074e225843d096106c621a82dc81532c24147829109ba02a40d88b8903ea277c1078b78836302a40df81c703922d2c5698bad166238e42fd8e6e815313740d88ad3005e02a40fa8b8903920cec5d641b18382071c20440a985220a145848abd09ba2de410781a3130227842fd861d0c36212c4f48191011612e42e181d303be001c08b80a9036205942f984750c8a1b6c121886c83a7022c0c8842f0a96135c0d885970d3a1b6c023863d0c2e17cc436824503a51376147829116c62ecc59d81bd1e2207ac5d1802f162a) (q (ReplayFast.packedGroup 6 0x346c3cc8233072e1f4c38b4761834238742dc8139051a00940cf8013044e346c6798d0d205e074410b83a70d3a1f4c3b080da842718540d0819f0222095c09c828d0de21dd43c487771ce612e42a482470d3a1b0c1098d1a8ec706843b1858716c22cd45ba820f03e61dd23b1c40d081606843c787a310061fdc70e82270c9214d47e38b7487c30fd40d08e5d02720a340cf83e10f1e202438587a30972170c0c8822720a2191431e875d0ebe1a74131854504b21eca1f0c3f50342397409c828d0b0e0f840c38ec30c8a18f430a875b0eae14641fe875f0de61e640458f2b01ba05923afc139051a06840cf82271a3633cc6868215039e05923adc139051a068437887750f12022c25c816503aa0854108c2111a350f861fa85870b72068472e813907c2387437887750f121cdc43684b902ae18f43ae8a3f0eed161e138858687c30fd40d08e5d02720a341f087370dda1ce43ad808b0322089c32281651a36085467943e189d616e40cf81570c921d7c31f86bd0ec215b425081cd01020cbc1f047618a8a151c2a48fc30f4d1d7e758886d0e050fd60d087c30dee1efc3bc8e1d0eae14643af873d0c921ef40c9873507ea1eec7148f2a8ebf068472e87950ef20094009812d04ea1d7c076871d01b608a4817475f9e560ff43dd475d8c7a1854322828d01160644361821b02c91d6e2dc886d1d861bb23acc7a30e721e4c1fe85350f311cd62db813901023c02127c24d0e6a093a1f0c3ff07c1162e113858a8eaf113c0d0843d2015161e2c3815704e209cc39b475583420b8a3a9c0bb171d1d361e687e887c304e43d483e10e051d260cb882e8e8f191431d8f0c8e8b12840e64741894241a239ac1b50bb51cce06e821e8e5f0084225831107e610041ff87f10e9e3ba4404472983423974227843d0896111474b82e31f211c9628181f68e43142c51f46df8b8212dc36f8f4a8e3f092410a82170d411c6e0c884628e331ef438e83cd0f711c5637b86f504ca1bb2388c47f1d0d1c3e0c890508c93113c21e8b228b0f1de43c782670eed152e75f85991d550d060cf81cd04c2112c01083110a961c1c3eb87bf0e9e02340c88083013a3b3c2ee85870b72199440483410c920c0c3f8454b833e0734130844b00420c443778649053a1bec38586ed0dee12dc76c429d853a1d0c3aa873d02b312a40c88158853b020c0c2870f096e02342a5829d0f851c3e20287da8ddf098437786ff07f61bb2377c6ef0106061438783fb0fa11c3e25b808d0a9602743dd8f130bb91bbe3a187470e7a12dc046830303223eec75b46498b92154c63883e9074615e2311c36106ea1bea28ec3750539082e1bc8f048273188c10581390e6a1c5410581390e6a0a043b6875f032a0fcc3b285531d6614fc3b1876f0dde0f2c18b41398ebe1d6413781870eda170c28e82970c7a18bc10586b30eba044c324824d0a8a04e420087668d6706840cf827d1d3119263ac820b034207643ad84010ece172409c85a3208a088a09cc649041604e42e481c90af11926105813908020fec3b390a90ec9082e3b9820b080a1cd2105c20b0c471d6428ec75f046608d4113870f0ede1b6c3ad420b841618fc35e877302ae1d743b6851d07fe1d9a28ec7590a921d7c13385c31ea61dbc2778243895215b2105c7730ebe055c3ae82671f461db209cc1390ee61d7c22781a1087a1d6428482430ece172c7a98735030e082c31e862f07fa1d9429a875d0b9e3d3c0ec81690fc61d6a121c3ff0ee5082e3af827103421acc79f82270e1e3a5c3ad41578342067c13d825082731db4311864904861cd409c827d0aea1d743ac85cf0ece055c387820b00c21d82105c75f06ee27a4105413984861db437787350342067c74c875d02261d7c0c386490b8621b432286430be21ac4818808306ea073461c813909421c4459b84c884871db4311875f0dde19242e1886d0c8a178c14083750a3a090c040809a8a3b0a042b9851d0eca0fcc38acf7d0ecd19263af81a1033e098474c86490eb9188e3b6875f0342067c0b390810eba1c543b386230c93098c3ac46238ebe100439a81970e1e1bbc1be8fdd0417140c3b7415789d61d7c0d082330e22192432085eb0c46055c10587631cba1d6a38ac1a1033e059c840875d03021d7c3b6819b03321c3c39a86ef0226099434a86450be21c4404181388e2303043ac4701834207ec64645338a66087229ac12b0a691aee2df8f508d3f06640a5463187520e9470844cf8316133c04b4157879a055a314cd231a4e14a4690462588e6116c242453b8b52167429d45178a2e11f2310ce0309b234f22f6c26d140d157e62a8133196d15360c48187030a21ba29ac1a1033e157c12f44bb830e061437b42939f3a0a4a231c5c31e4111361ba8361102d112623182ae8553171415444438a36089221dc1c11e750f8e2d1857c85e3063482842ab845e181a154cc111dc50a9e0c78ea8854b0d9454c428b850209fe0e5815082af038439140278326178200ec23902ad005600e8027054a005415582f115260eb406d82f1152a2b4c1788a93152a0a9c1558abf089a009c0f6827f117e10ec15382ab05e20f040b48ce30b36173c54985a9055205e41ad87110b460fa406e850b152a2afc145872f0f421fd416a87b1031e04640ec821d07c618a2145c43b054e0aac17883c102d2) (ReplayFast.packedGroup 6 0xdcc2e28a4d1da60fcc04087f10aa604847e18ebb0a7e24120afc19101ca04e425c82131d6d011e3df80470326062c0e84047812e038c227843d08961114023824d0f7a0fcc0af87bb0aa6048429f8fc31d761c9c3e0404786ea04e404580e30102072c04e85dd0c5e08442538215008e102c20687bd04321eea10ac26901ca025c07181a10bce1eec67c8e2d066a0e8c6944047827212e430a86c31ce618bc373808b04d2039414682470492175c0238215049e1e5434e82650b821ef2108c13909720dd4045809d0bba18543618e7304d2039414681a1172a34b415582470b76175c3e0821504210aae1ba86d284d3067c0d080e31d3209a404081390dea022c07287ad06ea3d9c3d242698342067c0718e990dea039409c81cd09421eb425c837517a61e920e8c71d03a21ef2132c1390116025c071828d03423b941ae8f19202a3c7a072c0e5049b025c7be80e281cb0934071813904ca098c3c286f10f1206541be815f0972039482887290eea08b4155871305aa01843bd83c920ee1dfa132c24d0342067c0718e9902721bd43d687770f52064425c837d01ca414411a8227023109363df81a101c61de437b80971efa1ef40af824d01aa099437187b90a060f2c3e0426581c6025c75983f30f7509363de871d0e320f6483b87c082bf064c0af41d1884a038a0afc1390972022c0cf837d20da412434984a11c622a5c0e6409782be1bb412680e3012e04e43a784b90e7a06440e88eb6849b06840cf80e31d32057c39d873704c61cf20afc15f0342067c0718e990e2a025c3788243049a323c0f9902e849b0094009842501b5090e06084250dd5085e0d0873283a3172476d80e482bf090c10b815f012e09342e181d0849b04e407188070b7e21b432285e310ba0d743344243842e057c0718097048612841fd824d0fe2154c29f424d827212e4766835d10b9090e07185810a06038a10cc5c91cb1085e0af81850272022c07180970b9206840cf8e990a8e1efc10b81cb0b0215fc78c85450aa6400c3ca82190a061f0210cc7bb081a04e425c828d0b763f8c212871c842f061409c819f039a1284244808306ea16242dd82430f8208463aa879483a304e40cf848920621d120c4c4a10911057e0d0819f01c63a640c4815f0f49062613281d0812f062439e80970342067c0718e990f4a07461348778839f3a5c38e4189812e06840cf80e31d32062439d82630e6d06260d0819f01c63a6404b826502bf09bc3bb4097849a025c0af84010e71057e04b81a1033e038c74c815f08021cea0afc1390342057c67681d9031212e43c441898342057c67682170492091c09c80970312102c14681cf03aa0f8430c861702ca08642cb41cf812e129409c415f842e04e404b8189039e07441fa815f1d6219140d081390312102c146821102c9074609c81cf03a2102c146824707c21c7a0c4c19503121cf21f0c5c50b821efa04bc1a1033e038c74c87a90e960f8409c87bd0e0615343fd8695011619142f1809687c3020c381424d87c21c0c1f087bd0e9606840cf80e31d321ea410b8139010640c461881d10ff6084c34a415f8342067c0718e990a8e17140af851306e63b3c041833b0499151e3d281130e79144e28981130dd9144e0d0819f01c63a6437a44a581161004376424d832a093409c43e187c2128409c83f5032a1004126c24d0e9d0fd6200873c87c306840718f190441093625c837120ad090e09c808b051a06846188c39042a3c7a10bc21704861ef43a581390e061fec7398e630d29090e09c819f04861bdc39e87bf011606142e08e7306fa186430a85e30d5e02743a08f6a848704e40cf819508021bb43a7808b097239cc1be86190c2a178c357809d0e82412a10bc1a1033e038c74c81390e761ea43d281890dea022c3d684b91ce60df430c80e50bc63ac409b809c84270dd4072415587fa1bb208cc7930eaa1eba072c6430d6219142f18139033e412c3a08ef681c704e414681a102320f8407186f70f7e1de43dc808b097216dc70e8757081e0b8c3ca851301ca055410986a10976064c39e86490f79084e2a285470a9222120aac5b7027212e40d0819f02aa044412b87a50a92044c77e873d04521cd475d871c81c70f8408c81390342067c2dc858701c61bc43bf8789032221b420784b90c8a18f430a82170222084c12b82210e421dda10bc1390de2022c14681a10eb61ccc0b240e387c2161c2dc8119034238743ab84eb05c61d8c12180e3044e162c14a8b770c8a18f43af8217030e06440c6817102e61bb437a8a290dd5038e2dc8139051a1bcc372879d0f2e022c0c8886d0972191431e863f02ca185435e80e31ce61b0c126875902ae1e4a126c62f097215241268a3f036a15b425285da848706843ab82e30ec6387427583e10b0e16e40cf815502220a6412b863d0c7e1af410b87930f3a152412142178342067c12b8e1d0b7204e414682270b16346c6798d0d205e074410b83a70d3a15142a383ed0f4d0f8608c8139051a06840cf87c30f1e202438587e90eae022c0c8840f05c61e8c11380e520a21904322862702ca386c08882570f6504660d0819f1cba0fd43b183e10222095c08c878f0f461ecc131858a823306840cf8e5d07ea1d8c1f0811104ae055409c85b90b0e0a6431e861504261d5c3b086f30f261e7473982470232))) (q (ReplayFast.packedGroup 6 0x85c0b281110226092c3a8869d0a163b24111872d02d2052c05f80fe8233083409c87550232201c0ab86b30ea23cb4405415f80a606840af82e31d2e1cb411987c082bf014c01081f70f3e089c3e0405380a608d41158237039d05561bf908680a7014c02381a10392071c0fd8d25067630da029c02102aa014c02381a11a4e33f40e481c71b1a314473785fb1c721874598832703b235d423b8d6b068a0ccc6bf41558342067c68581fb1a25004e0d083410e1205543798e5d04423a5c37e850b0dd60f4c11b815f002505561f286ff0e0e0d0438485bb027212e402382610a1e39fc37a81570d6605521f2c3410e1214d41f286f482bf011c14086f702be1c2a1f2c021034210f437583e5046e1bcc72e86fd07a6414a21ec02103423a5c379822b03b218a21f2c1d90042011c0d086eb0452004c69381c9050234942b2870a80271bb4010802500261bac06d80c10e0232ba1a0c02103ed05560aa870a84bf41cc2cc8fc28043011c227843d00421424140843d089e0084284825f00a60d0425d83e5099a1bb42008702899b13343a884010ffd13362dd81390972011c13084cd0a921cf2266c1390116011c130840101063d9c3de44bb86fe21721f2c7fb08021d3a1a0c43d089e0084284825f02720f943e087b50f7e1bdc39e84b90dce12ec144834087cb011c130813907ca12e42e184cd0df215265e9833b1da5133609c84b9008e098426687090e221bb2266c5c30272011c130844b8dc621b21f2c1390e0e201c04585bf046a3d421a0c1390e061ffc3fd87c70f7a11fc25c86e08527065c75d80d50e09025e2e084cc804300841a080470392097c21e8013056e0e2c02381c718f100861a0825f00a6008422580610526140c04b83e5058e14646148f4102f20c4c1ad4097808e098404b8fd107fe1524398429386821fec381825f0a0604e425c804704c20a4a1a0c0531f52172c02381c91d5640c41a04357895239a21a0c5cb008e10f4010844b00263aac15b8503050614d41898c7084bf0d5c281835706ba014c02381a10042112c0cf83410b96192414184270a6a059c0b583131e0e097a1abc35d089e10f4284885d0683394c1b983710e0d090e2e58357011f05ac21340538486023c02983630fad090e383808f8c46014e02382610272014c25c808f0486022c372834117a60cec7b346e58326022c2e0866b0cca1794357809d0a970cec7b543418486014c3db8eaf011e04e42e083410d6a0c8c7b5434182721edc0c9808b0bc602741928eae8487090c37b429d872e0f02121c6fb011e04e402984b9008e0984758819520ae191431d83231e19023e09c80530972011c1308243011e0a74149c7bd0526200a14ec08f0486014c0238261053a023c0298243068204e404584b9008e09843ed87c30b862f4c7b3886d064e1d1a1a0c44b00a60084188824306820fe42a587ba868304e425c804704c20a4a14ac1390972011c130878f0ef20a4e2548bd2811f023c023829305021d0a149c1390486022c029808f0972011c13082930e7a170c5e98f6710da191431d83271d5d090e0478053008e1bb412182810e15090e37b85b7027212e437882430c861ac4254904a8487011c13081a1052a3cfc11386eb1d2e1bca047c13900a612e437283410df61c0c37a82430e1616dc04746ef87a6143411b8fe4811f044c09c808f0822011c13081a109761bdc14c86450c7a2ffc30a8a3f01ba0754285821b04461bca121c1130272011c13084bb0dee1bc42e18299048619142f8863b20190d0609c808b00a6011c130834101063d9a1a0c047038e072409683410f791b9e09c808b09721094281871d0c7e1f02372c0530a6a04b4377804685270a04023405380a61cbc3fd405380a60a4c404874f008e0a0c29a83fd0fe10a4e02987890f7e10943838139008e0984395823305261b8e32285e30cd1014e2258021008e0a0418888090a960fe43f8405180a601422b6c5b709de08d42b68eed1f451b8611a871a8dbb3e0418984990afd1b660f78e1c8d871a64323906a8d7b024c01446a782421d22350c39720123caa34ac5cf02d23caa31fc18b0dc2218a31bc28102a11826304847688f311e476a462f846a21cc7b44015802a3fc2050c015014103c600a80f0873b00541ce44c7802a131a2abc0150aad04a600a8128823b005408e4619802a41f230bc0151dbd17e600a86d88bcf005480045db802a3d1a069c01501a5035e00a80d68b8b00544a04597802a1b7227ec01509f9162e00a8e6081df00540774589802a38ba07ac01501e900a600a802888a3005422845338c8218f4313862f0a65161e46482d48a931d3440141cf8342073c3ca45479c820a0a2a2c5b71e01144e25c85f889af063c26b44a586ba0f9a251c5530af10c5e0ca831683af16fc0eb41d1889e0742222c5c51dc502ce05c80b287eb116c5cf43c7832a0f1a1f0c0730d4d0aae17b863684d302ec58e426581762e82127c0bb17d9093605d8b80849302ec573424781762fba10ac0bb1795084e05d8be6842302ec5f941fd81762eea0f2c0bb17d1075e11c84a283a3147c0f2415f8b723052072c26312b9038e11b81fc812f0ffc3e1404781ca025c07180470e0e1bdc126870306e2065452683f30dfe075c29f8fc30e120f2c37e4047808e057c126819101ca025c07181390ff6) (q (ReplayFast.packedGroup 6 0x1ca639484168e330a4438c47758ca635742948d608ee712bc30c47718b7612223b7c02f0066308a1f8c07d07e23e32274c5a90b4a13a42ed476d80662baa30cc5c70c311dae2ed83588ecf168c2d2847c8ecb166c75547638aae185a0f8c44703e11b7e3298dd882730f3409c436586ca1b7a33fc18d0cfd1d861bd88968ebf0da4757475d85fa1bc23adc05f00b21d6600580288cff12e433f45f9834217e20f3c205040e32ba091c12303cd1d5e0cb8e9103891d467b78e6a8e9f01d403c843c8e631cc47b247498e9e1d441388273127903be111900301dd0ca63a48329065e357a3aac8dd1aad1d46500827512ad1d3e4bd8a6704de28aa30bd0030c2d1d3613e86cd07591d2e11988f68e031c041138a3a8e9335f419a8d568e8f418c1988c428e8b23746ad46c98d921d0e3298d5a82ef05dc3a188cd044e23623a1c22d0466279a3a0cf79044e08cc46b41e7808e079c12e473d817205fa39dc335066e2bf205bc17f016e404a12dcfed05a9079e0dd81e704b517b62f689ee81cb03943f640f581ea0f0a37ac93513f209cc50746c9808a3ecc8134417882e0ef230cc619068215bc1de407b80f60c3a2bfc5a50afd16c619d8c50895712ac0d540238542008a0b8c17100fe03ba1c0c38107650c66094862285d70cc418c832918c10ba620986f4813316c417480991b820bac6ec42e9a0c20ba436442ef85de0bcc5f5473985de396a39bc2cf005102b62c48029015a043a39ac46d056d1cce6a78c4106723512398c2010406337a397c49f08a11cb645b903713a91cae039835a8e5316b40bd83c48e37168c38d47279aae14ac6ea4721863a2f5238fc5ad02f641342c7471d988e0c946b6471b893e155a07cc01701f11c662ab83bc8e071c0c6564419815a10620bbca0102ee23a22acc4910ab2114220bc4170a4211420c7c18f10291c5e481884a8e2b313c1918c448e27312c2948c4c8e23290c66b470b984630b418f8c248aaf148c28f8450839f223c0e743ef8aae04a41f7470786e21c1a384c0f10a751c1e1b9835e8e0707e469240f9803e03e2380ca330456294237ec6fd0e0236ec2968db28e0314ac2978db68dff1bfc6cb82ed1b1d1bfe17282f31b411bf66a88d4d0a52352a37dc47d0b1515ee2e3857a8df305cc0b5814c8def08045a346f581f205fa379cd510412327a378c46b0c21079e0f3845088bb15cc22e46ed823a05fa375c0b100511ba62c58578838b16240e246e7823a0532372c8c505a91b8e09483ec8577083415d441d883a2592370c3a91afd1b0e07a83c087bb42541ee46b38d020f7212ac07b00ee10f2129c25304aa0732352c3d1155d092e12583d5079e285a34ec3bd0af20a3c14146498c92197610081f31929192665381f91a3d18a6093853d824600a228ac53d0a2a07b2313c3c913f9142e01f810b021a127428580890276104a311c07b062517de85184228b8b355c07e8cc48b6337a46f3454986ee11121bcc3d706f20aa229ac29101d605fa299c6c31fc114461e583d91201142e005849d007e034c0444509833613de076810e89c705cc7328e23097a0d6224cc13b02fd0c4603c817e822f0c44187849907d9014608b805088f3045c23c44db822e28a2266c11709c5127608b901a88bb045c26d444f822e2c2a21ec1171ca910ce08b8f3c8833045c2e24415822e263a209c1170bed0f9608b8e56815b045c05643bd822e16c20bfc11702fd0d0630c853c85c7045c09d8fda854f115c35284f6852b1164157428d87b22972125ca0b0796282210ec5fd0ba63e8210dcae50909085e17988dc83b30bb40cf41cf903a20641e58820836b003451841af8076018454141ad9c8e031a0cfc3b502c63c247bf4177845228d20b7c03b01b50596542815711f1058e1da83bc82bf0f541e58a7882bb007c1d04157879a0f5c53c413981c20a9a08cc18f046e18ca08bc119022e055c19283191f4e04e208cc119022f105420c8f8f022e0c3208cc41308320e1c08c4157882610641c38119179a0cc40e58ae28273072c574411982320cbc1918bcc82332f7c18c8bf0822f10dc21f841508323ec4733830f022e003c00b82b71cda0b8408c813906762b745838aef08ba2bec2198af482732c0424e80bf075d046608b816f02ee0ea40a58119180e2cb45fd8b01178e0ed4099897082330cbc19d8fb315d1045e08b8bb106762b5a08bc335066e2c0208ac5031d25044e048809301ad04461ff83f9143d002e00586f10016044c023878f05021de439b81110f11044e00586f10016044c1ba878882271e242b0800b052903fe0d08e9680170d0400540538c861ac4009c5b709521202005c0ff02be014c009804704c204e414688070f3e12e400581130f5e14d43f9840d0f821acc2e18fa3101618f43ae865c8227002c07f80530f3e201c0af801303b204e425c804704c21f042e18fa31f7218f42998163043628fc40582810ea204462e1804704c204e41ba802181063b4a005c053100e03fc0af8013004204e425c879f0dd2011c13081c70f823e8c7978fb90c8206bc0d6862700161ebc29a81570fe604543a8400b80d2057409c81a103b2045c0da821d1a4e30dc2888465005e002a07fc15f00a604e4009808b008e098414681a11cba071c3aa8119100e1f943e084b9081e06442e18fa31e5e1904322863d0bd6) (ReplayFast.packedGroup 6 0x202640988b51012387245ace1d00c2054c54180430755204e05784a10f3e1dc40308401100d1e561c3835f0e611c9e10081ff040632fa30fc7271ba1169632a82ea87df19ec32a83ee815f02bc2d2800b0f2a070c0e5805f0c3e0ec2110c221043e1fa62cd90448f2b02bc2d288090f29048e0f6812303d51e5670e81c305aa1e543f4461f85fa0dac21081711dcd02be03085a5035e05bc05781c304ae187a3e6c81301061f323f4c0e50df9187e70e80e50dfa0b522d2c425095a12bc0e588b50b92002c2d28e1d1dfe1fa42be81690882154c2aa8e8f1f6a25422d2c5c909420b5477f885d0afa05a40b6835d0b4616942aa86fd0e26231c30f88c4918f0ebc36688c5844604dc40348b5801622fc2ab902d1dfd122616a88a90b7622d424488c18f5208e445648b5926608e445048a9940608e44674803880a200a369c18506ea020c369489d880a228244bcf2d1305224650e83d311a520364068cda911f163406542b385660e94447859b01ea41941e1488f8842173c17b9090901b38040538c75101a3812446c46b0a8618da443c55f11e52216200893291070fcc200893a910328844ff89e5119619fc4c4424386fe090a386c70d071521e600f80bd073e0c4a39ec19b0e7921de200885890e72d7c19f486790ce0f4c439837506c62a82439c89d06c2221a433c86706ea0d8c5484867911a0d84440480982a60eba3f4c5c90fd120167de88048abf20242af47f192fa1e643f8895a8e1b0bdc38646ff801607c432a879706bd037e37f80df1b29212e2028a2e9067050c09e8412905f1af41ac482d9a6607d46ca4807900e24fa414c2f305ca2f0240bc08b0d75203622d8b5a8f9f15cc3e74807923224cc450867f125d0e861d588070741202e42c8811027221523dec1410f79200e1fd8ab68e5b1cb440588031175202e39690372071202609a8137184d201e81a83b0900b387c1ba837110f1200e1e583d911691dc616a898b127a289c3b8885890031e94501470785521c1a3ffc1f10cf611a4184848f06b51ff6042808700511c1e461813913f90d7e383835e80ef01dc58847cb8d9a3edc1d545ed9cf23ca21a1c3db079e22a215cc2b90685164e416826304e2237a072c5ed0b261f2c07245ed8f9617b42c946fb8c16054c1d6435f8df6220c1b0835e8d7b024435e47fb9eea13d23fcc0d50c6d1fb67de87ec8ea31d4436647f787e6296409c88e68feb0aa451387e313151fce2ce847c87c7166c1f147f19f3a39a23f7ce9f1f091fb6506837510a11fae46e80a88fd3162c2be44e589ca3cea3f3ca0113ce262c466867f144d1e5612c82570b32059c2e7426b8f2a09ac138826314951f6e07683c30b361f6a3f2c8c111a6099c46147958f2a28023f1c4b91cd11f860888a2a8fbb04841f547db8b4616a420b47d782a23a0c7da47d58106026a28ec4b70a391f4e610832119691f4671f84768f9f14042b78479002907666ca8cff1b1e365c69481d91b250bbe05482ef0b1d188e24986228f3f1e7c43b47c987fe0fcc530823915711ec616a88c7047227ea3d4c983136608dc45942a789a60a9a0d6c2010359105620a87b10f511c062ab8ec88bc317845b943118e021f2203ac07506211f2616a89e3045e27e23d4c4150f51187e05884cc887f14642a042d785ae0b6421f861e8e833de43a088e1045228ca2f0c1f516b9135e0c985e109ad1f162b585691b191e3e52988f9045a28f21a8c5b906a11d2e3e287c90e960b52395c06d0e551b5e41986d710511bd63c786f48f9b251c4a288a50462256a3e2cfef14a105c60bc81708f8301dc0bf47bb8f76281a3dfc7c10f8a1efc47447c5846e08cc53247b38f661f0e19b8335189d1f0616a8a01047223323dfc23512211eee477823714d512763dd833509391ef6068813b00a200a23ddcd5f063a35ca3dccbfd20091ede280850708a11ed604380850c2d12761918d548113127404447b39abe0cec62147b1837611423d7ce07067631d2136c94f04d91eb646e8d448f4323443d047ab8aae08923d4cf0308a11ace2ab822088bf116422f8d8a89f7193c29486b289eb13ec21684f48e271c4c62847a7840e35223d2c4b920911e8e05c825c8f43352c1038d888e8f1d1c8318d568f3f0dd41b888588f2f176c1a9470b8f2e1c2c0998c528f3b414414d8fff15751e564f98267145509b63ca8a4504da29aa3c7c78f14a609d44a9478f84e209bc4b5426b948209ac533478193e2219c5074609876a1822252cdb51b6613146d5440998f2129420446fb86ea2a72175c2eb0f021e3a094ce2b0df501ee094807a8f37119470c4799897212dc4904773895a1dca3cbc137026a308a3cac94f12b51c662b9856f0e311e0619b8c6a828b23941e588ec827f051409f817e8e3716a438d473d816a1cf226ec5cb09b91c2610087088eff389c3c0831d18891c463bf902683f332ac0fc8d228e17237465847098e161c4419383391985086e22d821a89fb1b341d544bf89fa07da24bc497097e1c223c9c50306d51e4644885948f1f318c1928dc48f131e241ba836110a51e2642d836314211e1e58d86248f0b08e4807467b886a19ea3c1c1cf06ea24123c0ce2718851dfe3bf8d5d05ca359a3bfc2ed05e6354a3b7c0370edd1df6200896a8683171c1a0477b868a3e1c7e947798b8e15f23bbc2fb0e19))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c286823916790b2e04584b90c7d0b1e2db84a90995023e1bf82c70596023c1ac4357896e0d841ab477b83160f6c2df82390eef41ec7a84775811a062c1b0823920561d9673486450bc618ec7ef809c8eab0dfc163859d0b5221923a8c48b036d1d3e4bf85128e5324c45fb8ade8e3b1fec34b4719866e2b32385cd87066a356a37fcdd3064637122bfc59d0afd026e719809a8d2b0e5c34a85cf0b463fda04ac04b01291bce16883c48d930f444b946b382e602f2313c66d072117862c88fe88b0f12e482b41b183620ada2c1c96912c20f4c45341298af23a4c094457b941e12a4506449b89360fa22b1c5550af515660238812822b04547ab45478b12035c087453d9f063f4c2908e7a8a6f3d642a341ad910606b2260c967080a2a2222ec62713f10fbe23f8536878f06ac7fa879a869b2a0455583cf157506b60d683fb143d0c662608562831f0f1c0c742ff878e0bfc0c5886e817b05e405e86bc85ff0f1c0c788e885d33a2426342df99ce0ce461542c9990e0ce460d427f803e0e6c07a425b98f60824613418f8326063a0aec15d0625095e08b83ea848709ec7db41d99f3a2292088c1110fc106e60e4805c835b220c49e419d8b361fca088c11107e628920c0c7a7140105c6379897712f60fe44ba412384ae06e429e40f98ee2155c16a40b98e9e035a05bc80d1b55017e22d8b1280bb017c17c846b05fa018401e80590396070c00580b700ba1e441d483a3095a217428082c9017222fc07c879706be1c7207cc7ef0632176c417876b02f221e205bc05f05f211ac17e8061007a01640e581c30942002c61481f70a2e1e4c0b88e7d0a0613fc1d4812302a20fbc85786ff1a56201c1fd888080ef312c19b8d5a80bf002c3aa81ad0f22017c03084ad08d2072c0e180770ab222fc3bf407780161d540d6879100be018402c84ad08d2072c0e184a105c21d4418c81d9016e16a42d78243061a1fbc03b87cf073e1a8451683a705fe1acc31b835d117e0ba43d682df030206744a640b783b2002c3aa81ad0f2212b402c805f0632070c3a880610ae615bc23481cb09420b8438c88bf0e8e0d7417d872904fe005405c847d0b5a1eb416f80f9074e18dc4a680b7070e3bfc0c0819d833a096c46e870a84b71e6473488a507a625520cec7f12042096a05bc37f0692067405b40f986ba12843f783ad1c820dfc05f80f90302241439684b91cd2413c2e087f685bf2374416427f89c2178422e41d98eaa06b43c881c30ea2002c03084ad08d2072c25081d904860c343f78789145a0e9c3598151117e053c4034243869a0d1c17f41d98f2215cc2b7846909420b840058719117e1d1c1ae82fb0e521b243d6827f0b0e04dc7558806835b017c02c8f7b001630a43b98e7d0eaa11a40e581c305c219ec2ca81f10caa05c409185830eca172c755843f0486039416f87ad0b9e059c0b5807f0eb6028c0ec83a703591d962ca858308d2195461482e10eea0e9c0a880e50f5a0bac0058777070e1af405181ad962a1d9407e81ac8eeb30a417582e10eee0bec71080e503b323740ec417182e2110a3b2c7d319611d560fb805c85c7072c2d242c98ab20b243f7417582ea0b8a244c48920751c9e79b81e68de7100440146eb85f61dea049c0930f1910fe2e5843e8dcf068437542e382ce0b8a31fc37b0c7d1b7603986dc8adb09c42b6462380ae1b9a2acc1710f55136e2ac8f3a829f053c09b8135183d10560078b5081b303640688028851707b43d181ea829f327c0998c4081f3053c07c8284817307b40f580b91d0909fe3298c42829f188c3e08284815f3ed446d80eb09b50176057805d0396070c3ca872704fe0a2c05784150de6053c159c35d13d5053e3c5819905aa12840058881029e188c3bf82b30e260fe419288911add1bce14581f104fe1bcc7da81cb015e1054714876504451bce0e580af1e6210563ca82d50e4e09fc05f828b03e202bc250800b0f3e40a420a8fb50de639743f383ff0eaa281a379c8c910161bcc1e38193140110560e581c305aa19ec17084a104a2047c20a846b029e06043ba86f28f2b0a2c0f8827f1c3a3ed405781c31e76168c0e588db0e8738a41124727851602bc3a181cb03e21e540cc8e290fae1c9a3ddc8c105a91e563cf82d50f7e0ffc3dd87558a66234a3a1c0af051607c413f8e1d1f6a070c79d8f6f0b323aac3df83ff0f92243213fc27f015d1c9e10f88be8de71fd44c188011401079e39381e70de5017600581cb01aa065c7488f4300ba0f8e02b8028851701841f180af06ba3b943cf8e1d05161e840e18f1b0d9a3cdc72787828e0f1efc1b98f3287c702bc7be8061015e1d5416a8fff0e86072c250828b017e0e941f18e290786161c11288bf0e0e1f9a3aac74305fa155a3a1c0af1efa02bc0e587df01aa070c0e587950fbe02bc78d82e107c638a43e58223117e1d541c386cf0b0e1d0a3efc637015d0a2e14580ae8f4f064c4274795815e070c78d84fd1c39155e2ab820314451dc681e8489207d1d467b786231e99155e3d38a22891314b42978e0a8593155c22885db059211f2057c489015e202470e87710f2a417c0e18751075d1dc624481af1c3917360c98ffc882b07c42e6848f082a3ed2244c0af101212840e5806109121dc43cf88b50552312c3ef884e916b17fc2c348138ab20972244c4891e65) (q (ReplayFast.packedGroup 6 0x3e3439446c185de0eca35cc6bd06a91aae6da83231b4904c663181311b21061e0c38b26883b04cc20e41d58972075234cc35d05aa3b2c3f644f988e20bb424243b58d5a1b1a1c9c393065e31da1c9c0c90d3230ac1d48c810726080c6264393855631a463f83b50752320423083a518fa159426984f90d721b043368605072600140d543b5876a0e9463e46998586320410486970c021ab463f856509ea14b462640c98646032419d8c6e8193032419a8dc881930cbc6fa80c919aa19de28582fd001a3c9a064c32f1bea19dc09680c91bfa0b0e2368fb2819300cc2b282090d2e17ec30186011c6a17a435680c9018a1aac27a8dfb000e03ec21783db07a60b0c1cf8de48cef0cbc6fa83bb1f660bf47ea846d01f637f434b8dfb0412180c30085e90d5a031420284f50a5a35c233ac6771c99191e30086ad0c0600cc10484d30cea167a006c2ef001909fe008827e8a170bbc28543e585de0f922d9c5c90945148617d85b2873f00f41cf42ff8a421bca0c7c2ff0836063a24cc14105de12622e6c1950b9918de01f87bc83a7074c3ff462b8fa2303a311c0d5038918660c18185030e205216dc3c3078211ec16d460783263b843cd45bf807a421c031413f823a333409f833519d516ce1a28fd2827f33a408e8ccd08ce072c6578c2f1f9617f42e98c891e92339208ecb2f0b6630bc30385bf07160e14722843700162d54675803d023a2d4c7d68b2b0d7a01340cc817f1c460c8c66c411d8b6630bc3038e45086e2d54675803d027d0226005803d009e06c41cf834b01da066c71b811d011116fe66f85b3185e181c5aa85be8c0f0bf466f81b90b7f0cbc67545b38b660cc466f45b399d21d7417e8ceb1cde17ec71a85b319a60e1419e8ce505da303c644413f80162cbc191832f19b2337c03983e11cbe36041a48589027e1a9a02ec1c900ba1bc22d9c2ab064e33622c9c1f3000116161a28f988aff15fc20283ff12c915fe3be8a848a23164c3f244e3988e04cc65342ef838e0bbc14782910e4e3ddc83344278b4205b421344af85c22372241c72720cd0bbe1d480a90906163c17982ef10521c84252c0730dd5120e1d487ea87c71f146a885651a9d053650382811265046e0cb800b029a0544037811b00720f8a20cc19701aa043c0cb800b04f6277c74880870b110ba66148618858300bc3c341e783ce0b52066cfaf03cd025623f8f5e808305ac0bc810e800335040208d3d00020bd469f4001819a00bc61f80010396350a000c0cd005e30fc0198c9d006e34dc000802b001633c46a0847308b6010469e8b71098a120c3518e3505d20e7c69c833f058234ec19e807307c20254271814108310e7e02782f900c50ba6066802f187e00cc64e8b710a1503366a08cf108e6116c55380411a7a35042628d43019a05d60e48e1c819b349c6788d4108e62ab42978d3e80830ba46a18041066a34da020c39f187e0ba46a18041064634ea020cfb3086e0bf4005804116e20f840668e230826065c0ba439f85d20cec6a142e98eba0ba40e58c3e85d30cdc69b40cd80e60e746c08fad211a0e7c2c480cc843b116c10e8108859f39240624175809a087c69381f7117d00360da804b001a05d40a08412833b184c31c827681eb20141c58d7a8053046423e802900be1c2a014c11905023df42578087010a067417480471e32161407a839b00520b3c1c542e988fa046402f8328833b04641408f19095e0204252847d0232017c7be8f57039e141c24e832906ba0e1c1a289050996413c2888281008e048472c819d05d1132e36a870e895f11f408c805f0f65129608c8cf888fb11f445f8281023218aa23ec11905023c641a0441f8f761ea411a823311750d063da87428553146c3da8e29088504667be81b90716072c31b81cb03723f5402f84ad095e0a04023803b0ec61d1c45f85030681017e02f81b90b7d017e140804719f211b43d187a7010e391402f81970c45017e14087a319f21e9c23683a314aa3c641e185031c8a13ac7be812d02320bdc154841f03823c6c02f87bf0f3e3cd423e8aab14c6410c44c447d894a0dd43ca441f99f21e9c28182811efa0e8c3d18a551e320f0c7168081120a073c1ba87ac85531e9c1408cf908da391428183a30f46295478c83c31c5a046417b8f7d025a1444154805f99b638147008dab014e081402f42a986e20dcc1f9889482330a043d18cf90f4e1be423683a31c5a3c64280857f008e04641ac8e67038211f42c5872e823333e43d383a31c5a0a043d18a551e320f0c28184eb1efa0d7438686dd0b6602043d684cb031e107c34986991c62191c08c8ab301160aa430387bb07e608d44e742a985521e743d486328f3b0fcc52f42a987e6296208ccf330552213c435887102322052265c2ff0f7e1e743e0889b103a222c265886e8f830bfc04e808b135e22dc7c484cb13891e762ef8e310d8a190c3ce8a651e8a296a3d6c1cf0e5a022c3cd8e310c86144417f87bf0f3a413a288c3f30a2239d4485470d85021e8c37c857f1efa1c323d5c1c11e351e9e31b87a3875233e23cdc09d15660bfa39bc58504fe1cda066c0cd1f9d1e6645f8b7e8b7f2d5444645318b7e14c23cac86f04c621a23bac4b70ee91d5617d838a811f1d54047479387ae15223c6c37b0ef51e261c2842286070c0c3af463f81c20f4408344cb831a) (ReplayFast.packedGroup 6 0x192c32d867315e60b9401a8ac10056103420783a715da0e3c1c8842d000a0aba18ec5851585084657982f315f1047601a8ac1074e00aa055c4d901562c7a01ac21115aa112457c831d15c2124c01a864b0cda424c5768af304222b5412482f3023a2b6c1a28a1b061a005c17d839705b100d61088ad5006a2bcc57c829585e60a5218ec211063a2b52173c2c300550846015846d1f6609220d5c2e7023b08445f2402b87820c840158aff035613ec08e8af306462b841558adb07ba2be2190c5d900560474206840b06422c9460283230aca150c5e84321823a19841ee85290bb210d41908b18886b191c0d584fb05ee391421a840d081617547b881f700460e5c55a432180560474206840b178a15941918bb70412423427a812d06421afa330c5d900560474206840b181a2ca42b2832317ae150e846812d0a861a5a323c3af0bb313ec33b81ab80160f04015811d081a102c0d58ad5175e15941918b9d211a04b42ec8407162e426434545d9881a102c096813b0282101c20986831c7619b4038909b01422e9224cc04d009612620d5c1ab00560cd460241ab8056047419a803703563032224c33515fd01c60398071089113ee015824709f60cd413244fb8056091c08e83c1049213ec134840d0bb210d421b82b1049e0c8c33a8215042636041cb81e507ba3dc40fe45d99c8a093c17c81e507ba07f227dc3c1049200ac123811d0aca103420583a50426426c1918671042a1a140398407025a3b421e0c4fb00560cec12343bf87821fa41df44fb867613ea2c2c411081e218227dc02b180a00ac08e84fb178a30341eec40f08160bb41ee44fb80560cdc5d782ab064a2f721eec52907ba3dca224cb4d00d62e720d5c40f081606aa108c5d91ee506ae17984fb089102ee2328646805707240e181b90396047405d821108d60adc0158585158e2b440d58ae08b0b0474206840b064a2e343468569026e150e30183218d12101a108c1c903860c8456a802f04210c860e485430b0a04dc18e8ae0817707240dc81cb023a02ec1908385068a07242a18585026e2b5456d82070ca60b9457945438a8616165c5833715a1150e206840b0ad2101c3458605040e429c7b18ad48643092419b82648177072c08e80bb081a102c23582b70a8600ac19087530abe15a4203868d0c0a1a2a190c46b056e003c142838b21520daa108cb4d173a2e2c0d5c1ab0d1904763308b050422047460b858517c61d741908bb48b0b1b1c08e8c1704221d745da858518262c142d586031816194417989068d8f304c5e4811d182e08443ae8bb50d830b9c7b98e350c96241a330c11d211506ae330806a823b047458281ab06722ed20d5c11d160a00bc2308211182606ac5f182ab17922d2434ec4710822103c02481a716be0b120d5c11d064e2c1208ec335176a084433b811d172e00cc230840d081608140d586030d1215ac09a84068c6f0f847d982fd0cee10dc6c08635824a0e2a0d1c50b010e068a12bc3eb0692095a30dc1c70249046e06a811a8c33064442045e199820bb4664429d8016016c02a829c8363002c0cb89eb1d56035427b82930b321674087803901d2039c2a3839d1d7e292417e878903621caa1a1c3430b050f1e0d483c68b5f1b2445540899d92018a011c02301110ba601182e884ab008c12a45ad804620ca05cc0230171169e01186368b43008c3e7458f80461f6a284c0230ee5105e0118416815b008c05640518046014223cc02308f1133601184cc89ab008c71b443d804610f2209c02308250ef601183bc82ff008c0bf44838372073223ac1f30402326464882e7192510ae0f982011931109e101813e8767062c04f4381832212dc04687650e1d0dde144847f06ee178216bc239121d01d6011807501590a7601181970dd90a460cd859683c71cc4599864881df00440f180ee851f0d1416b427583722d520d2d01f1305068e0058756800718d431c8e390c0206940d1842b000606da0fac24103ea11842b5848b04ee18d431c8e390c0206dc00181aa83c3081401981e0841f1bfc19a831d1bed077665d820f196209d417e8fb3086e11b409f828f196632e41768529197204fc1078cb103ba32f42c0856515160cec1918c21196a0f846c08a551ea60a743538164851f083c65882751f6610d417e839f1ee214243aa4275996e07741978cbc841f077419a8cbc83bb06e43788cb103960cdc61041db9842080462041d980862a0a0dec1bd03b2278413989ec83b309d41378a38837b25144978271129106ce011873d16a505ee02a805b0c5105b62b284f4815314ac09f402381523dec011817b0b4e0a3c2d785a102da0a442d6810f075203545c182d50e4e072434e40a99ef602a401185a102da173c1cf871e82fb11d439140a98152008c2d7817d0b420a442d682f906b201840d985410f3106ce1af842701530bf401140318c3240940ec40238046072401181c70e7602a2011c023038602a401881cb0e3100c65d480a900622e4c01b81a70bf6186c0d98337037906ce0ff8b5716122db40ed820f048210c40ee4031975202a47bd8031051e0a440d9848280632c24018858f05df3d241798a04804702a401186c703671b041c0402381522c2436a81bd076600dc1778acf15ee2b2457e8b03039a081c23984d50366008c56246d581521b1e147808120d2))) (q (ReplayFast.packedGroup 6 0x84e0dc86f11942072c19b8c1e84230cec65641fd871620146534183846e295a081c183046e040a0f2cecb00c20e120e9c2b10dd107160b38704835714a401982090d2e2ab4300842f0d5a3c5204dc09b09e1068631183ba8297310c1798c4c828b012c1ad4141801e005c12a8062823300cc34b86030bd217ec336820916b102be100842680630b5449e83cb127100ae2bb802b04fa3edc3a6402b89c209f40f7801108da15d40a0802b08420dfc15b402b8282138413e81eb029600ac23685750ae2113c0d086cd1c9e07bc00c801f002200c41ae81ab0ed605ac2a38783015d00c601880af89c209f40f5814b08da15d42b8844f03de00443668fb7038e04647d98061028900c6270827d03d6052c01581ab028211b42ba8571089e06843668e4f03de006400f8011015e3ecc01841ab85f2252a018c2610ed605ac2a3872d120a073c03780310cd23ad475b414189c209f40f581ef029600ac236801f1fce1b340d081408297138413e81ef03d616a405a8224828f0cec38a41458f5e1c1c1978d86828306fc08b871a815f0a040574119856e0eb2057c4e1023238840a880af005104ee719906c82331eac7db86cd00be0eb2069c0d511e102860e587f9023101c652a86f9053901be8278145079a0a32002c0050631014600285f4806b00142eb402b8aea15c41de401b809a3c9a004c2db05b1001e3c082510de90016003800500120cd40e58c04800f00140158ba708da00140038009177e07940288ba6800b00d4004806f00e61bac002801b049e0bcc05080fd049901be01a804f001200e400d806f049e0854179831f0142091c07d81b900c501be0048035003606ac07d80a105e62f5c18f909e806b001c01a801b05e62f0a01ac007000a006c05080fd16f9006e003802b00362e6416181fc8037006c1328009001606ac01c8005017e2dec5d583f50bf638ec03881c50775006e17c8034800b001c004802b000a006c1348b17163211b4028c2f71c89006e004801b02820144086841480a300240a08ed08037001400d8009028e002c037814b02760144069414b800a051c0048ed100df0024015806d00e601bc26a83a702961034207840b07d625bc55185cf0b921014554414b80560e9c206840f081606c43ee8aa2828f00240a380850829051e0a387b90011051e00d8009028e011c2d3401b800e09240154005805600141d38b2905e600241348007163206ac07d80a0800b001c004840d081e102c0a5826916422c640d580fb16520bcc00d83df000a189c33e41ab85f6013c7d6414b842e001c5e1824f05f60024055c3e50a160eec24c8f268143103c205864d120d006e207840b07be1034207867d0d0219b4327838f085a0aba003c0070056028400d8bf9074e2ca200dc6c10035028600d80a103563002050c01b03560b94483864b1c6a16145a0401b80362e9c5d582ed1ee61964331800900e2001c5d2800b077602ac58b8499014102ae00d8bab1672116c019869c8037006c01ac02b08da3914004401b8056001c17e8034800f00ac003801b08da3ecc0f2401b800e052c5d340078296001c33786570b0a2ce4015846d1f6600ac23680070cde195c0048e4505c23dcc127400782961044206840f212602ac1c8838f000e10bc16286590cc6006c1768b29001200fc01583a916ca01c4109401b8056006c58b82c304d1006e01583a904ca2d94305801b1f6d052e208840d081e074c172821107220e3c002814a84231044207866f0ce6195c32782bd057e10a45b741d38422192c71a81d2842310342078211212602ac1c8838f000a10b415782e100122c945b5803f07ca084e285800d0dcd0846337865703a7161459f414b800e10b47cd82be80d71a542cd814a803700ac208840d081e102c1d38f591c9e2a8c546837f14e1002600d83370011006e015806b08da006c170861080d72eac00d800900d62ebc5d3826505c20bb45cc81d309260d14290828f07060c3423d869502971664185406b8676002200dc00904260c7400d8009081a103c205806b14e229cc43a808312c20476090869e80d7006c1098b1700d600240158411081a103c08e813312be258c39f832506762e745d7830708d219542b9855304210476109806b00121044205811d02960b9c537414b842601ac00d8009082210340cc814b024229b4173c34503a70c945ce411d8426006c004802b0822103408e8f7d0332052c0b9812114da074c182411d84262e6400d8fbf001200ac208840d081629ec53787c708a60484173846902390b9e17f84c684270b9c035c01b04ca09a4127806b0bf60fd4126406b805619b484980358746084a00dc02b00d6002401583a906420c140158469006a0ea41928b9d068a195400d85a08643002417d8034863b06e4182c33b175d00d6015803504930ea45cc406b8752099201ac03500d6047608e8bae80d700d45d58f730cb61a1c0358249173901ae32c866300d509260158469081a102c32a85610aee2e2c09b840684230e2c1c28f7d068e105c4b0411d97563dcc32f860508aa3f2a035c06b064e2d340e18bae806b0ea40154009805600d4560800907522b52004c31d15b6084408e8aed055a00d4560824900561044206840f120e192c71d866d072a0e3c1c88acb086200247db86fb060a3d647278ae1068a2a3218ec31d1c6a) (q (ReplayFast.packedGroup 6 0x9fe0c682d6804b009413f40f983ee03e2002c4c3000909d6558834c84a3011c26d4123808e048a123cf8b07e9079e0e386a683b7004c2a286af0102185477781cc83a707cc645417986fe27aa0adc0a10b0104ae1d18d7681a71e1448b823511a501b684681cb00da03246c5406d80da072c24e406d82560c8c03680d305f22d54055804500460bd46be40d380da0be47b08b55015601146c681ab03f901b6095804504ea35a417683bb00da116c67d815b075219dc28583a503ee0d540698d7c82b7008c0fe8d7d10e60422095c12b04ea35ca095c32f1ada19dc011412783fa08146a7411988b20bba089cd0108ee36fa085c8eb0f0a233c11a891481b720c44bc8013124d035e2d2840881a300dc0178c628037042c00d40cf83720e2a05ec73503ed02e628d861680fb06e41c2405780ae02e416181f680af015c05c90af06be02e402b81f7074601f417c82bc80fb02e40fb83a900fa077205cc05d00ae02f41d486fd01720bf406782f905c20e9406880d31b3a36c46d48dad0aae11c415340d382320efc1af40d1a10e0a32067cdb5065e36aa05cc0cf017a017405c8f26819f00f405e83a9074a1bf40238017009a013c02586c301a202ac06740d185aa38743d080d31d5606642cd84331619033e02b8047007a02f41d2804f002e1b0c02e83a90dfa02e40e680cf1eb23e3424d40cf839a0c5416c86ab048e1aac2c080cf05da2a2c1fe8a7e819f368c1918d9a8173011c02a80d701720f940e640bd80ae00f405e82f9009e079c1d1853d00c502f601e80bd05b60ada05ec1dd00ae0b8417e806104a2033c1af85f7023101f66ce8dad1b560bb412840578226018402b811305620be417e803d008e034406d817902e6012c0f383a3051e13fc73e84430dc602f403e828a81b70d5424b835881a3034408982fd13d6015c17c82b1007a011c0f3828f02b6423403e848281a3044c02b81dd019e011c01e82fd05f20ac406882e10f060942068caa50bce0e6c41740cf85f20bf402e8dab1b6636d43b68d9e80af044c15882f905fa00f402383a9074a015c06780d10d7a20bc3b584bd01b63a2403e8d8109050346023803d02260bf417c82b107520e9406780d101622ff41f88482819f0d4c35c80b109d1015e02b80cf03a61ae2089c03d008e076c3088437087211b416282e7019e044c21e81f70dfa0b5436c8127025618a4189814485cf184416dc46d03cd0b16308843703b60b1416d86771f5a2cac7ea81450c6a0c4a16dc61108da076c02e81e7074a184421b803d00c63f540a283131eb23c5a0edc2c503b63eca16ccdb918b60c9c6d341db858a0d1c23681e708da14ec2ce85a900ba00f433b838b1d163aac0318fc903b61f346a783231a8d0b1616282d90156079a16ccf61058b0174162832f06623172162cdaf0676315215fc05503a50af629e839e853b11c410d428f8f2e0d5426f84e10d6509466d582511b5a36746a4820100663fca146c6fd153e03e20f3c6fd03ee079a0edc1db18a60cd462e41db98b2316c620845b051a0ea41d181dd03b6315c07e8bce851b316c620852f18be07dc53b426983ba08048174145809e0512132c113008109466a4852f1b59087607e86f6842b15bc10a41d384aa035a0bfcf39150d024e2e6854d12ad024602290410e720bd46ae40778b36168c2d48f3b09990116048804500ee356c7d986111af227ac0dc8d8706660c6c62583e11add01de15683351b0e072c03b4091808a02447d9817f071502466bc8fbd100a0d7c0dc832b0372361c6c28d79001600f417c8d6503a6094404983550d72024410e8bfc84a30be46b281b91b0e36146bc83e100e6016410ec00b098a036410e81fc83a70be46b28d851af206e46c38fcd189505fe170874482870ea40fe413d827a050c0bf416d84a205b477f81691d1e074c0dc800b0a0e162c779802b0a061094035808f1cba22fc3d98e67093905b677f81691d1e09440e9885d05ee05b2128ceff02d23a3c00584251efa01ac04781b9082a0c3c1288507074e1edc2c583c31de616a40df849e84a33bfc0b48e8f001617240dc86e9049f0ac423741d3801617240dc81d3076109362e384a2849324241e48912848f0d0c2d7858280130d2c004423786660e4a109c1e909ca07b2108c2030b2505b61d183be8233219c22688fd06c6207a016cc27198a0ce466e4023805a1d7417e835d03fa008c7b082110412071c2c083e3140e28bc265885e8047008c0fe802d189204641618210804707f4019802d07460844232820900461a5c30086ad02da159438984f482db0bf401984650412008c34b8e45008a08240b68c4d0192071c31b416d8c021ab4294816c80470bf41d1875d189e362c72281a90bfa01142e9890309f235a42ea8023071500b60fe8213074608443ae833b041200b46c58d87035206ac099860305da17a46b480c501f60e7a109c1fd1f6611b4108875d067604646c142118eba36342d8821305fa084431b8d7484271d746c681c70b6108461088b5506463632108c32518a107f610981fd0422307a0fec1cb03fa328419a8cac83fb07f465281cb064632b20fec237194e07f46c084371f6507f611b8ca70556328c65582471ec22d5409f8cad0aca32a40fb82ed0a522a2c2d981fc848f08dc17e8ca6846f0cc460f81cb065e32b210ac5730779) (ReplayFast.packedGroup 6 0x2a041b985530a7e2a1c29988f50d4e02820e8c87b15020dcc7e8820715120744759806904e9081e1ff8a8083a310044b341a5880a259a050c0a112cd060e145844312b103f637e82d6819b03340f540ad80b6066c02a80ac81a311b414540c79d5a06943008431076902de05b8467055a034462381a70bfa174c6198c77016e3d2463a40bb83920b6a05bcc75008e309c07e8047184e31d405b8c7b0d2e02ec63986030bd2096c06380a5187a139c05186010c5a311c296823d020308340f640b7808e309c05b8047184e080462340b7820202dc6314101820231d407ec0fd188d04065a3845b18ed02de05383a318e502860508401150102860968425098101f60418182801f0e8c5aa81d100fa15dc050850305aa003c42e87ed016e157c080400f80fa14042b783a3001611ac841838b070a003c77f85db02ce05ac1f682850b420d6a03ec75d040e070c5aa81c902a217b403e420786d60e8c5aa81d1215e39f43f683e90392054444341d1840e07440e48268840f0ea40ba41eb84d207460ff820503f902f6030803d017906de23282ee834b159c1224137930622cc060891c826340740d2411384fa158a06bc56d04e2223a062c97f0991011e02180470005019e103905c8087000c03383a9008634140fb8d030a5229dc67b404381ae010c29481c907520e940fb82d50406071c6bb8c471afa134c062404387521dc41d481c9022637e41d28e030546383406b84730086071c0df8c7b1a2e39bc16085fb05c20bb45a78deb0282188402786e68227383419381c718f5035e1d48e0b1af607dc3b88a7680cf000c03383a91c11031616c8b4480cf13ac0fb877114ee0112023c3a901f1000e0018d150382102401fc00303863452001c0031ba600fc0e48d90807f355c0ff803f1baa011c2b08dd10c3e1fec16e40478006374c02381cb18c5011e01f8dd508ca355c0ff90a70bf6180471c86ad008e019c218861f0ad213ca023c03f1baa000c6e98d57048234c430f823f214e180431686ad03fe07c40f5820d0476099c27a403f8006374c01f8c63008e03146ab81ff1ba20b742fd8e3900ce121c2ca40c59aae07fc6e882dd0c0218e42b0813704ed011e01f80d10006374c6ab81ff1ba20b7430086390bf618742348261008e08fc1208d3109c23edc662813105d6035c18485610ae615bc23c827904aa08bc089403f8006072c6e94003891600fc0e88d91018a355c0ff8dd105ba000c2fd8e39036e01942b58277025a0eea062c03f08c203120e8c03f08c2071c062cc6301a22b6201fc461047e0bfc062803f05f6375466286970c021ab46ab8203053900fe17f823f1e220bfc05882cf18c600fc11f8fb503a2021454180eb056d0bee3668dcc818b355c17f823f1f6e33141678c6305f604d417f823f1f6e33146e883f50c0617a410080c50b8a373a17fc2cf18c634c412082fb838e3642167c4a10102102214ec61f0b3d09566df8dd101320a720c1c3631e39053e11a88fe825f060c3d8407d850604ba00cc7b30e8e01f43d987470efe124c0dc838b068a0d1c00587110392006428b84be80330d740a7814104aa0c4c00c80550f1605ba0a7c151029e20ac4a98969102e247a12ac2551e4d0af610081f319350956086803b001609541a480ac845308a449988a1045a24ba114c229114a089c4514229846608a44a242ab80161eda150c3231ad909b621084230b3640b2107c38b041d09262988b9b164d091623084aa842f023425b8e3d1d79075604683670c0d067613e8ef482ff115c2768a1282cb17ac7624157a00e3f020a4c1650492055c352412f81ca015a080c93507aa24f2034c503161e0a043bc405181aa052201ac5c300d2190c43680e103220a1c0458051048a00d2034c3751c6219a201ac0350bbe01a201ac5c30bd601a471885e30c861ad401a886c80d30dd43344035850e064404580e102fe08cc0ce803500d218540ea83750b8612040098513094e1d4423986130c1e18e42e98277090a04bc1e88100833b170c1ba85dd0c7a1abc77b886d0902004c041819d166105fe1ba808b0b863d420a2c17f10f904ce06a8070823306e408a40b390fe2a141ec8a5304720af203ac4b70b823c92031cb531e4e16b40b7403780c605141c440098232386470b82fb05da37cc6c6839f01f6085c6418009027e02bc1fa8133059d002608c8e191c2e0bec1768df3054e0bd4706839f03ee002c01b801b01aa002421e807502f636f42c0826c8013013c1d2800880eb00dc08c8e191c2e0bec17a8e0d05da37cc00d896d073e04346848473054e36341558dff054203ec005804f042e320c177803d087a01d468c85ab091a17ec300869b0c5a13445f080b300010bee10b8c831c320a9c1608d08842f00dc055813f1b1a0a9c0fb820105a904666f08e17042e386201bc0611c320bec6f080371b1a342408c8e1685f73634170839f1c2e0a9c6f98e1905de13e435186a91c6a18141fa813f1a12058c31842ef88c24152173c25d0ece156209ec13d03690b6e02385a085b33dd473742d783ee0b52123c47108b6091a162c36f0ef50b0e0c883750ada16347344125817e098409241a180160a4c01c808503410af618b8a88856f3c8c76442a792061c5c022428f86fa2bc2146c361070103fe07f8700849b140c126428b80562ee2077c01f01dd)))) (q (q (ReplayFast.packedGroup 6 0x360c304819f041a2564692404980b2017417c8d691afa362c02282f501c235cc01e8cfb01ca11b41d481fd0066012419e8c0f0cbe38d430286a30352189409381d10a4e0a2a024c1fd006635a467d8049053e35f46c5804505ea0e8c03d8d83022e058c05380650ba1039602e8d7d1b16011417a845b00120a9c0d584f903fa1a8c71a816301c9038607080f900ba362c0708d7d008a0bd4079839f01fa00240fb82a70356051403c81fc81fb00f439a40f380ba33ec6be8d8b008a0bd46b4833f0cbe38d430286a30c4a149c153846d01e60ea40d481270516074207cc05d1b1633ec6be804505ea116c17c8d69067e197c71a86050d46189415381a701e700cc0a140e5874a360a070c05d004619dc1928c4e805f01746c58cfb08e6008c1d482a7008a19dc627802f073e35a4176821a81270b540498a69045e020c497407980f210f40cd82650f1101e60b980ad00f205ec28581b1000e07342128282813b213c0728933030a027419e8a030246020c07980e101fa281a079c10701cb039450380f31ea60ffc50040f3813a0cf416a812301e603e4461809d1406213c75585991d7e3f0418081750cce1d7a079c84f140602741b480f9118628047f086910cf20f6403a8301067a048c090817507d5039642780f91186062c04e800714063df450085c1022a0b541ec8075054a0c9c0ea409d9406213c1ba89fb012602747d48a0108020ffc503814d01750276392809d01f24224072409d813a213c3928a0714063d4c09d409d909e27e44618a0314020f5c0794093812627e416a8a03109e260c045876105961ad446185e301f224cc0c280830139024e04982d513f6213c17081531186062c11881611402023c4fe89830116027c2ef85dd0cf218540aa416185aa024c4fd8153118608c445f82e11fc21a4434786790c2a17fc4fe8155877218ac501884f20f2260a049c9fb05aa024c0aa88c3008a0f641e98a01011e27f20aac09302a703e40aa8107910a2802049c2d51406213c4fc8107118603e404981851265041e23f85bb07b6041c35b86cb20fe218a083c5e50bde0ecc0b08106812703e449982d513f2024c50185bb109e020c0a98a030952109450340939406024c50040f9836203e20bac38d072e3a044fe41539df6260a09dc8971265048e4278a0313fe27ec18186650d5e048c1638a068247213c4ff8a0313f60c0c1f98a010cd617947be807d126503f6046851c81f303e44fc8293038e046a07cca0101f20b8406a819709ee117207cc84f1402280c079c0270116260a070c0e10e4a0b52070c007109e172474588c31406154c77980e113f612ec4fc82cb130503862e48e8b118601ac4fe83d30a1a03847be884f011a0da425b8eff02ce39c429b8301071a0eda072c9331402100c50340cf8b22118a05bc38b016d02ee28185c7161e15f203ec18500f902d60b98256812b27ac1f0409383020dda00bc37d02762aca00ac54d0b9a061c049400f82160dec799400b802e09d47a981b4800f06e40e4803f002a070c005800f01fa07dc16a80950142261442880070b7606247be8934812b00540e1800b001e03f404a805b03620154091842501c9025600781f7002a0b5405a804507b6230c40888cf012a22b205ac2d5083e3ccc08580950596230a00ac00f001605d2007c1b90016003c00a84ad08d209a401f800b0ae6173c0b4821f084a22fc04cc1cb003100563c8803f1ea611a42588491001612540e4825901ca072c21f81b90caa19ec24780151ee21bc406f80190e820794132835a802b00fc26e8790801f0ea4007400b801600540f684410872070c0f489590392094405a8153013102d6005801503da10e4223844103d2054c12281b91ee205ec21c81c303920b9a00ac0b1016a06e401f834f16a5002e0dc800b002a02ec2cd82251d9203cc79386f10761005600a81f1007e059c0b4816b044a168c0d981ef0386072412e40bb8b9e00fa00ac03f1dfe05a4112851f0029002e01f84dd09c23ca442e838500160056291801481330eac0ec83ae804f0df4013906c807f033c0dc8805039203e40dc86f1048206e41c58805007e02ec04c88dc84831e440dc86f108d230a40dc838b04820b8a05bc1c7016d02a605481fc830f0644418400b8016061a056c00b015909f6005873684f3002c15f42658016099213bc00b0ff904a6005812884eb002c148417b801605ea134c00b05d1096e00586e881b3002c06c425580161b8a122c00b0b1d0906005850880f7002c03d401580160052078c00b01e108f6005839c8477002c2cb421580161622103c00b08a104be3d88233025d07ee0e3832c83a30af438141a5999e178417282f319a1037e02b80de830f11a479485db042905f60fd8d2481672a2c05988f8824b09344db40a1824a2a0405083f314f9044e2818112824b069454485c908420494527817d12ce2a1c0d28a89084a408c0c386450bc60d7443d80831dee26ea0d2c1a502fb028453e8f7d07f22a22092cf5312ce02841fd8a7c814304945448725149e07440928a891efa259c05088f500d629d454381d71419049605081d100d629d443d81a51ea6293c47a8a8707a616d40708239040e04940be40a183a206c40504207950e16d447a818b149e408c436816582ca19020e8ca4f03a2081c54482711419081e0e8826110f6) (q (ReplayFast.packedGroup 6 0x79c6e540218f3e0274009805d00a20084467801310b6028c13080a50d2638c4334898c814b0b5422283d50142046c200893e81470b547e883d50142100449f80958502046a010c02105aa0146009803f00a2093402ec3ff145d014600983f3144100862998013944e00d442c809d0322004c5058095119a008413080a705aa11fc099898b127a022c28980831db900860098a0b10b202740c88a270b860a6432186b100421c9405282d48043289c0098095119a0e2c01a803f1456017420283f91b5e24f450f81c71b95004e42c809d0322289c2e180510532190c35880211456004c4c54021813a21640c88a270b86014414c86450bc600d401082810faa24f2010ca27013a170c051803510b202ec3df81331316008449e40518146098402880bb00c21efa028c2610e9204cc02888cc814f098405d8749083209aa052c7611315028e05180c3144e0b5401a8859008a092c37280ed1df224f404e80830995028e01f80450186008c50582f30e4a01746c54095931621645058a27006a02743bd82d50e4a007a028c09d144e21640c580fb01861efc0bb80511c62190c75b826101760aa43a44051813a216451380350cd2262a01ac3750f3e0d7401a89eb104d00d6012840510bd00ae4498025006a00ac7a986d68057027425c8191005612a47968e6909ba3d4c114402b813a009429388d309ba27b4116867f1e5e0a34015808f142900d604e85c3004a12e401a808b10da2f4c7b386450952020c193863b12861d7c444837f142900d6408885f031a12a42c3401f813a170c00f90890a4e1a6404e81910116170c25c838b006a2f4c77d86d304c20204028807f92860ffc49e4035817a0cd4001401f811612e400f8033100a00d42bd84d700b900d604e8805006a2f4c505826107fe02ec0554033803e022c25c8025013a00cc01a8a0f1e5a3d4c49a403586f60ecc368904a80670274012801f0a4e022c2bd837b0766177430a843f1ce600ae25480351439007e39288d307fe3cb44668f5311410046008801f16a6085403c810e804b10940128503006622fc03f802b044101fe21280250a0600cc45f8eff02d2001c78c82248067030c2e48033000e01fc00c849d038e086436e407f804a00cc003819d2066140c2128221117d00ce01285070c21009600385c90b9e05ac01985790a9e15442c08e2b094610947be81c7037e00941d0839f012900962e485cf02d605a40b3885d1d260f1416882d3004a0d1412d807f0eb20ad4638409586b60c4c0ae8415075d00ce2e485790a9e128c42e838502da0e8417b82b10251000606180af0372039415380a900660b8407382fd0912000417c80a31c2a0294053837501920dc404a8858814f030c17081b9054e0be417e8489014608da052c0c701c2015a051c52b098a091c6f740018186039429782e10372039c17c852d1be202a401981b7015e08741e380a3014e02942fd8e0f000218742738d07020211da073c0af01ce14b429786531bbd039e05780e70a56194c6ed40e7815e1b7a072c0c3015e0b5a070c1c7046d033601182ad03f63522061c4af004502d6011845f1d4607f2054c1fd027e02a42968ce0815702ac47c8099150a422452980b5151608d450740b581322a1405588f90fb2294c43f80a10e1e19142f18099150a02ac47c81b10faa25aa055c0ab14a608cc50740ab941e001c43f80a114a61c3c07d8b53004602ac3c080b5017e03340e387c2816b008c15680fb0c8a178c32085eb03fa133c03180810e6502ae07d8b53141e026454280ab03fa05bc7938199023e104a055c0fb01322a1405f80c112d6066408f89df08263eb204cc09901561e3c04c80a110fe106c2ff8149004e022c4df40b38a960a3a04cc41b0afe026420d803f10fe02841be8ef9052602f407380e9047a083a04cc41b151602d404c815f016603dc2008ef912d502d618880ab937e02842e0887f06fa064c25c808b14a6186419d8e68813321fc050837d151613c43498e31032628dc4df4091831a1dda039c3db07dd019e30d811c80bb28ac2548a26809322cc0d0891c805f04bc3d8814f11c5008e00d8023025a01b400c40238036008c0178c43038e35140e08d0f0132357c0ef856b03ea347467a849d094a01cc6a9804903fa08140f08ffb021208fc6ac85fb05762cea024c0b10eb602aa017c01b01020062011c01b0046000c6ae8091014213140038d5e804706e4194401b805e006c011832f005d008e1508d7b08aa01140118d7f009207f401980670212017405a80a7025502d66bd86030bfa17a42e980c309f203ec1cf8d6280bb07f4236852700ba192410280b480bb149c2368b851a3e017405ac28b00ad019e09683e109c5017609a82051ff604aa024c6e1004735ec22a80450a521594011804300ce3522011c4eb03fa1cc438e401b85fa008c00d867700ba01240a08fb3074a10dc13c83131fd602d47ac813d1e2d012602e8023005e19dc0a3402f80ba03846b98049004609e4017407b841207f2024c05d1afa362c02282f501c235cc024807b009e0e7c07281fd0356002423685bf1c8a0a4c20e8c4e81cb00f402e80f280f7017467d803d1ad201ec02a80e503fa03ce1d480bd02821b9c00482a702fa0b52072c05d1afa362c02282f5007a06ac39a800880f701746be8d8b008a0bd45a980e50746) (ReplayFast.packedGroup 6 0x100449689db000a3ac4322860d011a02ac03088bd012614641f989d11e823f0c12f82cd0ab603c2046c3ff136a3ac4322860d1092276c200892d06fa001420d8793011a22f204bc4031239023603080d50db6000c1c581e2800b001404640939092272c1e6906c803f024c4d18097000a267c04e891b036222c44d085bb106e265c11c878d13321dd44cd808f003e267204ec097080a269204bc9a10126268c41b8025133e064c0148997000608d41bb80611331024e04987251349024e0498025134a10147a9891a81270ffc4cf408d87fe2772043c0bb006300a4200892b050204ca014c41f000602340438031012616f445983d91fc2038c348868f132617ac3328029123a04dc08181391d4e03744d589a70a4a26c436789a905723c2a046c08d012700a4200892a811b00a404385330802227a043c3730061001601883ff136a276c04380050005021e1ff89b50062276c1be8533117a0f5403080aa810b1004496403180621004412407f87aa1522018c847000620e411a819507fe2124422841b007e0ddc5938031050220ec3208085010e056c78c86c504fa13ac60c883e80f722f4202889e80ef3ccc1be826d0f7d01d60578044801f003c3a5405f842601dc1a0405d807e1602029c38b081101460678248806b0b8407a4033808e3372017c8fb08ea1c42015c20103b90086057807b1b1900760f58002802f256428a40138026203c00b84051045005e012881d002610044074013802e01a40094017803a004e41180170025007600b881d1042207c2e0847d102a063c59386410d8a007440c81cf1e8a13ac140815a803b005c40e8eb307e6206a00bc017004a208c001881f102a3d4c41084a90ad9005e0128823103e12a47a98f3300062054138858d0566032a009c3ff1039001611a83168007027400b801d0b860014010801300060094387886d0f0a08b426e81bc802f0074010800500660b540158775002d00ae32285e3080a000c0128013000a007401a802b1285005e010878505aa00742e180050026005c001801f005d00ce32285e3000a004c00b8003004a00cc4a1807d1f522852019c0170006172c32186b1000a00740098405058e3d5449b402f9272023c49b4021802e000c012802100c2234a015c0831dee2642010c013113a018400b401d802600740014013802e000c0bc8012803f06440b2829a8027000c0d880250026234c0108a148027000c0d88013003e2844254802e803f007c0028159003e16e40028191000606c400982d511520a5c320867907f2288400181b1119e3aac035859902ae286200fc0030362005c012801f14222854254802f0056261a017c005142200d40c8802f1cd212e44c3401f800606c4012801f11a600860018025145e00143ba828d05aa08b426e89ec803f099c0028261000606c400b8025003e14444fa8775051a0b54116802b09ba260200fc00303323aac2cc8020802f007c0018025002e014416a90890066264200fc05105aa005c0018025000a014c00f84051231014e028801305a900ce0028033000501460028017006a000c012805101561dec23f88d303620174001802500a2005c055847f002e001401a8003004a06443a7899080a3005c002803503220144029847f09520312029c017000a01444c285c300a621b2028c527000a005c01a8191000600941398051126a06c43a5857b0fc62612028c005002e00d400180250ef611fc02881b100bb3d7c098405184c2001400b80070322076c45640178142005c16a8051119e0b140024051800606c400ec93f004a212a00bc003004a28bc009893f04e600142dc8191131a022c43686450bc6224c04f40139ea6000a002c003004a217c00980031ea6000c012885f000a20440d88013880a209a002c2d510b6000c012885f0b6e03ec003809d1e660a1c00b8013104e1b5c00e83fd0c8218f442b86c500d621541e9850d20ea3d140028db48027005c001809d004a217c0cc8eab0b32004c133884d004310ec7414013813a0b5413f80fb1e66027416a885b006a004a00bc0fb1e66027416a885b006a098413f801305aa000c04e826104fe190433c802510be209c14183fd10ae01ac80c8854802701cc4288003036220440c6802510be216c0bc835710a5000e00180170026209a00bc00310ed004e0018013002e01a41ff885e802f0b5400180171022008401a80130a66027200bc021000620d425c82d5002603ec04e8195051217cc4284003804200d4009809d00a2017416a853300060a040188081002e04cc45640318ff200a2001c013004200d404e805d05aa017c00b84b90006064c200833b0f4a39a401885ff0125017e2008918802f170425c808b051e186400b85e30a5e1ad404b405d80a200fc034808c80070cf41c380510026064c010803500ba017c034800300fe01d418f82a480bb014401f805d011b09340d6405d804200d404e801303260b5402e807f00ea0c9c152407f8026008401a809d05aa01742e0807f064a085a03fc08d0a5e1aea02ec08d0b82186400b852f06c90146009840100fe014402e80a30042027438786430d6219142f1803500261704059405d802601741ff894280bb0294130805c814b02740098193004200d475b86450bc619a4051c01307fe264202ec09d00260ffc46980d3045a0aa44f640518222))) (q (ReplayFast.packedGroup 6 0x340e6800b0032000c0ff80df0e95002e793804f0076018c7ea800303ee30a405c800b0a0a13fc28b860b1d1a00dc4028d2a801f2d4c00b800f0382071c595805f0039003e0038ddd0ede069c3018651002a3f54003800304021d2c0078709034a1bac01640179faa2d4c01980071bba1dbc0d386030ca2005c00ac023002a011200bcb53000e000c10080350b9613742a08017005e1d0201ac805071600b2019c0390382071c59580b904260072015c1ff005500c621581f880530e2c4028046803f0b7c7a482c8802b0a54665401398720ce46964005802600c44d98005004a26d400184ef003e26c42db8839002a22cc20f818b1c8600a2018c013000a00944da8031080a2472018cf53000900a601489aa803f004c05f8015000a00944da813700ce007a014c06b003f0fe44d640158026001407d8049004a10144da400580260054014801f000a0a04019401f802a004c0148725136a007c13d8096805300541ff8013002a26d405d802900620354019c401123900c600a8013136a02ec014803100e22472018c013006200544da8003007e0fdc2c089ad145a07aa018c013136a00d40408015017600a4009803f0b0213ac2838f190062264c07580ff0446094c2ae40318026005400180bb006200a44d8883906fa064c01f820d0a1e08ac0288633134e00cc4d5405188fe2f6201ac015002601444c980350bfe26aa01ac0bb002600c44d8883906fa00d2028c015017600a40098003006226c441c837d032600fc106822b06ee269c01989ab006b0f2c04d40338aaa0e6474d8e950376081c155824e802b26bc009c03300261e14001805505e219043628015006a00940288825125624b43c686ef123e248c04787751241014601980130f0a0154178805100b6211c41d836d00e5016e01a8025002600cc02a805b13ba1e34055405b806a00cc009878500aa0bc432085eb00060dd425483f901ae273c4de806b0c7e2722028c0350066004c3c2805500a2211c14681791381014601a80250066004c3c28055031a0144424835702f220f2028c0350066004c3c28055000601444f5835d0952035a028c035004a00cc009878500aa0a340bc89c2806b00cc00980fb00b6015402888430f1a26e43c280c2802b00cc009878500aa0bc432285e30be203ec02d818d000609bc060801510860dd40418ea50f350056019802500ba00940098003018200cc3c2805505e219042f581d7080a21244e58105137e023c14689c2802700cc009801500b622dc012807a802b004c00a807d006a00940018055104a24b40348061123d00d60098015000601f420280251092015411a803480fb0094019892b00bb10144ee401580660054028c9d50062001200ac0130006005402880610802247a028c003002608d402a8843124e00d638786450bc60dd43ea4015846a005401980550b860b8423f803520221914306807f10860dec02884eb00d2021404180b700b900d6412820b124d004e001803300aa004c0d8807d010a0a040438235011211fc01a4087810e2752044c033036201f404282810d4e02244db83f31371022601981b100fa0254042c00513ad01f60d88003006601541ff89d5108601a403089b88027000c0198055083e004c45d805b116e009445e84a9058501a60c8837b0119016e0148004806700cc1ff807d006601a400f841900b6212445e83790466000a03ec033083600fc03e8113010a0ffc4964085880200ca03ec0330e4a007a02dc033083600fc02d807d123e100c04c83f7024901f602d803300d20ffc055403380fa00cc0448842806701f402a84a900b606441ba8085007e0e2c001827117a636bc2c681c706a20f9c1048032810b01f4202805b010a3d4c48f408580fa1c947a9908900f6015420283750b86000c11983f9012224941e8806b124501f602d872500aa01f442489d70156064475b837b0c8a178c3ea8f53125901f613080bb13ae3d4c13080bb0261016e049800300b602ec0dc805500fa01847a988b713ae08cc13884a91a9d01f60498055010a064402d80bb02623adc32186b100fa275c20280da8127030c02d80bb003e000c1198c291cfa024c28d8fc9089e03bc03088bd0806389444f80d904ee0542049c0030466089c03088ae810b0214421805b0176024a044cf53011102162e5805b017621242028eab1049016e08c805b003e09ec1ff808481270ffc424405b84c20464170852700b63d4c03e884901131014412407d80aa170c43686430d6201f449682c71f52248203ec0550b8621b432285e3080a01f47d489c280b7098402a89d710861da4254819106ea031482b858d096612d41a8817f0005015602a89db0e4a01544ed802513a6016c14084011251016e02a89db004a274c014805b026624a202dc9d900aa276c01289d3108a0dcc02a89db004a274c001823504de00fc1fb8fd9139a0f2c78c86a1138d0156202892900b6015445c8f5313b2000c79f86410d8a1bbc4e3806b07f2273202dc3ff13a5015604989950ac2027400289d300c2015402d8e8b0b36022204ec0930db62652049c0610ac221140c880a1012600144ec89d30a1e06c449480030c5e0ff41e789cd00d6271a049d0890ac2024c494840313a5024e20c81b1003e274a046c47f09de08d4028401f803e0ffc4da808d04c6000a046c3ff136a) (q (ReplayFast.packedGroup 4 0xbf4005800100860184001810b00ee2352000c2fd0006030c10081f303720004068800c8017001400381f71cfa071c02c83a905fa000c061820103e606e4005800d83a23074199865c801707dc39283a305fa00f4857825502e209ec7df8443166500160038061001e002c0018007018607fc002810b11aa3ccc2ff808b002a003411087bf0b820df4013844b00dd00560018211035e09ec27e400f8016001c0fb8527038e000c06181f305c2003446e8d3518760b04677400d848606ba005c1c70ede001c0dc80c3000637740d386030ca20804170800b055e33242978cc680171dbc6ee81a70bfa174c005801f0a71002e6118cc905823212003c007055a002c007800700060ab400d80fd015d001e005800d021a001c1f2823a8023000c01181ff03e634a2003c00b001a001c03c8052801f01e4014400d801600340e380030056068c036400d8ede002c0038003038a01046ee81a70bf6180c71c8651001a066c0088535001e25640f581d1037e00540d88025050608fc05680650ea100560e9833b1869003e00180af004201d401180b50672052a006c007000600d4402838b04020814066400b80062d4c00582ad073e006c7f581ff03e60804026804b00ae04f4057846d0306087c0188c9719260bb43a0400b800e003c0318f27009e) (ReplayFast.packedGroup 2 0x6001c0618001005607fc02b82e100b2001400488dd0021002602c81af016209da002c003018607fc02b82030372001462f800906723662002c003018600ac01d81ff00ae07cc0dc8483000a004c00840059f6e17e43054001800e030c0e38005055a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23372 : (runProg 6 (evenMask 217) (s23372,get4 s23372 0) p23372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h46 h68 h82 h84 h86 h88 h90 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s23372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1302 18),(R (R Z5538 u90 90) u96 96),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u46 (R u38 Z2363 38) 46),(R (R Z6679 u108 108) u116 116),(R u46 (R u38 Z2363 38) 46),(R u46 (R u38 Z2363 38) 46)⟩,⟨Z3493,(R Z7818 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z247,(R Z4877 u72 72),Z247,Z247⟩,⟨(R u86 Z1546 86),(R Z5783 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2668,(R Z7035 u116 116),Z2668,Z2668⟩,Z3729⟩,⟨⟨(R Z587 u4 4),Z5042,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1871,Z6096,Z1871,Z1871⟩,⟨(R u106 Z2997 106),(R Z7355 u83 83),(R u106 Z2997 106),(R u106 Z2997 106)⟩,(R Z4032 u72 72)⟩,⟨⟨Z758,(R (R Z5418 u87 87) u90 90),Z758,Z758⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6467 u92 92),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R Z3228 u110 110),(R (R Z7673 u92 92) u108 108),(R Z3228 u110 110),(R Z3228 u110 110)⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4749 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5578 u90 90) u120 120),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6890,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3564⟩,⟨⟨(R (R Z379 u4 4) u24 24),(R Z4907 u90 90),(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5835 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,(R Z7108 u92 92),Z2753,Z2753⟩,Z3774⟩,⟨⟨(R u79 Z648 79),(R Z5094 u87 87),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u38 Z1931 38),Z6147,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3061 127),(R (R Z7573 u92 92) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4098⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5451 u87 87) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2135,Z6543,Z2135,Z2135⟩,⟨(R u127 Z3252 127),(R Z7702 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4808 u72 72) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1452,(R Z5659 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z6971 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3616⟩,⟨⟨Z471,(R Z4967 u90 90),Z471,Z471⟩,⟨Z1788,Z6031,Z1788,Z1788⟩,⟨Z2860,Z7128,Z2860,Z2860⟩,Z3849⟩,⟨⟨Z708,(R Z5113 u90 90),Z708,Z708⟩,⟨Z2001,(R (R Z6283 u83 83) u116 116),Z2001,Z2001⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z7631 u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩,Z4152⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z5486 u87 87),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2237 u108 108),(R Z6590 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3272 63),(R Z7736 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R (R Z4827 u72 72) u96 96),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1500,(R Z5746 u96 96),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6993,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3661⟩,⟨⟨(R u15 Z519 15),(R Z5002 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1818,Z6071,Z1818,Z1818⟩,⟨(R u113 Z2947 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩,⟨⟨(R u15 Z735 15),Z5151,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z2033 38),Z6407,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3177,(R Z7651 u92 92),Z3177,Z3177⟩,(R Z4330 u87 87)⟩,⟨⟨(R Z1260 u17 17),(R (R Z5510 u90 90) u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2295,Z6626,Z2295,Z2295⟩,⟨Z3395,Z7768,Z3395,Z3395⟩,Z4680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4726 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u18 Z1308 18),(R Z5545 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2401,(R Z6686 u108 108),Z2401,Z2401⟩,⟨Z3505,(R Z7826 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4889 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5787 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7067 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3747⟩,⟨⟨(R Z591 u4 4),Z5046,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1912,(R Z6106 u83 83),Z1912,Z1912⟩,⟨(R Z3013 u90 90),(R Z7397 u83 83),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R Z4042 u72 72)⟩,⟨⟨(R u15 Z762 15),(R (R Z5426 u87 87) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6494,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u63 Z3235 63),(R (R Z7681 u92 92) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R Z4410 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4757 u72 72) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1397,(R Z5582 u90 90),Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R Z6896 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3578⟩,⟨⟨(R u1 Z420 1),Z4915,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5856,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u38 Z2767 38),(R (R Z7113 u92 92) u108 108),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3800⟩,⟨⟨(R u79 Z659 79),(R (R Z5099 u87 87) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z6159 u116 116),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z3085,Z7578,Z3085,Z3085⟩,Z4108⟩,⟨⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R Z5456 u87 87) u96 96),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u106 Z2182 106),(R Z6558 u116 116),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3257 127),Z7712,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4498⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4812 u72 72) u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1465,Z5671,Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R Z6976 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩,⟨⟨(R Z484 u42 42),(R Z4973 u90 90),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1797,Z6050,Z1797,Z1797⟩,⟨(R Z2882 u24 24),(R Z7134 u116 116),(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3863⟩,⟨⟨Z718,Z5126,Z718,Z718⟩,⟨Z2007,(R Z6291 u83 83),Z2007,Z2007⟩,⟨(R u63 Z3128 63),(R Z7636 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4172⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z5497 u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2247,Z6599,Z2247,Z2247⟩,⟨(R u127 Z3293 127),(R Z7745 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4576⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4845 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1506,(R (R Z5750 u96 96) u120 120),Z1506,Z1506⟩,⟨(R u113 Z2572 113),(R Z7006 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3686⟩,⟨⟨(R u79 Z543 79),(R Z5008 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1823,Z6076,Z1823,Z1823⟩,⟨Z2961,(R Z7171 u116 116),Z2961,Z2961⟩,Z3967⟩,⟨⟨(R u79 Z743 79),Z5155,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2040,(R Z6430 u108 108),Z2040,Z2040⟩,⟨(R u46 Z3196 46),(R Z7658 u92 92),(R u46 Z3196 46),(R u46 Z3196 46)⟩,(R Z4355 u87 87)⟩,⟨⟨(R Z1282 u90 90),(R (R Z5518 u90 90) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2342 u110 110),(R Z6635 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3418,(R Z7779 u116 116),Z3418,Z3418⟩,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4737 u72 72) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1349,(R (R Z5563 u90 90) u120 120),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6706 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3521,Z7842,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z341 79),(R Z4893 u72 72),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5825 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2731 113),Z7097,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩,⟨⟨Z618,Z5052,Z618,Z618⟩,⟨(R Z1920 u102 102),(R Z6122 u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3031 63),(R (R Z7429 u92 92) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4064 u87 87)⟩,⟨⟨(R u15 Z766 15),(R (R Z5430 u87 87) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2105 u42 42),(R Z6514 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3241 63),Z7690,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4764 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1404,(R Z5586 u90 90),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R Z6921 u83 83),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3591⟩,⟨⟨(R u65 Z440 65),(R Z4954 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u106 Z1752 106),(R Z5860 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7118,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3829⟩,⟨⟨Z688,(R Z5103 u90 90),Z688,Z688⟩,⟨(R u46 (R u38 Z1939 38) 46),(R Z6242 u83 83),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z3093,Z7590,Z3093,Z3093⟩,Z4118⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R (R Z5461 u87 87) u96 96) u120 120),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),Z6564,(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R u127 Z3263 127),Z7717,(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4508⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4816 u72 72) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1478,(R Z5715 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2540 113),(R Z6981 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3639⟩,⟨⟨(R u106 Z492 106),(R Z4977 u90 90),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1808,Z6059,Z1808,Z1808⟩,⟨Z2912,(R Z7142 u116 116),Z2912,Z2912⟩,Z3874⟩,⟨⟨(R Z722 u110 110),Z5137,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2019,Z6316,Z2019,Z2019⟩,⟨(R u127 Z3152 127),(R Z7642 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4182⟩,⟨⟨Z1142,(R Z5502 u87 87),Z1142,Z1142⟩,⟨Z2251,(R Z6611 u108 108),Z2251,Z2251⟩,⟨Z3319,(R Z7751 u116 116),Z3319,Z3319⟩,Z4630⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4857 u72 72) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1513,Z5774,Z1513,Z1513⟩,⟨(R u49 Z2597 49),Z7014,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3701⟩,⟨⟨(R u79 Z551 79),Z5015,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1830,(R Z6082 u108 108),Z1830,Z1830⟩,⟨(R Z2986 u42 42),(R Z7331 u83 83),(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u79 Z747 79),Z5179,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z2044 38),Z6446,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z3210,(R (R Z7664 u92 92) u116 116),Z3210,Z3210⟩,(R Z4364 u87 87)⟩,⟨⟨Z1287,(R Z5522 u90 90),Z1287,Z1287⟩,⟨Z2347,Z6648,Z2347,Z2347⟩,⟨Z3456,(R Z7795 u116 116),Z3456,Z3456⟩,(R Z4698 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4745 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1357,(R (R Z5574 u90 90) u120 120),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6712,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3542,(R Z7852 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z4898 u72 72) u120 120),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1630 u24 24),Z5830,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R Z7104 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3764⟩,⟨⟨(R u15 Z634 15),(R (R Z5088 u87 87) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u46 (R u38 Z1926 38) 46),Z6135,(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨(R u127 Z3050 127),Z7488,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4072⟩,⟨⟨(R u79 Z788 79),(R Z5444 u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2112 106),Z6535,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3248 127),Z7696,(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4450⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1413,(R Z5607 u96 96),Z1413,Z1413⟩,⟨(R u113 Z2527 113),Z6960,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3602⟩,⟨⟨(R u65 Z449 65),(R (R Z4963 u87 87) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z7123 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3842⟩,⟨⟨Z692,(R Z5109 u90 90),Z692,Z692⟩,⟨(R u38 Z1943 38),(R Z6255 u83 83),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3097,Z7604,Z3097,Z3097⟩,Z4138⟩,⟨⟨(R u86 Z1057 86),(R Z5469 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2214,Z6572,Z2214,Z2214⟩,⟨(R u63 Z3268 63),(R Z7730 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4530 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R (R Z4822 u72 72) u90 90),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1495,(R Z5738 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z6987 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3645⟩,⟨⟨(R u106 Z503 106),Z4987,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1813,Z6066,Z1813,Z1813⟩,⟨(R u49 Z2932 49),Z7151,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩,⟨⟨(R u15 Z728 15),(R (R Z5145 u96 96) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2028,Z6346,Z2028,Z2028⟩,⟨(R u127 Z3163 127),(R Z7646 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4314 u87 87) u90 90)⟩,⟨⟨Z1236,(R (R Z5506 u87 87) u120 120),Z1236,Z1236⟩,⟨Z2261,(R Z6620 u116 116),Z2261,Z2261⟩,⟨Z3326,(R (R Z7760 u108 108) u116 116),Z3326,Z3326⟩,Z4644⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4864 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1526 u22 22),Z5778,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2632 113),Z7020,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3719⟩,⟨⟨Z562,Z5020,Z562,Z562⟩,⟨(R u68 Z1848 68),(R Z6091 u116 116),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2990 u42 42),(R (R (R Z7338 u83 83) u92 92) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,(R Z4010 u72 72)⟩,⟨⟨(R u79 Z751 79),(R Z5187 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2048,(R Z6454 u92 92),Z2048,Z2048⟩,⟨(R Z3224 u110 110),(R (R Z7668 u92 92) u108 108),(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R (R Z4378 u90 90) u96 96)⟩,⟨⟨(R u18 Z1296 18),(R (R Z5532 u90 90) u96 96),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u46 (R u38 Z2356 38) 46),(R Z6663 u116 116),(R u46 (R u38 Z2356 38) 46),(R u46 (R u38 Z2356 38) 46)⟩,⟨Z3467,Z7802,Z3467,Z3467⟩,Z4708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4718,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z1303 18),(R (R (R Z5539 u90 90) u96 96) u120 120),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u46 Z2364 46),(R Z6682 u108 108),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3495,Z7822,Z3495,Z3495⟩⟩,⟨⟨(R u38 Z262 38),(R Z4879 u72 72),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5784,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2670 u20 20),Z7036,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3742⟩,⟨⟨Z588,Z5043,Z588,Z588⟩,⟨(R u38 Z1873 38),Z6098,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u106 Z3003 106),(R (R Z7380 u83 83) u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5420 u87 87) u90 90) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z6474 u92 92) u108 108),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R Z3229 u110 110),(R Z7676 u92 92),(R Z3229 u110 110),(R Z3229 u110 110)⟩,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4750 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1390 u92 92),(R Z5579 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6891,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3566⟩,⟨⟨Z406,Z4908,Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5853,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2755,(R Z7109 u92 92),Z2755,Z2755⟩,Z3793⟩,⟨⟨(R u79 Z656 79),(R Z5096 u87 87),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u46 (R u38 Z1932 38) 46),(R Z6150 u108 108),(R u46 (R u38 Z1932 38) 46),(R u46 (R u38 Z1932 38) 46)⟩,⟨(R u127 Z3062 127),(R (R Z7575 u92 92) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4100⟩,⟨⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R Z5452 u87 87),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 Z2170 106),Z6546,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3253 127),Z7703,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4809 u72 72) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1454,(R (R Z5660 u96 96) u120 120),Z1454,Z1454⟩,⟨(R u113 Z2532 113),(R Z6972 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3617⟩,⟨⟨(R Z481 u42 42),(R (R Z4968 u90 90) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1789,(R Z6039 u83 83),Z1789,Z1789⟩,⟨Z2870,Z7129,Z2870,Z2870⟩,Z3854⟩,⟨⟨Z709,(R Z5114 u90 90),Z709,Z709⟩,⟨Z2002,(R Z6287 u83 83),Z2002,Z2002⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z7632,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,Z4158⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z5487 u87 87),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2238 u108 108),(R Z6591 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3273 63),(R Z7738 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R Z4833 u72 72),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1501,(R (R Z5747 u96 96) u120 120),Z1501,Z1501⟩,⟨(R u49 Z2549 49),Z6994,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3665⟩,⟨⟨(R u15 Z530 15),(R Z5004 u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1819,Z6072,Z1819,Z1819⟩,⟨(R u113 Z2953 113),(R Z7165 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3886⟩,⟨⟨(R u15 Z737 15),Z5152,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z2034 38),Z6410,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3182,(R Z7653 u92 92),Z3182,Z3182⟩,(R Z4346 u87 87)⟩,⟨⟨Z1273,(R Z5511 u90 90),Z1273,Z1273⟩,⟨(R u46 Z2300 46),Z6627,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3397,(R Z7771 u108 108),Z3397,Z3397⟩,(R Z4682 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z4730,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1311,(R Z5547 u90 90),Z1311,Z1311⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6687 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3506,(R Z7831 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z308 15),(R Z4890 u72 72),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5788,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R Z7070 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3749⟩,⟨⟨(R u68 Z593 68),Z5049,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1917,Z6110,Z1917,Z1917⟩,⟨Z3018,(R Z7411 u92 92),Z3018,Z3018⟩,(R Z4046 u72 72)⟩,⟨⟨(R u15 Z763 15),(R (R Z5427 u87 87) u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6495,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3237 63),(R (R Z7685 u92 92) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4414 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4758 u72 72),Z35,Z35⟩,⟨Z1398,(R Z5583 u90 90),Z1398,Z1398⟩,⟨(R u49 Z2510 49),(R Z6898 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3579⟩,⟨⟨(R u1 Z426 1),Z4919,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5857 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2775 u22 22),(R (R Z7115 u92 92) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3813⟩,⟨⟨(R u79 Z660 79),(R Z5100 u87 87),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1936 38),Z6162,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3086,Z7581,Z3086,Z3086⟩,(R Z4110 u120 120)⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z5458 u87 87) u96 96),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),(R Z6559 u116 116),(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3258 127),(R Z7713 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩,Z4500⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4813 u72 72) u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1467,Z5704,Z1467,Z1467⟩,⟨(R u113 Z2536 113),(R (R Z6977 u92 92) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3632⟩,⟨⟨(R Z485 u42 42),(R Z4974 u90 90),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1798,Z6051,Z1798,Z1798⟩,⟨(R Z2883 u24 24),Z7135,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3864⟩,⟨⟨(R Z719 u110 110),(R Z5127 u96 96),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2010,Z6310,Z2010,Z2010⟩,⟨(R u63 Z3137 63),(R (R Z7638 u92 92) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4174⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z5498 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2248,Z6603,Z2248,Z2248⟩,⟨(R u127 Z3296 127),Z7746,(R u127 Z3296 127),(R u127 Z3296 127)⟩,Z4584⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4853 u72 72) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1507,(R Z5752 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2573 113),Z7009,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3688⟩,⟨⟨(R u79 Z544 79),(R (R Z5009 u96 96) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1824,Z6078,Z1824,Z1824⟩,⟨Z2965,Z7172,Z2965,Z2965⟩,(R Z3974 u72 72)⟩,⟨⟨(R u79 Z744 79),Z5156,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z2041 38),(R Z6431 u108 108),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u46 Z3197 46),(R Z7659 u92 92),(R u46 Z3197 46),(R u46 Z3197 46)⟩,(R Z4356 u87 87)⟩,⟨⟨(R Z1283 u90 90),(R Z5519 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2343 u110 110),(R Z6642 u116 116),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3434,Z7781,Z3434,Z3434⟩,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4738 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1350,(R Z5564 u90 90),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6707 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3522,(R (R Z7846 u108 108) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z344 79),(R Z4894 u72 72),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1627 u24 24),Z5826,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2732 113),Z7098,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3761⟩,⟨⟨(R u15 Z621 15),Z5053,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1922 u102 102),Z6126,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3037 63),(R Z7433 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4066 u90 90)⟩,⟨⟨(R u15 Z767 15),(R (R Z5432 u87 87) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2107 u42 42),(R Z6522 u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3242 63),Z7691,(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4422⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4767 u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1406,(R Z5598 u96 96),Z1406,Z1406⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6925 u83 83),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3596⟩,⟨⟨(R u65 Z441 65),(R (R Z4955 u87 87) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u106 Z1753 106),(R Z5863 u120 120),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u63 Z2808 63),Z7119,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3830⟩,⟨⟨(R u46 Z689 46),(R (R Z5104 u90 90) u96 96),(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u38 Z1940 38),(R (R Z6246 u83 83) u92 92),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z3094,(R Z7592 u108 108),Z3094,Z3094⟩,Z4120⟩,⟨⟨Z1023,(R (R Z5462 u87 87) u96 96),Z1023,Z1023⟩,⟨Z2189,Z6566,Z2189,Z2189⟩,⟨Z3264,(R (R Z7724 u108 108) u116 116),Z3264,Z3264⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4818 u72 72) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1479,(R Z5716 u96 96),Z1479,Z1479⟩,⟨Z2541,Z6982,Z2541,Z2541⟩,Z3641⟩,⟨⟨Z496,(R Z4978 u90 90),Z496,Z496⟩,⟨Z1809,Z6062,Z1809,Z1809⟩,⟨(R u49 Z2920 49),Z7144,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3875⟩,⟨⟨(R Z723 u110 110),(R Z5138 u96 96),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z2024,Z6326,Z2024,Z2024⟩,⟨(R u127 Z3153 127),(R Z7643 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4184⟩,⟨⟨(R Z1153 u24 24),(R (R Z5503 u87 87) u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2252,(R Z6612 u108 108),Z2252,Z2252⟩,⟨Z3320,Z7752,Z3320,Z3320⟩,Z4634⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4858 u72 72) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1516,Z5775,Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z7016,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3703⟩,⟨⟨(R u79 Z555 79),Z5017,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1832,(R Z6083 u108 108),Z1832,Z1832⟩,⟨Z2987,(R (R Z7332 u83 83) u92 92),Z2987,Z2987⟩,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z748 79),Z5181,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z2045 38),(R Z6450 u92 92),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3214,(R Z7665 u92 92),Z3214,Z3214⟩,(R Z4366 u87 87)⟩,⟨⟨(R u18 Z1290 18),(R Z5528 u90 90),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u46 (R u38 Z2350 38) 46),Z6651,(R u46 (R u38 Z2350 38) 46),(R u46 (R u38 Z2350 38) 46)⟩,⟨Z3460,Z7796,Z3460,Z3460⟩,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4746 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1361,(R Z5575 u90 90),Z1361,Z1361⟩,⟨Z2454,(R Z6885 u83 83),Z2454,Z2454⟩,Z3553⟩,⟨⟨(R (R Z376 u4 4) u24 24),(R Z4899 u72 72),(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R Z1631 u24 24),Z5831,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2744 113),Z7105,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u79 Z645 79),(R Z5090 u87 87),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u38 Z1927 38),Z6140,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z3051 127),(R Z7567 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4076⟩,⟨⟨(R u79 Z791 79),(R Z5446 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2113 106),Z6538,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3249 127),Z7697,(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4456⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4803 u72 72) u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1416 u20 20),Z5615,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u113 Z2528 113),Z6961,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3613⟩,⟨⟨(R u65 Z452 65),(R Z4964 u87 87),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1770,(R Z5869 u120 120),Z1770,Z1770⟩,⟨(R u63 Z2826 63),(R Z7125 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3843⟩,⟨⟨Z702,(R Z5110 u90 90),Z702,Z702⟩,⟨(R u46 (R u38 Z1944 38) 46),(R Z6270 u83 83),(R u46 (R u38 Z1944 38) 46),(R u46 (R u38 Z1944 38) 46)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7611,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,Z4142⟩,⟨⟨(R u86 Z1058 86),(R (R Z5470 u87 87) u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2229,Z6575,Z2229,Z2229⟩,⟨(R u63 Z3269 63),(R Z7731 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4534 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1496,(R Z5739 u96 96),Z1496,Z1496⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6989 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3647⟩,⟨⟨(R Z506 u90 90),Z4989,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1814,Z6067,Z1814,Z1814⟩,⟨(R u113 Z2940 113),(R Z7153 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3882⟩,⟨⟨(R u15 Z730 15),(R Z5146 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,Z6348,Z2029,Z2029⟩,⟨(R u127 Z3164 127),(R (R Z7647 u92 92) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4318 u87 87)⟩,⟨⟨(R Z1256 u17 17),(R (R Z5507 u87 87) u120 120),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2262,Z6622,Z2262,Z2262⟩,⟨Z3328,(R Z7762 u108 108),Z3328,Z3328⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4865 u72 72) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u86 Z1534 86),Z5779,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2634 113),Z7021,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3721⟩,⟨⟨Z565,Z5031,Z565,Z565⟩,⟨(R u68 Z1851 68),(R Z6092 u116 116),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2991 u42 42),(R (R Z7341 u83 83) u92 92),(R Z2991 u42 42),(R Z2991 u42 42)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u79 Z752 79),Z5189,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2049,(R Z6455 u92 92),Z2049,Z2049⟩,⟨Z3225,(R (R Z7670 u92 92) u116 116),Z3225,Z3225⟩,(R Z4382 u90 90)⟩,⟨⟨(R u18 Z1297 18),(R (R Z5534 u90 90) u96 96),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u46 (R u38 Z2357 38) 46),Z6668,(R u46 (R u38 Z2357 38) 46),(R u46 (R u38 Z2357 38) 46)⟩,⟨Z3488,(R (R Z7809 u108 108) u116 116),Z3488,Z3488⟩,(R Z4710 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4720,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1305 18),(R (R Z5540 u90 90) u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R u46 (R u38 Z2368 38) 46),(R Z6683 u108 108),(R u46 (R u38 Z2368 38) 46),(R u46 (R u38 Z2368 38) 46)⟩,⟨Z3496,(R (R Z7824 u108 108) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4880 u72 72) u120 120),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1553,Z5785,Z1553,Z1553⟩,⟨(R Z2671 u20 20),(R Z7058 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3745⟩,⟨⟨(R Z589 u4 4),(R Z5044 u120 120),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1897,Z6099,Z1897,Z1897⟩,⟨(R u106 Z3005 106),(R Z7382 u83 83),(R u106 Z3005 106),(R u106 Z3005 106)⟩,(R Z4036 u72 72)⟩,⟨⟨(R u15 Z760 15),(R (R Z5421 u87 87) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R Z6482 u92 92) u116 116),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3233 63),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4406 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4753 u72 72) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z5580 u90 90),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6893,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3574⟩,⟨⟨(R u1 Z414 1),(R Z4910 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5854 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2764,(R Z7110 u92 92),Z2764,Z2764⟩,Z3794⟩,⟨⟨(R u79 Z657 79),(R Z5097 u87 87),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z6151 u108 108),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨(R u127 Z3063 127),(R Z7576 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4104⟩,⟨⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R Z5453 u87 87),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 Z2171 106),Z6547,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3254 127),(R Z7707 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4810 u72 72) u87 87) u120 120),Z88,Z88⟩,⟨Z1455,(R Z5661 u96 96),Z1455,Z1455⟩,⟨(R u113 Z2533 113),(R Z6974 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3618⟩,⟨⟨(R Z482 u42 42),(R Z4969 u90 90),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1791,Z6042,Z1791,Z1791⟩,⟨Z2871,Z7130,Z2871,Z2871⟩,Z3860⟩,⟨⟨Z711,(R Z5116 u96 96),Z711,Z711⟩,⟨Z2004,(R Z6288 u83 83),Z2004,Z2004⟩,⟨Z3124,(R Z7633 u92 92),Z3124,Z3124⟩,Z4168⟩,⟨⟨(R u86 Z1112 86),(R Z5495 u87 87),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2240 u108 108),Z6595,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3274 63),Z7741,(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4568⟩⟩,⟨⟨⟨Z194,(R Z4836 u72 72),Z194,Z194⟩,⟨Z1503,(R Z5748 u96 96),Z1503,Z1503⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6996 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3680⟩,⟨⟨(R u15 Z531 15),(R Z5006 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1820,Z6074,Z1820,Z1820⟩,⟨(R u113 Z2956 113),(R Z7166 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3923⟩,⟨⟨(R u15 Z741 15),Z5153,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2038,Z6411,Z2038,Z2038⟩,⟨(R u46 Z3194 46),(R (R Z7655 u92 92) u108 108),(R u46 Z3194 46),(R u46 Z3194 46)⟩,(R Z4350 u87 87)⟩,⟨⟨Z1277,(R Z5516 u90 90),Z1277,Z1277⟩,⟨Z2338,Z6628,Z2338,Z2338⟩,⟨Z3399,(R Z7773 u116 116),Z3399,Z3399⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4732,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1341,(R (R Z5548 u90 90) u120 120),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6703 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3517,Z7832,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4891 u72 72) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5823,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),(R Z7095 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨(R u68 Z602 68),Z5050,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R Z1918 u102 102),Z6112,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3024 63),(R Z7423 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4048 u72 72)⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5428 u87 87) u90 90) u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,Z6503,Z2083,Z2083⟩,⟨(R u63 Z3238 63),(R Z7687 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4416 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4762 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1400,(R (R Z5584 u90 90) u120 120),Z1400,Z1400⟩,⟨(R u49 Z2511 49),Z6899,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3585⟩,⟨⟨(R u65 Z434 65),(R (R Z4952 u87 87) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z5858,Z1712,Z1712⟩,⟨(R u86 Z2788 86),(R Z7116 u92 92),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3823⟩,⟨⟨Z671,(R Z5101 u87 87),Z671,Z671⟩,⟨(R u38 Z1937 38),Z6164,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z3087,Z7586,Z3087,Z3087⟩,Z4114⟩,⟨⟨Z934,(R (R Z5459 u87 87) u96 96),Z934,Z934⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),Z6562,(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3259 127),(R Z7715 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4814 u72 72) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1470,Z5707,Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R (R Z6979 u92 92) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633⟩,⟨⟨Z486,(R Z4975 u90 90),Z486,Z486⟩,⟨Z1799,(R Z6054 u92 92),Z1799,Z1799⟩,⟨(R Z2884 u24 24),Z7136,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3866⟩,⟨⟨(R Z720 u110 110),(R Z5135 u120 120),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2015,Z6311,Z2015,Z2015⟩,⟨(R u63 Z3140 63),(R (R Z7640 u92 92) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4176⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5500 u87 87) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2249,Z6604,Z2249,Z2249⟩,⟨(R (R Z3316 u96 96) u120 120),Z7748,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩,Z4588⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4854 u72 72) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1510,Z5763,Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z7011 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3697⟩,⟨⟨(R u79 Z545 79),(R Z5010 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1826,Z6079,Z1826,Z1826⟩,⟨Z2972,(R Z7321 u83 83),Z2972,Z2972⟩,(R Z3978 u72 72)⟩,⟨⟨(R u79 Z745 79),Z5167,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z2042 38),(R Z6438 u116 116),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3199,(R Z7660 u92 92),Z3199,Z3199⟩,(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R Z1285 u90 90),(R Z5520 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2344 u110 110),(R Z6643 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3437,(R (R Z7788 u108 108) u116 116),Z3437,Z3437⟩,Z4694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4740 u72 72) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1355,(R Z5565 u90 90),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6710,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3536,(R (R Z7847 u108 108) u116 116),Z3536,Z3536⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4895 u72 72) u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1628 u24 24),Z5828,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2733 113),Z7100,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3762⟩,⟨⟨(R u15 Z622 15),(R Z5054 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1923,Z6130,Z1923,Z1923⟩,⟨(R u127 Z3045 127),Z7446,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4068 u90 90)⟩,⟨⟨(R u15 Z768 15),(R (R Z5440 u87 87) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2108 u42 42),Z6527,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3244 63),(R Z7692 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1407,(R Z5604 u96 96),Z1407,Z1407⟩,⟨(R u113 Z2525 113),Z6933,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3598⟩,⟨⟨(R u65 Z446 65),(R Z4960 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u106 Z1758 106),Z5864,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2811 63),Z7120,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3831⟩,⟨⟨(R u46 Z690 46),(R Z5105 u90 90),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨(R u46 (R u38 Z1941 38) 46),(R Z6251 u83 83),(R u46 (R u38 Z1941 38) 46),(R u46 (R u38 Z1941 38) 46)⟩,⟨Z3095,(R Z7594 u116 116),Z3095,Z3095⟩,(R Z4130 u87 87)⟩,⟨⟨Z1038,(R (R Z5463 u87 87) u96 96),Z1038,Z1038⟩,⟨Z2191,Z6567,Z2191,Z2191⟩,⟨(R u63 Z3265 63),(R Z7725 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),(R (R Z4820 u72 72) u90 90),(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1490,(R Z5727 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6985,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3642⟩,⟨⟨(R u106 Z498 106),(R Z4980 u96 96),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1810,Z6063,Z1810,Z1810⟩,⟨(R u49 Z2921 49),(R Z7149 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3879⟩,⟨⟨(R u15 Z726 15),(R Z5142 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2025,Z6328,Z2025,Z2025⟩,⟨(R u127 Z3154 127),(R Z7644 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4186⟩,⟨⟨(R Z1154 u24 24),(R Z5504 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2259,(R Z6618 u116 116),Z2259,Z2259⟩,⟨Z3324,Z7753,Z3324,Z3324⟩,Z4636⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4862 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1519,(R Z5776 u120 120),Z1519,Z1519⟩,⟨(R u49 Z2609 49),(R Z7017 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3704⟩,⟨⟨(R u79 Z556 79),(R Z5018 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1835,(R Z6084 u108 108),Z1835,Z1835⟩,⟨(R Z2988 u42 42),(R (R Z7333 u83 83) u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z749 79),Z5183,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z2046 38),(R Z6451 u92 92),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3216,(R Z7666 u92 92),Z3216,Z3216⟩,(R Z4370 u90 90)⟩,⟨⟨(R u18 Z1293 18),(R (R Z5529 u90 90) u120 120),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u46 Z2351 46),(R Z6654 u108 108),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3464,(R Z7800 u116 116),Z3464,Z3464⟩,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4747 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1364,(R Z5576 u90 90),Z1364,Z1364⟩,⟨(R u46 Z2465 46),Z6888,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3557⟩,⟨⟨(R Z377 u24 24),(R (R Z4901 u72 72) u120 120),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5832 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),Z7106,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3767⟩,⟨⟨(R u79 Z646 79),(R (R Z5091 u87 87) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u46 (R u38 Z1929 38) 46),Z6143,(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨(R u127 Z3056 127),(R Z7568 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4078 u96 96)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5448 u87 87),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2115 106),Z6539,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3250 127),Z7698,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4805 u72 72) u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1418 u20 20),Z5616,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2529 113),Z6964,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3614⟩,⟨⟨Z455,(R Z4965 u87 87),Z455,Z455⟩,⟨Z1786,Z5915,Z1786,Z1786⟩,⟨(R u127 Z2846 127),Z7126,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3847⟩,⟨⟨Z703,(R Z5111 u90 90),Z703,Z703⟩,⟨Z1977,(R (R Z6274 u83 83) u108 108),Z1977,Z1977⟩,⟨(R (R Z3120 u92 92) u108 108),Z7617,(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩,(R Z4146 u96 96)⟩,⟨⟨(R Z1075 u87 87),(R Z5471 u87 87),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2230,Z6579,Z2230,Z2230⟩,⟨(R u63 Z3270 63),Z7732,(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4538 u96 96)⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R Z4824 u72 72) u90 90),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1497,(R Z5741 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2546 49),Z6990,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3649⟩,⟨⟨Z512,(R Z4991 u96 96),Z512,Z512⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨(R u113 Z2943 113),Z7156,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3883⟩,⟨⟨(R u15 Z731 15),(R Z5147 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2030,(R Z6402 u92 92),Z2030,Z2030⟩,⟨(R u127 Z3165 127),(R (R Z7649 u92 92) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4322 u87 87)⟩,⟨⟨(R Z1257 u17 17),(R Z5508 u87 87),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2263 u42 42),Z6623,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3392,(R Z7766 u116 116),Z3392,Z3392⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4866 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1535 86),(R Z5780 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z7024 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3725⟩,⟨⟨Z581,(R Z5033 u120 120),Z581,Z581⟩,⟨(R u68 Z1857 68),Z6094,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2992,(R (R Z7342 u83 83) u92 92),Z2992,Z2992⟩,(R Z4026 u72 72)⟩,⟨⟨(R u79 Z754 79),(R Z5190 u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2050,(R Z6459 u92 92),Z2050,Z2050⟩,⟨(R Z3226 u110 110),(R Z7671 u92 92),(R Z3226 u110 110),(R Z3226 u110 110)⟩,(R Z4392 u90 90)⟩,⟨⟨Z1298,(R (R Z5536 u90 90) u96 96),Z1298,Z1298⟩,⟨(R u46 Z2358 46),Z6670,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3489,(R Z7816 u116 116),Z3489,Z3489⟩,(R Z4712 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4722 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z1306 18),(R (R Z5541 u90 90) u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u46 (R Z2371 u42 42) 46),(R Z6684 u108 108),(R u46 (R Z2371 u42 42) 46),(R u46 (R Z2371 u42 42) 46)⟩,⟨Z3498,(R Z7825 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u86 Z290 86),(R Z4881 u72 72),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5786 u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z7066 u83 83),Z2700,Z2700⟩,Z3746⟩,⟨⟨(R Z590 u4 4),Z5045,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1911,Z6100,Z1911,Z1911⟩,⟨(R u106 Z3008 106),(R (R Z7396 u83 83) u116 116),(R u106 Z3008 106),(R u106 Z3008 106)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u15 Z761 15),(R (R Z5423 u87 87) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z6490 u92 92),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3234 63),(R (R Z7680 u92 92) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4754 u72 72) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1395,(R (R Z5581 u90 90) u120 120),Z1395,Z1395⟩,⟨(R Z2505 u108 108),Z6894,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3575⟩,⟨⟨(R u1 Z415 1),Z4911,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5855,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2765 38),(R Z7111 u92 92),(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3797⟩,⟨⟨(R u79 Z658 79),(R Z5098 u87 87),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1934 38),(R Z6158 u116 116),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3071,(R Z7577 u92 92),Z3071,Z3071⟩,Z4106⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5454 u87 87) u96 96),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 Z2172 106),(R Z6551 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3256 127),(R Z7709 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4811 u72 72) u87 87),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1464,(R Z5662 u96 96),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R Z6975 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619⟩,⟨⟨(R Z483 u42 42),(R Z4971 u90 90),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1796,Z6043,Z1796,Z1796⟩,⟨(R Z2881 u24 24),(R Z7132 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3861⟩,⟨⟨Z714,Z5125,Z714,Z714⟩,⟨Z2006,(R Z6290 u83 83),Z2006,Z2006⟩,⟨(R u63 Z3127 63),(R Z7635 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4170⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5496 u87 87) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2241,Z6596,Z2241,Z2241⟩,⟨(R u127 Z3291 127),(R Z7743 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4574⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4844 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1504,(R Z5749 u96 96),Z1504,Z1504⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6999,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3684⟩,⟨⟨(R u79 Z539 79),(R Z5007 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1821,Z6075,Z1821,Z1821⟩,⟨(R u113 Z2958 113),(R Z7170 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3931 u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z5154 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2039,Z6415,Z2039,Z2039⟩,⟨Z3195,(R (R Z7657 u92 92) u116 116),Z3195,Z3195⟩,(R Z4354 u87 87)⟩,⟨⟨Z1280,(R Z5517 u90 90),Z1280,Z1280⟩,⟨Z2339,Z6631,Z2339,Z2339⟩,⟨Z3417,(R Z7777 u108 108),Z3417,Z3417⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4733 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1343,(R Z5550 u90 90),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6704 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3519,(R Z7841 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z320 15),(R Z4892 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5824,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),Z7096,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3758⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z5051 u120 120),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1919 u102 102),Z6118,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3025 63),(R Z7424 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4062 u87 87)⟩,⟨⟨(R u15 Z765 15),(R (R Z5429 u87 87) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2104 u42 42),Z6507,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3239 63),Z7688,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4763 u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1401,(R (R Z5585 u90 90) u120 120),Z1401,Z1401⟩,⟨(R u49 Z2515 49),Z6900,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3589⟩,⟨⟨(R u65 Z437 65),(R Z4953 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1736 u42 42),Z5859,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u86 Z2797 86),(R Z7117 u92 92),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3826⟩,⟨⟨Z677,(R Z5102 u90 90),Z677,Z677⟩,⟨(R u46 (R u38 Z1938 38) 46),Z6166,(R u46 (R u38 Z1938 38) 46),(R u46 (R u38 Z1938 38) 46)⟩,⟨Z3091,Z7587,Z3091,Z3091⟩,Z4116⟩,⟨⟨Z935,(R (R Z5460 u87 87) u96 96),Z935,Z935⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z6563,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3261 127),Z7716,(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4506⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1471,(R (R Z5714 u96 96) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z6980 u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3637⟩,⟨⟨(R u106 Z489 106),(R (R Z4976 u90 90) u120 120),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1800,Z6058,Z1800,Z1800⟩,⟨(R Z2885 u24 24),(R Z7140 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3868⟩,⟨⟨(R Z721 u110 110),Z5136,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2016,Z6312,Z2016,Z2016⟩,⟨(R u127 Z3151 127),(R Z7641 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4178 u120 120)⟩,⟨⟨Z1141,(R Z5501 u87 87),Z1141,Z1141⟩,⟨Z2250,Z6608,Z2250,Z2250⟩,⟨Z3318,(R Z7749 u108 108),Z3318,Z3318⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4855 u72 72) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1512,Z5764,Z1512,Z1512⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7013 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3699⟩,⟨⟨(R u79 Z550 79),(R Z5011 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1829,Z6080,Z1829,Z1829⟩,⟨Z2978,(R Z7322 u83 83),Z2978,Z2978⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u79 Z746 79),Z5178,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z2043 38),Z6444,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3208,(R (R Z7662 u92 92) u108 108),Z3208,Z3208⟩,(R Z4362 u87 87)⟩,⟨⟨(R Z1286 u90 90),(R (R Z5521 u90 90) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2345 u110 110),Z6647,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3439,(R Z7790 u108 108),Z3439,Z3439⟩,Z4696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4743 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1356,(R Z5573 u90 90),Z1356,Z1356⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6711,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3540,(R Z7848 u108 108),Z3540,Z3540⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4896 u72 72),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1629,(R Z5829 u120 120),Z1629,Z1629⟩,⟨(R u113 Z2738 113),(R Z7102 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R u15 Z630 15),Z5056,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u38 Z1925 38),Z6131,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z3049 127),Z7473,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4070⟩,⟨⟨(R u79 Z785 79),(R (R Z5443 u87 87) u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2110 106),Z6531,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3247 63),(R Z7694 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4446⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4801 u72 72) u87 87),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1410,(R Z5606 u96 96),Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R Z6959 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3601⟩,⟨⟨(R u65 Z447 65),(R Z4962 u87 87),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1761 u102 102),Z5865,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2814 63),Z7121,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3832⟩,⟨⟨(R u46 Z691 46),(R Z5107 u90 90),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z6254 u83 83),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3096,Z7596,Z3096,Z3096⟩,(R Z4134 u90 90)⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R Z5468 u87 87),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2212,Z6571,Z2212,Z2212⟩,⟨(R u63 Z3266 63),(R Z7726 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R Z4522 u96 96)⟩⟩,⟨⟨⟨(R u68 Z176 68),(R (R Z4821 u72 72) u90 90),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1494,(R Z5730 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z6986,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3644⟩,⟨⟨(R u106 Z500 106),Z4981,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1812,Z6064,Z1812,Z1812⟩,⟨(R u49 Z2927 49),Z7150,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3880⟩,⟨⟨(R u15 Z727 15),(R Z5144 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2027,(R Z6338 u116 116),Z2027,Z2027⟩,⟨(R u127 Z3162 127),(R Z7645 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4188⟩,⟨⟨Z1235,(R Z5505 u87 87),Z1235,Z1235⟩,⟨Z2260,(R Z6619 u116 116),Z2260,Z2260⟩,⟨Z3325,(R Z7754 u108 108),Z3325,Z3325⟩,(R Z4638 u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4863 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1525 u22 22),Z5777,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2610 49),(R Z7019 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3706⟩,⟨⟨(R u79 Z557 79),Z5019,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1845,(R Z6090 u116 116),Z1845,Z1845⟩,⟨(R Z2989 u42 42),(R (R Z7336 u83 83) u92 92),(R Z2989 u42 42),(R Z2989 u42 42)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z750 79),Z5186,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2047,(R Z6452 u92 92),Z2047,Z2047⟩,⟨Z3221,(R Z7667 u92 92),Z3221,Z3221⟩,(R Z4374 u90 90)⟩,⟨⟨Z1295,(R Z5531 u90 90),Z1295,Z1295⟩,⟨(R u46 Z2352 46),(R Z6662 u116 116),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3465,Z7801,Z3465,Z3465⟩,Z4706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4748 u72 72) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5577 u90 90),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2479,(R Z6889 u92 92),Z2479,Z2479⟩,Z3559⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z4906 u87 87),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5833,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2750,(R Z7107 u92 92),Z2750,Z2750⟩,Z3773⟩,⟨⟨(R u79 Z647 79),(R Z5092 u87 87),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u38 Z1930 38),Z6146,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3057 127),(R Z7571 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4092⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5450 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2116 106),Z6540,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3251 127),(R Z7700 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4807 u72 72) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1447,(R Z5653 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6970,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3615⟩,⟨⟨Z459,(R Z4966 u90 90),Z459,Z459⟩,⟨Z1787,Z6030,Z1787,Z1787⟩,⟨(R u127 Z2849 127),Z7127,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3848⟩,⟨⟨Z705,(R (R Z5112 u90 90) u120 120),Z705,Z705⟩,⟨Z1978,(R (R Z6275 u83 83) u108 108),Z1978,Z1978⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),(R Z7626 u108 108),(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,Z4150⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z5472 u87 87),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2236 u108 108),(R Z6583 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3271 63),Z7734,(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4542 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4825 u72 72) u90 90),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1499,(R Z5745 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2547 49),Z6991,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3651⟩,⟨⟨(R u15 Z518 15),Z5001,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1817,Z6070,Z1817,Z1817⟩,⟨(R u113 Z2946 113),Z7157,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3884⟩,⟨⟨(R u15 Z732 15),Z5149,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z2032 38),Z6406,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u127 Z3166 127),(R Z7650 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R Z1259 u17 17),(R Z5509 u90 90),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2264 u42 42),Z6624,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3394,(R Z7767 u116 116),Z3394,Z3394⟩,Z4678⟩⟩,⟨⟨⟨Z244,(R Z4867 u72 72),Z244,Z244⟩,⟨Z1536,Z5781,Z1536,Z1536⟩,⟨Z2664,(R (R Z7028 u108 108) u116 116),Z2664,Z2664⟩,Z3726⟩,⟨⟨(R Z586 u4 4),Z5034,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6095,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u106 Z2994 106),(R Z7343 u83 83),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u79 Z757 79),Z5192,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2061,(R Z6466 u92 92),Z2061,Z2061⟩,⟨(R Z3227 u110 110),(R Z7672 u92 92),(R Z3227 u110 110),(R Z3227 u110 110)⟩,(R Z4398 u90 90)⟩,⟨⟨(R u18 Z1299 18),(R (R Z5537 u90 90) u96 96),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u46 (R u38 Z2362 38) 46),(R (R Z6678 u108 108) u116 116),(R u46 (R u38 Z2362 38) 46),(R u46 (R u38 Z2362 38) 46)⟩,⟨Z3491,Z7817,Z3491,Z3491⟩,Z4714⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23372 ok23372)
