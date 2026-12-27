import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def s18403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855419019271705673744) (lf 57349) (lf 57349)) (node (lf 1053937981793255562) (lf 1044943972181205062) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 15101305051) (lf 3408153)) (node (node (lf 5033271307) (lf 927837185984954414) (lf 5033271307) (lf 5033271307)) (node (lf 7010591510958326464662) (lf 9002776794681489833992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15638257831) (lf 3277149)) (node (node (lf 14161207443) (lf 1008923970718318676) (lf 14161207443) (lf 14161207443)) (node (lf 1630345) (lf 9002893894868871446548) (lf 1630345) (lf 1630345)) (lf 141303419347177) (lf 107212585271320)) (node (node (lf 1319067) (lf 1098955282677751820) (lf 1319067) (lf 1319067)) (node (lf 133605361344659) (lf 9002956955159259398182) (lf 133605361344659) (lf 133605361344659)) (lf 2056315) (lf 123158389325908))) (node (node (node (lf 1597587) (lf 8264961083723387158552) (lf 1597587) (lf 1597587)) (node (lf 131403384971407) (lf 129749620613200) (lf 131403384971407) (lf 131403384971407)) (lf 12987084341976450596896) (lf 3162411)) (node (node (lf 1206980094371930122) (lf 1116992771199598646) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12416639129) (lf 1044909887320621064) (lf 12416639129) (lf 12416639129)) (lf 7315742795) (lf 3309933)) (node (node (lf 3691192343) (lf 8855446081551400173658) (lf 3691192343) (lf 3691192343)) (node (lf 14698504331) (lf 7231871364596804927524) (lf 14698504331) (lf 14698504331)) (lf 16577880275) (lf 95668450885678)) (node (node (lf 6509830173) (lf 882810541331480612) (lf 6509830173) (lf 6509830173)) (node (lf 1761367) (lf 9002902928456405270596) (lf 1761367) (lf 1761367)) (lf 1007711) (lf 131954482577520))) (node (node (node (lf 13221568645) (lf 8855401009271242670104) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357025861650) (lf 1099005867393450088) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1990887) (lf 3227973)) (node (node (lf 13892722831) (lf 113258019799104) (lf 13892722831) (lf 13892722831)) (node (lf 581699) (lf 828739302619283468) (lf 581699) (lf 581699)) (lf 1639371844329750628) (lf 3391869)) (node (node (lf 10330428900450345598984) (lf 860278797419986952) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1695823) (lf 7305793448880598712356) (lf 1695823) (lf 1695823)) (lf 2023543) (lf 13086752826)) (node (node (lf 1466531) (lf 1098968476817285156) (lf 1466531) (lf 1466531)) (node (lf 51133398278219) (lf 9002956972751445442630) (lf 51133398278219) (lf 51133398278219)) (lf 2105473) (lf 783705503892357136))) (node (node (node (lf 13355835527) (lf 1080977167783411740) (lf 13355835527) (lf 13355835527)) (node (lf 1515669) (lf 7231862342004387381256) (lf 1515669) (lf 1515669)) (lf 7852564517) (lf 3260753)) (node (node (lf 88520417976457) (lf 981897974504915022) (lf 88520417976457) (lf 88520417976457)) (node (lf 47834057990151) (lf 9002758786880050085908) (lf 47834057990151) (lf 47834057990151)) (lf 16175194343) (lf 107212047859728)) (node (node (lf 6107127819) (lf 666609717040283660) (lf 6107127819) (lf 6107127819)) (node (lf 1513262256791076880) (lf 9003001990056021557284) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 13872528070710259515496) (lf 131948912074816)) (node (node (lf 3825524745) (lf 1062950674377728056) (lf 3825524745) (lf 3825524745)) (lf 9224371956933029675162) (lf 3219847) (lf 1080943082922835984)))) (node (node (node (node (lf 90119) (lf 9150666003643397701648) (lf 90119) (lf 90119)) (node (lf 1400973) (lf 111057050402890) (lf 1400973) (lf 1400973)) (lf 778331) (lf 3391773)) (node (node (lf 5033385995) (lf 1080959575597252654) (lf 5033385995) (lf 5033385995)) (node (lf 9076653868811560468630) (lf 828737103596027912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1908841) (lf 3440993)) (node (node (lf 1220629) (lf 119855089664084) (lf 1220629) (lf 1220629)) (node (lf 15637979273) (lf 9002920916466635718676) (lf 15637979273) (lf 15637979273)) (lf 140753663541480) (lf 113262784528412)) (node (node (lf 1826977) (lf 882786897200971796) (lf 1826977) (lf 1826977)) (node (lf 1089990970752647314) (lf 7231952437086679138354) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8255135803) (lf 981902379597906006))) (node (node (node (lf 1409359877) (lf 1008889885857677336) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176664227982) (lf 1044950569250971730) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 876645) (lf 3309875)) (node (node (lf 1155211) (lf 8265123229802647207990) (lf 1155211) (lf 1155211)) (node (lf 136351858475160) (lf 9002956938666584981512) (lf 136351858475160) (lf 136351858475160)) (lf 16040960235) (lf 3482023)) (node (node (lf 10268893319) (lf 9150666047623862812768) (lf 10268893319) (lf 10268893319)) (node (lf 13624713357) (lf 7231889378995314442276) (lf 13624713357) (lf 13624713357)) (lf 16309182643) (lf 963877534318641198)) (node (node (lf 4362346513) (lf 909832139095752740) (lf 4362346513) (lf 4362346513)) (node (lf 14430134471) (lf 1044942872669454404) (lf 14430134471) (lf 14430134471)) (lf 2105591) (lf 7600743184681767469072))) (node (node (node (lf 7231862348606289805445) (lf 9150593950447406153752) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 133602945163411) (lf 7231754255613330292744) (lf 133602945163411) (lf 133602945163411)) (lf 1925315) (lf 3162439)) (node (node (lf 13892706439) (lf 981902372551442496) (lf 13892706439) (lf 13892706439)) (node (lf 1630403) (lf 9002893890470824935436) (lf 1630403) (lf 1630403)) (lf 16175177963) (lf 3539325)) (node (node (lf 10268893321) (lf 891787499385962504) (lf 10268893321) (lf 10268893321)) (node (lf 131405532717199) (lf 8117450188125295378468) (lf 131405532717199) (lf 131405532717199)) (lf 7986798647) (lf 119859854393402)) (node (node (lf 1368103) (lf 1044957720237375526) (lf 1368103) (lf 1368103)) (node (lf 50033349713947) (lf 9003002010946742485066) (lf 50033349713947) (lf 50033349713947)) (lf 8658067521) (lf 8264925050528321617936))) (node (node (node (lf 1677860873) (lf 123151745450012) (lf 1677860873) (lf 1677860873)) (node (lf 2007205) (lf 8117306057544056471560) (lf 2007205) (lf 2007205)) (lf 15638241477) (lf 3227987)) (node (node (lf 87970662170760) (lf 8043744299713359953998) (lf 87970662170760) (lf 87970662170760)) (node (lf 12027736546106338197510) (lf 7305739396888977145876) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943791) (lf 1080953530431176720)) (node (node (lf 119857170497674) (lf 860288693293219852) (lf 119857170497674) (lf 119857170497674)) (node (lf 1728595) (lf 6789167522324991524902) (lf 1728595) (lf 1728595)) (lf 13872528070710125199416) (lf 113255335444515)) (node (node (lf 3825508361) (lf 945863680263340100) (lf 3825508361) (lf 3825508361)) (lf 53332555817045) (lf 3326211) (lf 7896134284241535614992)))) (node (node (node (node (lf 1204357) (lf 1008889885857382424) (lf 1204357) (lf 1204357)) (node (lf 15906152589) (lf 1044957722653294666) (lf 15906152589) (lf 15906152589)) (lf 1827035) (lf 3408159)) (node (node (lf 13624254603) (lf 8265105211006091182126) (lf 13624254603) (lf 13624254603)) (node (lf 66524816023607) (lf 9002839845076273135624) (lf 66524816023607) (lf 66524816023607)) (lf 16712016103) (lf 3539297)) (node (node (lf 83418980732527781374738436) (lf 131949717749844) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 50033081278475) (lf 8117513229723985657876) (lf 50033081278475) (lf 50033081278475)) (lf 7852679219) (lf 123156241842204)) (node (node (lf 1564823) (lf 990873288258060308) (lf 1564823) (lf 1564823)) (node (lf 51132995624981) (lf 8560172056890246201400) (lf 51132995624981) (lf 51132995624981)) (lf 68727329366109) (lf 1117012567442522202))) (node (node (node (lf 2483134469) (lf 7896134288639582126104) (lf 2483134469) (lf 2483134469)) (node (lf 7583834159) (lf 1044956066809110620) (lf 7583834159) (lf 7583834159)) (lf 876579) (lf 3350935)) (node (node (lf 3154255887) (lf 131948912050234) (lf 3154255887) (lf 3154255887)) (node (lf 516155) (lf 7231790286609372577804) (lf 516155) (lf 516155)) (lf 16040943819) (lf 3252619)) (node (node (lf 12282159239) (lf 127556167467103) (lf 12282159239) (lf 12282159239)) (node (lf 15906611397) (lf 9002776810074652622884) (lf 15906611397) (lf 15906611397)) (lf 68727597867109) (lf 107214061666350)) (node (node (lf 123156108083344) (lf 945846088077295652) (lf 123156108083344) (lf 123156108083344)) (node (lf 1843415) (lf 8560235113882099269700) (lf 1843415) (lf 1843415)) (lf 2056439) (lf 684626316519211024))) (node (node (node (lf 2617368583) (lf 95661806960668) (lf 2617368583) (lf 2617368583)) (node (lf 12416606357) (lf 7231790284410349322248) (lf 12416606357) (lf 12416606357)) (lf 1876069) (lf 3195211)) (node (node (lf 44531361898505) (lf 1008926169741606976) (lf 44531361898505) (lf 44531361898505)) (node (lf 1459221260487139394) (lf 738671708118220820) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1957999) (lf 3506559)) (node (node (lf 10268876937) (lf 990866691188293640) (lf 10268876937) (lf 10268876937)) (node (lf 1071978770998050958) (lf 990882084149657636) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712130743) (lf 13087244346)) (node (node (lf 1035927981531652258) (lf 1044940128319766570) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 138003542139091) (lf 1099008059235991632) (lf 138003542139091) (lf 138003542139091)) (lf 8657969249) (lf 819734301314039824))) (node (node (node (lf 9731907717) (lf 1008923970718318620) (lf 9731907717) (lf 9731907717)) (node (lf 1499191) (lf 6789149491433807593480) (lf 1499191) (lf 1499191)) (lf 15906676901) (lf 3490135)) (node (node (lf 3422724115) (lf 963883578277150798) (lf 3422724115) (lf 3422724115)) (node (lf 13893165191) (lf 8117396136133673811988) (lf 13893165191) (lf 13893165191)) (lf 1974385) (lf 878297595049787416)) (node (node (lf 10478164982626875817996) (lf 76972189941772) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438020456222141603906) (lf 7305739406784581795878) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141303956283625) (lf 1008919579315667022)) (node (node (lf 860217) (lf 1044957722250641476) (lf 860217) (lf 860217)) (lf 51133398294557) (lf 3260685) (lf 981863889644453904)))) (node (node (node (node (lf 1204359) (lf 8855220865286147522584) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 120952655151184) (lf 3154468903) (lf 3154468903)) (lf 70925010313297) (lf 3178789)) (node (node (lf 13624500363) (lf 927841584031465526) (lf 13624500363) (lf 13624500363)) (node (lf 4362543129) (lf 8707745983091911983112) (lf 4362543129) (lf 4362543129)) (lf 1117024664621465828) (lf 3178861)) (node (node (lf 10268876947) (lf 981902374833176662) (lf 10268876947) (lf 10268876947)) (node (lf 14698537163) (lf 9003001981259928535060) (lf 14698537163) (lf 14698537163)) (lf 16577896691) (lf 13087244316)) (node (node (lf 8191210140627507527822) (lf 1044957719029415956) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327672045637) (lf 8560235107285029503032) (lf 64327672045637) (lf 64327672045637)) (lf 14020102025499227553884) (lf 1117015865977405536))) (node (node (node (lf 4630814725) (lf 1008889885857841176) (lf 4630814725) (lf 4630814725)) (node (lf 925713) (lf 1099000919389798492) (lf 925713) (lf 925713)) (lf 1990885) (lf 3522881)) (node (node (lf 5301985295) (lf 963883575726948416) (lf 5301985295) (lf 5301985295)) (node (lf 1564847) (lf 7231862344203410636812) (lf 1564847) (lf 1564847)) (lf 15772246187) (lf 3539321)) (node (node (lf 1253401) (lf 860268901815189512) (lf 1253401) (lf 1253401)) (node (lf 129757137682628) (lf 7748461263454904713252) (lf 129757137682628) (lf 129757137682628)) (lf 13724936101522781798484) (lf 107214598209590)) (node (node (lf 417827) (lf 1044925280483532836) (lf 417827) (lf 417827)) (node (lf 2040033) (lf 8707908145663846449220) (lf 2040033) (lf 2040033)) (lf 2023615) (lf 79170474573840))) (node (node (node (lf 10134560903) (lf 131948912050204) (lf 10134560903) (lf 10134560903)) (node (lf 2007219) (lf 9002677715489687502856) (lf 2007219) (lf 2007219)) (lf 7852630117) (lf 3342667)) (node (node (lf 44532435656713) (lf 123153624596544) (lf 44532435656713) (lf 44532435656713)) (node (lf 11953940565910645915652) (lf 9002749779680795328532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449927759) (lf 136352529055779)) (node (node (lf 12416393353) (lf 1044957718224109576) (lf 12416393353) (lf 12416393353)) (node (lf 53331750412305) (lf 8117513238520078680100) (lf 53331750412305) (lf 53331750412305)) (lf 16577781943) (lf 119859854393408)) (node (node (lf 319525) (lf 1044957721042681906) (lf 319525) (lf 319525)) (lf 138003407855819) (lf 17248952545) (lf 927820693310537744))) (node (node (node (lf 1138699) (lf 1080987063388209180) (lf 1138699) (lf 1138699)) (node (lf 135802102669479) (lf 6789167505832317108232) (lf 135802102669479) (lf 135802102669479)) (lf 7047274567) (lf 3490139)) (node (node (lf 10134659219) (lf 1008919574550937678) (lf 10134659219) (lf 10134659219)) (node (lf 8486466157489704943750) (lf 882786896194338836) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584194641) (lf 963859940656201752)) (node (node (lf 221199) (lf 1044940126306500620) (lf 221199) (lf 221199)) (node (lf 102158438020456222074355730) (lf 7748515307749944885286) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 17249018089) (lf 119852807913507)) (node (node (lf 10994736874783047434250) (lf 108858027147334) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 68725987057693) (lf 3277077) (lf 8265105194513416765456))))) (node (node (node (node (node (lf 90117) (lf 8855446040869469945872) (lf 90117) (lf 90117)) (node (lf 1400997) (lf 1044957722384859206) (lf 1400997) (lf 1400997)) (lf 15034196186) (lf 3424537)) (node (node (lf 2885804043) (lf 95663149285422) (lf 2885804043) (lf 2885804043)) (node (lf 9076653869361651925158) (lf 7231925392399170682888) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040911015) (lf 3318163)) (node (node (lf 14161240211) (lf 1080981565829988436) (lf 14161240211) (lf 14161240211)) (node (lf 15637995657) (lf 7748524305053594992660) (lf 15637995657) (lf 15637995657)) (lf 1153054011731837160) (lf 107214597963804)) (node (node (lf 1319063) (lf 738671709124853780) (lf 1319063) (lf 1319063)) (node (lf 1089990970954113218) (lf 9003001991155533185062) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8389615707) (lf 131954482479188))) (node (node (node (lf 7158066364012550996100) (lf 9150404799263056248856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855780147877691534) (lf 134148203995216) (lf 855780147877691534) (lf 855780147877691534)) (lf 17248821469) (lf 3309867)) (node (node (lf 1206980094170578948) (lf 9150512902146787754038) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16711622839) (lf 1062924286098538504) (lf 16711622839) (lf 16711622839)) (lf 7315742763) (lf 3342701)) (node (node (lf 5838675991) (lf 9150593986731289870426) (lf 5838675991) (lf 5838675991)) (node (lf 8634058124478159274122) (lf 747687703466000420) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880243) (lf 95662008434734)) (node (node (lf 2214797329) (lf 882795693293994020) (lf 2214797329) (lf 2214797329)) (node (lf 65426781003847) (lf 8117477227315245695044) (lf 65426781003847) (lf 65426781003847)) (lf 974943) (lf 136352529088632))) (node (node (node (lf 10000375941) (lf 8265123213309972791320) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1099008059235991647) (lf 12282388627) (lf 12282388627)) (lf 1892547) (lf 3260741)) (node (node (lf 11745222795) (lf 119852807913536) (lf 11745222795) (lf 11745222795)) (node (lf 614467) (lf 8560117989505461846028) (lf 614467) (lf 614467)) (lf 1639378441600868458) (lf 3416479)) (node (node (lf 10330428900450345582600) (lf 860280996443275272) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 44535523139655) (lf 7453367401470543560740) (lf 44535523139655) (lf 44535523139655)) (lf 8121147479) (lf 113262784528442)) (node (node (lf 1315106069256880132) (lf 860285396503117862) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 67626206978131) (lf 9003002008747719229510) (lf 67626206978131) (lf 67626206978131)) (lf 8658067577) (lf 783705504295010320))) (node (node (node (lf 11208417415) (lf 113258019799068) (lf 11208417415) (lf 11208417415)) (node (lf 2007225) (lf 7305649318299359805448) (lf 2007225) (lf 2007225)) (lf 6778560549) (lf 3293521)) (node (node (lf 720655664502898824) (lf 1008919572671791182) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 56630687883271) (lf 6789167512429386874900) (lf 56630687883271) (lf 56630687883271)) (lf 16175194319) (lf 89619861864464)) (node (node (lf 6107389979) (lf 860277698176778252) (lf 6107389979) (lf 6107389979)) (node (lf 1513271052884099088) (lf 8707908128071660404772) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 13872528070710259515448) (lf 131954482479168)) (node (node (lf 466981) (lf 891820484734795844) (lf 466981) (lf 466981)) (lf 9224371956933029609626) (lf 3227907) (lf 1116971880478670864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080943083728535568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1941675) (lf 945866978798223434) (lf 1941675) (lf 1941675)) (lf 778327) (lf 3490077)) (node (node (lf 5033517067) (lf 1116988373153087534) (lf 5033517067) (lf 5033517067)) (node (lf 1515577) (lf 7748461248061741924360) (lf 1515577) (lf 1515577)) (lf 66528037642341) (lf 3473761)) (node (node (lf 46730922074131) (lf 1080987063388209236) (lf 46730922074131) (lf 46730922074131)) (node (lf 1908873) (lf 945837291111841812) (lf 1908873) (lf 1908873)) (lf 140753663525096) (lf 13086916636)) (node (node (lf 1269911) (lf 891794096455729172) (lf 1269911) (lf 1269911)) (node (lf 8929206034056095482002) (lf 882806687403638840) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739) (lf 1080981571400237142))) (node (node (node (lf 2483101701) (lf 1080947480969347096) (lf 2483101701) (lf 2483101701)) (node (lf 532527) (lf 1044957723190165586) (lf 532527) (lf 532527)) (lf 876647) (lf 3424567)) (node (node (lf 1187981) (lf 9150593966940080570422) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 9003001974662858768392) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16846266603) (lf 3178869)) (node (node (lf 12282175639) (lf 1080987064193646688) (lf 12282175639) (lf 12282175639)) (node (lf 15906611403) (lf 7453250307880231714852) (lf 15906611403) (lf 15906611403)) (lf 9224480056519836713138) (lf 1008913530592428078)) (node (node (lf 6509830161) (lf 909817291058266148) (lf 6509830161) (lf 6509830161)) (node (lf 14430134423) (lf 1062957271447371844) (lf 14430134423) (lf 14430134423)) (lf 2105583) (lf 8264825971336519286800))) (node (node (node (lf 1105927) (lf 1008889887736987672) (lf 1105927) (lf 1105927)) (node (lf 1089971177395601554) (lf 8559919828922833928200) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1990851) (lf 3211591)) (node (node (lf 13892968591) (lf 1008923970718318656) (lf 13892968591) (lf 13892968591)) (node (lf 1663171) (lf 9002956940865608237068) (lf 1663171) (lf 1663171)) (lf 1941739) (lf 3359103)) (node (node (lf 88520954912905) (lf 909801897895477256) (lf 88520954912905) (lf 88520954912905)) (node (lf 131405532684431) (lf 8560172045895129923620) (lf 131405532684431) (lf 131405532684431)) (lf 7986667575) (lf 123158389325882)) (node (node (lf 100617059360903) (lf 1062954526560845862) (lf 100617059360903) (lf 100617059360903)) (node (lf 104576584825608357357961242) (lf 1098993765584617552) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034801) (lf 8855220860888101011472))) (node (node (node (lf 9739988966106397196292) (lf 131948912214044) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2007189) (lf 8560027915313891016712) (lf 2007189) (lf 2007189)) (lf 15638241445) (lf 3277139)) (node (node (lf 87970662154376) (lf 8265105228598277226574) (lf 87970662154376) (lf 87970662154376)) (node (lf 12027736550504384708614) (lf 7453313349478921994260) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16040911055) (lf 1116999919636250640)) (node (node (lf 51129237069845) (lf 882782499154460684) (lf 51129237069845) (lf 51129237069845)) (node (lf 50033618231379) (lf 8560054953404329705510) (lf 50033618231379) (lf 50033618231379)) (lf 16712130805) (lf 113262784577614)) (node (node (lf 7046897701) (lf 990899676537126980) (lf 7046897701) (lf 7046897701)) (lf 68725987057755) (lf 3211529) (lf 8043708236831480463376)))) (node (node (node (node (lf 1335429) (lf 1080947480969052184) (lf 1335429) (lf 1335429)) (node (lf 1941645) (lf 1062960569982378058) (lf 1941645) (lf 1941645)) (lf 1827031) (lf 3440927)) (node (node (lf 11476787339) (lf 8265123225404600696878) (lf 11476787339) (lf 11476787339)) (node (lf 3825655833) (lf 882780299124572168) (lf 3825655833) (lf 3825655833)) (lf 16175145189) (lf 3162467)) (node (node (lf 10182981044251920580612) (lf 8265123247394833252438) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12175328519692063694914) (lf 8560235087493820203028) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8255332435) (lf 123158389325852)) (node (node (lf 1826967) (lf 1004423673115541524) (lf 1826967) (lf 1826967)) (node (lf 64327135158341) (lf 9002893914660080746552) (lf 64327135158341) (lf 64327135158341)) (lf 114852675792889672658419804) (lf 119859854671962))) (node (node (node (lf 4630618117) (lf 8265069170114444247064) (lf 4630618117) (lf 4630618117)) (node (lf 7583686673) (lf 1044957723861254236) (lf 7583686673) (lf 7583686673)) (lf 106994141370981130044981282) (lf 3408193)) (node (node (lf 5301739535) (lf 1008923970718318650) (lf 5301739535) (lf 5301739535)) (node (lf 516151) (lf 7748299120674179547148) (lf 516151) (lf 516151)) (lf 16040943787) (lf 3424633)) (node (node (lf 14429642887) (lf 129755190755423) (lf 14429642887) (lf 14429642887)) (node (lf 14832672909) (lf 6789203550022498926628) (lf 14832672909) (lf 14832672909)) (lf 68727597867093) (lf 107214597996598)) (node (node (lf 303139) (lf 990882084351082532) (lf 303139) (lf 303139)) (node (lf 15101255833) (lf 9002956971651933814852) (lf 15101255833) (lf 15101255833)) (lf 2056431) (lf 783705503086903312))) (node (node (node (lf 4764852231) (lf 1080959575597105180) (lf 4764852231) (lf 4764852231)) (node (lf 16443187379) (lf 7748299118475156291592) (lf 16443187379) (lf 16443187379)) (lf 7315726437) (lf 3244363)) (node (node (lf 1140957193) (lf 1080983764853276736) (lf 1140957193) (lf 1140957193)) (node (lf 1459212463387459588) (lf 7748371182666264117268) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 7584211023) (lf 3539327)) (node (node (lf 12416393365) (lf 1004423672310235144) (lf 12416393365) (lf 12416393365)) (node (lf 1071978770998018190) (lf 1044925280483409956) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16577880279) (lf 113262784528448)) (node (node (lf 1035923583015338118) (lf 1044957720505810986) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510733439131) (lf 9003002015344788996178) (lf 121510733439131) (lf 121510733439131)) (lf 8657838145) (lf 9150404794865009737744))) (node (node (node (lf 10268778629) (lf 1008926169741606940) (lf 10268778629) (lf 10268778629)) (node (lf 31339772796967) (lf 7231871349203642138632) (lf 31339772796967) (lf 31339772796967)) (lf 16443547845) (lf 3359067)) (node (node (lf 5570207763) (lf 8265123242996786741326) (lf 5570207763) (lf 5570207763)) (node (lf 15503909063) (lf 8560117993903508357140) (lf 15503909063) (lf 15503909063)) (lf 62129722695761) (lf 107212584730648)) (node (node (lf 270359) (lf 945832893937762316) (lf 270359) (lf 270359)) (node (lf 102157552558725185994768402) (lf 8560118003799113007142) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 17249018101) (lf 1117005970372755534)) (node (node (lf 860169) (lf 1062957271447494724) (lf 860169) (lf 860169)) (lf 68725718605853) (lf 3293453) (lf 1008885487811330064)))) (node (node (node (node (lf 1335431) (lf 819738699360550936) (lf 1335431) (lf 1335431)) (node (lf 7449468971) (lf 122610311200848) (lf 7449468971) (lf 7449468971)) (lf 12987084341976450695248) (lf 3227941)) (node (node (lf 7453250302387237781643) (lf 100061195796534) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120705081) (lf 9002893888271801679880) (lf 8120705081) (lf 8120705081)) (lf 1925227) (lf 3195245)) (node (node (lf 10268876933) (lf 8855446079352376918102) (lf 10268876933) (lf 10268876933)) (node (lf 15772278987) (lf 9003056024455457079316) (lf 15772278987) (lf 15772278987)) (lf 16846332147) (lf 878301994572759086)) (node (node (lf 2214830105) (lf 1062930883168428052) (lf 2214830105) (lf 2214830105)) (node (lf 51132995510293) (lf 9002956965054864048184) (lf 51132995510293) (lf 51132995510293)) (lf 1056887) (lf 123156242071648))) (node (node (node (lf 9463472261) (lf 1080947480969510936) (lf 9463472261) (lf 9463472261)) (node (lf 7583834129) (lf 1062977062656868447) (lf 7583834129) (lf 7583834129)) (lf 1876163) (lf 3547567)) (node (node (lf 9731956875) (lf 1008919572671742016) (lf 9731956875) (lf 9731956875)) (node (lf 11806492703664705568800) (lf 738667310071709708) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9224444023324234301610) (lf 3187075)) (node (node (lf 31337759285257) (lf 666607518017028104) (lf 31337759285257) (lf 31337759285257)) (node (lf 120959836651660) (lf 8560118002699601379364) (lf 120959836651660) (lf 120959836651660)) (lf 16712114419) (lf 981891933365026870)) (node (node (lf 1351843) (lf 1044957720103157796) (lf 1351843) (lf 1351843)) (node (lf 1843353) (lf 9003056050843736145988) (lf 1843353) (lf 1843353)) (lf 1958111) (lf 1008885487810871312))) (node (node (node (lf 11208302727) (lf 8322023452) (lf 11208302727) (lf 11208302727)) (node (lf 16443138213) (lf 6125057697579801018376) (lf 16443138213) (lf 16443138213)) (lf 7315693637) (lf 3178833)) (node (node (lf 5435957257) (lf 1117024657037197376) (lf 5435957257) (lf 5435957257)) (node (lf 1876165) (lf 6789149498030877360148) (lf 1876165) (lf 1876165)) (lf 7449927727) (lf 107212047613968)) (node (node (lf 6789122479188201341064) (lf 1062924286098661384) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62127843434513) (lf 8560235096289913225252) (lf 62127843434513) (lf 62127843434513)) (lf 16577650871) (lf 123158389325888)) (node (node (lf 466983) (lf 101161445752888) (lf 466983) (lf 466983)) (lf 120410684874907) (lf 141303889133792) (lf 79170474868752))) (node (node (node (lf 1006739467) (lf 123153624596508) (lf 1006739467) (lf 1006739467)) (node (lf 100617327796375) (lf 765686708812726280) (lf 100617327796375) (lf 100617327796375)) (lf 7449927751) (lf 3539291)) (node (node (lf 10403094675) (lf 9150666037728258162766) (lf 10403094675) (lf 10403094675)) (node (lf 1630405) (lf 7748515297854340235284) (lf 1630405) (lf 1630405)) (lf 7584161873) (lf 963877532842246168)) (node (node (lf 778267) (lf 1044912086343999500) (lf 778267) (lf 778267)) (node (lf 133605361377491) (lf 8560172046994641551398) (lf 133605361377491) (lf 133605361377491)) (lf 17249018041) (lf 119859854393428)) (node (node (lf 10994736881380117200906) (lf 945864779774967878) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 68725718556701) (lf 3293461) (lf 8855401004873196158992))))) (node (node (node (node (node (lf 286725) (lf 9150593946049359642640) (lf 286725) (lf 286725)) (node (lf 11476967565) (lf 1062958370959122502) (lf 11476967565) (lf 11476967565)) (lf 1826911) (lf 3490073)) (node (node (lf 5033287691) (lf 963865983540789294) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651925142) (lf 7231952413996934955016) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577781927) (lf 3375457)) (node (node (lf 14161436819) (lf 1008926169741606996) (lf 14161436819) (lf 14161436819)) (node (lf 1908933) (lf 9002902902068126203924) (lf 1908933) (lf 1908933)) (lf 132507124990184) (lf 13086703644)) (node (node (lf 1319055) (lf 860278798225293332) (lf 1319055) (lf 1319055)) (node (lf 981902380672499858) (lf 8707908129171172032550) (lf 981902380672499858) (lf 981902380672499858)) (lf 8389615675) (lf 136352529055828))) (node (node (node (lf 1089541) (lf 927825091357048856) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 990907373118521426) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101304993) (lf 3326251)) (node (node (lf 1206980094371930116) (lf 8043744286519220420662) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 136901614297241) (lf 1098953083654373384) (lf 136901614297241) (lf 136901614297241)) (lf 7449960491) (lf 3285391)) (node (node (lf 5838921751) (lf 1008926171620704346) (lf 5838921751) (lf 5838921751)) (node (lf 14832722117) (lf 8117315080136474017828) (lf 14832722117) (lf 14832722117)) (lf 16846315731) (lf 107214061174830)) (node (node (lf 4362346521) (lf 891817740586237988) (lf 4362346521) (lf 4362346521)) (node (lf 47834326425623) (lf 9002920942854914785348) (lf 47834326425623) (lf 47834326425623)) (lf 115457138689183988937637950) (lf 6715299469142098378768))) (node (node (node (lf 11074183301) (lf 981868289972715544) (lf 11074183301) (lf 11074183301)) (node (lf 16308953267) (lf 6051162634893771505672) (lf 16308953267) (lf 16308953267)) (lf 1892515) (lf 3293509)) (node (node (lf 13892706443) (lf 123151745450048) (lf 13892706443) (lf 13892706443)) (node (lf 680003) (lf 7748515293456293724172) (lf 680003) (lf 680003)) (lf 1639378441600868452) (lf 3441021)) (node (node (lf 84122774184073) (lf 860288693024784392) (lf 84122774184073) (lf 84122774184073)) (node (lf 61028331806791) (lf 882795692287361060) (lf 61028331806791) (lf 61028331806791)) (lf 8121147447) (lf 13086916666)) (node (node (lf 1351813) (lf 860288695038050342) (lf 1351813) (lf 1351813)) (node (lf 51133398278171) (lf 8117513259410799607882) (lf 51133398278171) (lf 51133398278171)) (lf 8658067569) (lf 783705505637187600))) (node (node (node (lf 13356032135) (lf 117653516222492) (lf 13356032135) (lf 13356032135)) (node (lf 12416491669) (lf 7453223270889304653832) (lf 12416491669) (lf 12416491669)) (lf 15906709733) (lf 3342673)) (node (node (lf 79724123619464) (lf 1080977167783460942) (lf 79724123619464) (lf 79724123619464)) (node (lf 12027736550504854511682) (lf 9002776801278559600660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175194287) (lf 107212047908880)) (node (node (lf 14698111123) (lf 738667311078342668) (lf 14698111123) (lf 14698111123)) (node (lf 12396716473473078771728) (lf 9003056033251550101540) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 13872496543863466164280) (lf 136352529055808)) (node (node (lf 303113) (lf 909834883244310596) (lf 303113) (lf 303113)) (lf 9224371956382669815962) (lf 3285391) (lf 79173159223312)))) (node (node (node (node (lf 1106053) (lf 83567178907672) (lf 1106053) (lf 1106053)) (node (lf 1351821) (lf 1004423676739420234) (lf 1351821) (lf 1351821)) (lf 778319) (lf 3522845)) (node (node (lf 9597722763) (lf 95665833639982) (lf 9597722763) (lf 9597722763)) (node (lf 4362543159) (lf 8560117987306438590472) (lf 4362543159) (lf 4362543159)) (lf 8121098345) (lf 3490145)) (node (node (lf 46731190542357) (lf 123153624596564) (lf 46731190542357) (lf 46731190542357)) (node (lf 127556637982856) (lf 1062930883168305172) (lf 127556637982856) (lf 127556637982856)) (lf 1990771) (lf 117660831105052)) (node (node (lf 1269903) (lf 909808494965243924) (lf 1269903) (lf 1269903)) (node (lf 51132995625029) (lf 7748515317645549535288) (lf 51132995625029) (lf 51132995625029)) (lf 16846250203) (lf 1117010368419266646))) (node (node (node (lf 4630585349) (lf 1116976278525181976) (lf 4630585349) (lf 4630585349)) (node (lf 385041) (lf 1062964968028889170) (lf 385041) (lf 385041)) (lf 942183) (lf 3359035)) (node (node (lf 1155205) (lf 113254932676666) (lf 1155205) (lf 1155205)) (node (lf 11585104751532957843482) (lf 9003056017858387312648) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15906726091) (lf 3277173)) (node (node (lf 12282159251) (lf 120959097626716) (lf 12282159251) (lf 12282159251)) (node (lf 14832722061) (lf 765702101975515172) (lf 14832722061) (lf 14832722061)) (lf 2007157) (lf 1080959579020197934)) (node (node (lf 6510092321) (lf 105014366961700) (lf 6510092321) (lf 6510092321)) (node (lf 16577650887) (lf 1098986069003206724) (lf 16577650887) (lf 16577650887)) (lf 2105567) (lf 8855121781696298680336))) (node (node (node (lf 2617319431) (lf 9150666008041444212760) (lf 2617319431) (lf 2617319431)) (node (lf 1515699) (lf 6051198663690790535176) (lf 1515699) (lf 1515699)) (lf 1990819) (lf 3227975)) (node (node (lf 7600842263877932630150) (lf 1080981565829988416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1728707) (lf 6789140490831622602772) (lf 1728707) (lf 1728707)) (lf 1974509) (lf 3383707)) (node (node (lf 10805780629) (lf 74773166686216) (lf 10805780629) (lf 10805780629)) (node (lf 1071978770998051014) (lf 8707745998485074772004) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16712130803) (lf 131954482479162)) (node (node (lf 127005875364007) (lf 1098983323579875366) (lf 127005875364007) (lf 127005875364007)) (node (lf 104576584825608357357895706) (lf 1044956066809086032) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658034785) (lf 9150368766067990708240))) (node (node (node (lf 9731907719) (lf 8322187292) (lf 9731907719) (lf 9731907719)) (node (lf 16443023509) (lf 8707601867903835865096) (lf 16443023509) (lf 16443023509)) (lf 16443613413) (lf 3359063)) (node (node (lf 1204243) (lf 8855401038958056620110) (lf 1204243) (lf 1204243)) (node (lf 14430101703) (lf 828743700665794580) (lf 14430101703) (lf 14430101703)) (lf 16040911023) (lf 107212048400400)) (node (node (lf 51129237020685) (lf 891789698409218060) (lf 51129237020685) (lf 51129237020685)) (node (lf 63228026216531) (lf 6789203551122010554406) (lf 63228026216531) (lf 63228026216531)) (lf 16712130793) (lf 963883583041880142)) (node (node (lf 7046733833) (lf 1004423676336767044) (lf 7046733833) (lf 7046733833)) (lf 53332555816989) (lf 3326217) (lf 9150512881256066826256)))) (node (node (node (node (lf 1597573) (lf 83571205439512) (lf 1597573) (lf 1597573)) (node (lf 129753781928076) (lf 1098989367538212938) (lf 129753781928076) (lf 129753781928076)) (lf 1827023) (lf 3490079)) (node (node (lf 13624270987) (lf 8855446057362144362542) (lf 13624270987) (lf 13624270987)) (node (lf 8120639543) (lf 7748515291257270468616) (lf 8120639543) (lf 8120639543)) (lf 16712016101) (lf 3309923)) (node (node (lf 10182981046450943836164) (lf 8855419057754612645974) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12175256455500754599946) (lf 9002956945263654748180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8255332403) (lf 131954482479132)) (node (node (lf 1564815) (lf 1044940126843371540) (lf 1564815) (lf 1564815)) (node (lf 46734814781461) (lf 1044936275599687736) (lf 46734814781461) (lf 46734814781461)) (lf 14020102025499227619436) (lf 1080987068958376032))) (node (node (node (lf 2483200005) (lf 8855364980474223640600) (lf 2483200005) (lf 2483200005)) (node (lf 532497) (lf 1062970465587028060) (lf 532497) (lf 532497)) (lf 1892581) (lf 3440961)) (node (node (lf 5301723147) (lf 1080983764853276730) (lf 5301723147) (lf 5301723147)) (node (lf 516143) (lf 9002677717688710758412) (lf 516143) (lf 516143)) (lf 16846250187) (lf 3449251)) (node (node (lf 14429905047) (lf 860264503768612872) (lf 14429905047) (lf 14429905047)) (node (lf 15906414733) (lf 7231952429390097743908) (lf 15906414733) (lf 15906414733)) (lf 68727329300565) (lf 107214598045750)) (node (node (lf 319523) (lf 1004423674189283364) (lf 319523) (lf 319523)) (node (lf 2040023) (lf 8560280149878373056580) (lf 2040023) (lf 2040023)) (lf 2023663) (lf 79169132396560))) (node (node (node (lf 4764917767) (lf 113254932676636) (lf 4764917767) (lf 4764917767)) (node (lf 1466533) (lf 8117233999950018412552) (lf 1466533) (lf 1466533)) (lf 7852597349) (lf 3260747)) (node (node (lf 44531361882121) (lf 1080987063388209216) (lf 44531361882121) (lf 44531361882121)) (node (lf 1459221259480481796) (lf 8117306064141126238228) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 7584210991) (lf 13086752803)) (node (node (lf 10805780617) (lf 1044940126038065160) (lf 10805780617) (lf 10805780617)) (node (lf 8781650092016033906830) (lf 1062939679261327396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880247) (lf 13086916672)) (node (node (lf 1035927981061849222) (lf 1098971775352168490) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 138003542139083) (lf 9003056058540317540434) (lf 138003542139083) (lf 138003542139083)) (lf 17249018097) (lf 79169132642320))) (node (node (node (lf 10268844169) (lf 1080983764853276700) (lf 10268844169) (lf 10268844169)) (node (lf 93696104730989123407757334) (lf 8117315064743311228936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 9003074085041038983332) (lf 3391835)) (node (node (lf 5570256915) (lf 8855419053356566134862) (lf 5570256915) (lf 5570256915)) (node (lf 14430036103) (lf 8707691946493453205524) (lf 14430036103) (lf 14430036103)) (lf 7584194665) (lf 107212584779800)) (node (node (lf 778273) (lf 990868890211549196) (lf 778273) (lf 778273)) (node (lf 102158438002440724053245970) (lf 8707691956389057855526) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712114409) (lf 113262784905294)) (node (node (lf 7046897673) (lf 1098986069003329604) (lf 7046897673) (lf 7046897673)) (lf 68725987057749) (lf 3326221) (lf 1080943082922999824)))) (node (node (node (node (lf 1597575) (lf 7600878297068635340824) (lf 1597575) (lf 1597575)) (node (lf 96218744414351) (lf 127550328922192) (lf 96218744414351) (lf 96218744414351)) (lf 12987084341976450695200) (lf 3309861)) (node (node (lf 1155085) (lf 1008906378532094006) (lf 1155085) (lf 1155085)) (node (lf 66524816023577) (lf 8560199052099731406856) (lf 66524816023577) (lf 66524816023577)) (lf 7449976939) (lf 3244397)) (node (node (lf 83572884127876) (lf 9150593984532266614870) (lf 83572884127876) (lf 83572884127876)) (node (lf 13893197963) (lf 9003074038853966594068) (lf 13893197963) (lf 13893197963)) (lf 16443662547) (lf 107214061125678)) (node (node (lf 2214830097) (lf 860278799299035172) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045589) (lf 9003002001051137835064) (lf 64327672045589) (lf 64327672045589)) (lf 1056863) (lf 123158389555296))) (node (node (node (lf 10000343173) (lf 8043744270026546003992) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1062977070374420584) (lf 1466419) (lf 1466419)) (lf 1876131) (lf 3178821)) (node (node (lf 9731956871) (lf 1080977167783411776) (lf 9731956871) (lf 9731956871)) (node (lf 1597507) (lf 8560027917512914272268) (lf 1597507) (lf 1597507)) (lf 1941613) (lf 3219847)) (node (node (lf 10330428900450345598996) (lf 860277697908342792) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 129755929673868) (lf 8707691955289546227748) (lf 129755929673868) (lf 129755929673868)) (lf 16712114405) (lf 1080971125167358006)) (node (node (lf 1368227) (lf 1062954526426628132) (lf 1368227) (lf 1368227)) (node (lf 2039961) (lf 9003074065242245660740) (lf 2039961) (lf 2039961)) (lf 1958079) (lf 1080943082922541072))) (node (node (node (lf 13355786375) (lf 963883575726948380) (lf 13355786375) (lf 13355786375)) (node (lf 16443138197) (lf 6567779555349635563528) (lf 16443138197) (lf 16443138197)) (lf 7315693605) (lf 3211601)) (node (node (lf 82209907356971112272592904) (lf 131949717749824) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1613957) (lf 7231871355800711905300) (lf 1613957) (lf 1613957)) (lf 7449731119) (lf 783715955024183312)) (node (node (lf 3959660571) (lf 1098953083654496264) (lf 3959660571) (lf 3959660571)) (node (lf 62128917192721) (lf 9002956954059747770404) (lf 62128917192721) (lf 62128917192721)) (lf 9150697582724241866934) (lf 131948912050211)) (node (node (lf 319497) (lf 1044940129259290680) (lf 319497) (lf 319497)) (lf 9224371956933029675210) (lf 3162371) (lf 963849490866372624))) (node (node (node (lf 1812045835) (lf 131949717749788) (lf 1812045835) (lf 1812045835)) (node (lf 135801968418983) (lf 8117333079141820743688) (lf 135801968418983) (lf 135801968418983)) (lf 16040927463) (lf 3178845)) (node (node (lf 12013707411) (lf 1080977168588996686) (lf 12013707411) (lf 12013707411)) (node (lf 13356277897) (lf 8117450179329202356244) (lf 13356277897) (lf 13356277897)) (lf 111225898279995991999184976) (lf 1080971123154092056)) (node (node (lf 778263) (lf 1044957718492545036) (lf 778263) (lf 778263)) (node (lf 120410953375891) (lf 9002893904764476096550) (lf 120410953375891) (lf 120410953375891)) (lf 16712016057) (lf 123151745450019)) (node (node (lf 11745452171) (lf 990900776048754758) (lf 11745452171) (lf 11745452171)) (lf 12839492374438441861204) (lf 3326229) (lf 963849493416689680))))) (node (node (node (node (node (lf 548869) (lf 1008885489690476560) (lf 548869) (lf 548869)) (node (lf 15906201765) (lf 1098987168514957382) (lf 15906201765) (lf 15906201765)) (lf 794719) (lf 3522841)) (node (node (lf 2885902347) (lf 1008901980485582894) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651826838) (lf 7453313342881852227592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15503777959) (lf 3408225)) (node (node (lf 7748434236364146507923) (lf 1080983764853276756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613961) (lf 7748542319452104507412) (lf 1613961) (lf 1613961)) (lf 140753663541484) (lf 13086752796)) (node (node (lf 1564833) (lf 828743699524943892) (lf 1564833) (lf 1564833)) (node (lf 1089988771729391762) (lf 8560118005998136262698) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 8255266907) (lf 13087244372))) (node (node (node (lf 872488965) (lf 83568521379864) (lf 872488965) (lf 872488965)) (node (lf 1071961176664260750) (lf 1004423677276291154) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1153045214564941984) (lf 3162419)) (node (node (lf 9731940491) (lf 8265105215404137693238) (lf 9731940491) (lf 9731940491)) (node (lf 16711622809) (lf 8117513223126915891208) (lf 16711622809) (lf 16711622809)) (lf 7181262891) (lf 3457393)) (node (node (lf 10268893331) (lf 1080983765658763354) (lf 10268893331) (lf 10268893331)) (node (lf 15906463941) (lf 8560036937906308562980) (lf 15906463941) (lf 15906463941)) (lf 16846315699) (lf 107214061338670)) (node (node (lf 6509830169) (lf 891802892548751396) (lf 6509830169) (lf 6509830169)) (node (lf 12618104422856248672278) (lf 945863679390908484) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2105595) (lf 684626312492679184))) (node (node (node (lf 13221666949) (lf 8855446045267516456984) (lf 13221666949) (lf 13221666949)) (node (lf 16308920467) (lf 6789032397843495747592) (lf 16308920467) (lf 16308920467)) (lf 1990891) (lf 3342661)) (node (node (lf 11745222791) (lf 131948912214080) (lf 11745222791) (lf 11745222791)) (node (lf 1614019) (lf 8560172032700990390284) (lf 1614019) (lf 1614019)) (lf 16175177963) (lf 3506557)) (node (node (lf 10268893333) (lf 882780300131205128) (lf 10268893333) (lf 10268893333)) (node (lf 113813078204559) (lf 7748515306650433257508) (lf 113813078204559) (lf 113813078204559)) (lf 7986896951) (lf 117660831105082)) (node (node (lf 1876133) (lf 882810541465698342) (lf 1876133) (lf 1876133)) (node (lf 67626072694859) (lf 9002956974950468698186) (lf 67626072694859) (lf 67626072694859)) (lf 8658067553) (lf 7895990169053459496976))) (node (node (node (lf 1122313) (lf 119852807913500) (lf 1122313) (lf 1122313)) (node (lf 1351829) (lf 738665111048454152) (lf 1351829) (lf 1351829)) (lf 16443580645) (lf 3162451)) (node (node (lf 87970662170764) (lf 113258019848270) (lf 87970662170764) (lf 87970662170764)) (node (lf 12027664488512300269574) (lf 7231952420594004721684) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040943823) (lf 107212048072720)) (node (node (lf 14698111115) (lf 860278797688422412) (lf 14698111115) (lf 14698111115)) (node (lf 1513271053890756624) (lf 9003074047650059616292) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 13872528070710259417144) (lf 13087244352)) (node (node (lf 860197) (lf 107758515519556) (lf 860197) (lf 860197)) (lf 1810525) (lf 3318163) (lf 927820693713305616)))) (node (node (node (node (lf 1138821) (lf 981868287690506264) (lf 1138821) (lf 1138821)) (node (lf 1941669) (lf 1044946171204460618) (lf 1941669) (lf 1941669)) (lf 1843423) (lf 3359007)) (node (node (lf 11476770955) (lf 1080959575597416494) (lf 11476770955) (lf 11476770955)) (node (lf 35737953558553) (lf 8707691939896383438856) (lf 35737953558553) (lf 35737953558553)) (lf 16175145191) (lf 3514795)) (node (node (lf 46730922074117) (lf 1117024657037197396) (lf 46730922074117) (lf 46730922074117)) (node (lf 1663051) (lf 1098959680724140052) (lf 1663051) (lf 1663051)) (lf 7852679251) (lf 119859854393372)) (node (node (lf 1237135) (lf 81370236452884) (lf 1237135) (lf 1237135)) (node (lf 64327672045651) (lf 8117450199120411656248) (lf 64327672045651) (lf 64327672045651)) (lf 138004951548122) (lf 117660831416406))) (node (node (node (lf 1409392645) (lf 83571205734424) (lf 1409392645) (lf 1409392645)) (node (lf 925743) (lf 1098993765584617535) (lf 925743) (lf 925743)) (lf 843811) (lf 3522875)) (node (node (lf 1171471) (lf 123151745286202) (lf 1171471) (lf 1171471)) (node (lf 532543) (lf 6789068428839538032652) (lf 532543) (lf 532543)) (lf 15906726059) (lf 3309941)) (node (node (lf 14429642899) (lf 127558314950719) (lf 14429642899) (lf 14429642899)) (node (lf 15906463885) (lf 8117333094534983532580) (lf 15906463885) (lf 15906463885)) (lf 68727597867123) (lf 1116999921649516590)) (node (node (lf 15100813457) (lf 90166329475108) (lf 15100813457) (lf 15100813457)) (node (lf 9076798001593970114710) (lf 8117513256112264724548) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105535) (lf 9150269686876188377104))) (node (node (node (lf 4764803079) (lf 1080947481775046680) (lf 4764803079) (lf 4764803079)) (node (lf 12416606373) (lf 6789068426640514777096) (lf 12416606373) (lf 12416606373)) (lf 8929278100447367282850) (lf 3162443)) (node (node (lf 1187857) (lf 117656066375744) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 7231862348601457147924) (lf 1613893) (lf 1613893)) (lf 1941733) (lf 3408255)) (node (node (lf 101715094446217) (lf 945830694914506760) (lf 101715094446217) (lf 101715094446217)) (node (lf 999912930287337614) (lf 9002893903664964468772) (lf 999912930287337614) (lf 999912930287337614)) (lf 16712130791) (lf 136352529055802)) (node (node (lf 819750800901554310) (lf 1004423674591936554) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510733439179) (lf 1099005860212703312) (lf 121510733439179) (lf 121510733439179)) (lf 8658034753) (lf 783705508321542160))) (node (node (node (lf 10268778631) (lf 981902372551442460) (lf 10268778631) (lf 10268778631)) (node (lf 1098979476094877844) (lf 9002749773083725561864) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 15906676933) (lf 3424599)) (node (node (lf 1543675923) (lf 9150548944137946316878) (lf 1543675923) (lf 1543675923)) (node (lf 15503843527) (lf 7748461254658811691028) (lf 15503843527) (lf 15503843527)) (lf 16040714415) (lf 107212584484888)) (node (node (lf 10478164982626875818004) (lf 909804096918732812) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 50033618214931) (lf 7231952430489609371686) (lf 50033618214931) (lf 50033618214931)) (lf 16712130745) (lf 981897981551394894)) (node (node (lf 466953) (lf 1044942872669577284) (lf 466953) (lf 466953)) (lf 68725718605909) (lf 3178765) (lf 927820696397660176)))) (node (node (node (node (lf 1138823) (lf 783709902341521432) (lf 1138823) (lf 1138823)) (node (lf 1433647) (lf 115455096930384) (lf 1433647) (lf 1433647)) (lf 1843297) (lf 3522847)) (node (node (lf 13624369291) (lf 1080959576402952238) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136281) (lf 8117450172732132589576) (lf 66524279136281) (lf 66524279136281)) (lf 16712081641) (lf 3342691)) (node (node (lf 10182981046451145187332) (lf 9150566962934502342742) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12175328513094792527882) (lf 8560280123490093989908) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7718199347) (lf 136352529055772)) (node (node (lf 1826959) (lf 1044916484390510612) (lf 1826959) (lf 1826959)) (node (lf 64327135158293) (lf 1062950674377605176) (lf 64327135158293) (lf 64327135158293)) (lf 14020102025499227619420) (lf 1117015863829921888))) (node (node (node (lf 4630683653) (lf 9150512885654113337368) (lf 4630683653) (lf 4630683653)) (node (lf 925761) (lf 1062972122370768988) (lf 925761) (lf 925761)) (lf 1925349) (lf 3506497)) (node (node (lf 5301723143) (lf 113255335444544) (lf 5301723143) (lf 5301723143)) (node (lf 1564855) (lf 6125057699778824273932) (lf 1564855) (lf 1564855)) (lf 16846250155) (lf 3506553)) (node (node (lf 7896026202252887867526) (lf 630578720997998600) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 15906611341) (lf 828752496758816804) (lf 15906611341) (lf 15906611341)) (lf 13724918087124272316500) (lf 927848737836482614)) (node (node (lf 352291) (lf 1044940127917113380) (lf 352291) (lf 352291)) (node (lf 1761433) (lf 9003002007648207601732) (lf 1761433) (lf 1761433)) (lf 2023647) (lf 927820693310242832))) (node (node (node (lf 9597689991) (lf 123151745286172) (lf 9597689991) (lf 9597689991)) (node (lf 1466517) (lf 8559955857719852957704) (lf 1466517) (lf 1466517)) (lf 7047258181) (lf 3293515)) (node (node (lf 5435957261) (lf 1117015860944044096) (lf 5435957261) (lf 5435957261)) (node (lf 11953940565910645915652) (lf 8560027921910960783380) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449960527) (lf 13086916643)) (node (node (lf 12416458905) (lf 1044909887320743944) (lf 12416458905) (lf 12416458905)) (node (lf 62128917192783) (lf 1098968476817162276) (lf 62128917192783) (lf 62128917192783)) (lf 16577781975) (lf 117660831105088)) (node (node (lf 8486322024707295297670) (lf 1044940128856637490) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510733373595) (lf 9003056064037875679324) (lf 121510733373595) (lf 121510733373595)) (lf 17249018081) (lf 1080943082922786832))) (node (node (node (lf 684626317392527492) (lf 119855089664028) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101717107859607) (lf 8560036922513145774088) (lf 101717107859607) (lf 101717107859607)) (lf 1892455) (lf 3440987)) (node (node (lf 5570453523) (lf 9150593980134220103758) (lf 5570453523) (lf 5570453523)) (node (lf 127008023109831) (lf 9002839851673342902292) (lf 127008023109831) (lf 127008023109831)) (lf 70926084186193) (lf 927848735823216664)) (node (node (lf 221207) (lf 1004423672578670604) (lf 221207) (lf 221207)) (node (lf 102158438020455122562727954) (lf 9002839861568947552294) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712114361) (lf 117660831105108)) (node (node (lf 1400875) (lf 909835982755938374) (lf 1400875) (lf 1400875)) (lf 53332555767837) (lf 3457297) (lf 79173159387152)))) (node (node (node (node (lf 1204363) (lf 819738700702728216) (lf 1204363) (lf 1204363)) (node (lf 131403384971431) (lf 127558314950736) (lf 131403384971431) (lf 131403384971431)) (lf 106390194929471084095471648) (lf 3326245)) (node (node (lf 1206973497100812292) (lf 1080963973643763766) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8120639513) (lf 990866690986868744) (lf 8120639513) (lf 8120639513)) (lf 8255283307) (lf 3260781)) (node (node (lf 1237015) (lf 1008923972597448790) (lf 1237015) (lf 1237015)) (node (lf 15772377291) (lf 6789149506826970382372) (lf 15772377291) (lf 15772377291)) (lf 16443662515) (lf 95661806960675)) (node (node (lf 4362346525) (lf 860280998322323492) (lf 4362346525) (lf 4362346525)) (node (lf 64327135043605) (lf 8707908139066776682552) (lf 64327135043605) (lf 64327135043605)) (lf 1007735) (lf 1117024662070427760))) (node (node (node (lf 11074084997) (lf 8265105198911463276568) (lf 11074084997) (lf 11074084997)) (node (lf 11289920813158002606098) (lf 1099005860212703327) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1925351) (lf 3195205)) (node (node (lf 11745239183) (lf 1117005965339246656) (lf 11745239183) (lf 11745239183)) (node (lf 565315) (lf 8560036924712169029644) (lf 565315) (lf 565315)) (lf 13429788193594314408036) (lf 3375485)) (node (node (lf 10330428896601853558792) (lf 738665112055087112) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 129757137633420) (lf 9002839860469435924516) (lf 129757137633420) (lf 129757137633420)) (lf 136355885498596) (lf 107214598537270)) (node (node (lf 1400995) (lf 1062939679261450276) (lf 1400995) (lf 1400995)) (node (lf 136354475983000) (lf 8117513257211776352326) (lf 136354475983000) (lf 136354475983000)) (lf 9445859000902036996286) (lf 79173158928400))) (node (node (node (lf 11208351879) (lf 1008919572671741980) (lf 11208351879) (lf 11208351879)) (node (lf 1515685) (lf 6789140484234552836104) (lf 1515685) (lf 1515685)) (lf 7852564549) (lf 3244369)) (node (node (lf 79724190736521) (lf 963883575726997582) (lf 79724190736521) (lf 79724190736521)) (node (lf 56630687948871) (lf 7748380189865518874644) (lf 56630687948871) (lf 56630687948871)) (lf 16175194347) (lf 878297594512916496)) (node (node (lf 6107144219) (lf 860268902083624972) (lf 6107144219) (lf 6107144219)) (node (lf 1513271053890756686) (lf 8560280132286187012132) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2039929) (lf 131952334995520)) (node (node (lf 860199) (lf 1044957721445335096) (lf 860199) (lf 860199)) (lf 8191345281055680184474) (lf 3187075) (lf 1008885487811166224))) (node (node (node (lf 2885787659) (lf 95661807058990) (lf 2885787659) (lf 2885787659)) (node (lf 135801968320663) (lf 8560054936911655288840) (lf 135801968320663) (lf 135801968320663)) (lf 16577798375) (lf 3244381)) (node (node (lf 14161191059) (lf 981902372551442516) (lf 14161191059) (lf 14161191059)) (node (lf 1908935) (lf 8560172037099036901396) (lf 1908935) (lf 1908935)) (lf 132507192107241) (lf 1116999920173121560)) (node (node (lf 86441664369572614215221262) (lf 1062926485121916940) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605092909203) (lf 1044926379995037734) (lf 133605092909203) (lf 133605092909203)) (lf 9445854497302812360888) (lf 123156241842260)) (node (node (lf 15772016811) (lf 1044943978019749958) (lf 15772016811) (lf 15772016811)) (lf 12839366271999406669852) (lf 3375385) (lf 8265123208911926280208))))))
set_option maxRecDepth 524288 in
private def p18403 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x208a354c23917790abe1578c2285b30afc16c468f857e305a341c0371851189e25386268c970b043254679806a2fda08ac037022907e60db81f8883f101c20f42e585820b92175c2c105d509d61598274862f0b0c18b42418372090231dc2af17b10aee15782ba85ab0afc16a42d1857e0b421bac2c506e90b9e16082e685d30b041744371858a0dc21bcc2c506f10dce1628372879b10241e646138c76184a31cc63b0c7118be31d862e8c0f18ec303417f8d1e05fa305c68f0c1518c634786788c0b1a3c302400b8c62002a30fc6310c3d17d631885f48bdb18c42f646638d06198a2f9c6830be51a9e35486a68cdf1ad433746ad8d861b0233ac6c30ce9185e36686168bd31b342f446738d9a19ca316c6cd0c591a9635286ac8d031a94340467f8d6219fa32fc6b10cbd194e35886528cbb1af432e44338d7610ca2eec6bb0bb9199e35d86668b4b1b4c2d246958d9e1692349c6d10b49185e36585a488671a4c21946158d2a10ca0bfc61502fd184e30b817e8c1f184c0bf45e98c1e05fa005c5e90015178e2f1800a8bbb177400542ab85620aaa156c2b105590f2e20483ca874f102c1d3431585860c52189c2c306250dde162837698d3101c20e441b880e106a56fc1ad15bd30fe0de8c3e914306fc4504c4b859a312a60cc52918312fee15f8bfa829711740a54579857215e2112c2b904490d5620a835487bb10441ee432385960c8a1a7c415069d0d3620a834c86a710541a94283856e0a0a143c2b7050d0a2615b828887070b341c141d5837a07520e8c1bd03a1075e0de81d687170b341c54385859a0e120e7c1bd039d0ebe20983ae85030adc1404285856e0a12125c1c1049508060df820085f30b2417c4389859a0e225eec4e317b90f9620883e487c310441f043df88220f7a1f1c41107c5109e207842696f30b2463442a5854a2de261ec2cd18792ffe15b8bfe898b06f42624c7989ca142263bc13d18eb1a24301c6b50c0531ce59a839f167d089e0e781d50906089a638c223018e02fc03b4c6f81e620b2338c68f0ce118ae35a862a8d5f14dc16b86450d5d2b8656e8ae098db17ec3574c6b80be319c0e94c6980ca121c17c4c67818e030c01142d7857e0b5a632c443003a074a5bcc2b70aa204ac1424adf880e174c20e4387859a0e1a56ecadd15be0e7c5bc4add872e0e4c56e4c63857202fc2bc4c61833e317e0ae816e975f0e5c5d74bb1873e0e5c5d84c5d83421a440b7860d8c76183262dc1630b120dac1e54b5996b22d1c567839116911086203842098b3138426f844e98af06841fb8c55880e173420e856118a71a24359c6b50d65314620381a107ee107240dc29f052a0a6c40d4c4f89021262626c05b007a01da5c0c0eb0c792df658c8bb7072a2f4a416c2bf006e044c61382d6870f14a41c34823905a208a570cae117020e545be4387820a0e1a450c2cb0972113a34bc03f00b601da312c4a300fe10cc0fc86970c621892416c299052622820c9c1890326056a411c823051a20b2625c0ff0711312600a801d00ed311e61d8c3e988b00f408e8c43803201da620c413081e0efa61fc05b03a930f62088413070530ee24284830b7d08fe0dc823e98730b3407f838696b32d64569838d15a92d661cd839516b130de166838697432e845d28343175930d60de848103a108a615c822898670894618c4ed09d2113a169c2bf05a530be06b80db148d30b62e285968c4300cc16cc45b05b107ee22d84a3057e06dc03f803303f6188416c46458d0619122fdc6830bf530ae14f853698530afc0b68bfb022a309e32385fd8c6217f2553caa715560e4c54b4c25887e11042c74bdf890e2f7a611c5c90575308615f845b05a9307e01581c2983b2fa430c4c1b8592105420982f88c4f022c0fc40eb8d76189a072c0eb030a03925dec22f046e1f0a5a6cb4d08c211745de4b4d969a11645a74c19820a0e2a2f5c02d05aa01ac2f5863e982f00b416a4c158592018406582f89827008c094824905091826361860883a706f40e94bdf837a2f7a1a8c41501960d42608c6370d1b1a3c3464c0f808603ec0114115873e03c408a45eb8d7a17aa606c4e50a0d19b633686cd0bfd302e2ef863c98131304603c4330d321aec3494c058b220e7429c414b8366052a601c4a10981070e0d981c29803128c2604bfd8c821a76358869c8c432ff43104bff8ab604d4142464f8c9e2ff635d863c829700c40e14145829605140cc4bfb88be00dc1cf82d897f3140427f85be97ef11840e14bf5834205fc20e860f0d9a1a122fcc6a50bf118461e6817f0cea1b0c3084bf38246150c0a0856717e3181434786b697df138c283457989ca08a2285c56d0af216fa262c48104ee018c0ea44c3898a10a426145058a0a16ac28540fb81f603e40cc435189de0d425f6c2b9044d2f9e20a84ef06a9001e003800317cd2fae20a83508c931aec32745df8bbe1922595c4a309422caa5f4c6bb0c4119ae2f08650800b001400184a303f117962f2866a8c9711e417445e18bc2192a5f3c4a1062d2f9632986b10cd12f8e01580271575195e32786bb0d31088e15c82228bcf179c32b45f78b8e174425f41338d161aa42fb412f825e04cc0114129826204b401141278252049c0114be18a0e11942844bdf80ca07525eec41106320d425edc4fb09f22e7a5ecc1ad0575) (ReplayFast.packedGroup 6 0x2106420840f082623b4474891a91db08dc2098239032e06243ee80ab134923a650f8415082623b40cb818906b223a407387fa934b01d407148e9943e104c20a88e914660cdc199832d147a27c4508845b13520d5c1ae87e900ea269418649a988261054476835906861fec5018075134b2de44ac89c9009a17aa474c8e908260fa44818413082a0d5c46f48e9881e104c2088415122624541ab88e8934316ec2d68508908316ec2d68509082a104c418840f107e21041ab8a1e933f104c2088978932b147461e497981fe0e124b4c86d12c70fac433419188b6064228ac5150b0a090240ac40707ea14cc20e8c530ac5203e40788151021186e04084a10c35257e040809e81eb0b1407a807d0bb9255604084a1062d25162ad8ce292870f3c625493d807233aa49cc5cf126b0aec25385628cd703dc33546b988c600e40e146ab8072270a335c51706ed192e4e386928c53118c01c82d4894f18e435c4051836a020c028800a840310dc223853e83230b5c5fe84c0804f06440f3802683eb022c2538343062d06463148cf71a16009c0f28954804f342c3148191040207d44bc8cf7004e25520fac62919ee08040c881f5127a009c4b141f5832208043258029004e257c13281f512d1192e0c88201126a00bc68689388403083432581910002342c31486ab136e269468489a1040208244cf464b99ee18a22f9c6a10be633e20c8c6290322342c67b893d03e626da100c329066a26b44d489bd09420d0c045864b0cd60c5a0c8c191057218a415b81d1087e073c00b82011a16274467b81f3128506464ca862919ee342c0c381910b5e0adc2dc826904ce097c0ad857f0d6207cc4a249959a1626541068978932b342c31486ab13fe0b044e589d719ee25540db82b9056e073c025807f01a633e42f785dd01e227744ca4d0d83e209944a249dd9a1607bc13289dc9a1718a415b82b91869342601c802d1279341e09189291a0b2fc409e4d0388da14fa680c3cf0705272e15b82b9039e074400c89ca99f301fc04f4cb3857231b625c8099040130ae3388692939b129c18b49cb8882092a4e3c40d017205fa3d2c7a505221e9a355c2b70572121c03281d68c5318a435549c581ae027a4cec03908c6270a30dc6190c3a186c32485f30d3a0c5c04f835b098118a6314899d12cf118c01c8966938732cc0e142e588f20b924c2c4f309811aae4e383070d55259e68081c29283147429f46ab8c5226740f289408c530834133898504be271412a8269041e270c4e68967139517ee28880f1185608fc31480eb0bf61aac089829d0a6d30ae148828f18d9259e22c8967005e340c67c851101e2341411f862901d617ec3558c2b02253416149829518db044c636853699f30e7c67c4d0383de2502680c61d0c8a0b5267fc47919fb013c1754cfb875230e267cc307138d33de15b82b919eb016c0e74cf38562161430b4527837e06f411245238a4e148a678c5850b3133260118c67199131fe2ec8c7e811b0254046833c9847171c61140bd817602f401142ab82ba161415542758a96049413a4cef87f205c2676c1230a860e9a675c46305ad33a667481f303ca2cea674ca8d03ce297a607c1290046090c142408f811e06fc6074ce787e60fc44864ce5852e04842a2827499c704d41d7481587d62052670c1a7028124a62a185628203040c0808198916b16142c188b491f70d6445f47ed8fda24a4404835911f51fb63f6835d06b623da3f6c80506ae1fb266fc4ef01960d4a66ec0c7039608a266ac4ef19a9336e1fa81a7184731a461185969853171c6144cd998ce08a266bc2cd05960f7a66ac0cb0451334e190816707c5334618c85a70b560f8c667c18d17d5333664a8170992f05742c28c9702e1332e64a8596999307f45f645e9856218b42f482ab023e08f41424cc7831a0f8a662c5fb0c45316e0658c5a998700cc16a8cc1813e32fe2fa8646997b0bb41a64cbb984631a265cc2f1069d31d60d0810d18ea314265bc17702e132d633a86869967329c16b4cb18bb2206a63acc75028532be2fa86a2995b154c2df45238a4616fa655c15d02e132a60ce84db190f0fe42e3841e855b05742c282ac82f316643568632815f02bc0bc8c86994f187c3234ca5831e056a63ec2bb18fa0502651c129050d3286086813c993f029c0114c9d899a141226dc58502ba0ac41fc85c70342101c34286870c5a182435682ad055605bc0b885990b2e1b3c03f84a30a2203c4260869917d203ac21981f9047e152426d8616993704ac1424c9986460cf264bc599192b18343644c9380b6074a614cc29083d324624081d2974f0e5c5d34c8f82be0fcc2c183cc81d30c040744c8d8c621b1a645c31906a13226086816e990f0ab40fb8bec990b03040734c83817e2fb2640c0bf18d531fe0d7842698fb181431b4c7b82be160c1b583ca98d713945f64c5b89de2fb2623c5e50c8530ce2c183ca98531664611c6ad0d0d305e02b80590331304e2328498980b05fc3494bf789c60d4a5fac01700ed1abe22f86ae97b311946274bbd89c6140a411c3f918d1206e2668c0c8da7139411246d18c5e1a42367c59708b21662312c1b70c491b3615b8c128d97101c5fa4227837a089a361c2b918651b060de8c468bd70afc2f546bd837a31aa20ec5cd08391aee22c8c048d6b102462d46b19036)) (q (ReplayFast.packedGroup 6 0x1444f8830712fa01444f880d11482065c0c4895901d2284450f80e3064a0c9c06a8a33147a16443fb40e981d2014417e89f081d301444f880d112b225f40cb8189082a287c07180d50fcd03461638a41009a104c20880d11332043c1cb839d021628ac5198c19022e276419982fb060e28f40dc832512fa287c501895914220b0402780810686178c329895481a329040cb8189133e28ac1c78a3306660bec183897d143e038c501895901aa03441a18325142103462098411082a1fa41b587ea80a329040688051006e00e44cc89bb01d209944ef41118792058c50889d706560cb44e98a3d03f625f206cc9d713a5021662985668017021402983170862002a028c04d027201442af8c4080a32904028850f0d5d014606c8a4108be0b5c32186a50c7a03ac323804d125e104c202841114560b3460c89d9134214442fe845f057e045407885390a6e066c0af8515048208fc1f983cb024219dc33d862b0c5e184c672805105590366520845f05ae190c35286470bfa18f407582bf009a24bc209841101b228ac1668c1913b206e428889bd1466267c4cc811501e214dc0cd816b047e04441fc85388223103c20984050822105448988f3024a33b405a866f0c1d03b6288853881b3290422f82d70c7a199c287866b06ee276407980d901d3013409c85ad0b6e0a2c2bf8c4081b3266412889de816f048c0d385c718ee31a2051c29f17e5013605180b713e2116c25e85bb0b5a104c2088a1f0a06036421780e9009a28ac4cf8385133203b4416404d814602dc4f8845b10820dbc1b6804d12b2044431e82d08223028c05b89f108b6044450884a10586104c20a8649062e0d0c5018b7900ba272460d81b508ee10ca026c0a3016e27c422d8111142212841618413082a00b4347863d0c920c5c1a18a0316f227240da804d0bb903a606c80a30222284420a831109f2239206cc0b713e2203c4d488ed01a2277c4cc8a4102a203a44ac40d1873e0e4c4228998816f064c19985bb014612f42d68503143e0364515884101a20dac0888a11032e103c0c484150bce238c485834306b6280c05b87f28bcf16ec05184bd0b5a140c50f80d914562104068836b0222284440781970312179c1a1835706b2280c05b87f48bcf065c0c4841511ca0d744d287e681a3064c06c8a2b01a2290405184bd0222284440785bb032e16b420781890822105421783971332054417d8a03143e140c1a188f311ea0ccc1ae80e30fd510be20a841111c2103c48285bb0b5a287c28185f08327036451580d11482028c0888a11082228cc1c783c10b22242206cc99f13320444508841308220e1461e80190882306c50180d91096034452080a30222284420a895512fa0ccc519839d0b22239a06cc41108260e1400c8c3d0882306c50180d11482267c4cc82c71832276407885110372028c22c81111422128416188410caa179c32986a50c2a1aec1718a33066625f4040802f0bc50346474852d014612f40888a110586203c420892f0b7616b42078405082a0c1c4ac85f91332064c0798029051615dc17d8a1f0a06280c1d283a30686013c3f886590ca217b42f0806b05d2033c06c80d1085e1fb4005856501121acc30747f1943e044450882fb14060d0c05184a1062625541e0897d066628ca2fcc30712b2203c0a989df01d307a44e140a3814625f451e8413082203a4515899f070a26544cc80ed14820cdc519839d066a271c4f845f186ae241a074c0a312fa28f419b8a33147a028c4be811114220f04074838d066a27c2074c1111422065c20781890822105448288e1143e0d0c1ac8a0301d21fc2051c1111422028c4de8a330bf227c4019899514560f042f8838d1332265451582d30c7a199c12e866b13b117e64de8a33013a0444508880f032e06242088415143e265451583c10be226640a882fb12b2038c50180d506861faa2f8c41102da0f041c888668147028c4e54117873e0cc44f840a3948204445088081138a27fc4cc816d014617c42fc8116938b00bc0198999138a27c24ffc9c502220f9c4eec09d067527160888a41133e28ac1c78a110782104420a88e105fb0bf450f4117805e05b41ce81169343267c4cc438b888e0e2a088c41308220444515841513420c8c00f838493430444515844718790446088897d065e28f41968329146627c422d838d134231bc4cc49a1822225f4194832d146627c41c6832f147a21b42c8826b148121b6207841110da24241f6890c822304444cc82671376268451e845d13ae274c03f84a3138a17bc2fa8be90d4607e411784c093af104420a89d1813212e419149c5806204444cc8cf9138a256406a8a1e938b054440749a18822105425683270656287c19189f1146601e4019838d05a6191c2fa89c4822303cc01789a1147a0c9c19589f114660e540b681110bf2190c16949a193a226844f8809d032e06241838959064a28cc50f80e3072203543dc49a1805e03cc1628395134218824e8c16d139726f4519484b8686287a407c411081e100c4074845933e28aa17ec34305f6280a05bc2fd01c502d605a80b70bb9203e519840f0822203c425884307f22112425c3ed07e6212a4e3c45f1059270e13689ba937b103c4dbc411080526b61f688649353054c47689989343309c088484193422102476c39f072a2904474c9951455) (ReplayFast.packedGroup 6 0x6940cf881091cf02ac19e48e5831e088a0b7c58502ba05bc2cc48e181560452461c0ff0a551b4616286d1055922f607488aa90cf14cc1fa8c2281a72b040698a88909713343be45878246161c494484987f63222411c5c3104521062e78840908b06940cd87b481bb037420f43c98b9a150c1e44105820a0e223d2c8450f4a0a7414b87d0908b1f8c3d7828f0fa518562d985b50c2921062e188d88c230fe4308482d835e321240ac0ff0239203e2d6884e901b03041a747f1835a06840d3880c8fd720a40cd88568efb06fc0dd82148ef302ac072476987ee0f3237cc2970df119de08683fb0b8e19da345c1830d151bee14e81768df3170c0cd810d0a661aaa366c19b19411b0612286a68b370a842cd46bb86f614aa253c19f055e129c2b14177821a06941fd82af0c6a18dc301860b02ed1aae09085450bf91a9e14282830262074a345c18f01cd06d60da833c8cf704342fe4679837a070414141fb98a607ea33bc19b18d21a2434386030c1205de0bb813c8ceb33cc2c286bf0b2d13ae33a869488fb11f424c416189d605822b1c5c30a66158a335c1c1059a14a42274655848a0a1231dc40107b9166e1228c9a8ad3069c0868c7718a115960df81bd078907ee2b4859b0ac9065e0cb81fa8c4f14cc2cb462183421ed230ac3e503160eba0b7cc9502dd114e09184528c2332ec678460f83ce076453b46058c0a2d4c0ec8b7e8c0b079c0ef8b228c0307cc0ee81e5164d0c460d3836d0a66167c18845fd9a0a158a2fcc01f003203322fbc135051117c60f28ad68bcf2f3c0f38b568bc704941d340a58242180c359814103e602922eecc5d083d16562e186010c0a1ab435b85950b3e158a125c24b04dd16de2e383f518d116b61fc83cc884310840f981e714cd10865a981e515410f0e2e883c30841161e5f88140822310f421d8110826705045f8856281bb04cc06e4173833e0aba0a1c6750c6504fe0a18173027d05de0bb816e8a730e7c4ce453796f23054111451587ca100a289c295113d13f60f881db164d13de2e7845289cf2f6c5cb84f51729129614f882a8937018c0ea447b88f62a340ef8a7088f707cc0ee8b7288ef07bc0ed8a5a88a7069463e406580ca074a219ca5b03be29aa217c4a7057510b645e835911a9107627a8baa88332bfc0c98b1a882b016c02c828887db2aec0698a66878f17340d38420805300a453043c187820f1c5b143c189ea0f021e6cadf182209921e4c085084102962a285668143029400180a0878f13e45a943c5817e088a1e1c68b0d4e13f21e0c4fb16a90dde2938cc886eb112c366436f80660b521b6c5c310290d162298984862f068467743118b8e336a17eccf70d810ba601982d685c70fb467342e187e231ea16fc40708390b160d08c86857f0afc31042c3836e189a0d9c1b30cf109962e9863a84bb06040c680e68483118c1cd86aa83f733a40f181f114d5078603f84a303f106e62da85b30a5631620dac4b10645065e0f78ce883270e641cf8b1683131be437d844e82d719fc3344163880e102c48e416189ce113a09dc401063233442138181030a0f8c2d98bea822f147c29f4115835e039a088c12702b5043e0d0816e8217067c65540b5816602d42f7809e81d30a44147884881b3173449440d192d221a2044c8e512160d643fa4087803e0c8a041c2a3077d01f643e892707da24aa02ac1e70015014e48283f9121101461fb83fb1249013643983f510ed002e028800b04d62662005c00b13e201440268139081e104c18383bf12b215dc09d89de8017002c4b389ba8017014400588ed01d1002e0288053001600dc01c89c31331014e23189bb04d20142005c051132a28ac00580f301ee266412e89d880170b5c31e810f0216280c02884130cce265451582c50822105400588e10ef223fc1bb80b505c2144c2ee805300aa021c04480d880ab01444ca8a2b0822104c47f83a3009a048c20a88e1034e24bc2028613143e0d1420c85a480a70134208841311fe048c0d3892f080a28cc02986130d222b7c461405380fa02244be832d1421002e16b863d0216280c02889951456002c088810f109601340d386670bbe01444ca8a2b058a24bc2028a1113ae274c0db80b500a60dd421682eb0106144c02a86108107104c4d64053858a0db4068400b85ae18f4087810b140601340d380510826190434e86490bbe191c4ca8a2b058a24bc2dd85ad080a104420a88df0ed2048c1d18a1f00a61774174807902c210ac23d800b1422275c19189d3095a01fc0418a3d0a0625f40bf88e5065a13dc51983c30d25002e0b0804d034e01444ca8a2b058a24bc20283c7078202040058a3312fa184c19b85a50bee28f2029c051132a28ac20a841311be0e8c1b6804d02461da40d382c5125e101402982e308660444309817f0d2219ec08a83c118d2171c47341158b0e24bc2028a11079a275c20c89d3094a1a4a088c3c5022228ca06cc0d91421042e028840f0826013409c83bf0aee277c20a810a821f01442078413009a04e41df857713be265451582c508221054482890111c61df41b7836d01a2280c085cb79060227240f0895881d309b44cc40d18822105417082df0bba10cc03c831109360c8c508405180a227c407483331466034452085bb0b5a103c20a8a1f066a28f42818591121a239c1ab891081d3))) (q (q (ReplayFast.packedGroup 6 0x101c23a82e505ce0e7c5fd863f0cba0d7c2798a2d140a0ea41c185798802240223ac451081a1024203864d0bbe197c329863d06be0b542798003062a143a173c439081a101c173835f09e628b44cd8cfb14090b9e21c8451081a102432d865d0c9218fc16a8003062a250c1968a0b19f627da0d9c43908a21034203896508e225fc279835f0cb619742ef863f05ca2fec16883931265038600084fb0af1033e206840912b9000628b843900020b9c232846b08ea18f432380e10c92187c067895b127e28fc01c8a431296253c1e78c4b036624ea067c63f0cba18f4324840d080e033c51f836101aa1a0c4b2832d1355250e196898c926725cc4b08cfb12d911d6228868f12b624fc01c8c2081c3190c34080e112b625441cc814481c318f42ef843908a21034205802d07fa03841cc839f144a264467d8a3313f9038622880e0819f033c06d89c085cf11444ab82e714620e64070c0db01c10b9e228802d07fa28a421c80791896265c1cf80de80f3103420483cf141e1a3c31e8649147e0c5451d8081066e25ea000c51708a201e425e800108ea00fc173839f0726265c51486b982a22052173c40d080e24c416840df8812102c203809591fe0ec4482400180f210e4228840d08160004025805d01be0b4431e86430bbe1924333868105ce28fc1b8814513f627dc4fe89430129037e000805d009611ac03c840d08160e7c1c989330c7a177c17380df0d7227ea499c6291842260c4d8803302a223d44b240018002025401e815100ed025603c846b081a101c04a898317f624c631f865d0d3713e41af41458812101c52d409580f213e42bc407980021144067803907fa18a431e86470c92187c2ef869b08ca28b449880790366266a03cc933087a10ec2068409080a00f407f802300f20c545098097012a051403b4931881a102c025805d05ce281234dc0cf0c5218f42ef86470c3e103420581b3132e1a6c025805d05ce280234dc45100720ff451480ff007a24c4314863d0c9210f421d840d081210140118079062a283c04b8095028a20521fec39314b9033e1fe8a3b08e226e2000c0cf0002012c02e840d0816101c4e083610cb6177c17380df940211ac4d34001819e10e4206840b080e29ac1cf83930d3627041b0865b0cba177c31f8c210002037c173846b134e260c67d89b08d37033c228840d080e26fc34d82d494d7033c22880e094bb0b5c62383708a1f28d44bf832d14250dc6204840b0a1e0dc24dfc03901be0ff6232846b137d0386206840706c2284416840df806e00cc012843d08761014498897b132e038406f80fb193d05ae204840b0a1e0e3c1fe816b06e10ff620484070b220e3c1fe4a438812102c1c9850f14860b6235cc0390872114452e896d0d72267430d8399073e27dc4fe894313152976204840714a60b6431e86430c921a0451f89f7065a27f452dc59107f9294e1cf898b1497054447a4a43988e0dc251fc40d081212841894a158c9a197c503c0db06c10b96206840b05c927d616a89d58c7e260632e8a3e92bb020418a437382da0ffa079c409081603cc1b9467d8c9219f228bc95d1486145c4fa89d5142a281c32d840d080e0d8419a80d713012906279835e947f13ec1af4a07881a10243248313062a12840408a43066a26024eac9d51486257628b89f5081a102c2038305147e13cc18382fb06be2574503865b0bbe33fa519c04f05cd275628b832713e9270620684070c521a6e50883608a2f145c4e0840d080e18a42bc863f0cba08e41b04579881a101c51945178a2e26042068407040a08444ea8a43094613e422d84c10d360d7a28bc0d70066103420383610cca19742fa863f1842290c1038cf913a908fe28b823e883f174420f40a3834601a405142c394d62a745258a7f08c200c41618c1d0385149600b80c303aa15e2290c5250a4216fa51ec399073e2b52519c62914220d7a515c48103a9287e1b38a118cbe1902501c51b0a3216fa4ffc58307de164a336c5d5181904f6086813d0cda0e9a2a7c54f0a9a113a2b3c5430acd27c6256832293bf149c0118c6700b608a24ecc9a5176210624e9c1d903c62dca4d2c9a5177527362d985a70a0d272e2ea8508939317442e388dc938f115c1b749c588b60dba408c4bd102121062e68840908b068c42246558aaa19522cdc5550b3501962438064816b01ec05a49c38d160a1a34dc65d0d3526f602d892693770ff44d6c67f0c8126a61cb8ac4934b2f541ca8b1a920f26944838ad8934b0e4c1cf8ad2911f08ac11b888e9343197434d84c292fb25f4146829b115522f624181d0912b22f41158237112926664a283be930b11ac23e497d91ae0a5444e496987320b5a300c60114d1022e04589cc8d07329c35c460f87320e34554460194de29845228a4d0d062972219c6010c1e10ca4acc22f046e1c82497cae715ee0e4c57749278906074a486c90d073e0e545cd490d97260e5c5c6490992122944529839314b12426484839f072a2aa2484ca9b072e2a52483c39516b923d6021881491e72d1c5678397169d22f646a822f110d2076148881c8d5f00dc1cf86ae820b14a40824821806a2942408c45b16991fae40887ea8fe30a5c44c47eb8fe21faa2ddc5bd0b7604041c240e981d222f414e882091db2c441c98afc91d30c641a740a783fa029c10a48118fe2) (ReplayFast.packedGroup 6 0xd2c1d7837d0002147416683490192031468183790a7e008c2398467067a00ec186436186c20bb44744379887a113429f437187f6332c42443618812101c1d882ed19be2fdc449822f12410d1e204840b13ca27a44b580f706f22f9406740e38596038a18ac2cb08da12b2173c165004506ce0c6834707c905e60bc82ba81c70c6c22740018a2e10242058407062a0d8400080e3122501e61a6834f0b6a000e0c783ae800306cc001851706e20004173834d069e16cc0c683e480030dc40d9807900020d3203cc3610006145c17f82fb060227bc4ab845f073201e4518400186e20d8418a81b30006000428b840b080e143c48f85350af20bfc17d89ef07060e64518457989c6102c203891b06a2224440682330ff1143e166837b076a05843cb85330f3511d61a6834f0b66331a1efc3dd07be16cc667437186c20c5428b840d0816101c47588f90a660dc21fec61b02950d8618a81b300020d842068409080e238c3bf89050f020bb417b861506f605821b0c3150816101c480431587720ec428b840908160d841d885170276103420583148707000c28b82ff06020b9c4f7807912ad0bde1a68beb07520bdc0c682f907c90d7e30a834c85f3162c2c6844e83671034205840703660c641af88eb05f20ee447742f983660c64205835f081a145c46f840b081a0be21afc35f03660c64206840707620dc61da88f686bf06cc18c85170762103420388e30a6623e20d9c1b306bd0d96060835286bf102c204851706be0d8648b80610812102c299891886bf1024203840b0772244a18ac8df11de0be629988f085cf0bec18082ff12ae27bc514802d08be0ff20d9c5170812101c1d8890501c70ed449185331249037e14b8bff1151017623f8553089d000e07180df0a2e000c02e894281c70bec06fc51700060174279840d080e038c06f89e281c7000c27980e30a2e1034203830706be196c33085df0d020b944fe8949028a0e740f6898b04ce269a071c51700060174279894f01c6000c279866481bf0b9406f864c81c7278c19289f681bf197c1af40918b22130a02ec4f308aa1a0c4a7865b0cba177c31f82e517f60b44610868f07260094019896112ba0b441c983990d1e037c02e832d1449017604882cb05a20e643478bfb065a06cc4c88951037603fc02e802281bf0e4c4fd8a531291000e28b8455126e000c4f980e307320e7c1c98a35133628b417383a9140a0b942ef80df0c7a284c16a803306290b9e07f840b080e0e141e78401067a247c47a83bd0a662472071c45513e6102c20382d10c7a177c33382e506e2281451683a900c215e449d40618812102c47f4003926e0184001821105cd000e197800281bf1034204847480c324dc03080df0007145c00183650a2d037e4b589e5019e19442f0865d0a1e251c180838280c324dc28b8455081a101c03080df13aa0b4206fc517126e0184206840b12d6195c4f18301128e143c32d866706e227a41d4893301bd0186195894b13d60e3c4f4839d131203fc4b5840d0816101c06b83610cb6177c17289e3075233ec1c2844106320c043f488eb035e038c03082f8929711541cc897500660b5431e863f0bbe19741728981060227f249bc95b066a0c9c4b6865b0bbe19244a580cf126d252e183840b12f6252a4b6c30712fe19442f089370a1e0bec1728948926f0c1c205893719fe0bec4b6497f860e25fa4c0c9750a1e25424bfc97f0a1e033c4a5497f881a101c503893692f733fc17d89f68a1f1034203850e92e71a041ff495b881a101c183895b05f6281450a82e4895b12b4227450f81aa0d8218ac30f0a1d000e22a840d080e27d42068409080e000c18a89810ca125be2f082e492cb00cc067864f05a90d9622a896512de00cc1b28a1105a9259622a809d042226ac01c81ed07fa26741cf895c92c325b4180893692bb25bc505894b1496263232bc2e50c9a197c1b2c40d080e13ec06b83648943128451f8657097d19f651f867d0289253e2068407147e0d7c34dc65d0ca11996172864d0cbe1034203835e81c3006408e400185b600040708471134611940f389ee81c30384000840d080e27cc332894f0cb61a6a4a7c649147e0cb44f24665800227cc4b5866513de103420389f309e60d7c32d85df05ca278c4a1c1f30602251a332c46b1346035c206840706c2199449fc61f02950386000851701c227bc23289f313d61644206840709f226841af40e18002038428b438385ca278a070c43913d603844f9847105cf079c4d140e1881a101c279816b06be27a432d86610bbe1a04172814513c60e7467d89888003145c21c845100020384173893f006e250c1cc82d10c7a0e0c3338370928710e42288a3513221a0c32d865d0bbe18fc17282d113fa0e4c67d8a24927f0b9c21c845107fa0b541c1c63d0c7e177c32e82e50d0628d45168a0507320ea41c1893b881a102c19c89338632237a341c40d080e2902173c47108a2103420389d5036718a4168839913650386000851708721144206840701c206cc01983fd05aa18f431f85df0c92197417280cf06be13cc34184711362269c17389aa8d0728b45028a1305cf0f3c1d483828367145c22881b307260dc42f2864305a106ce28b800101c206cc19b82e688eb19342ef86530c7a0c5400182d485cf145c00080e103660f9c21c840d0816)) (q (ReplayFast.packedGroup 6 0x274244876501ba196c0f783b707921d5a341c2c70596199e26683388ccb1d8c11c86e482cb0b1c164830d077a0592330c3bb0de9197e27782c90596032c1aa465b8dca01a437a4657846a08ac36f4625892e0c3230dc4e30699185616482cd0242048c2fb45fd81962f9a2fbc739128a1dda2f7cbdf19a9168e2d18b5b03e22ce22d1c1e703c62e621c4c5bf07b20e222d0ca1106c516765798b91072a2e622c9c53313490e26290838889fb05641fe43ff87f2068461443fd87fa13f41ff443d8b26076421e4593957e079c55b44a9895212ac2df458b847208dc3d34579899e132c227455f880605f22adc80b046a23722a4c2370fb5151e11a88d48a6b21ac463890b0b5a244228bc5a70a55143e1e78402883b087c10a43c18782259c20e45038f5a08d441544ed830a2fb220ec4ed09f61072276cba909f22ee2256c4ad047208dc3f144ad901208d446d44a58fea08d4463434589460d1224dc2bf00663302245c88f110608bc463446d88da08b411587da88db220c11a87c488bb117459081df169511760f381d916f510f60ef8abc88271aa421e8412888b1d7c11c86e2887b08b411587e088271f2c11a8888880b00fc03b43ff87fa2c7c0ef8b3a87fb079c4e943e581ae027e019807f013e17bc2fa8be90c8e07e421482d487bf0d6441a43838baa125c63c43798256126a1b0c55b0bed04161e7810486bf075461a805f17d90d2e11b82390fc90d261cc82e8868f08640f04337882632b218bc5d905ef133428342ed817e04542ec8c7f066e141a173c0bf11c10b4e31683f90b0a05741568cf319e21b3c18b85470a921892159c2b30242184a018c45d0061094e486892e847f04144a240f781ee08fa0d9c5b5137a0a1a0bec33b13e20cfa0bdc29b094905d6426829911b500c601883fc82cf10fc21b849882cb110c21d849882c7111421e849882670ae42ec84e50b7d02062a8828480ab090c140400b80aa26d41078055136a08340058953060e0cfa005c08103e6002a040c163146e0c144f68a1b00aa26d4099821112ee035c0198081197e0b4a0b1c30513da286c22d816312ee13e40b286410d3a01544da82051802273a0b2c30513da116c09982d082c70c1425e809d067d04ce02a89b5026628e4136899513260e54513405580aa259c18289ec8103027c67c8081139e275c5064133873e0e4c4c9899f144d037e0b2810680070ae427685be8003037c00180010a5a168c206817502fa167420583b107720eec46f88b911de20c414e867b10b9037e203840d0006217c06f80008223059c17340df8816101c20688eb0a5a168c0ba817d0b3a0ed41db88e311ee20cc086829f0bf903064d683fe80c3175429f40038182000c0d980610b56169c00085a30816101c2b98319069a2fac0b1853f030a03141d48cfb120221c41df891d123e30dc180801102220a2c25388ca818304ec001c00301820bdc1d883bb02f5000e03082f701821024203840b12260a2c2d585a905da0edc0018843020a037a060c2f700c216ac000852d0b4610240ba817d0b3a102c203825312260bb41db83531086030409980db0ffd094e17b840b00c2176420483b1122a13e42af81b3000214b41a4853f04a611b44f042f780c20bdc204840b080e244c2eb891685ef0ec403080010812101c2b98922836701842d585a9000214b428f851d03660d1c2eb82f7069316a42d1840902ea167420588c9122e24d4205840911920a2c0bd8291193622921a3c1b30002147403085ab0b521024205840712260bde17680028367000428e80610b56169c18c8163869a06cc5f5400380060d4a030c001068e0bdc28e806105da01e2030c06102c61024203831912090bde1a3806102c6101c1a4834b0efe0d7c0b0831905ed0d7e203806102c600041a4846d08ce2ef44858319000211b4239840711ce08e43f9434b859a0b2c164835e869301842048163080e24121a3c0610816101c0b1890080c30ec40b1813b00c105ee204840b11920a7441e416382f60d241a3817b0276058c0bd83490812102c48c88c90df60eec41e43478812102c09d886e82f7058c2af83490002102c203834710e2102c203891f080a0fec496817b09c6280c1a5853e82f7102c2038409122616840bd81751236247c296831907be147429f837908e627721a3c3490816101c48f84091226058c2af80010a5a168c2d081750b3a0f9c1b084bd1a06164c286851b0a3a1b1435f86b30c5a21c418c8331066e0f940c688b317ba325c0b782ab12360d1c1ca85611416122c4b243618692102c203891f0812244c000852d0b4205ec0ba836108e6119c5de891b07ce0c6419e8871013a0de66668c2c86c3058c2af80010692102c2038409122614fc28d851d0632322c1f28891031a2f74117891a82c70d842058349080e21c41bc883f02c6247c1fd840b080e000448f852d0b42167412c8597054a1b244538639119605d42ce828d05750de61a483610002102c20388710816101c29685a102f605d42ce8371123d0d861a4840908160ee409d891686930d241b083b10812101c1da892286c3101c204836106920ec417680c10ffe0edc000852d0b4610240ba817d0b3a101c421837911520a5c06d813286f314b44a2810517fe0a2c0348132869711b4233850286930d2418c8cbc86930ed42da8361031e) (q (ReplayFast.packedGroup 6 0x1d443a4853307de2eda09dc44b087614fc0578231058e0b2416584750ea21d0c2998ba08213112c21d853f015e08c416382cd021202cc5d94109889610ec29f80af058e0b2416580ef174204243a1874b0227075c06e810b8dc20d743a64109858e112c21d853f01de0b2c1648ba1015e08c40108015080201e4085836b0e1e0eec08e81090de5042e163844b004210ec2248443002a1c341dd811d031204260868b0080f30b2416582cd074201e41d9865b0eea1c2437c86f681df02bc05982308163112c21d853f015e08c416382cb01622e94059c5330ea102c6225843b0a7e008400a82cb059a02cc084839907260e7c05880ef160d0426059844b087614fc010801505960b345e3838d072a02c458480ef85da100a059c44b087614fc057823100420b1c00a82c905960b343a887050a660fec5e48bc708020e543a58b09034204740a883b7061a1d1c244854318a902c616382cb059a2e8c5e28393179102be05982310162170c057870b0bd2043c1dd86ef053a06942178562816702bc11880b10e261c2c0878585035a219a058c719015f043c11880af01661e740d085cd0f0e02c463486910c720a6c13240b985c21dd2059c231015e02e405985cf021d02e616582cd0b02162431d8792816708c415880af0f0e02c432582c905960b3405987750cbe037409d87310f4201e4343879309aa13ac3c740b3846202bc3c380b10c9602cc3d0868308021e4c05c8cb10e6102e6206815d05620b2416684dd0172169434986310d6a1e3c4a283b30e7e1c040cd82b28167103411882b1015e1e1c058864b05920b3426985a50d26181c31880b30dda186c20087930d6a1e3c4a283b30e7e1c0414b81f70d9902ce2068231015e192c15884d302ba06740598c0503ee0eec38040b185960b341f383f107ee1e4c058879c815f0b2c16680af07ce19941f983fb0ef602c666b83dd0302169c21340af815e067c08740af8162042c36f81090ed6136c11885c30b0a057415883970e4e02d415284d109a6135c26c81130c5e03bc05786128227042436b82310b86161415e86c90b2e1b3c678852f181103be0ae860d0c5e05c462f82ad00fe00bc07781f9198a044a152c5c30b0a057415885a50cea183431c862f0a6205c462f8173054a0aaa1cbc58502ba0ac416382cb09ba169434a860d0d5a05c41e48cf08217042432f81d701ba1c9c37382330f0502c608484db0462170c2c2815d0562066c30a810b0e4e08f43b5839703ae02c4373439785920b2c16686cb0f0204ec03c834d0d0e1344602423d881a1772085c615033608c432f80b50ed60a741e68667081a1e0431b817f05ce0e5a084c44b087614fc11881090b86161429985970d9218e4085828b02e6043a085c2c70a66170c2c285970d7e18b4155823d0d8e182c165826f021e042c04e841e8213161411885c30a66165c363860b0212318408744eb89d61ad226dc23105920b342a185450bed08c626d872f046208bc3cf44db84621e7c11b80b4846308c43cc87850db20af4278874f0f46171c38b84db18a10ffe587839315f108c6118868308021e441d8878d04621c5c3c280dd0ee60dac1ff86d5021a0eec37f46d585920b2c1668b0716160d0c58143ff804200541764231821e0ffc3cf82e704621cba1ffc6eb07fe1e7a368c19b03461b6a325c2c9059a150c32546ab99e61c72343c40b08121e2230dc2c70596186a333c29d02e519862ec85068cb70b241668737128a1db20fbc2c9059a048c09081f68c9715140fb461b81560cea304c2c9059a1c6c4a287288bf7267453445e985920b342a185450ccd177626e864a8b330b241668d070d561e244a2873a883f083c19e43ff8476043a1cbc0b30dcd0bb61dd811c85c303743d042d38aa20a0a152c02f0bf509ce22d84c117fa1a3a0fbc73f128a1e3a0ebc2c905962032087c7670e0e0a9405a8725056a0b1c165810f0eca196c2e181f704e61d6c17086170d7e075c0ce86e50156239c19d84bd07ce16620ebc0b50e4a0ad408787650cb6170c15281f704e61d6c17085a50e8205740eb861304e61d6c169875702461982170c409081a1d6409d875285a70b24166894507661cd409086f4854b16143a0427383ee043c3b285c30cb6101c0d083f918d21a14679874083ef02d439282c90596134426e834d0ea5075e05a872505920b2c05880b90dca20343a9410f87721d6c1fc81a10b8e02d400e82c708860b343aa874102ba16146348c230d0a1a1c316860905562124087823d0dea04241cb839f054a0a9c5c681d70e6a09cc56e40f187f206842e382e1196a31a206ec2c90596186a05ac0dd0ece1d042c2870702ba0bb43b185c50cbe1d4c269840d0daa085c15e82e701561d6c0d083f906ae107c2ee86d107fe1a1434381f7097a18b467986090d5a0854155854119560b4c12f80f1005e1cd405a85e8879312f41e442ed81ba1c1c176875b034232040fb876707061d9441186850c5a0ab43a042ed89ca0bb236fc407081610343b886f707661db2362c5b50449106e2e6841a8ccf1c0c4a2870c858b136c16246658cca0fec1fc87808ccb1c2c1fa87128cb70b2416685450a861cd44a2875681bb199416382cb0cce199426680dc8793027419e40dd87ce197c3a986e50cca32c43ad8359035602cc16382cb181a0cf4282866d0b82) (ReplayFast.packedGroup 6 0x41a289c51307360e745c94513971e0e7c5ce450b87322bc21f1c5590aaa0aaa088c2ed02220f8a284c5d7084d140e083810e86230c4446e44c78ade15ec2084297852e20a2066c185031e131c0ad409381260332166c2cd0afd13de0a3814d0331113e3de87d71006042c405427d8392009c221827d089e0aaa275c5b10b4e15fa0cacb4509f62d2a09bc1370331061e1cb834881cf061c0ca80e689bb16a42da8506851f22fc14788a289b71f2411587de89b313e404843e189be0f8226bc4b50645135611682351109134e0c28ca4898f046408d810e895f2284257833c881f0fec20744bf8536144a254c06300be0662252c3570f55118623084a5162a0e6457d44a5871a0e3c580446191da2c62058c0cb17ed002e00580b0889f002c254438980160e22225c00b0a15000e00580028893002c29044458016280a221c00b0a45023e005808e8203002c080443b8016305a217c00b18750bf600582fc883f002c5fc40fb801603ea208c00b0b7d06660058198881f170c31343ff845608b43ee43f180b63242026c4390931002e207804d136e002a1f0c4c70a0d03ae07580f687bb30340e9438b87160c8a076c46101d90e861d088e2809b01341ee886c809b103c2088051009a0fa41f7887a809b1044207805100990f76207841107ba258c43443dd881e10441fc83f312090f2e1ac88b680df01bc01143c98a96178a1d0c35906b6242a1cbc53d0a760aaa1c1c3830165050e1f9814287070e0c11586e2870708b405943778a66043452c4375892a1244155436b8192008a0afc1ab10cd050e0af8c33028605ca1a4c5b50b5615fa00ac0150af10be600a8cd885db005417c405d802a0172088c01502210b8600a89de859b00542a742cb802a328a0b0c01502c106e600a81b8859300541bb40bd802a02f2163c015181d023e00a808e8587005461842bd802a1af2159c01518b10ac600a86c2825300540944127802a049a097c015025d008e00a80228557005422742a584ba026a148c45b0bd505f61f0817c8217068408540ef889a03ba132c45f069104ce207813280ab04b402a42318ba62722000c001131d07e600089e683ef00044a641d7800228720d3c0011431062600089da830300044d74171800225c20b2c001144104ee0008a08824b000450b41218002288a089c00113f1043e00a82170166319a052c2930149042e2e3861082130a7427b40ef8aaa0dd206ecc5b0a6d036622d84be817302e43af80b3042e256205cc22b016702cc0de81bf0da602cc2b280b90dd208d43af40b98166159411b8444816b0b0c55640b3816613343be80ab0dba08d439040b38e4208dc39640b18ad615cc2df405187e2014203cc1a1033e06743ef4021894a08e42a4401d8b16140a00ac10f046e03640598079002a007439e80b501ba0ee43c586fd0f2a04940d381410c061a243c185b70f41007603c80b5092e02c401080dd021e01e42ea850909a2007422181d518c602cc11580ef0e361cac394812119c2101c2e9854b0bfe1aac398402180f2125c2ea810f18f2195a00ac079077a019c05c80790f0602cc01082c7002a0b24166830d0aea15f408e825281b301e415182c9059a251406c878b01ba1bf4091810f016601e41dc87830f2a174c2b4871481b3037403c82c9058e0364624862481b301e41c1849718ca1414057868b04220ff2059c10f00f202cc06e80d9070603be11586f081bb0ef403c40d9816608dc37e40b980f20b1c1648624816b0ed403c40b38532043a058c3b900f102be2a8828680f302cc03c80af0e9501e606e80ef046202e405a816500f202c41fa841b0d121acc14d8562817308c405c829b021d02e608780dd04e208c403c80b102ca0fd420d86890d6602e406c822b0c1103be16482cd128a02bc11885430e8d03761188079016205941fa841b0d121acc05787330a8a158c148810e817308c40b880b081670eec05880af046202cc0588079089610ec29f8021058e00541668bad17960e5408e83fe816302bc3a24079815e1d14225843b0a7e08c40588109027603bc06e839502161004089834300f20eec0c085cb0b8602e20c0c0af04620b2416581810ede1bcc40686d1053e16620c0c0af06d61d1a089c3950042005416482ed1609042e08480dd072a03bc058844b087614fc057823100420b1c00a82c90e0a1d2c089874306862c1408e8151076e0c343a384890a86315a06ec0ef0162112c21d853f015e0b2416582cd17820d0c0c0874b0e860374406810a830308c40b28109059203bc225843b0a7e0b345e080b1068604ec03c83bb059a008400a811d162a00dc20b82310b860b245e08343145e0f9c05784010312160c0c083cb0ce61afc4ff893118410626387810d0de506062e1800105920b2c0af85830e121bbc2f4870d069a33b42688c2a82e314cc0b2c0af0ea104ee057823101660424225843b0a7e05c40b282cd02762f4a0b2c0af0cca1d4209dc1090162112c21d853f02760d0c0578021058e0054166838d16fa04743a182c7059a2df40a880dd02c905c6225843b0a7e00841638015059a05c40c0838d05da2df20c0c021002a0b345e9839b05da2c520b8c021002a0b341cc8393073e0bb4588413b85920b3409d839907262efa09dc2c9059a2f041c68bc28213042409d844b087614fc0578231058e))))) (q (q (q (ReplayFast.packedGroup 6 0x211c0bb892a835f01f4151828b097a17240d78241020f122c44a8231017a0f3421d822f020d09061058c70835f082c113409f8b920694622809e834b081c08f409f8b9201f4209821700420a8c14584bd0416069408583e70c0a117421e8967147a035c04f8b30834b00840088c3f088230dc08583e713b2079c5ac410b834a08e411a88b111aa216408588dc834b113c3138195846e1f7a08fc03f023e104a0bcc8610f7a0d6443c414182c20d4a09fc3c51906089c32a82c280fb083c03e40bd891602f411782370282214205ec107017a08ac1fd889682130f641e8833a80fb042403e813f0416089c0bc413f827e01f408484cf0996045434580570176172c0e0824300e2008a09fc20b021204fc113807d02f30c2c1fe416f99ba0b2209fc07d0212172426784cb027e270c05c83e2827f132c267820b0b9206f402d82fd060201c4345824f0caa007c15280150906090203ec2a902121724126807d0172133c26583e30d160a2205ec22b10a501f6183826104c60a2c08484bd0b92019c185807100fa0ec40d782e71926009c21385c1017a08dc09f81410c2213ec5da896716bd0506245822f07f6223209fc22f10a102f62298107017a10642b48967024f2eec1ce8bb4820f20ac42c88dd1162066c08683fb02dd02f605e82bb034a067c40940bd8c6a180c0f3822b0ad204fc40c407d89960c1c154827704f2016c0de820b04c20934131828b097a17243f58107192600546418c5b0a1a13442d9852b06d20dfc05e8023061e0c8403e8127046e050442b88d9115e235c4688c8f0b860fcc6468cf082830f0c1ab88c110aa042c456412789f6079c24681950bce1abc568407d824e01f446a88dd021622c203ec07d1256050c490407d80fa0f32093c87d10f2216445a807d02f1009e2008423184a009a083c25d088206f42ed80270b1e041c01183210179041e083837d077d04262e48413021200fc103811f8d2e31c2084c5c90826082c084803d189a31c2084c1270212133c1858011023e110461f83fc823f14fc12541098b92007442284130996133c2568383097a019c1f185270abe073400a86370caa09bc08f852d053e04240a04241856e176c1c48998824f090423884cb024d090615483830b92090420984cf09960f8c2af4109821216541a588dc8abf082c472857886f70d841df424185520c1c1858011070612f42e48c4d0826007425681cd002a0dec1d8802104c6164c120855f069614cc2f3455f8b4a157a09ec543027916962f382350a662372120c5a5069613ec299841916ca2eec1208bd68b4b21142af80d7046a237442c88b10b860fec64b4593804210041c285930b4a18ee4b389068b2718ec1a584fb0b2518ee2af80d70a4614c455c81e7158d157e40587bd0df61f821bdc5c906020c1c30a841319be0aa41df894506f6157a229c83b121e114c463422799ee016c67a80bf044d18e60e682aa852f0f8c14b4637848a0052318c29b0fd9114e229890280230044621462f80ca121c06e4527989a185401e8077052e094420a407d882e01f2229c29d08a50a9605d82a4827b066c09e42fd8b520bf217cc52705f10ac60e482b08bef173462845658bee0e0a0e4c5650705009e0e4802686e3066c1b842c7833619ea11ec2b5047904f6091813c849f19e4163412787060aa41f182a90c2a0e0c01f8697024e093a313c3cd0faa1f9408587b48c4b0a7c3f1461b83c607c45af4615801e2fd22c1c5210a56160c15544bb8c120e0c25d461398da0cf2191c3230679172e2e581bd050102f601180bd054918465a881e71799158e1c885631765183654481e5166d110e27f85010902110a165c1e717290a5e33c82ca81d303a414b46098b921de2303c95f195e300a2ffc299051a207a2e4c30b193905e62e4817889770acc25d455796fa155c5d784608bef02ac425444981ce097422445f3892e327219bc337082117ae2f18a5f03ba2c7a2f4c4e51179178e0ec81e503c629c217ec1bd0b620f8c17e45dd8952074a2c4c493055513862c48a7503b229a226fc5f3180110be08d81190045061e26f84e1030d009e013842e85eb0bcc17a81108137062c04d81288877223442888870cee205a07dc0fb023904de21d813687d30fa443b424f850e093c14445d5943e0dba093c129024e0aa22d0c435088214fa191c32307ae0cfa1b1c5a11841022e1a183630d36022a07bcb8101ed110e15b82ab07c6110c35345d384aa097c14245cf850a172c2d485b517c1172e1f182848b7f0f8c64d45a5975a2e9c57c444988861122255c4ab0b1d167e0c784c504511666290833e8b2f100464c458b8802274225dc4bb055516260f281dd1649118e0ee8ae087d7117c231881116cd041e1268261020d01f603e83f907d621d22c1c33d067e0c7c2014581863a2faa2b7c2b9044a2fb402f856e8af7017c0ea4579850e09341444485842e02cc15c841104520f8c24281d48adf10bc0ea45698ad22d241ce8b4e8ad30e6c1cf8b608ac70e6c230455788c20e7c5be454f820e008a19bc3370aae0aaa1b6c7b90fb61fcc2d687f682bf06ac0af859f06d90a5e44e829711ad0dfe1bf83be8a971f9c1ab87f28a930bb435d44af888e12ba29bc3cf13a114c61ca839f159514be0808c368a472ac455a83931565109621281b08a43143c19e44498892) (ReplayFast.packedGroup 6 0xbe214bc4631211088e0878222847717ec54b40dd8426039420984cf04160a5c1d880dd061904f611d88cf027a216a169c02d006e293214bc20b04260394131820f049a09841c1841305a6100c267830d052e0372170c34f069a032449342d3804201640f381f30c01037631782b1088203720c6c223031a063c28140818d8a020211dc7b1105e08ec42740fd844a0ac411185b50b66043c07e88c281030ac4111818f0102043a165c35706ba1f6215dc065039e22f402f8354856f0d6c45d406780ce20cc1ad8846854f03141b542a586ae1eda094c12905110a5e26783ad05e6152400a42938c1e2a541c78a9a850f0dec154428390f60fbc43940e1801a038213cc3f504b909de153801084bb05e43dd835b10bd093e2d885b50b720cda118c2310981092e4d28bb116260e4c57f42498a4614c44d48ac8830f061c64e422f8fca0fe43da41958b9a15820c3c4cd030e065409b846b04d209544e684dd067e123c30483830776160a0bdc33f02f60cf206cc3990b2203620cac20d026d064e4ce8a5e830f064c0ca86090706061c4e54195892e064e26681930d6213741418255026d036606c82d88327133427882490bd6064c0ca820308b6092c60086a10c8a1a3c11782d4849729e40ee8b68849308342f542418a262b9c2858af6832300cc0c8423197fa0b5204dc18f013508be0198a4681b32ff406c4227844e0a6431242278f4e0a6c3d7422189ca05ba0d7c1e303de299a0d2c0ad0091065654781dd16e9064e54281dd16dd05ee18c8402802f006400b4177945604da09fc3530192324209bc5eb0bc611da069cc2f01a5049e2348c4e823f0f8c143411589020d7a083c0691071005e00b81690951039e1f1828281c71a9c61a406b805a01aa06fc45708b62e7a05fc467093102e60b0834c815701441fa83e8814f0cfc19e83d509ad029631d88f280ef1f6c1e588c4807700ec03b880706b623e203bc35706ba1fba02dc2ef01c5015e033835d07bd00ee405892b06b223f2008c0110156004401d807700ae016c2e484130412088a04cc55708c20e742b1405988320164093408184920a2203ec3cf070901c60f881e316a501b61658b3680cf1eb425287a880b310640c9839b17ad01062f78cde807f07fc31c4011814a01f42e483b9060e02e4008803f00b201b4345833f067a148420183210046095413380de80230c1c18580a5076a0ee4020807d0b92019c05f833f067a08542908403013232cc05383d7002201c4057808103c607c41fe85a31696047c1c9857316c902be2a8824e802302e400881b1188a02bc09b821d07f902be057818f01ce0b4c11482590691039e13d811504dd02be0cc821d015d019e183807d06160f0405283b90b92019c0d28177067e08c40ca83e718ea0f3442c40bf80b60ff205dc43f086e12ba052c5c90172010403e830b060e041c038806d0d1602943588175067a06bc1e040a5820e039c345806d00e20c1c2e480b9008201f40bd833f067a029441683b10176108c21f8447096212d420881af0ab90296183807d067a05ec083806d0b920c040e380a518da0cf425c833f0d16337c05f89d1017a0f541df85db075e16d424240a580fa01042e480b9020e01c4036868b02f60c1c19e830b09ce0cfc0d787eb038e0f9c09f88950462065463483cd0d12236c052889e835f071c0d7809909720f8c12741af838e04fc12a85d3050205f62ac8c9282f701f40838307067e0cf40bd882d0b1608520bdc30700fa1724083804106160cfc19e806d060204142ed83fd023f0c0467a8227187e337c05f841d03fe10d44e883d50909041608283be820f0c1c185830100fa172420984ad19be01641e08175020d0166183807d0b920cf419f83010826337c30a80b9008200fc08f8697080a071c0d784b9017a162c02c82970b6a0ebc1104107867e0f9c19e801d042a162c0108107062205da082cbff020a25120bac17b02e904560ff81cd072d02ee19f81150176165a020c3070081041e1e6823702ee14d2020c26100fa1724020817d049a02e415183b9076a08bc110807100da0974345833f067a041c04c854e844312cc2de86150022104c11084ef064606c409b422f82fa0c0412084130572337c117424181ce0d94117c4c7067e0cf41ea89d0834b0ee41e08534832b204c407882a82fb097c10a410b84720652083c3b90a410106183804104be01f4053c613042901060e4826104be01f42e4804100da01c405f82a9020e1a2c08a8215014e07fc2ed802305b60f8c2bc841d039a112415540bd867a14dc19f4041849a041c02080bd0551041e180825f00fa0aa410a8cdf067a0cfc2c5850f133102f6008861500ee0b842da8414813f165c19f404d88820132040c5ff11360a4c413407d813e0c2c03e820f07f901f603e809f07721724085868b00e201b418584bd041e082c1138551010208bc12c83490afe320c2e08107065602f430d410b8b9201f404f8301060e0c2c1da83b90826133c66f810b04160ac4112853b0691042e2e48021034a104c0088615097a31340be853b186e168c08581f103c62b5c1ca8b4a8217042c1c6839115cd05f6275834904de0e1c1058bed031a05f41958514845f089c152824e813f01f42bb8307013d06be30a801105c2104a04fc07d07720ed4185809f00e206ba0bbc8d510f2)) (q (ReplayFast.packedGroup 6 0x75c17d82e502250dd60198a4286d7255449f865886b70d6c610405387a6014a1b2c64302da25ca1afc171027607e422f839f06bd0996204840704ca0e644dd435f819e193c174435b98160b921abc20d03010cbe197813a86ab08d4116888686a310342058a32869f119c2ba8498869b16ec2fc838480430704010413f85fe0c1409f830b030d0d1e0e0846c8573122406f40fb857203ea179c2b905e50c4615c85dc80bb0ae402e40178572005a171c2b909ed0b0615c84a880170ae400542838572112a140c2b90889040615c8100847b0ae420f419985721042055c2b90331014e15c828080a302ac171805100a5077e1cd82828213003c00f810883b72a040f28b30836f048c11e41618be2295a02dc05b02c105661db838681bf0d340088159069a0c1c0db83fd05fa0b0406f81db16f6116c0ef8abf00660b5431e8be903820c4428284128623085c0f0820316d5037e0db8b7303be2b0c1fe82fd05822e4406f803305aa18f45f4834704062e1a160cb9f03b62e120efc20d07f906de17e834d002213f40ef81f1069a0c0412f8b7516e213d40db820316d106de23c82c104d22ddc22a81b704d22ddc12a8b6d0a220c421a6c34f08660d4453b81db06990d4621981f106990d3e21981ef069b097c23d413f89c6337c09f4283873201aa068c28301a220da0adc30702b50cee25182f881c712040714337837a0acc272824f0bd10c8e2518284861b337c0534293911a08b43f2428589f20be2118c06519220c320e4c4410b3607520afc02102be0b9a00dc01b039106fe22681be811f0ae404741ad8bb22fba049c05f0125050e0d681c10285027e04f859883930034149410f8392043a0dfc441050900fe0df803e833b0aac18f84ba8337066c0ce819f0f4d01ae035823105fe2c6a118c06b060207cc52c406b85fa2c7419b8b01161e116c582832314b200b4347804f0c7a191c31f86410bbe17b432e869d09f207cc06d82f909860d9c58d806b046210ac0f7833f05d60f9c05b42318616296417e8b1d066e2c0427c8230866f0c1419b830714b10cde0f98b1a864f116c26f423188b600b411884a315ca08140f28ad886470c2c58d81f10022056457b42f7800a085c19042858aa61522109c18f050a15ea097c12f0425039e627816701cd0ae60e082f70572104a17bc5bd0b5e0bda190c1c108250c462518c0718010c3e122824e8377042c401417f807a1ae207ac67102fe03d41d340ef8376071c0e281fd01de00fa17ec1c100290be622d823080eb01d400a42f3895228aa178cacd166a0e5459c41fb83f60f1a140c28103310bbe2798230859714cc0fd85b6856f16a428b4281875614ba0bec28102fa326a144c289014908fe11f8bfe84ef0f4c19c421f87d62d32109c21f075d040e081809707b60e2a105c569159d0206040842d06ba0ada0d7c7fd06b223c2093c86310f60d643df40d1903a2092038c1af0c190056038801504160e0c182830b01a2132c16583bd09220dd41dc82130416083c2b684bd026e0bbc62d801d04ee049c069806901ae078c5224277835e09da177c6c118690b2e0388383041600540688465009a104a068c30b060a1194264848f0a0213fc0c3811508860344635818f0b9d01c617782cb077a0042036c07100d90bbe1658011099a005410783b7060e054426584cf00220e0c1fe82f104b20bba178c26f070e008412981e301490bbe2d085bf187d0b2e00a820f032d0aee116888a802b098c266801484bb0ef412e42a78b86161a152c3ff0f8d0a760f381f314990a3e2b48ad481270874049428983d22422141c29d051d02be15180ae84fb032465c41c180ea1de2068c1c104f902ae06880ab0505022604482890a950a7614e87f085270bc40e9425d80220c320bcc17904ba0d740bc82a504b90a261ae83a084f329a4537839914c103e607c83ae84ef2cdc4b38b8a849f11042aa86a6821f043c1618bec80df01cc037421f8b52093a026cc4f009a0ac20e6c011032d057e29984ac828706ac310413d85262a9a05ac29b052a1f42024c21f1921005600a857d00920cd41938277054612f42098041041e082c20982170772108409380db01ae02d40f38a44802b00540ac8015077600541508049082601042568305041e12f414580210842049c01d823902be151a093c44f046e0b2c085411197be17f415d4015870601242378327066a132c15483e3041600542bc82dd0135005600882610092083c126820b05520a2c16e832705c2049c23783830662104c256801d0042072c0e68111002a108413c82a707620da40a18289027a0ddc08683fb03e62c5a170c35100ca0b820b0c16117d50a9e177852b0b4e16cc15342ef8b5216d4153c4ed084d09e601d8533054e014413c42e78696156a153cb6103ce2f5a024c049052f056400841d3854e0d4a084c1fd0445037601182a70b01020608487e080eb01d4008405d802e074a024c779041e084c02e83bb04c2012406e820b0afa11941548bd90102104a128c0db01ae292202ec21301ca0172084c2cb0fbd017606e857d0bb601740a98bd91826104c010847f0b42000c6128109052d017606e857d077e0e0c232816717b211f420982a900ba0942144c7b5047221620a1c235046e0a24400814310150a2611a82370f790946112859f040e0a2412882430092) (q (ReplayFast.packedGroup 6 0x15d423380bb12822a2a05dc39504d2064a031c26d14bd017e05d8214808301040e7805f00c503962a6852a81a3002c29f40cd949a0e7c53740b78aea16841a7405b80b6050205ac92918a60b7a055c31d0679029e0198326805700e4015401b8032006a050c439037d026e2b2819c812f04ac0be409589aa0a92045c7a501a203a2023c253049607ac052403d86320b8200ac1c10959004e0d481a31055003e1358261008a00f40cb800d026e324404b8013001e10bc023804303820054045821503fe026c24b808d012a195204dc197003a026c17f830d0505026e256815f053e2cfc0f28a90812f05dc0cb408f867e041419e408d891e1622033ca5f12ce2a12032c08d012e02aa031c065117a0d4a012c179021a009202bc14300f2215a012c05700cd005e0318a2b04f602840478095004a005c2628481093211ac137409580c612043048c9103aa04d41df85d9002a3032047c025002e018c2628481037a125464881d5026a04b413f827b04de0714077820d041e0b24087809b0b6614ac182807d067d00960318025026a28aa012c06314560094233857504f6131419b8c4e804b009423385710142313c2ec83be804b06f4240827f0332025425b8063031e05aa00bc48100c6324405084c5002e0bfc0c7818318d6023c18281d5099a32c419e866d020a0cfa00bc0a7098a018c182848103aa09ec09a8017008a10e461c8451004a09c4024c049166a2ce459980f705a901260e189670c322e240758b8c802f029c0218045001e0c140318c9109020bfc66f84c503aa06f413d80e705fa08540248016814f063c0c1818b01f5028624083788117005420e408381662fb201ac03905a500a601b8035005101ee4a28082809f03341144017814e0a0a002c0b50009002600b81d4800b1f8c14687d280032bb40008ae7060a00040bf8ae68003000417e8af4800313e40008aaf000a2b8c102896715990016002800915ea01d40b88a4e801300145668039067500160048a4f00ea2bd422d84a309821a645f4804f15e60be4002821704320fc456d404f80ea2bd4251845b09120bbc28282f6801300b4004832315e900260008211155d00060c08af300020bfc57440018002293c0f28acd00122bd40278001149e060457981e5159a002457a807b08be01ac04e80e5070603541f281dd0116085c56d8aeb09020c5418781d080f70354661807f009f081c57140098002293c02780d50066027416784bd08b630841428291067e175431e864108560f9c2ef869d19fa02dc261400183022bcc019809d059e261c03a8af508b6035c1938ae306de0be42ea8363198618f43238641085610c424e849f0682002403d85df0bea1a7418180bd0142130c5748aef0342171c17583a3024a0e940004181831201d40c08af4831307cc5274181938e190434e834515c6080c0f38acc82ff05fc1838a4e82ff07cc579417183ca07bc5664161853a0582068c35901a105b61aa84da81f70b8c07d416b97da32420b2c1cb015d00ae015882082970f6c13b414588be25a209dc235057502e618d80b881eb18241c182b28167085c05982c28003000407a412580021a4a090c0010c2d044e16081d4819f139412788bd030d03061098bed01c5025623382810555000600082ff018100060008095030207b40eb409584d20252000c1f700020c0408940c18226000606081f90002033c18581d705ca177c31e862906ad033e06081f903ee00b41a8864d0bbe194c31e8001081a102416a842908b60c4c197816481830004067830903ae030417240cf800207dc1a880c1866a0ca43268165024204ea000c1450002259c0c04001812a03041368000818305c40a280330812101c0608165019e069c1cd836505b1033e06081650296075c0b58113012a033c09281450a3a0b3c1d48d01067905ae0b8814500660d6a0a5c095019e0494079c4670aea2502060c095019e049428e80c103ae15d468140c1828a05c4204840708ae03cc0d3839b02da030417440f3828a115c0b8832b12ca04ea067c171028a0e5407986690bca194c33f8643057e05942048407019e04ec1958373034d05160a2817103f200040a581a702da0254239840d0812102c20382dd02d6217c388887310e20c6417a847482d7069c04a847308160ee44a0812507220ec4432414b864a04ec06786590c3e0cc40b28095029609a40c0414584d60252090c653147d025604a812102e205140b58265024a0b5c0fc839f000223d40bf815303ee08340c481e903010b5e04a817106660512132c39304c905ae0a2809502e205ac132c33303f105ae0a2812105fa059422c809502e205ac0c0803905ae18f43248a3f065a04ea0b5c095041a05c20a2c12105fa059404a8171034e05ac13281f9028a1a04321893d06ad099604a8171034e05ac17e816502420ca433e813a82d70bf40b281210b22116404a8171073207e418281d7065204ec27a84a0812b0bf40908165012a069c2c8826503f20c1418381d703e607da04ac2fd02ca02540c0816b12ce07e20b5c32506d604ea04ac12105fa05942068375012a07e419282fb02760c14089895503ae25bc328409582d6049404e84090816101c167839f06be0f3c04a437584ce00021b5c40d06d505ae1ba81f906ee04ec0b58325034d0dde1ba81f9081a255432885e1060a) (ReplayFast.packedGroup 6 0x8540fe800f02ca0ef4029405d80ba049411b816280bb08d411c88cc80a703845154051825a08b440b4017993a0026182830b030e123c1db805100a6133400b83b105fe13741d781990226052c0044053860a0c2c0c383b105fe1334249848f00362ffc11f89450cd614a40d3831f01360ce4049819900a5014618283b105fe13341db8493091e0ed400d805117fe08fc4a281a70a52026c10480bc80a3022c01b401b993a04fc006805d00be138c00d81c900a10176249808d05fe02e2028c4e30036172405b805d04be069406e805f099a0eec1238bef056e0e04028840309c1017e2668c9d005204fa02ec4cd00863272014c57d0552097c032800d060a0bfc185828b008600dc0d28029016232c411083bf06fa0144201807b00ee06fc11d83cd020d00a6126802900ca0c14247857d062e0a1c0cc831102960172014c57d049a0c14006825f043e0194249848f0616010c01b84f109c6139407a81a500be324400c8029077e0664050805c8053097c20b83b1070a10041a3802900f701ec0f2828e80f703345558a550a722a5a014c02903be082c0e1861d0cc60d9c06d8a9b073a294202fc5b30b6a0aa42bc8361050e04a40c1805f03d90196249800d00ca09340d040658afa0aa417f866100f5010e130830b060a061c24780650086176407083dc80870c1403280430616061c17f848f092e0384182808f03a9010e03282ff092e010c07185a901ad038e1858305030e123c60681d1192204c432a83e1011901960a980e306160c140c384810232046c15e82e3029a051c19e833f00ca0f5c07340e382a60c2c18281870902124c08585ab0b52010c08c80e3057a08245f640e386160c140a9818704ae038a085cc0d03a20c3c1f08180806b08d446c402b835204ca014c035005600a2082c1bb0216151a037c10500dd02460e0809080c3070403041af838206ba012c1c1004903a60e080e880970704025408b8382022a046c105011902e608280b880af070402b416d838205b20f6c1c10699016e082805a83d70704149419b8382066a0afc1c102bd06ee0e081ba83d304142174129820a04a2093c1c1024d02060e08080812707040494095838202520e9c10503a5037608280dc800b070400241dd838208ba0ebc1c1044d01de0e080768077070401d410b8382042a0bcc1c102f102260e08088839f070421241cb820a0b320dfc1c106d906f60e083fe837304141cb4079838201e200ec1c1003906c60e0834a834f041417641a383821aa20d0c105037106760e087ec833307040d8419383821eb20c7c1c10f81008e0828022831707043eb418983821f520c0c105055505fe0e087b282fb07043e7417783821f0a0b8c1c10fb105ae0e0880482d307043fc416783821f6a0b1c1c10ff5053e0e087e0828b07043e6414183821f4209cc1c10f6904d60e087bc826707043dd412f8382202a096c1c10f4d04960e087dc823f07043ef411783821f8a087c1c1100d04360e087e4820b07041c140f98a660dc207bc46b093103660b18167189e047a060c69d09b102ee29985431271027e1928a86812323043f2835911b10126024829505362262030c8cb0fba0d6445c405f8802334a01bcc9d099a13c404f805f006e172400680f716aa2d445338b5717c602443508645028a02ea01bc03700c2133406c81e5154600440608539161a053c0f18b9681b3018401b820900be172407c80d903ca29ea06cc039193a13c425181e501b2003455240f983ca2a7a01bc0610412027c26684f116aa2cb422d8c010d4219140828011006e03e2082c4cd16aa116c3478a6680c302dc030405f81ee027c26680bb059e041402f8613099a0852082c09f017613345aa85c904120cb459682cf09461334278833d041a09cc53340f982a22b42060cc9d099a00345e84037993a0c2459684cd16aa128c030803709e20be202fc05f013f030464e405f993a0c1464e82ff193a18241c184cd00be023410a81fd061630340068cdf013e0adc12680708183097c182846b091e03e41858187186a0c3c07a80c081f3123c272830b04be0c140c380c1899a080c12a80c081ef259c05d40f38b0a103a077c1d901de0a5c0ee80cc81df31cc00040cd819a2982075c9c50d1e291a06bc11d102a03e41df40d183820b9a05dc06101760c1c12f8305019f033c0f781f11541033e54481f3172902ee03080bb060a108205dc06106120a5c03640b7860a3272031cc2501a10186030825f1716018c5c581f106162ea2031c1ef152501865a28061168a0a5c0f28a9280c3078c5c5404b8c620202024c8a3051a22fa016c02d050900a60148ace801b03cc05b82fd04d201840e0830b060a098c0678575001a0124075807104120942024c06303ca2cd2006c96700c2123c0e0838306160c1428f82630a3614640c380e302660bfc067857508ce012413881d50a4a003402580bb0272082403880ef01ae03aa077c063167a034c14840498a3e0c14067830b038215d40778063167a00b422d804881df03ac07780d781b6035c1048a4481df08241f640eb844e166c002406188ce03d40308506819f0c2c2ba84670a7e045c05b851b0a3208f413180ce81d308b43da40e785c604640b440cf8882061c06780c189ba030205dc941077e0804097406380c60c145424063817600044b380628177)))) (q (q (ReplayFast.packedGroup 6 0x1f422380868013002402e406380120362025c0090095004e004801280c3002405f40278012009a02fc00901a1015e004810480a70024040403b801200ea028c00902e9013e0048178809b002404440218012008200ac00900290076004801c8093002425f404580120672021c009032500e6004818a806f00240a7403580122162019c00911b500c600488d4805b0024458402b8012234a014c0090eb9006e0048760802f0024415400f80122332006c00911b9002e1fb8050800f00240038859046a04d2003c239046e04e2000c009060a0004106804505fa0cfc19e800708d6097c17f800b000603dc4c28c4f009a013c23f858b01ad001e17f8cdf0015000617e830500020cfc19e800f05fe002c66f821513a209841eb8031043a04da000c209000209840384001860a0bf4006821f05fe005c19682610036001c0f281e30001001e27c8b2b09821a64324800716822ca40fa8b42800f13e401682f914c629941a18006803700a453681ef1679005e18282fd002e006c014c96703ca2a6200dc2fd14da07bc1308b3c802f0bf4182801709f20c14006821f0036079401c8629067619040ed80c114f9006e182800d005200ac00d83388057079454d402983ca2a5a00dc0a9001e0c1400684d90b221a8c34f861f0d4a307c0ec8a73003604f407f881500660f6c011814d0581006e07682571505005e00484f9001a087c00b8a6116922d3c06d8591025d005e27c80170c821a746008b3109b22cba00bc68f04f20b42004cc9d061600241dd8029004a00341458497091200dc00d8017099a010c18283b700be0cfc01589090492019c06a811f021e05a405d816a80530c140144033876e25e2014c00900860c2c269800d099a005c19e848f0926006c005881b18d602f445082b7006609140144033899a005c00d800900860c2c269800b18d602f400683bb006e094c02f402980120eec24b8037003625f40028359009100262668029092e015c004402f921207940524017993a0c2c64e8497003600dc00b800d04be1224145809d016e00cc1dd804305fe055c1db805f00ce01941f3832d01de018401a828b00ce00940318053005e22ec42085430a66159c5d0806b0d6e0e543058671196e0e9a031c28b01760abc31a862b04ea018a032c28b006e017c00684cd06720264081800d0516122402f809906d2019c077806480cf009403382cb07ea0f34017406781221da409340658516017c0308065006b00d40874065804a00340328053005e0fec29982a105e62e0a032c28b01760abc31a866f0792018e15088aa80c30184031823502d1018e1e683f5035d017e03b8235037d00ce00b8c9d099a00a200bc5f3002d002600483be802f00cc00b80579962002a019cc9d0086002c269820918d5005e00b83be80630b8c0e780fa805f235c47d8116800300cc542809f00662a141998a4705fa2a3c0178269000100be0188a5e800300cc54283330002297c5238033150a0bf45478031013d00061338057000200cc54282fd151e2a4422c8a47005e0c9454380d309f2181a02bc03306662a12019c03305fa2a3a019c2cf00ce015c101803280af0b3c106806680672a145238a7908b600cc0f086230c8a03aa019c057152200345468a4714f22a1401984f5014d00ce53c8a47150a128c019823305f1015e02b800104ce019a02bca4714f201fc2518a85073e2fec0c8849b0c7a2fa411981e080a704e442b835906ba215400d885880a3173405a4043899a010a00ac003002900fe17e817a80570bf429040278006057a012c079028600ac02b401f82ce0d7446240198602337a005c0030642068c266800b003208d409d885103d621fc2e1801f02da14141d88489077602540518050803f1c8c38f8ca906b2006c44040198016000c0bf817702fa063c0a2829b02e618cc35680f3068d002e001822b045a07ac0748189022e170c2c2815d003206f42a1800b0d0a007c03c816d03ba0b7a00fc22d04560c8426681ad02e20eec115819b036e014200cc22b01d208b40c4815d03d616140018117003201441a385c301f100661158003045a045c0f5818901d20d1c07986c70d1a17dc1d9816c8017161415a862d0242086c15640038be60c84001857d0016037c1518bdf04b9002e18282fb000617cc1de83b904be0a5c1308cdf0842058401280888007006400f856b0ae6002c00184e9037100660298019003e14f428d85b30b62163c03184ab03fe2fb406180c70af6084c057825b015a085200cc019003e00fc2d983bd0be616340dc848700be2fb40c2807b004e142202fc3bd010500fe62d81ff003e146c2c7853d007e0c64088401f877a00641a4808300be071462d81c700a6007c03285d70be62f7c03dc01d0022034408280cf00f605e414c85ac8107080c02f407b99be02040674065869213ac2b781ff0395007e0b2801f02dd017e00c81cc80a7037c00cc019040600640e281c718b6099c17e820d04d209540298109044a0ac4111818d07020c140da405389220bf4029854d0772084c5f685b301ca0c142cc40538166020c08a85510425006600c82570032096400c830b060a17cc1da8021070e0a241294019803200341374019801a0ef40298209001e017c00f8019015e28ac24a80fc80bf003c08e405385fa08540fe8053002204640374053826e) (ReplayFast.packedGroup 4 0x1241db812b0b36003c00c8021001600fc056800500560c6401e827d00aa008a002c0f100190006002802506ba045c246801100021fac00f82cb02190006002802506ba045c2468001028215141ae85d10272059c04285f6800300941ae801100a60a840004005804a0d7400880530516075c002800182ce04ac2cd80190002016c03180cb0192037c0048230800310d40e38009032e01840008012804b004402b401985b6016c0c280c5019207a40ad401380120094017401187760ee400883b10025004600c823907620eec1dc81b10b8a049408b801103ae150c2998123058e04e2009c037001a00cc00980210a6600dc0288017001a003c03482a6803308e40b34011825a08dc021400b815202aa004c075052e0c1c185801102a20eec00c8009067a0834036804d0016011c012c15904dd002e008801907760c2c14b8075060e002419e820d00da013402780a900de05541de815101be1684005804b0b3a079c178400b877a0eec022804d02b20404109854100a6012c253803a8013006400883b702a20c2c14b8307008201641dd804f077a0114026852d076e015c0258009004a002a02cc26900d90106010804100ba09040f880588083094c0f8824a803300440a480730616037c14b83010032010404b81b30486074a02ec3cf1a02)) (q (ReplayFast.packedGroup 2 0x420d86890d660edc0928543004e0652004c239000b00d4008801b005200c4000800d058a00b2000c001006a00440198841006200dc0298009000a005c0348c750041001601080110062002c01583b7000a003a005c011006200dc0d5803d001a0ae41654009800200d400880310066014c17e828b00a2) (q (ReplayFast.packedGroup 1 0xe431985850d5a103c01040018006004402b80050002002400a848d053e08e40fd81670a660432004c015003a00240b3800b07ea0432005c005091a) (ReplayFast.packedGroup 0 0x6000414d801480070004003801500be08d411b819f055e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18403 : (runProg 6 (evenMask 217) (s18403,get4 s18403 0) p18403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h24 h86 h88 h90 h94 h100 h102 h104 h106 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4895,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1075 u93 93),Z6591,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R u102 Z2376 102),Z3433⟩,⟨⟨(R u1 Z201 1),(R Z5456 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1388,Z6792,Z1388,Z1388⟩,(R u113 Z2624 113),Z3746⟩,⟨⟨(R u65 Z447 65),(R Z5839 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7136,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,Z2896,(R Z4120 u126 126)⟩,⟨⟨(R u79 Z742 79),Z6099,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2128,Z7387,Z2128,Z2128⟩,Z3124,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4987,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1171,(R Z6647 u104 104),Z1171,Z1171⟩,(R Z2479 u44 44),Z3517⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5606 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1423 90),(R Z6866 u104 104),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2706 49),Z3816⟩,⟨⟨(R u15 Z518 15),Z5863,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1906 102),Z7178,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2952 113),(R Z4326 u96 96)⟩,⟨⟨(R u15 Z762 15),Z6194,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2189,Z7740,Z2189,Z2189⟩,(R u63 Z3239 63),(R Z4728 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5044,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1260 u26 26),Z6708,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u113 Z2531 113),Z3635⟩,⟨⟨(R u79 Z335 79),(R (R Z5731 u96 96) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6975 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2776 u22 22) u38 38),Z3874⟩,⟨⟨(R Z590 u44 44),Z5966,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1977,Z7248,Z1977,Z1977⟩,Z3018,(R (R Z4472 u93 93) u96 96)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6231,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2300,Z7786,Z2300,Z2300⟩,Z3264,(R Z4801 u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5169 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),Z6754,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,(R u49 Z2550 49),Z3692⟩,⟨⟨Z390,(R Z5818 u106 106),Z390,Z390⟩,⟨Z1783,Z7067,Z1783,Z1783⟩,(R u127 Z2837 127),(R Z4004 u93 93)⟩,⟨⟨(R u15 Z633 15),Z6031,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z7289,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R Z3092 u44 44),(R Z4543 u96 96)⟩,⟨⟨(R u20 Z978 20),Z6487,(R u20 Z978 20),(R u20 Z978 20)⟩,Z2344,Z3320,(R Z4856 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4901,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z6603 u104 104),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,(R u63 (R u15 Z2417 15) 63),Z3452⟩,⟨⟨(R u1 Z212 1),(R Z5461 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1393,(R Z6822 u104 104),Z1393,Z1393⟩,Z2647,Z3760⟩,⟨⟨Z459,(R (R Z5846 u106 106) u126 126),Z459,Z459⟩,⟨(R u100 Z1860 100),Z7151,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R Z2910 u88 88) u104 104),(R Z4160 u78 78)⟩,⟨⟨(R u79 Z746 79),Z6131,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2134 u106 106),Z7568,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3140 63),Z4676⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5008 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1180 u88 88),Z6663,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2510 49),Z3560⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5643,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6873,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R u113 Z2727 113),Z3830⟩,⟨⟨(R u79 Z543 79),Z5869,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u102 Z1957 102),Z7192,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u113 Z2958 113),Z4348⟩,⟨⟨(R u15 Z766 15),Z6202,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 Z2217 108),(R Z7751 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3249 127),Z4743⟩⟩,⟨⟨⟨Z87,Z5052,Z87,Z87⟩,⟨Z1277,Z6721,Z1277,Z1277⟩,(R u113 Z2535 113),Z3642⟩,⟨⟨(R u79 Z344 79),(R Z5738 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7000,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u86 Z2783 86),Z3879⟩,⟨⟨(R u108 Z600 108),Z5995,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z2019,Z7253,Z2019,Z2019⟩,(R u63 Z3036 63),(R Z4496 u93 93)⟩,⟨⟨Z917,Z6284,Z917,Z917⟩,⟨Z2313,Z7814,Z2313,Z2313⟩,(R u63 Z3268 63),Z4809⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5174 u78 78) u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z6760,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,(R u113 Z2570 113),Z3701⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5823,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1788 u36 36),Z7109,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z2847 127),Z4038⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z6054,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨Z2083,Z7295,Z2083,Z2083⟩,(R Z3097 u44 44),(R Z4621 u106 106)⟩,⟨⟨(R u20 Z984 20),Z6547,(R u20 Z984 20),(R u20 Z984 20)⟩,Z2349,Z3327,Z4877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4917 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1121 86),Z6620,(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R u127 (R u79 Z2443 79) 127),Z3462⟩,⟨⟨(R u65 Z227 65),Z5495,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1401,Z6828,Z1401,Z1401⟩,(R u100 Z2681 100),Z3764⟩,⟨⟨Z481,(R (R Z5851 u106 106) u126 126),Z481,Z481⟩,⟨Z1886,Z7159,Z1886,Z1886⟩,(R u49 Z2921 49),(R Z4174 u78 78)⟩,⟨⟨(R u79 Z752 79),Z6155,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2143,Z7649,Z2143,Z2143⟩,Z3194,Z4704⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1191 24),Z6691,(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u49 Z2520 49),Z3613⟩,⟨⟨(R u15 Z308 15),(R (R Z5660 u93 93) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6891,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2738 113),Z3854⟩,⟨⟨(R u79 Z555 79),Z5943,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1967 102),Z7201,(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2976,(R Z4368 u126 126)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z6211,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7756,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3253 127),(R Z4750 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5091 u78 78) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1317 90),Z6738,(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2541,Z3663⟩,⟨⟨Z360,(R Z5743 u96 96),Z360,Z360⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7046 u104 104),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2806,Z3885⟩,⟨⟨(R u108 Z606 108),Z6015,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z2027 u104 104),(R Z7274 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3051 127),(R (R Z4512 u93 93) u126 126)⟩,⟨⟨(R Z965 u84 84),Z6338,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2327,(R Z7832 u104 104),Z2327,Z2327⟩,(R u63 Z3272 63),(R Z4827 u96 96)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z5179 u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1341,Z6767,Z1341,Z1341⟩,(R u113 Z2574 113),Z3722⟩,⟨⟨(R u1 Z414 1),(R Z5827 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1798 100),Z7114,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2859,Z4064⟩,⟨⟨(R Z695 u30 30),(R Z6075 u104 104),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2104,Z7334,Z2104,Z2104⟩,Z3108,Z4636⟩,⟨⟨(R u24 (R u20 Z988 20) 24),Z6560,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,Z2355,Z3376,(R Z4884 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4963,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1130 24),(R Z6639 u104 104),(R u24 Z1130 24),(R u24 Z1130 24)⟩,Z2468,Z3488⟩,⟨⟨(R u65 Z239 65),(R Z5600 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u20 Z1411 20),Z6846,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R Z2695 u84 84),Z3810⟩,⟨⟨(R u90 Z488 90),(R Z5856 u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u102 Z1899 102),Z7169,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2940 113),(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u79 Z757 79),Z6160,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2153,Z7675,Z2153,Z2153⟩,(R Z3201 u30 30),Z4716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5038 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z6700,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,(R u113 Z2527 113),Z3619⟩,⟨⟨(R u15 Z320 15),(R Z5726 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6907,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2745 113),Z3864⟩,⟨⟨Z565,Z5958,Z565,Z565⟩,⟨(R (R u102 Z1971 102) u104 104),Z7232,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z2990 u26 26),(R Z4444 u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6223,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z7766,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,(R u127 Z3259 127),(R (R Z4761 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5145 u78 78) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6747,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,(R u49 Z2546 49),Z3670⟩,⟨⟨Z371,(R (R Z5749 u96 96) u126 126),Z371,Z371⟩,⟨(R Z1737 u38 38),Z7052,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u63 Z2823 63),Z3966⟩,⟨⟨(R u108 Z611 108),Z6020,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z2039,Z7279,Z2039,Z2039⟩,(R u127 Z3062 127),(R Z4536 u96 96)⟩,⟨⟨(R u24 (R u20 Z971 20) 24),Z6440,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,Z2338,(R u127 Z3298 127),(R Z4851 u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5187 u78 78),Z194,Z194⟩,⟨Z1376,Z6781,Z1376,Z1376⟩,(R u49 Z2597 49),Z3739⟩,⟨⟨(R u65 Z434 65),(R Z5834 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1817,(R Z7130 u104 104),Z1817,Z1817⟩,(R u24 Z2875 24),Z4098⟩,⟨⟨(R u15 Z732 15),Z6090,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2109,Z7356,Z2109,Z2109⟩,(R u108 Z3114 108),(R Z4653 u106 106)⟩,⟨⟨(R Z1046 u22 22),(R Z6575 u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2364,Z3417,Z4890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4898,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),Z6592,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,(R (R (R Z2397 u78 78) u106 106) u126 126),Z3434⟩,⟨⟨(R u1 Z206 1),(R (R Z5457 u96 96) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1389,Z6808,Z1389,Z1389⟩,(R u113 Z2633 113),Z3756⟩,⟨⟨(R u65 Z450 65),(R Z5840 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u100 Z1854 100),Z7139,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R Z2906 u104 104),(R Z4140 u78 78)⟩,⟨⟨(R u79 Z743 79),Z6103,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2130 u106 106),Z7394,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3127 63),(R Z4664 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4989,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1176 u88 88),(R Z6651 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u108 Z2492 108),Z3524⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5630,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1424 90),(R Z6867 u104 104),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2707 49),Z3817⟩,⟨⟨(R u15 Z519 15),Z5864,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1923,(R Z7181 u104 104),Z1923,Z1923⟩,(R u113 Z2953 113),(R Z4327 u96 96)⟩,⟨⟨(R u15 Z763 15),Z6195,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2203,Z7744,Z2203,Z2203⟩,(R u63 Z3242 63),(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5047,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1264 90),Z6711,(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2532 113),Z3637⟩,⟨⟨(R u79 Z340 79),(R (R Z5733 u96 96) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6979,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R (R Z2777 u22 22) u38 38),Z3875⟩,⟨⟨(R Z591 u44 44),Z5970,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1978,Z7249,Z1978,Z1978⟩,(R u63 Z3024 63),(R Z4484 u93 93)⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z6242,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2301,Z7793,Z2301,Z2301⟩,(R u63 Z3265 63),(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5171 u78 78) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z6755,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,(R u49 Z2551 49),Z3694⟩,⟨⟨(R Z401 u104 104),(R Z5819 u106 106),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1785,Z7070,Z1785,Z1785⟩,(R u127 Z2840 127),(R Z4006 u96 96)⟩,⟨⟨(R u15 Z634 15),Z6034,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7290,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R Z3094 u44 44),(R Z4544 u96 96)⟩,⟨⟨(R u24 (R u20 Z981 20) 24),Z6535,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,Z2345,Z3321,(R Z4857 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4902 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z6607,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,(R u63 (R u15 Z2420 15) 63),Z3456⟩,⟨⟨(R u1 Z213 1),(R Z5462 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1394,Z6823,Z1394,Z1394⟩,Z2658,Z3761⟩,⟨⟨Z463,(R Z5847 u106 106),Z463,Z463⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z7152 u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R (R Z2911 u88 88) u104 104),(R (R Z4164 u78 78) u106 106)⟩,⟨⟨(R u79 Z747 79),Z6135,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2135,(R Z7645 u104 104),Z2135,Z2135⟩,(R u127 Z3162 127),Z4684⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5009 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u20 Z1187 20) 24),Z6664,(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,(R u49 Z2514 49),Z3575⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z5648,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1470 u30 30),Z6880,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2731 113),Z3842⟩,⟨⟨(R u79 Z544 79),(R Z5870 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u102 Z1958 102),Z7194,(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z2961,Z4356⟩,⟨⟨(R u15 Z767 15),Z6203,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u108 Z2219 108),(R Z7752 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3250 127),Z4747⟩⟩,⟨⟨⟨Z88,(R Z5053 u126 126),Z88,Z88⟩,⟨(R Z1287 u93 93),Z6728,(R Z1287 u93 93),(R Z1287 u93 93)⟩,(R u113 Z2537 113),Z3644⟩,⟨⟨(R u79 Z346 79),(R Z5739 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7026,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u102 (R u86 Z2789 86) 102),Z3880⟩,⟨⟨Z602,Z5999,Z602,Z602⟩,⟨Z2022,Z7254,Z2022,Z2022⟩,(R u63 Z3037 63),(R Z4500 u93 93)⟩,⟨⟨Z960,Z6286,Z960,Z960⟩,⟨Z2318,(R Z7822 u104 104),Z2318,Z2318⟩,(R u63 Z3269 63),Z4810⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5175 u78 78) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z6761,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,(R u113 Z2571 113),Z3703⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5824,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1789 u36 36),Z7110,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2849 127),Z4044⟩,⟨⟨Z678,Z6063,Z678,Z678⟩,⟨Z2084,Z7304,Z2084,Z2084⟩,(R u108 Z3100 108),(R Z4624 u106 106)⟩,⟨⟨(R u20 Z985 20),Z6555,(R u20 Z985 20),(R u20 Z985 20)⟩,Z2351,Z3352,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4918 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z6623,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,(R u127 (R u79 Z2446 79) 127),Z3463⟩,⟨⟨(R u65 Z232 65),Z5499,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1402 20),(R Z6841 u104 104),(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u100 Z2685 100),Z3765⟩,⟨⟨(R Z483 u26 26),Z5853,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1892 u38 38),Z7160,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u49 Z2929 49),(R Z4176 u78 78)⟩,⟨⟨(R u79 Z753 79),Z6156,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2144,Z7651,Z2144,Z2144⟩,Z3198,(R Z4708 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5032,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1192 24),Z6692,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u49 Z2524 49),Z3615⟩,⟨⟨(R u15 Z309 15),(R Z5694 u93 93),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6895,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2739 113),Z3860⟩,⟨⟨(R u79 Z556 79),Z5947,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1968 102),Z7215,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2977,(R Z4424 u93 93)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6219,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z2275 108),Z7758,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3254 127),(R Z4753 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5099 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1318 90),Z6742,(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u49 Z2542 49),Z3665⟩,⟨⟨(R u24 Z365 24),(R Z5744 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7047,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u63 Z2814 63),Z3886⟩,⟨⟨(R u108 Z607 108),Z6016,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z2028 u104 104),(R Z7275 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3056 127),(R Z4524 u96 96)⟩,⟨⟨(R Z966 u84 84),Z6340,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2328,Z7839,Z2328,Z2328⟩,(R u63 Z3274 63),Z4836⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z5183 u78 78),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1343,Z6769,Z1343,Z1343⟩,(R u113 Z2575 113),Z3733⟩,⟨⟨(R u1 Z415 1),Z5828,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u100 Z1799 100),Z7115,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2871,(R Z4076 u93 93)⟩,⟨⟨(R u15 Z727 15),Z6079,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2105,Z7340,Z2105,Z2105⟩,(R u108 Z3109 108),Z4644⟩,⟨⟨(R u24 (R u20 Z989 20) 24),Z6563,(R u24 (R u20 Z989 20) 24),(R u24 (R u20 Z989 20) 24)⟩,Z2358,Z3378,(R Z4885 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4980 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1133 24),(R Z6640 u104 104),(R u24 Z1133 24),(R u24 Z1133 24)⟩,(R Z2475 u44 44),Z3491⟩,⟨⟨Z244,(R (R Z5601 u96 96) u106 106),Z244,Z244⟩,⟨(R u20 Z1412 20),Z6847,(R u20 Z1412 20),(R u20 Z1412 20)⟩,Z2700,Z3811⟩,⟨⟨(R u90 Z499 90),Z5857,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u102 Z1900 102),Z7171,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2943 113),Z4320⟩,⟨⟨(R u15 Z759 15),Z6163,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2154,Z7677,Z2154,Z2154⟩,(R u63 Z3233 63),(R Z4718 u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5039 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1202 24),Z6703,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u113 Z2528 113),Z3620⟩,⟨⟨(R u79 Z328 79),(R Z5728 u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1629 u30 30),(R Z6910 u104 104),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2750,Z3866⟩,⟨⟨Z579,Z5959,Z579,Z579⟩,⟨(R (R u102 Z1972 102) u104 104),Z7235,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u90 Z2995 90),Z4452⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6224,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7767,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u127 Z3260 127),(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5147 u78 78) u96 96) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1323 90),Z6748,(R u90 Z1323 90),(R u90 Z1323 90)⟩,(R u49 Z2547 49),Z3689⟩,⟨⟨(R u24 Z372 24),(R Z5750 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z7056,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R u63 Z2824 63),(R Z3980 u78 78)⟩,⟨⟨Z612,Z6023,Z612,Z612⟩,⟨Z2040,Z7280,Z2040,Z2040⟩,(R u127 Z3063 127),(R Z4540 u96 96)⟩,⟨⟨(R u24 (R u20 Z975 20) 24),(R Z6467 u104 104),(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,Z2339,(R (R Z3316 u96 96) u126 126),(R (R Z4852 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5189 u78 78) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1381,(R Z6786 u104 104),Z1381,Z1381⟩,(R u49 Z2606 49),Z3741⟩,⟨⟨(R u65 Z437 65),Z5835,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z7131,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u24 Z2878 24),Z4100⟩,⟨⟨(R u15 Z734 15),Z6091,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2121,Z7359,Z2121,Z2121⟩,(R u108 Z3116 108),(R Z4656 u106 106)⟩,⟨⟨(R Z1048 u22 22),Z6579,(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2367,Z3418,Z4891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4899,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1108 86),Z6595,(R u86 Z1108 86),(R u86 Z1108 86)⟩,Z2401,Z3437⟩,⟨⟨(R u1 Z207 1),(R Z5458 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1390,Z6819,Z1390,Z1390⟩,(R u113 Z2635 113),Z3758⟩,⟨⟨(R u65 Z452 65),(R Z5843 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z7144,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R (R Z2908 u88 88) u104 104),(R (R Z4144 u78 78) u93 93)⟩,⟨⟨(R u79 Z744 79),Z6106,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2131 u106 106),Z7395,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3128 63),(R Z4668 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z5004 u96 96),Z35,Z35⟩,⟨(R Z1177 u88 88),Z6659,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u108 Z2493 108),Z3525⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5638,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1430,(R Z6868 u104 104),Z1430,Z1430⟩,(R u49 Z2713 49),Z3823⟩,⟨⟨(R u15 Z531 15),(R Z5865 u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1955 102),Z7184,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u113 Z2955 113),(R Z4328 u96 96)⟩,⟨⟨(R u15 Z764 15),Z6198,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2204,Z7747,Z2204,Z2204⟩,(R u63 Z3247 63),Z4738⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5050 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1265 90),Z6714,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2533 113),Z3639⟩,⟨⟨(R u79 Z341 79),(R (R Z5734 u96 96) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6995,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2779 u22 22) u38 38),Z3876⟩,⟨⟨Z593,Z5982,Z593,Z593⟩,⟨Z1983,(R Z7250 u104 104),Z1983,Z1983⟩,(R u63 Z3025 63),(R (R Z4488 u93 93) u106 106)⟩,⟨⟨(R u90 (R u86 Z907 86) 90),Z6246,(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨Z2302,Z7804,Z2302,Z2302⟩,(R u63 Z3266 63),(R Z4806 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5172 u78 78) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1328 90),Z6756,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u113 Z2568 113),Z3696⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5820 u106 106),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1786 u36 36),Z7081,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z2841 127),(R Z4008 u96 96)⟩,⟨⟨(R u79 Z657 79),Z6035,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z2055 u36 36),Z7291,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z3095 u44 44),(R Z4548 u96 96)⟩,⟨⟨(R u24 (R u20 Z982 20) 24),Z6539,(R u24 (R u20 Z982 20) 24),(R u24 (R u20 Z982 20) 24)⟩,Z2347,Z3324,(R (R Z4858 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4910 u78 78) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z6616,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,(R u63 (R u15 Z2421 15) 63),Z3458⟩,⟨⟨(R u65 Z221 65),(R (R Z5463 u96 96) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1399 20),Z6826,(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u20 Z2665 20),Z3762⟩,⟨⟨Z472,(R (R Z5849 u106 106) u126 126),Z472,Z472⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z7156 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,Z2912,(R Z4168 u78 78)⟩,⟨⟨(R u79 Z748 79),Z6139,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2141,Z7646,Z2141,Z2141⟩,(R u127 Z3164 127),Z4688⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5010 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z6667,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,(R u49 Z2515 49),Z3589⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z5655 u93 93) u96 96),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1471 u30 30),Z6882,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 Z2732 113),Z3847⟩,⟨⟨(R u79 Z550 79),Z5939,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1959 102),(R Z7195 u104 104),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2965,Z4358⟩,⟨⟨(R u15 Z768 15),(R Z6206 u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 Z2223 108),(R Z7753 u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3251 127),Z4748⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5054,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z6731,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u113 Z2538 113),Z3645⟩,⟨⟨Z349,(R Z5740 u96 96),Z349,Z349⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7041,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u102 (R u86 Z2795 86) 102),Z3881⟩,⟨⟨(R u108 Z604 108),(R Z6003 u104 104),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z2024 u104 104),Z7255,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3045 127),(R Z4504 u93 93)⟩,⟨⟨Z961,Z6290,Z961,Z961⟩,⟨Z2319,(R Z7827 u104 104),Z2319,Z2319⟩,(R u63 Z3270 63),Z4811⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R (R Z5177 u78 78) u106 106) u126 126),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 Z1334 90),Z6762,(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u113 Z2572 113),Z3716⟩,⟨⟨Z406,Z5825,Z406,Z406⟩,⟨(R u100 Z1796 100),(R Z7111 u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z2850 127),(R Z4048 u126 126)⟩,⟨⟨Z689,Z6067,Z689,Z689⟩,⟨Z2095,Z7320,Z2095,Z2095⟩,(R u108 Z3105 108),Z4628⟩,⟨⟨(R u20 Z986 20),Z6556,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2352,Z3359,Z4881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4920 u78 78) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u86 Z1125 86) u88 88),Z6627,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,(R u127 (R u79 Z2447 79) 127),Z3465⟩,⟨⟨(R u65 Z233 65),Z5503,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1403 20),Z6842,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u100 Z2687 100),Z3773⟩,⟨⟨(R Z484 u26 26),Z5854,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1893 u38 38),Z7162,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u49 Z2930 49),(R Z4180 u78 78)⟩,⟨⟨(R u79 Z754 79),Z6158,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2145,(R Z7670 u104 104),Z2145,Z2145⟩,(R Z3199 u30 30),Z4712⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5033,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z6695,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,(R u113 Z2525 113),Z3616⟩,⟨⟨(R u15 Z315 15),(R Z5699 u93 93),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6900,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2743 113),Z3861⟩,⟨⟨(R u79 Z557 79),Z5954,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1969 102),Z7228,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2982,(R Z4428 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6220,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7763,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3257 127),(R (R Z4757 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5140 u78 78) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6744,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,(R u49 Z2543 49),Z3666⟩,⟨⟨Z366,(R Z5747 u96 96),Z366,Z366⟩,⟨(R (R Z1735 u36 36) u38 38),Z7049,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u63 Z2815 63),(R Z3930 u96 96)⟩,⟨⟨(R u108 Z609 108),Z6018,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z2029,(R Z7276 u104 104),Z2029,Z2029⟩,(R u127 Z3057 127),(R (R Z4528 u96 96) u106 106)⟩,⟨⟨(R Z967 u84 84),Z6347,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2329,Z7841,Z2329,Z2329⟩,(R u127 Z3295 127),(R (R Z4838 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z5184 u78 78),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1366,Z6775,Z1366,Z1366⟩,Z2593,Z3735⟩,⟨⟨(R u1 Z424 1),Z5829,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u100 Z1800 100),Z7116,(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u24 Z2872 24),(R Z4080 u96 96)⟩,⟨⟨(R u15 Z730 15),Z6087,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2107,Z7341,Z2107,Z2107⟩,(R u108 Z3111 108),(R Z4648 u126 126)⟩,⟨⟨(R u20 Z990 20),Z6567,(R u20 Z990 20),(R u20 Z990 20)⟩,Z2360,Z3380,(R Z4886 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4983,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R Z6643 u104 104),Z1167,Z1167⟩,(R Z2477 u44 44),Z3495⟩,⟨⟨Z247,(R Z5604 u96 96),Z247,Z247⟩,⟨Z1413,Z6860,Z1413,Z1413⟩,(R u49 Z2701 49),Z3813⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z5858,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u102 Z1901 102),Z7172,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2946 113),(R Z4324 u93 93)⟩,⟨⟨(R u15 Z760 15),Z6170,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2155,Z7684,Z2155,Z2155⟩,(R u63 Z3235 63),(R Z4720 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5042,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,Z6704,Z1235,Z1235⟩,(R u113 Z2529 113),Z3632⟩,⟨⟨(R u79 Z331 79),(R Z5729 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1659,Z6914,Z1659,Z1659⟩,Z2753,Z3868⟩,⟨⟨(R Z588 u44 44),Z5962,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R u102 Z1973 102) u104 104),Z7236,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u90 Z3006 90),Z4460⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6226,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z7768,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u127 Z3261 127),(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5166 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1324 90),Z6751,(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u49 Z2548 49),Z3690⟩,⟨⟨Z375,(R (R Z5751 u96 96) u126 126),Z375,Z375⟩,⟨(R u102 (R u100 Z1751 100) 102),Z7058,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R u63 Z2826 63),Z3990⟩,⟨⟨(R u15 Z621 15),Z6027,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2050,Z7282,Z2050,Z2050⟩,Z3068,(R Z4541 u96 96)⟩,⟨⟨(R u24 (R u20 Z976 20) 24),Z6482,(R u24 (R u20 Z976 20) 24),(R u24 (R u20 Z976 20) 24)⟩,Z2342,Z3317,(R Z4853 u96 96)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5191 u78 78) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1382,Z6789,Z1382,Z1382⟩,(R u113 Z2621 113),Z3742⟩,⟨⟨(R u65 Z440 65),(R Z5836 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u100 Z1848 100),Z7133,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2880,Z4112⟩,⟨⟨(R u15 Z737 15),Z6092,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2122,Z7361,Z2122,Z2122⟩,(R u108 Z3117 108),(R Z4657 u106 106)⟩,⟨⟨(R u86 Z1052 86),Z6587,(R u86 Z1052 86),(R u86 Z1052 86)⟩,(R Z2369 u38 38),Z3420,(R Z4893 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4900 u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1109 86),Z6599,(R u86 Z1109 86),(R u86 Z1109 86)⟩,(R u63 (R u15 Z2411 15) 63),Z3439⟩,⟨⟨(R u1 Z211 1),(R Z5460 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1392,Z6821,Z1392,Z1392⟩,(R u113 Z2636 113),Z3759⟩,⟨⟨Z455,(R Z5844 u106 106),Z455,Z455⟩,⟨(R u108 (R u100 Z1859 100) 108),Z7146,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R (R Z2909 u88 88) u104 104),(R (R Z4148 u78 78) u96 96)⟩,⟨⟨(R u79 Z745 79),Z6121,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2133 u106 106),Z7431,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3138 63),(R (R Z4672 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5005 u96 96) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1179 u88 88),Z6660,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R Z2504 u104 104),Z3553⟩,⟨⟨(R u86 Z276 86),Z5639,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1436 90),Z6870,(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u49 Z2719 49),Z3829⟩,⟨⟨(R u79 Z539 79),(R Z5867 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u102 Z1956 102),Z7185,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u113 Z2956 113),(R Z4344 u106 106)⟩,⟨⟨(R u15 Z765 15),Z6199,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2212 u44 44),(R Z7748 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3248 127),(R Z4740 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5051,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1271 90),Z6719,(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2534 113),Z3641⟩,⟨⟨(R u79 Z343 79),(R (R Z5735 u96 96) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6998,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u102 Z2782 102),Z3878⟩,⟨⟨(R u108 Z595 108),Z5991,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z2016,Z7251,Z2016,Z2016⟩,(R u63 Z3031 63),(R Z4492 u93 93)⟩,⟨⟨(R u90 (R u86 Z908 86) 90),Z6254,(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨Z2312,Z7807,Z2312,Z2312⟩,(R u63 Z3267 63),Z4807⟩⟩,⟨⟨⟨Z141,(R (R Z5173 u78 78) u106 106),Z141,Z141⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z6757 u104 104),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R u113 Z2569 113),Z3697⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5822 u106 106) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1787 u36 36),Z7108,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z2846 127),(R Z4024 u106 106)⟩,⟨⟨(R u79 Z659 79),Z6038,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z7292,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R Z3096 u44 44),(R (R Z4552 u96 96) u126 126)⟩,⟨⟨(R u24 (R u20 Z983 20) 24),(R Z6543 u104 104),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,Z2348,Z3326,(R Z4876 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4916 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),Z6619,(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,(R u127 (R u79 Z2437 79) 127),Z3460⟩,⟨⟨(R u65 Z226 65),(R Z5491 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1400,Z6827,Z1400,Z1400⟩,(R u100 Z2679 100),Z3763⟩,⟨⟨Z474,(R Z5850 u106 106),Z474,Z474⟩,⟨Z1871,(R Z7157 u104 104),Z1871,Z1871⟩,(R u49 Z2920 49),(R Z4172 u78 78)⟩,⟨⟨(R u79 Z751 79),(R Z6143 u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2142,Z7648,Z2142,Z2142⟩,(R (R Z3175 u93 93) u126 126),(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5011 u96 96) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 (R u20 Z1189 20) 24),Z6669,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,(R u49 Z2517 49),Z3596⟩,⟨⟨Z300,(R (R Z5659 u93 93) u96 96),Z300,Z300⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6889,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2733 113),Z3848⟩,⟨⟨(R u79 Z551 79),Z5942,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1960 102),Z7198,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2966,Z4364⟩,⟨⟨(R u79 Z793 79),(R Z6207 u104 104),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2241,Z7755,Z2241,Z2241⟩,(R u127 Z3252 127),Z4749⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5055 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1316 90),Z6736,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u113 Z2540 113),Z3661⟩,⟨⟨Z353,(R (R Z5742 u96 96) u126 126),Z353,Z353⟩,⟨Z1712,Z7043,Z1712,Z1712⟩,(R u102 (R u86 Z2798 86) 102),Z3882⟩,⟨⟨Z605,Z6007,Z605,Z605⟩,⟨(R Z2025 u104 104),Z7256,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3049 127),(R Z4508 u93 93)⟩,⟨⟨(R Z964 u84 84),Z6336,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2326,(R Z7831 u104 104),Z2326,Z2326⟩,(R u63 Z3271 63),(R Z4812 u126 126)⟩⟩,⟨⟨⟨(R u100 Z176 100),(R Z5178 u78 78),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u90 Z1338 90),Z6763,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u113 Z2573 113),Z3719⟩,⟨⟨(R u1 Z408 1),Z5826,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u100 Z1797 100),Z7112,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z2852 127),(R Z4052 u78 78)⟩,⟨⟨(R Z694 u30 30),Z6071,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2096,Z7333,Z2096,Z2096⟩,(R u108 Z3107 108),Z4632⟩,⟨⟨(R u24 (R u20 Z987 20) 24),Z6559,(R u24 (R u20 Z987 20) 24),(R u24 (R u20 Z987 20) 24)⟩,Z2354,Z3372,(R Z4882 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4955 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1129,(R Z6631 u104 104),Z1129,Z1129⟩,Z2454,Z3467⟩,⟨⟨(R u65 Z238 65),(R Z5507 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1404,Z6844,Z1404,Z1404⟩,(R u100 Z2690 100),Z3774⟩,⟨⟨(R Z485 u26 26),Z5855,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1894 u38 38),Z7167,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2932 49),(R Z4184 u78 78)⟩,⟨⟨(R u79 Z755 79),Z6159,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2146,(R Z7671 u104 104),Z2146,Z2146⟩,(R Z3200 u30 30),Z4714⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5034,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z6696,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,(R u113 Z2526 113),Z3618⟩,⟨⟨(R u15 Z318 15),(R (R Z5725 u96 96) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6901,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2744 113),Z3863⟩,⟨⟨Z562,Z5955,Z562,Z562⟩,⟨(R u102 Z1970 102),(R Z7231 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z2989 u26 26),Z4440⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6222,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z7765,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3258 127),(R Z4760 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5144 u78 78) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z6745,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,(R u49 Z2544 49),Z3668⟩,⟨⟨(R u24 Z369 24),(R Z5748 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1736 u36 36),Z7050,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u63 Z2820 63),(R Z3946 u106 106)⟩,⟨⟨(R u108 Z610 108),Z6019,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z2038,(R Z7277 u104 104),Z2038,Z2038⟩,(R u127 Z3061 127),(R Z4532 u96 96)⟩,⟨⟨Z969,Z6438,Z969,Z969⟩,⟨Z2330,Z7850,Z2330,Z2330⟩,(R u127 Z3296 127),(R Z4846 u93 93)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5186 u78 78) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1375,Z6776,Z1375,Z1375⟩,Z2594,Z3737⟩,⟨⟨(R u1 Z426 1),Z5833,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1808,Z7117,Z1808,Z1808⟩,Z2873,Z4092⟩,⟨⟨(R u15 Z731 15),Z6088,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2108,Z7342,Z2108,Z2108⟩,(R u108 Z3113 108),(R Z4652 u106 106)⟩,⟨⟨Z1023,Z6571,Z1023,Z1023⟩,Z2361,Z3395,(R (R Z4888 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4984 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,(R Z6644 u104 104),Z1168,Z1168⟩,Z2478,Z3496⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5605 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u20 Z1414 20),(R Z6865 u104 104),(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u49 Z2705 49),Z3814⟩,⟨⟨Z512,(R Z5859 u126 126),Z512,Z512⟩,⟨(R u102 Z1905 102),Z7176,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2947 113),(R Z4325 u96 96)⟩,⟨⟨(R u15 Z761 15),Z6174,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2156,Z7685,Z2156,Z2156⟩,(R u63 Z3237 63),Z4724⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5043,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1259 u26 26),Z6707,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u113 Z2530 113),Z3633⟩,⟨⟨(R u79 Z334 79),(R Z5730 u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6929,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2774 u38 38),Z3873⟩,⟨⟨(R Z589 u44 44),Z5963,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R u102 Z1976 102) u104 104),Z7237,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R (R Z3012 u106 106) u126 126),(R Z4468 u126 126)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6227,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z7783,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,(R u127 Z3263 127),(R (R Z4767 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5168 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z6752,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,(R u49 Z2549 49),Z3691⟩,⟨⟨Z380,(R Z5817 u106 106),Z380,Z380⟩,⟨Z1782,Z7062,Z1782,Z1782⟩,(R u127 Z2834 127),Z3992⟩,⟨⟨(R u15 Z622 15),Z6030,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7287,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z3071,(R Z4542 u96 96)⟩,⟨⟨(R u24 (R u20 Z977 20) 24),Z6484,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,Z2343,Z3318,(R Z4855 u96 96)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5443 u93 93) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1387,Z6790,Z1387,Z1387⟩,(R u113 Z2622 113),Z3745⟩,⟨⟨(R u65 Z441 65),(R Z5838 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7134,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2886,Z4116⟩,⟨⟨(R u15 Z741 15),Z6095,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2125,(R Z7380 u104 104),Z2125,Z2125⟩,Z3119,(R Z4658 u106 106)⟩,⟨⟨(R u86 Z1053 86),Z6590,(R u86 Z1053 86),(R u86 Z1053 86)⟩,(R Z2370 u38 38),Z3432,Z4894⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18403 ok18403)
