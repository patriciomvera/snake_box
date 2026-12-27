import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s32644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293523) (lf 828743701471100948) (lf 57349)) (node (lf 2214797329) (lf 702645106632753168) (lf 9002956971651933814852) (lf 2214797329)) (node (lf 7315529803) (lf 9150593984532266614870) (lf 7315529803) (lf 7315529803)) (node (lf 131407344877774) (lf 1004417079669555274) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 9740205138888510980100) (lf 119857706909763) (lf 1044932977064558628) (lf 9740205138888510980100)) (node (lf 3691405331) (lf 123152819290128) (lf 3691405331) (lf 3691405331)) (node (lf 1728595) (lf 1004417075508805644) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417144) (lf 7305577260705321746440) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 882796792604295206) (lf 14161191059)) (node (lf 66524816023577) (lf 7379535384781250838556) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 114362027737124) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105583) (lf 1062924286098636808) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 113262784528448) (lf 8560172056890246201400) (lf 6107144219)) (node (lf 15369576645) (lf 7896107283534492270646) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 860290895269298232) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 8707745985290935238668) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597575) (lf 3440993) (lf 882786896999645204) (lf 1597575)) (node (lf 1400995) (lf 963856087935844368) (lf 1044943972181180486) (lf 1400995)) (node (lf 7315431437) (lf 860268901815189512) (lf 7315431437) (lf 7315431437)) (node (lf 8255332435) (lf 122609505894480) (lf 8255332435) (lf 8255332435))) (node (node (lf 2885902347) (lf 113260637044752) (lf 1044938474622779428) (lf 2885902347)) (node (lf 3825623061) (lf 837753097467314200) (lf 3825623061) (lf 3825623061)) (node (lf 2007237) (lf 860278798225293332) (lf 2007237) (lf 2007237)) (node (lf 8389615707) (lf 74772964999176) (lf 8389615707) (lf 8389615707))) (node (node (lf 86321931657349) (lf 109964249595950) (lf 8707709972986590625834) (lf 86321931657349)) (node (lf 103916399648923) (lf 9150485866255372320796) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 1004396186532397094) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 9002677717688710758412) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237020685) (lf 981894675969933379) (lf 9002947957855609290808) (lf 51129237020685)) (node (lf 127007486173319) (lf 1008916274136809536) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040911015) (lf 1062950674377728056) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 1062926485121892364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3375473) (lf 9002947938064399990804) (lf 4630683653)) (node (lf 12416508041) (lf 1116992771199516688) (lf 1062963868517236816) (lf 12416508041)) (node (lf 113813078204559) (lf 936853734980976648) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 129755190755420) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887580933094851559428) (lf 819744752580083736) (lf 111056849027108) (lf 9887580933094851559428)) (node (lf 7852236821) (lf 981868287690801176) (lf 7852236821) (lf 7852236821)) (node (lf 1761433) (lf 909808494965243924) (lf 1761433) (lf 1761433)) (node (lf 68727329366077) (lf 7674674271766769500168) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 100066497396790) (lf 7674692309255023198258) (lf 14429642899)) (node (lf 4362575901) (lf 900822184887795758) (lf 4362575901) (lf 4362575901)) (node (lf 843843) (lf 1062972118746890278) (lf 843843) (lf 843843)) (node (lf 3285391) (lf 7305658327697637818380) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 1008919577168183374) (lf 8560181066288524214332) (lf 720662262378037388)) (node (lf 57729796874249) (lf 136347495825472) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 1004413780731969604) (lf 16712016101) (lf 16712016101)) (node (lf 3522875) (lf 1044916484390027284) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 1098969576328445988) (lf 10134560903)) (node (lf 1548459) (lf 1008916274136809488) (lf 1548459) (lf 1548459)) (node (lf 6510223433) (lf 105012755988492) (lf 6510223433) (lf 6510223433)) (node (lf 16712130803) (lf 6789032397843495747592) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361882121) (lf 89620399128600) (lf 7231889380094826070054) (lf 44531361882121)) (node (lf 135801968418983) (lf 9298140881439586730008) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 122606686879780) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131196) (lf 8707745983091911983112) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101715094462613) (lf 102265520652346) (lf 1044932977064902706) (lf 101715094462613)) (node (lf 11806208975238779568160) (lf 1135017065582231598) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 860288695843356722) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 828739303424589836) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 1117012567442522202) (lf 9003074060844199149628) (lf 1319063)) (node (lf 15638077641) (lf 9150566955237920948296) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 1004413780866187334) (lf 1941613) (lf 1941613)) (node (lf 3227975) (lf 6789203541226405904404) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3490135) (lf 7231970434992514236436) (lf 548869)) (node (lf 6509830161) (lf 83567178874896) (lf 8707908145663846449220) (lf 6509830161)) (node (lf 5033730061) (lf 9298167939321234718810) (lf 5033730061) (lf 5033730061)) (node (lf 62129722695761) (lf 1044946177043005514) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 110511187370119) (lf 136350381572163) (lf 882806686598234148) (lf 110511187370119)) (node (lf 92487031319406406267060242) (lf 138546787516432) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470512453668770955282) (lf 76972190040076) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130745) (lf 8559955857719852957704) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 9002902911963730853926) (lf 14161240211)) (node (lf 16711622809) (lf 900805692213428252) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605853) (lf 122609640030244) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 9003074032256896827400) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 119859854393408) (lf 891813887463702584) (lf 10537361555)) (node (lf 1630279) (lf 900822184887844922) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611204) (lf 882806688410271800) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195173) (lf 891789698207891468) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3539297) (lf 7674737328758622568468) (lf 1335443)) (node (lf 30239724199943) (lf 1134992876326060048) (lf 9003056051943247773766) (lf 30239724199943)) (node (lf 1695823) (lf 747672311309844488) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 1062972121565462608) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476770955) (lf 119857706909712) (lf 909834881834975268) (lf 11476770955)) (node (lf 7852236851) (lf 1008889885857529880) (lf 7852236851) (lf 7852236851)) (node (lf 134154513055892) (lf 1004396185324437524) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980599019) (lf 9002758780282980319240) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 119857706909742) (lf 9002893906963499352106) (lf 702645114753925252)) (node (lf 7010609527555859234970) (lf 8265123215508996046876) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695248) (lf 1004403883113906214) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8657838145) (lf 846753699786424332) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127537679366701088780) (lf 109958679560227) (lf 8707908139066776682552) (lf 85837127537679366701088780)) (node (lf 8486466154191170060422) (lf 963883575726948416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 882808887433527356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 9003074034455920082956) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 1098959680724238356) (lf 13221568645)) (node (lf 1908921) (lf 981886979388424208) (lf 9003074071839315427408) (lf 1908921)) (node (lf 8781650092566125297806) (lf 74773166784520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104933028083) (lf 134155384815708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 83567178965016) (lf 114355383959588) (lf 1171471)) (node (lf 11363716799950966112276) (lf 1134990677303099416) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 16711868569) (lf 945860935041040404) (lf 16711868569) (lf 16711868569)) (node (lf 114852675792889672658419772) (lf 9002839845076273135624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 927848737836482614) (lf 9002857882564526833714) (lf 1253401)) (node (lf 12685107357) (lf 1135009369000722478) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 860285396771553322) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 765688908641288204) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 981902379597906006) (lf 8560199080687033729084) (lf 846764701413179532)) (node (lf 110514274869385) (lf 8043708267617806041160) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 945863680263340100) (lf 1925227) (lf 1925227)) (node (lf 3440961) (lf 6936723450620822208532) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 909820588183601188) (lf 13355835527)) (node (lf 15906201741) (lf 1008919572671741968) (lf 15906201741) (lf 15906201741)) (node (lf 6510223377) (lf 860285394758287372) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 7674476113383164837896) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728588) (lf 1134996726496591896) (lf 7231925408891845099558) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 1116976278525575192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 122607894986788) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153060609204256956) (lf 8560181037701221892104) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 88520954912905) (lf 981886984287633466) (lf 9003074055346641010738) (lf 88520954912905)) (node (lf 11806492703664705568800) (lf 1135024762163740718) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 891817741525762098) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 7231970430594467725324) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 1117015863829921888) (lf 8560181070686570725444) (lf 1269903)) (node (lf 1663051) (lf 9298167929425630068808) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 108864469696582) (lf 7584194661) (lf 7584194661)) (node (lf 3162443) (lf 7453286327881157722132) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3490139) (lf 846758099980615700) (lf 1106053)) (node (lf 15100813465) (lf 981868287690473488) (lf 909835982554611782) (lf 15100813465)) (node (lf 6241787973) (lf 9298276029010826690656) (lf 6241787973) (lf 6241787973)) (node (lf 13577380161132323242064) (lf 1062960569982378058) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13490004101) (lf 107212852920336) (lf 1044936275599491108) (lf 13490004101)) (node (lf 133603213598867) (lf 702645109048705048) (lf 133603213598867) (lf 133603213598867)) (node (lf 14698569875) (lf 1044957718492545036) (lf 14698569875) (lf 14698569875)) (node (lf 16712114361) (lf 765686706262540296) (lf 16712114361) (lf 16712114361))) (node (node (lf 1677893651) (lf 1134996726765027356) (lf 9003074048749571244070) (lf 1677893651)) (node (lf 33539064422427) (lf 85769423683612) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389369885) (lf 127556167467044) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 6789068428839538032652) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 13087146048) (lf 7674755362948341383224) (lf 12550627475)) (node (lf 98530627489893313900199942) (lf 1135009369000771642) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274535) (lf 909832140437930040) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 8560199054298754662412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3260771) (lf 7674755343157132083220) (lf 872488965)) (node (lf 10847144912192639614982) (lf 117653515911184) (lf 9002947967751213940810) (lf 10847144912192639614982)) (node (lf 100949364644900102929432590) (lf 860290892048072712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 122609640112210) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476885643) (lf 10939662352) (lf 1062957271447273508) (lf 11476885643)) (node (lf 4094107685) (lf 819738699360550936) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248573974) (lf 860290892853379092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 7231925392399170682888) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 123158389325870) (lf 7231952437086679138354) (lf 3691175955)) (node (lf 9224227823600260169882) (lf 9298167905236374257692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821457) (lf 1004413778718703654) (lf 17248821457) (lf 17248821457)) (node (lf 141304157634784) (lf 936825693676011532) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 86322065875085) (lf 1117002669690388552) (lf 7453367414664683094076) (lf 86322065875085)) (node (lf 57729259987013) (lf 1117010363385823296) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 103360469106748) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359031) (lf 828743699055018004) (lf 3359031) (lf 3359031)))) (node (node (node (lf 882786900221427845) (lf 3342709) (lf 765703198936973348) (lf 882786900221427845)) (node (lf 1400875) (lf 119852807749648) (lf 1099005860212703324) (lf 1400875)) (node (lf 5436465225) (lf 1062954524547579912) (lf 5436465225) (lf 5436465225)) (node (lf 16980549861) (lf 1099005865245966440) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 900827138058944536) (lf 115454895603748) (lf 5301739535)) (node (lf 30239992635415) (lf 900803495874592792) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 122605479362580) (lf 2040009) (lf 2040009)) (node (lf 139105067245805) (lf 846751502910849032) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31337759285257) (lf 1008906383028650038) (lf 8560172053591711318066) (lf 31337759285257)) (node (lf 138551150198940) (lf 123151745286190) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876131) (lf 1004411579963850794) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 801717705660317708) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 117660831318102) (lf 8560226102284798001212) (lf 778273)) (node (lf 15638012103) (lf 9298086864632337252424) (lf 15638012103) (lf 15638012103)) (node (lf 16040960235) (lf 1044942878508122180) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 9002758786880050085908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 1098971775351734308) (lf 7305658333200028598407)) (node (lf 15906349197) (lf 1008923970718318608) (lf 15906349197) (lf 15906349197)) (node (lf 62127843385361) (lf 882810539720867852) (lf 62127843385361) (lf 62127843385361)) (node (lf 9150697582724241866934) (lf 9002641686692668473352) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 9002839861568947552294) (lf 3422724115)) (node (lf 3825655833) (lf 900805692213280796) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855819) (lf 107758515421220) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 8707773004689676255240) (lf 1007735) (lf 1007735))) (node (node (lf 12416393365) (lf 1116994973108994106) (lf 846777891189915704) (lf 12416393365)) (node (lf 614467) (lf 1135030259721961518) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 945860937054306354) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 8560136003903971360780) (lf 3391773) (lf 3391773))) (node (node (lf 1564823) (lf 136350381572208) (lf 909834883042984004) (lf 1564823)) (node (lf 120410416439435) (lf 8265105228598277226574) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554371817700) (lf 1062958376529264710) (lf 138554371817700) (lf 138554371817700)) (node (lf 3457357) (lf 8707664924895688933396) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3293533) (lf 7305793440084505690132) (lf 1597573)) (node (lf 319523) (lf 1134990677302771728) (lf 8560226107782356140102) (lf 319523)) (node (lf 6241787917) (lf 107764958093380) (lf 6241787917) (lf 6241787917)) (node (lf 7986913395) (lf 945870283775557712) (lf 7986913395) (lf 7986913395))) (node (node (lf 1812045835) (lf 10939269136) (lf 891816085010481188) (lf 1812045835)) (node (lf 1089973376418857106) (lf 702645112269930520) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728661) (lf 1098983321835044876) (lf 1728661) (lf 1728661)) (node (lf 9445854497302812360888) (lf 882780298319003656) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182728842672787832836) (lf 102265520603182) (lf 6936804527508742930474) (lf 10182728842672787832836)) (node (lf 67623924883483) (lf 7896107269240841109532) (lf 67623924883483) (lf 67623924883483)) (node (lf 778331) (lf 129749620613156) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 7674512144379207122956) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 138551552344128) (lf 9002920936257845018680) (lf 14698373275)) (node (lf 118211393167559) (lf 1008908578629353530) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 1004418177973239864) (lf 16577798375) (lf 16577798375)) (node (lf 3326247) (lf 8560226075896518934540) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3211625) (lf 9002920916466635718676) (lf 1409392645)) (node (lf 1035927981061849222) (lf 136347495284752) (lf 8707908148962381332554) (lf 1035927981061849222)) (node (lf 131405666967751) (lf 891817738707189768) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224480056519836713138) (lf 1098993765584724050) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1155085) (lf 138549404860432) (lf 1044943972181000228) (lf 1155085)) (node (lf 7852204069) (lf 9150404799263056248856) (lf 7852204069) (lf 7852204069)) (node (lf 9076798001593970114710) (lf 891817739512496148) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 9002812823478508863496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 138546786975779) (lf 8707691962986127622194) (lf 10268893331)) (node (lf 68723839311931) (lf 100059853537326) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 91265841201190) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 1098955282677268492) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 1135017065582231619) (lf 8707746011679214305340) (lf 103914654638229)) (node (lf 57729259986953) (lf 1135026961187029056) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196226605860044872) (lf 891820491177246788) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391803) (lf 909808493555646484) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 936839987327189028) (lf 4764803079)) (node (lf 10994736881380117200906) (lf 138546787123216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434569) (lf 1098953083654496264) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 1099008066416705644) (lf 8121147447) (lf 8121147447))) (node (node (lf 113259295359110) (lf 981874339165716504) (lf 1062977062656868388) (lf 113259295359110)) (node (lf 101717107957927) (lf 927825093638864920) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101141145) (lf 1062930883168428052) (lf 15101141145) (lf 15101141145)) (node (lf 141304224719037) (lf 7305793433487435923464) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330428896601853558792) (lf 1116992774085738550) (lf 9002920932959310135346) (lf 10330428896601853558792)) (node (lf 516151) (lf 981894675969933358) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1062972119015325738) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 7231952416195958210572) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 1135024766928781398) (lf 1062952873400959036) (lf 188431)) (node (lf 114912455598217) (lf 9150548940839411433544) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943787) (lf 1062972120760156228) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 7231889370199221420052) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40133315338245) (lf 89620667195420) (lf 891810587452260388) (lf 40133315338245)) (node (lf 11142328850567594852366) (lf 1008926169741606928) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027440328) (lf 909832137485139980) (lf 14027440328) (lf 14027440328)) (node (lf 13872528070710259515496) (lf 6567707497755597504520) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570453523) (lf 900805692213190684) (lf 9002857875967457067046) (lf 5570453523)) (node (lf 66524279136281) (lf 1134992876326207516) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 122608834625572) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 909407) (lf 8707800026287440527368) (lf 909407) (lf 909407))) (node (node (lf 6789122479188201341064) (lf 109962102112320) (lf 7305793459875714990136) (lf 6789122479188201341064)) (node (lf 1663171) (lf 900819985864589366) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 1062972119552196658) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 7453367388276404027404) (lf 3522845) (lf 3522845))) (node (node (lf 2214830105) (lf 1135043453861691427) (lf 936856480807256132) (lf 2214830105)) (node (lf 1053962173196812426) (lf 8265123247394833252438) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 1098987168514957382) (lf 7449960527) (lf 7449960527)) (node (lf 3162451) (lf 7305739396888977145876) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 90117) (lf 3342675) (lf 8560117993903508357140) (lf 90117)) (node (lf 4362346521) (lf 83565970915344) (lf 1044942872669552708) (lf 4362346521)) (node (lf 5436432397) (lf 1135024762163953750) (lf 5436432397) (lf 5436432397)) (node (lf 62129856946281) (lf 945866978798223434) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9740205143286557491204) (lf 123156241842243) (lf 1062947375842476068) (lf 9740205143286557491204)) (node (lf 7717969971) (lf 1117015860944044048) (lf 7717969971) (lf 7717969971)) (node (lf 12470512453668972421186) (lf 945832893937762316) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710125199416) (lf 7453151213295266594824) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 9002893904764476096550) (lf 12013723795)) (node (lf 12416639129) (lf 8264979100320919928860) (lf 12416639129) (lf 12416639129)) (node (lf 53332555816989) (lf 114355585286180) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 1098953083654471688) (lf 2105535) (lf 2105535))) (node (node (lf 3959644179) (lf 117658683621440) (lf 8707746009480191049784) (lf 3959644179)) (node (lf 13490495621) (lf 8265105215404137693238) (lf 13490495621) (lf 13490495621)) (node (lf 16443613413) (lf 846777891391242296) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 9002893890470824935436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1204363) (lf 3473761) (lf 8560172037099036901396) (lf 1204363)) (node (lf 1466531) (lf 981870486713761808) (lf 1062958370959097926) (lf 1466531)) (node (lf 7315628045) (lf 666607518017028104) (lf 7315628045) (lf 7315628045)) (node (lf 8255332403) (lf 1044949475577888848) (lf 8255332403) (lf 8255332403))) (node (node (lf 5033517067) (lf 113262784528400) (lf 1062952873400696868) (lf 5033517067)) (node (lf 7852204083) (lf 83567179055128) (lf 7852204083) (lf 7852204083)) (node (lf 1613973) (lf 747678908379611156) (lf 1613973) (lf 1613973)) (node (lf 8389615675) (lf 1044909887320260616) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537345173) (lf 113260637044782) (lf 9002857878166480322602) (lf 10537345173)) (node (lf 138001394393267) (lf 9298059818845317169180) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 860285396503117862) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 747674506507878412) (lf 8658034753) (lf 8658034753))) (node (node (lf 51131384569877) (lf 981894683016511560) (lf 1044936275599786040) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 109958679560256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 1062972119954849848) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 1098955282677727244) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 945837291782946836) (lf 4630814725)) (node (lf 15637880999) (lf 102258876825616) (lf 1098992666073071696) (lf 15637880999)) (node (lf 131405532717199) (lf 936823495659749384) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121131109) (lf 129749620613212) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537246859) (lf 878301993096364056) (lf 1044946171204288548) (lf 10537246859)) (node (lf 7852040213) (lf 1008889885857677336) (lf 7852040213) (lf 7852040213)) (node (lf 15101255881) (lf 1004413777510744084) (lf 15101255881) (lf 15101255881)) (node (lf 68727329235005) (lf 828737104401334280) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 107214598045750) (lf 846774592655032370) (lf 12282159239)) (node (lf 8389140541) (lf 1008908577555300398) (lf 8389140541) (lf 8389140541)) (node (lf 843811) (lf 1098983323579875366) (lf 843811) (lf 843811)) (node (lf 3293443) (lf 7674593209172499939340) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228692) (lf 113260637323342) (lf 9002902924058358759484) (lf 846764701413228692)) (node (lf 114912455614661) (lf 138546787516480) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241481) (lf 936856487451033668) (lf 15638241481) (lf 15638241481)) (node (lf 3350935) (lf 1062930883167944724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 828755793682972708) (lf 11208302727)) (node (lf 1400973) (lf 109958679560208) (lf 1400973) (lf 1400973)) (node (lf 7583965257) (lf 76972189581324) (lf 7583965257) (lf 7583965257)) (node (lf 16712130791) (lf 6936606350433440595976) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 107212585173016) (lf 9002776811174164250662) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 1008889886931681304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 67626206978131) (lf 105014769303588) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153060609606975676) (lf 9002893888271801679880) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10268893333) (lf 900822190994817082) (lf 1062947375842820146) (lf 10268893333)) (node (lf 11806492703664705601592) (lf 1008923970718318638) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 860290894866645042) (lf 1990819) (lf 1990819)) (node (lf 3326229) (lf 8560117989505461846028) (lf 3326229) (lf 3326229))) (node (node (lf 1319055) (lf 1135026963804553306) (lf 7453376426261984362564) (lf 1319055)) (node (lf 14027399305) (lf 9298140907827865796680) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930667) (lf 936857586962661446) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260743) (lf 6936777493816350752788) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3539287) (lf 7305757411287486660628) (lf 155655)) (node (lf 6510092321) (lf 900803493189845008) (lf 9003056050843736145988) (lf 6510092321)) (node (lf 7315628107) (lf 9298276025712291807322) (lf 7315628107) (lf 7315628107)) (node (lf 111225898279995991999184976) (lf 1044946171204460618) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13490004103) (lf 89620398407696) (lf 891813885987192868) (lf 13490004103)) (node (lf 102816619585683) (lf 1135043453861691408) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698602707) (lf 122604942491660) (lf 14698602707) (lf 14698602707)) (node (lf 141303956283625) (lf 8707529810309797806088) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 89620667564060) (lf 7674755353052736733222) (lf 14161436819)) (node (lf 136351858475160) (lf 963856087936139292) (lf 136351858475160) (lf 136351858475160)) (node (lf 8389402717) (lf 12818546724) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 666609713080860684) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 123156241842240) (lf 8560181064089500958776) (lf 10537361547)) (node (lf 47834058006599) (lf 1008908577555349562) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1004410481391730744) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 8560181039900245147660) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3162467) (lf 891794096254402580) (lf 1597587)) (node (lf 56628540203047) (lf 102258474074128) (lf 936859779342139466) (lf 56628540203047)) (node (lf 44535523139655) (lf 1004393985495842824) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 1098992671106433104) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624254603) (lf 119859854393360) (lf 936856480001851428) (lf 13624254603)) (node (lf 3422855189) (lf 83570400280600) (lf 3422855189) (lf 3422855189)) (node (lf 1761367) (lf 860285395295158292) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 9002776794681489833992) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 123151745138723) (lf 891806190882308138) (lf 1237015)) (node (lf 9224227824150620029098) (lf 9298140883638609985564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12987084341976450695200) (lf 882796792805621798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050873) (lf 882782497342259212) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736280084) (lf 109962102440008) (lf 9003056044246666379320) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 981902372551442496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 891817742196850748) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 747678904554389524) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000375941) (lf 3506545) (lf 8707908119275567382548) (lf 10000375941)) (node (lf 1908873) (lf 1008908577555300368) (lf 1044950569250947154) (lf 1908873)) (node (lf 8781650092566125265038) (lf 122604674056200) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16980549875) (lf 1062977068226936936) (lf 16980549875) (lf 16980549875))) (node (node (lf 1140973579) (lf 89620398735384) (lf 1044949469739221028) (lf 1140973579)) (node (lf 11363716799950965997588) (lf 7896107267041817853976) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1843401) (lf 945837291984273428) (lf 1843401) (lf 1843401)) (node (lf 114852675792889672658288700) (lf 7231970428395444469768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 963870386754863158) (lf 7305793456577180106802) (lf 13745439023113)) (node (lf 16980091067) (lf 109955995140142) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 882810541734133802) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 6789203536828359393292) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 1008923975214694486) (lf 8707773033276978577468) (lf 270363)) (node (lf 14027399367) (lf 8265069196502723313736) (lf 14027399367) (lf 14027399367)) (node (lf 7315742795) (lf 107764958068804) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 7231871355800711905300) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 93464662720548) (lf 11208417415)) (node (lf 1548429) (lf 113257214492688) (lf 1548429) (lf 1548429)) (node (lf 7583965201) (lf 860288693293219852) (lf 7583965201) (lf 7583965201)) (node (lf 16577781975) (lf 630578720796672008) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512728584) (lf 1135014318682636312) (lf 8707664934791293583398) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 1134990677303492632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694811) (lf 105015977410596) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056887) (lf 8707754990291166740488) (lf 1056887) (lf 1056887))) (node (node (lf 101715631349909) (lf 1008908582051905594) (lf 7231970454783723536440) (lf 101715631349909)) (node (lf 1597507) (lf 1008926169741606958) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 1004411580500721714) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 7453331359479384997900) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 1117015865977405536) (lf 8707755023276515573828) (lf 1564827)) (node (lf 6107553867) (lf 1117002666804641864) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 108858027245638) (lf 8389533805) (lf 8389533805)) (node (lf 3244363) (lf 7674647256766074994708) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 8560136008302017871892) (lf 1138821)) (node (lf 123156108116120) (lf 1008889885857349648) (lf 8560199086184591867974) (lf 123156108116120)) (node (lf 7315529797) (lf 1135043453861691504) (lf 7315529797) (lf 7315529797)) (node (lf 13577380161132323209296) (lf 1062972121162809418) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13490135177) (lf 10939121680) (lf 1062950674377408548) (lf 13490135177)) (node (lf 837769598262853778) (lf 7379400274593406222360) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 1062954524816015372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 801715503818375176) (lf 17249018089) (lf 17249018089))) (node (node (lf 1946329107) (lf 1135014318951071772) (lf 6789203553321033809962) (lf 1946329107)) (node (lf 67624059232299) (lf 1116978477548437532) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441861148) (lf 127550328922148) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445859000902036996286) (lf 6936642381429482881036) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 136350381572160) (lf 909828285973217336) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 7896107285733515526202) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 909828286174543928) (lf 7986798631) (lf 7986798631)) (node (lf 3211559) (lf 8707773006888699510796) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 909808494763917332) (lf 1409359877)) (node (lf 12282290311) (lf 119852807602192) (lf 1044946171204436042) (lf 12282290311)) (node (lf 114912858300615) (lf 1004406080123928584) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846315731) (lf 1062964968028889170) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 13087146000) (lf 1098986069003108388) (lf 13624369291)) (node (lf 4094107669) (lf 7379517368183718068248) (lf 4094107669) (lf 4094107669)) (node (lf 14430134471) (lf 846758100181942292) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 7305712368694143107080) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175943) (lf 10939662382) (lf 7305739413381651562546) (lf 3691175943)) (node (lf 1548349) (lf 1116978477548830748) (lf 1548349) (lf 1548349)) (node (lf 15101206689) (lf 936839988334166054) (lf 15101206689) (lf 15101206689)) (node (lf 3162371) (lf 76971988254732) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 1117002671837872200) (lf 7674728343549600366652) (lf 103914386186389)) (node (lf 40136939708425) (lf 1008926169741606976) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 1044940129527726140) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424567) (lf 846758097832935444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 846767993437601828) (lf 1006706695)) (node (lf 32438747488267) (lf 123151745286160) (lf 1099008059235991644) (lf 32438747488267)) (node (lf 6510223439) (lf 1062924286098661384) (lf 6510223439) (lf 6510223439)) (node (lf 1135043461982863588) (lf 1099005860212703327) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 927848735823216664) (lf 127550328897572) (lf 5301985295)) (node (lf 65424633258023) (lf 9150485864056349065240) (lf 65424633258023) (lf 65424633258023)) (node (lf 1646745) (lf 1044940126843371540) (lf 1646745) (lf 1646745)) (node (lf 139105067245757) (lf 8560136001704948105224) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84626873552489231146975240) (lf 1008913531129298998) (lf 9002893911361545863218) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 7516717102) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 1004418177033715754) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8707664920497642422284) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 1117010366271782998) (lf 8707800054874742849596) (lf 221207)) (node (lf 13490512009) (lf 8043744296414825070664) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 1044942872669577284) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 6567806583544469602324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3506559) (lf 828760191729549348) (lf 1122313)) (node (lf 129754989936780) (lf 117655261069328) (lf 129754989936780) (lf 129754989936780)) (node (lf 62128917192721) (lf 882782499154460684) (lf 62128917192721) (lf 62128917192721)) (node (lf 2039929) (lf 666607514057605128) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 837759151358033948) (lf 7231970444888118886438) (lf 5570207763)) (node (lf 8120639543) (lf 1008892084880785436) (lf 8120639543) (lf 8120639543)) (node (lf 138003407790235) (lf 122608700391460) (lf 138003407790235) (lf 138003407790235)) (node (lf 1007727) (lf 9002920909869565952008) (lf 1007727) (lf 1007727))) (node (node (lf 10805780617) (lf 1116999922454822970) (lf 8560136028093227171896) (lf 10805780617)) (node (lf 680003) (lf 136347495825454) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 122607492628530) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 8707709956493916209164) (lf 3440925) (lf 3440925))) (node (node (lf 1564815) (lf 136352529055856) (lf 8560199085085080240196) (lf 1564815)) (node (lf 1053962173398212802) (lf 9150548944137946316878) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 1062958370959122502) (lf 1957999) (lf 1957999)) (node (lf 3359055) (lf 9002812830075578630164) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 7453367392674450538516) (lf 1138823)) (node (lf 352291) (lf 85764994203664) (lf 8707800060372300988486) (lf 352291)) (node (lf 7315529741) (lf 122608834625599) (lf 7315529741) (lf 7315529741)) (node (lf 7852679251) (lf 945870277333106768) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 13086752784) (lf 909830483788398628) (lf 2885787659)) (node (lf 8929061901273685835922) (lf 9150287705672744402968) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400389) (lf 1098955282677751820) (lf 16443400389) (lf 16443400389)) (node (lf 2056315) (lf 891787497707962376) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657363) (lf 10939269166) (lf 7231952432688632627242) (lf 86321931657363)) (node (lf 94905178124558541550665754) (lf 8043681221830785957916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 129757338239012) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 666609716838957068) (lf 8658067553) (lf 8658067553))) (node (node (lf 1286173) (lf 927851487487967304) (lf 936849883737489464) (lf 1286173)) (node (lf 127007486189767) (lf 9298276008120105762874) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 105015709237304) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 8707800028486463782924) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3309929) (lf 936830092528189460) (lf 2483134469)) (node (lf 1515687) (lf 138546786975760) (lf 9003056054142271029322) (lf 1515687)) (node (lf 114912858267791) (lf 891787499385962504) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007157) (lf 127556167467100) (lf 2007157) (lf 2007157))) (node (node (lf 15944059559947) (lf 878287699444989976) (lf 1062958370958917668) (lf 15944059559947)) (node (lf 7852204053) (lf 837753097870065688) (lf 7852204053) (lf 7852204053)) (node (lf 1843415) (lf 891794096455729172) (lf 1843415) (lf 1843415)) (node (lf 2072701) (lf 6936804508817045258248) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 138549404860462) (lf 9002839868166017318962) (lf 10268893319)) (node (lf 4094124061) (lf 100063074762798) (lf 4094124061) (lf 4094124061)) (node (lf 942181) (lf 122606687322150) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 6567788564747913576460) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638221) (lf 1135017070347386952) (lf 9002893916859104002108) (lf 103914654638221)) (node (lf 57729796874309) (lf 123152819290176) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860028488) (lf 891820484734795844) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3440955) (lf 936830091722522644) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2617434119) (lf 3473785) (lf 91265639432228) (lf 2617434119)) (node (lf 12550758539) (lf 927851479636181008) (lf 12550758539) (lf 12550758539)) (node (lf 44535523123217) (lf 860268902083624972) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986896983) (lf 5460866824533992112136) (lf 7986896983) (lf 7986896983))) (node (node (lf 9346855575561) (lf 981891931351760920) (lf 1099005860212703268) (lf 9346855575561)) (node (lf 101717107957911) (lf 8043744270026546003992) (lf 101717107957911) (lf 101717107957911)) (node (lf 16711950489) (lf 1062972117538930708) (lf 16711950489) (lf 16711950489)) (node (lf 141304224653501) (lf 7674728314962298044424) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330428900450345598984) (lf 1116999922186387510) (lf 8707800049377184710706) (lf 10330428900450345598984)) (node (lf 516143) (lf 1008916274136809518) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1098983323848310826) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 7305739392490930634764) (lf 3440913) (lf 3440913))) (node (node (lf 778263) (lf 1008926176385433690) (lf 1098981670956793916) (lf 778263)) (node (lf 15638012101) (lf 9298122893429356281928) (lf 15638012101) (lf 15638012101)) (node (lf 16846250187) (lf 1098986074036666436) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 765693306687799316) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852209157) (lf 10939293742) (lf 909824986230177828) (lf 40133852209157)) (node (lf 11142328850567594819598) (lf 119854284357648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15034097870) (lf 1004413776973873164) (lf 15034097870) (lf 15034097870)) (node (lf 113643749955258445950943288) (lf 6789068426640514777096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 900809546141335580) (lf 7305793449980110340134) (lf 10134659219)) (node (lf 4362543129) (lf 819740898383806492) (lf 4362543129) (lf 4362543129)) (node (lf 1126021967331803290) (lf 111063492804644) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 115457138689183988937637950) (lf 9002947931467330224136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269787) (lf 109955995164736) (lf 7453367412465659838520) (lf 1269787)) (node (lf 1728707) (lf 1008906378532094006) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1098976173398417458) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 7674728317161321299980) (lf 3359007) (lf 3359007))) (node (node (lf 2214830097) (lf 1135043456478969976) (lf 8560226106682844512324) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 981902374027870294) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 1099000917913403462) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 7453313349478921994260) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 155653) (lf 3359063) (lf 8707691946493453205524) (lf 155653)) (node (lf 6509830169) (lf 819738698689216528) (lf 1062957271447470148) (lf 6509830169)) (node (lf 6241738821) (lf 1008926170815397978) (lf 6241738821) (lf 6241738821)) (node (lf 62129856913489) (lf 111057050501194) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9740205143287027277828) (lf 10939662403) (lf 1098976173398310948) (lf 9740205143287027277828)) (node (lf 7717937171) (lf 1135030259721961488) (lf 7717937171) (lf 7717937171)) (node (lf 12470404365078690807826) (lf 1004418175020449804) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905775554793) (lf 7674512142180183867400) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 891803991859052582) (lf 14161207443)) (node (lf 16711622839) (lf 837755300114546716) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 122609505796132) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 8707908112678497615880) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 117660831105088) (lf 9002893914660080746552) (lf 6107389979)) (node (lf 15369543813) (lf 9150593966940080570422) (lf 15369543813) (lf 15369543813)) (node (lf 15906676933) (lf 1004406083345154104) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 7453376395475658784780) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335435) (lf 3490145) (lf 8707745989688981749780) (lf 1335435)) (node (lf 1315106069256880132) (lf 1008892084880637968) (lf 1098987168514932806) (lf 1315106069256880132)) (node (lf 12249124504285802479684) (lf 105012487553032) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7718199347) (lf 1044949469739343952) (lf 7718199347) (lf 7718199347))) (node (node (lf 9597722763) (lf 117658683621392) (lf 1098981670956531748) (lf 9597722763)) (node (lf 4094058533) (lf 900803493190025240) (lf 4094058533) (lf 4094058533)) (node (lf 2007189) (lf 1004393986301149204) (lf 2007189) (lf 2007189)) (node (lf 8255135803) (lf 1062924286098178056) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268876933) (lf 117658683621422) (lf 7674728333653995716650) (lf 10268876933)) (node (lf 102816351084699) (lf 927827292662120476) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 801717702841630732) (lf 8657969249) (lf 8657969249))) (node (node (lf 51131384569869) (lf 1008916278633300040) (lf 1062950674377703480) (lf 51131384569869)) (node (lf 7896134315035445444742) (lf 1117002666804314176) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 1098983324787834936) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8707908114877520871436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 1044916484390486036) (lf 9463472261)) (node (lf 15637733513) (lf 900822184887795728) (lf 8707908152260916215888) (lf 15637733513)) (node (lf 8781650092566125297862) (lf 945830694914506760) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8389566565) (lf 129757338239068) (lf 8389566565) (lf 8389566565))) (node (node (lf 10537246853) (lf 837759151089598488) (lf 1062960569982205988) (lf 10537246853)) (node (lf 11363464596172407341076) (lf 83570400428056) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 16711868617) (lf 936853735786283028) (lf 16711868617) (lf 16711868617)) (node (lf 68726792364093) (lf 8560117987306438590472) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 900819991971561526) (lf 8560136024794692288562) (lf 14429642887)) (node (lf 68723839311901) (lf 102262098051118) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 1098969576328912934) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 747674510131773452) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 1135020366734786638) (lf 7674755365147364638780) (lf 846764701413228684)) (node (lf 13490512069) (lf 1135043453861691456) (lf 13490512069) (lf 13490512069)) (node (lf 16712016073) (lf 936856481008582724) (lf 16712016073) (lf 16712016073)) (node (lf 3375425) (lf 1098959680723779604) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3391869) (lf 846770192460890148) (lf 13355786375)) (node (lf 1941675) (lf 1117002666804314128) (lf 1941675) (lf 1941675)) (node (lf 5436416017) (lf 122604942032908) (lf 5436416017) (lf 5436416017)) (node (lf 16712130743) (lf 7231754255613330292744) (lf 16712130743) (lf 16712130743))) (node (node (lf 82209907356971112272592904) (lf 1116982327987077144) (lf 6789203551122010554406) (lf 82209907356971112272592904)) (node (lf 9076653869361651925158) (lf 9150593950447406153752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278171) (lf 105015306240036) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609606910140) (lf 7453376393276635529224) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10268893321) (lf 927843788759089210) (lf 1098976173398655026) (lf 10268893321)) (node (lf 96718788228421268288241696) (lf 117655261069358) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 846774592856358962) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 8707691942095406694412) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 123156241973344) (lf 7674737355146901635140) (lf 1564833)) (node (lf 15638012041) (lf 1008916275210747976) (lf 15638012041) (lf 15638012041)) (node (lf 7584194667) (lf 936857580520210502) (lf 7584194667) (lf 7584194667)) (node (lf 3293511) (lf 7231925398996240449556) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3359067) (lf 7453331363877431509012) (lf 155659)) (node (lf 10805813401) (lf 927825091356721168) (lf 9003074065242245660740) (lf 10805813401)) (node (lf 6241738765) (lf 1117015860944175200) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323242088) (lf 1044957722653294666) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10268778629) (lf 107212584452112) (lf 936849882931986468) (lf 10268778629)) (node (lf 133603213631667) (lf 702645107840745496) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134419) (lf 1044940126306500620) (lf 14430134419) (lf 14430134419)) (node (lf 17249018101) (lf 9002677715489687502856) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 1116982328255512604) (lf 936839988132839462) (lf 7748434236364146507923)) (node (lf 1531963) (lf 981870486714056732) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 6376095780) (lf 6510321693) (lf 6510321693)) (node (lf 2023615) (lf 6124985642184786214924) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 123158389325888) (lf 8707755016679445807160) (lf 12550643867)) (node (lf 56630687883271) (lf 102262098100282) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986815079) (lf 891813887665029176) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 7674755338759085572108) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 8560181044298291658772) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 4295344144) (lf 8560226109981379395658) (lf 10846928735012479320070)) (node (lf 61028197556295) (lf 860285394489851912) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1098992666073096272) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476787339) (lf 123156241842192) (lf 107758314094628) (lf 11476787339)) (node (lf 7852154917) (lf 1116976278525034520) (lf 7852154917) (lf 7852154917)) (node (lf 65426781003847) (lf 801722103908155412) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980598971) (lf 6789203534629336137736) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 123156241842222) (lf 9003056036550084984874) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 1008892085954936860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095471648) (lf 1004410480183771174) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050849) (lf 891789696731217932) (lf 17249050849) (lf 17249050849))) (node (node (lf 85837127663781805736280076) (lf 109958679560259) (lf 9003074058645175894072) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 1008923970718318656) (lf 1646665) (lf 1646665)) (node (lf 66528037642343) (lf 909830485197799484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 765693303332306964) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3539313) (lf 9003056024455457079316) (lf 13221601413)) (node (lf 15637880969) (lf 109955995140112) (lf 1098993765584699474) (lf 15637880969)) (node (lf 8781650092016033906830) (lf 1044940126038065160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028069) (lf 1062977062656868447) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1140973575) (lf 107212584779800) (lf 1062963868517138468) (lf 1140973575)) (node (lf 1499191) (lf 8043681219631762702360) (lf 1499191) (lf 1499191)) (node (lf 2040033) (lf 105013293318164) (lf 2040033) (lf 2040033)) (node (lf 114852675792889672121417788) (lf 7305757404690416893960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301641) (lf 981884785264377910) (lf 7674728338052042227762) (lf 31337759301641)) (node (lf 139100906021021) (lf 117653516058670) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 882798991828877354) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 6936777489418304241676) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 1008923977362178134) (lf 9002920938456868274236) (lf 270359)) (node (lf 128107132035271) (lf 927851481917931592) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315742763) (lf 107758515617860) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 747678908178284564) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 1044928579017981988) (lf 13355901063)) (node (lf 1941693) (lf 1117005965339246608) (lf 1941693) (lf 1941693)) (node (lf 62128917192777) (lf 860290892316508172) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577781943) (lf 8559919828922833928200) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512712200) (lf 89620667023388) (lf 9002812839971183280166) (lf 10035389081661512712200)) (node (lf 1515577) (lf 9298275989428408090648) (lf 1515577) (lf 1515577)) (node (lf 67626072629275) (lf 103360468844580) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056879) (lf 9002902895471056437256) (lf 1056879) (lf 1056879))) (node (node (lf 10805780629) (lf 1008913531397734458) (lf 7305757431078695960632) (lf 10805780629)) (node (lf 565315) (lf 123152819290158) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 909832140035276850) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 7674692288364302270476) (lf 3522841) (lf 3522841))) (node (node (lf 1826971) (lf 1135030262339436640) (lf 9002902928456405270596) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 1135017065582559304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980484331) (lf 122608834805830) (lf 16980484331) (lf 16980484331)) (node (lf 3293515) (lf 801722103706828820) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3244381) (lf 8707709960891962720276) (lf 1204357)) (node (lf 1335331) (lf 83570400100368) (lf 8707773038774536716358) (lf 1335331)) (node (lf 5436383245) (lf 14965792804) (lf 5436383245) (lf 5436383245)) (node (lf 13577380161132188991568) (lf 1098989372571549770) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 900803497552822404) (lf 100066497314832) (lf 1098979471933243428) (lf 900803497552822404)) (node (lf 1089973376620322978) (lf 8043483061248158040088) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1728709) (lf 1062926485121916940) (lf 1728709) (lf 1728709)) (node (lf 17249018041) (lf 828737101985251336) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944596496389) (lf 100066497314862) (lf 6936777505910978658346) (lf 15944596496389)) (node (lf 32439015923739) (lf 1134992876326354972) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 127558314950692) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 7231790286609372577804) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 136352529055808) (lf 8560199078488010473528) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 8265042167208377647162) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 936853738202202168) (lf 6912794663) (lf 6912794663)) (node (lf 3227943) (lf 9002920912068589207564) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 8560199058696801173524) (lf 2483101701)) (node (lf 15503646887) (lf 123151745138704) (lf 1062960569982353482) (lf 15503646887)) (node (lf 131405666967755) (lf 882810539452432392) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315699) (lf 1062972121699680338) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 136350381572112) (lf 936857579513495588) (lf 13624500363)) (node (lf 7852236857) (lf 8264961083723387158552) (lf 7852236857) (lf 7852236857)) (node (lf 16577650887) (lf 882810540257738772) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 8560090965708674318344) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 136350381572142) (lf 7674674294856513683506) (lf 5838659591)) (node (lf 4362575931) (lf 1134992876326748188) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564843680) (lf 1004417077253636134) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3187075) (lf 1044912086343516172) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 1135017065582231587) (lf 882808887232200764) (lf 103914386186381)) (node (lf 57729796874311) (lf 119854284357696) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960349040712) (lf 1062952873400983612) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3522871) (lf 882786895388770324) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 882796790993436708) (lf 1543577607)) (node (lf 58827831894059) (lf 7516717072) (lf 9003074085033454960744) (lf 58827831894059)) (node (lf 7583965263) (lf 1062972116733624328) (lf 7583965263) (lf 7583965263)) (node (lf 2023543) (lf 1099008064269221996) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 963859940656201752) (lf 129749620588580) (lf 13892706443)) (node (lf 65424633159703) (lf 9298059816646293913624) (lf 65424633159703) (lf 65424633159703)) (node (lf 2039961) (lf 1044916484390510612) (lf 2039961) (lf 2039961)) (node (lf 139105067180221) (lf 8707709954294892953608) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10330320810210796666888) (lf 100066497790006) (lf 8560181060790966075442) (lf 10330320810210796666888)) (node (lf 532543) (lf 136347495432238) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 122606955757610) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 9002812825677532119052) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 1117010368419266646) (lf 9002947960054632546364) (lf 221199)) (node (lf 14027399365) (lf 8265105225299742343240) (lf 14027399365) (lf 14027399365)) (node (lf 15906726091) (lf 1062957277017636932) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 6789167512429386874900) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 846774590507466788) (lf 13745036271623)) (node (lf 25841409253391) (lf 1117010363385823248) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085573321) (lf 1004410478438940684) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926621122665) (lf 6124985639985762959368) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422773267) (lf 89620667170844) (lf 7305757421183091310630) (lf 3422773267)) (node (lf 35737953558553) (lf 85769423536156) (lf 35737953558553) (lf 35737953558553)) (node (lf 1126021967331868874) (lf 108864469516324) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 974959) (lf 936823495458422792) (lf 974959) (lf 974959))) (node (node (lf 12416458905) (lf 1135009371618508858) (lf 8707709980683172020280) (lf 12416458905)) (node (lf 1614019) (lf 138546787516462) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1044940128856637490) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 9002857861673805905932) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627507527822) (lf 138549404860528) (lf 8707773037675025088580) (lf 8191210140627507527822)) (node (lf 981897982089117834) (lf 1008919573745631310) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 1062972120894373958) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 6936804515414115024916) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 7674728321559367811092) (lf 1204359)) (node (lf 417827) (lf 85766202163216) (lf 9002947965552190685254) (lf 417827)) (node (lf 7315628101) (lf 860264503768612872) (lf 7315628101) (lf 7315628101)) (node (lf 7852679219) (lf 114362027835472) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 109962102112272) (lf 936852081955274788) (lf 5033271307)) (node (lf 4094107699) (lf 9297861658262689251352) (lf 4094107699) (lf 4094107699)) (node (lf 14161584277) (lf 105013292859412) (lf 14161584277) (lf 14161584277)) (node (lf 8389615731) (lf 909801896485879816) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268876947) (lf 13086752814) (lf 828755796099006506) (lf 10268876947)) (node (lf 94905178124558541550600218) (lf 8265042150715703230492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 134153237332004) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 8559955859918876213260) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069845) (lf 963880282359513160) (lf 8560226100085774745656) (lf 51129237069845)) (node (lf 113812943986823) (lf 963880277192015936) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 1044936275599810616) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 9002947933666353479692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630618117) (lf 3342697) (lf 8560226080294565445652) (lf 4630618117)) (node (lf 1368201) (lf 100059853537296) (lf 9003074068540780544074) (lf 1368201)) (node (lf 131405666967695) (lf 1004411577682149384) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727597867123) (lf 127550328922204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944059559941) (lf 89620398587928) (lf 1098987168514752548) (lf 15944059559941)) (node (lf 4093943829) (lf 8264979098121896673304) (lf 4093943829) (lf 4093943829)) (node (lf 1761481) (lf 1004411578487455764) (lf 1761481) (lf 1761481)) (node (lf 68727732084845) (lf 7231952413996934955016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282175639) (lf 138546787147822) (lf 7231970451485188653106) (lf 12282175639)) (node (lf 8389107771) (lf 1116992771199516718) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 1044926379995160614) (lf 876647) (lf 876647)) (node (lf 3252619) (lf 6936723446222775697420) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 963883583041880142) (lf 7674737350748855124028) (lf 103914386137229)) (node (lf 44535120437257) (lf 1117015860944044096) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016103) (lf 1004411581708681284) (lf 16712016103) (lf 16712016103)) (node (lf 3473723) (lf 945837291111481364) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 1044926379994693668) (lf 4765048839)) (node (lf 15772115115) (lf 963880277192015888) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192783) (lf 666609717040283660) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896951) (lf 630578717038575624) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361898505) (lf 1008895936929988632) (lf 1099008059235991588) (lf 44531361898505)) (node (lf 135802102669491) (lf 8265105198911463276568) (lf 135802102669491) (lf 135802102669491)) (node (lf 1117015867253129368) (lf 1098983322371915796) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 139104664527037) (lf 882780299929878536) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345582600) (lf 1135007172595253302) (lf 9002947954557074407474) (lf 10330428900450345582600)) (node (lf 1564859) (lf 109958679560238) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1098971775352168490) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 7453313345080875483148) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 119857707090010) (lf 8707908141265799938108) (lf 86441664369572614215221262)) (node (lf 13490495625) (lf 8265123239698251857992) (lf 13490495625) (lf 13490495625)) (node (lf 15772246187) (lf 1098986069003329604) (lf 15772246187) (lf 15772246187)) (node (lf 3162439) (lf 8560054943508725055508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852274697) (lf 100066497421366) (lf 936846584397053988) (lf 40133852274697)) (node (lf 1466419) (lf 1117012562409111568) (lf 1466419) (lf 1466419)) (node (lf 123159329751240) (lf 936853735249412108) (lf 123159329751240) (lf 123159329751240)) (node (lf 13872528070710259515448) (lf 6936642379230459625480) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10403094675) (lf 900805692213452828) (lf 7453367402570055188518) (lf 10403094675)) (node (lf 8120705081) (lf 9150404801462079504412) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956382669815962) (lf 111057050353700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105595) (lf 8560235080896750436360) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 109964249595968) (lf 7674728341350577111096) (lf 1946378259)) (node (lf 1613893) (lf 100063074844726) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1098983324385181746) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 882782498953134092) (lf 3408159) (lf 3408159))) (node (node (lf 4362346525) (lf 1135043453861691459) (lf 8707800059272789360708) (lf 4362346525)) (node (lf 5436432453) (lf 9150566962934502342742) (lf 5436432453) (lf 5436432453)) (node (lf 16040943823) (lf 936859785985917002) (lf 16040943823) (lf 16040943823)) (node (lf 3227987) (lf 7674674278363839266836) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 9002839851673342902292) (lf 286725)) (node (lf 4362346513) (lf 837753097467133968) (lf 1098986069003305028) (lf 4362346513)) (node (lf 7315480645) (lf 9150593986731289870426) (lf 7315480645) (lf 7315480645)) (node (lf 70926084186217) (lf 122609103241290) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268778631) (lf 136352529055779) (lf 846777889042399268) (lf 10268778631)) (node (lf 32439284424723) (lf 136347495825424) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 105012756447244) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130793) (lf 666607517815701512) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 8707755006783841157158) (lf 12013756563)) (node (lf 136901614297241) (lf 9297996768450533867548) (lf 136901614297241) (lf 136901614297241)) (node (lf 6241869853) (lf 115455096930340) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 9003056017858387312648) (lf 2056431) (lf 2056431))) (node (node (lf 85232590957988797898440714) (lf 119857706909760) (lf 7674737348549831868472) (lf 85232590957988797898440714)) (node (lf 1026930679425286276) (lf 1116992771199991862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 882810542673657912) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 7674737324360576057356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3514795) (lf 9002893894868871446548) (lf 1597579)) (node (lf 1368103) (lf 85769423388688) (lf 8707908146763358076998) (lf 1368103)) (node (lf 12249124504285802430476) (lf 122604673597448) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16577896691) (lf 1062963868517261392) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403029131) (lf 117660831105040) (lf 891820483057057828) (lf 10403029131)) (node (lf 4094058517) (lf 981868287690653720) (lf 4094058517) (lf 4094058517)) (node (lf 16443285653) (lf 860280997248581652) (lf 16443285653) (lf 16443285653)) (node (lf 16980599027) (lf 1098953083654012936) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 117660831105070) (lf 8560172049193664806954) (lf 10537312389)) (node (lf 138001260109979) (lf 8265105201110486532124) (lf 138001260109979) (lf 138001260109979)) (node (lf 1843297) (lf 860288695038050342) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 828739301008506892) (lf 8657969217) (lf 8657969217))) (node (node (lf 85835946946058649289785356) (lf 1008916280780783688) (lf 1098979471933538360) (lf 85835946946058649289785356)) (node (lf 8486430125394151096454) (lf 1135017065582231616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 882810542942093372) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 9003056020057410568204) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 1062930883168403476) (lf 10000343173)) (node (lf 1515657) (lf 963872580610506768) (lf 9003056057440805912656) (lf 1515657)) (node (lf 8191291231262545068174) (lf 105012488011784) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681444) (lf 134148203995228) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771370446980) (lf 878304192119652376) (lf 1098989367538040868) (lf 85771370446980)) (node (lf 11363716799950966112292) (lf 1116976278525181976) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 14430052505) (lf 936830092729516052) (lf 14430052505) (lf 14430052505)) (node (lf 114852675792889672658419804) (lf 8707691939896383438856) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 900827140072210486) (lf 8707709977384637136946) (lf 14429905047)) (node (lf 8389107741) (lf 1116994970222805038) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 9002758782482003574796) (lf 3326211) (lf 3326211))) (node (node (lf 846763051944411276) (lf 981902377450422358) (lf 909830484996472892) (lf 846763051944411276)) (node (lf 128106595147973) (lf 7896134315027861192776) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 945863686705791044) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408193) (lf 6567788569145960087572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 882798990016725028) (lf 11208351879)) (node (lf 15906349227) (lf 1135017065582231568) (lf 15906349227) (lf 15906349227)) (node (lf 7584096337) (lf 1004393985764278284) (lf 7584096337) (lf 7584096337)) (node (lf 16577880279) (lf 7305541231908302716936) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389073414974177288) (lf 1116999920173121560) (lf 6936777503711955402790) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 9298167903037351002136) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 105015708942372) (lf 67626206978123) (lf 67626206978123)) (node (lf 1139548161054703804) (lf 7674737322161552801800) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12416393367) (lf 963872585778118714) (lf 9003056040948131495986) (lf 12416393367)) (node (lf 11806492703664705601568) (lf 1117010363385823278) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 882810542271004722) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 9002839847275296391180) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 123158389456992) (lf 891820484533469252) (lf 1269911)) (node (lf 8560226109437932765320) (lf 9150593976835685220424) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930661) (lf 1004418178912763974) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342663) (lf 7305712375291212873748) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 7674692292762348781588) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 963853888912556048) (lf 7674755370644922777670) (lf 15100813469)) (node (lf 7315480589) (lf 1135030259722092640) (lf 7315480589) (lf 7315480589)) (node (lf 13577312605488510992464) (lf 1062960575552520266) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 110511187370117) (lf 89620666875920) (lf 101161244229668) (lf 110511187370117)) (node (lf 133602945163411) (lf 6715317487938654404632) (lf 133602945163411) (lf 133602945163411)) (node (lf 16309248211) (lf 1044912086343999500) (lf 16309248211) (lf 16309248211)) (node (lf 16712114409) (lf 747672307484622856) (lf 16712114409) (lf 16712114409))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 9002947947960004640806) (lf 1220629)) (node (lf 33539064487979) (lf 1008892084880932892) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 14966030372) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958111) (lf 6567707499954620760076) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 10939662400) (lf 9002902921859335503928) (lf 14698127515)) (node (lf 98531217821735768226848834) (lf 1116994970222854202) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047274567) (lf 1004411580903374904) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 909804096717406220) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3228003) (lf 9002902902068126203924) (lf 1089541)) (node (lf 10847144907794593103878) (lf 109955994992656) (lf 8707800062571324244042) (lf 10847144907794593103878)) (node (lf 100949364644900102929465358) (lf 828737104602660872) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 115455097012306) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624270987) (lf 123158389325840) (lf 1044942872669356068) (lf 13624270987)) (node (lf 7852154901) (lf 1134990677302951960) (lf 7852154901) (lf 7852154901)) (node (lf 12618104422856248672278) (lf 860288693830090772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 6936777487219280986120) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 123151745310766) (lf 6936804531906789441586) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 9150593952646429409308) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450596896) (lf 1004411579695415334) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249018081) (lf 909804095509135372) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736230924) (lf 109964249923656) (lf 7305793462074738245692) (lf 85837127663781805736230924)) (node (lf 44535120453701) (lf 117655261069376) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454243913) (lf 936852082962071612) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424565) (lf 801722100888141844) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 9003074038853966594068) (lf 13221666949)) (node (lf 127555698213000) (lf 117653516058640) (lf 1062977062656868444) (lf 127555698213000)) (node (lf 1712209) (lf 1044909887320743944) (lf 1712209) (lf 1712209)) (node (lf 16980582645) (lf 1062977070374420584) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154255887) (lf 900809545872900120) (lf 1098992666072973348) (lf 3154255887)) (node (lf 31339772698647) (lf 8265042148516679974936) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843353) (lf 81370236551188) (lf 1843353) (lf 1843353)) (node (lf 114852675792886373586534460) (lf 7674692286165279014920) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 18143619751945) (lf 981891933365026870) (lf 882803389674061874) (lf 18143619751945)) (node (lf 16980091037) (lf 119852807749678) (lf 16980091037) (lf 16980091037)) (node (lf 1876163) (lf 1004410480452206634) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 7674647252368028483596) (lf 3227913) (lf 3227913))) (node (node (lf 270351) (lf 117658683834454) (lf 936852082760745020) (lf 270351)) (node (lf 114912455614601) (lf 9150512912042392404040) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181262891) (lf 122608700588100) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 8707610881700160389140) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 1062942977795899428) (lf 13356032135)) (node (lf 1941645) (lf 981902372551442448) (lf 1941645) (lf 1941645)) (node (lf 53331750363153) (lf 846753702135431180) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577650871) (lf 8707493781512778776584) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 819744752848519196) (lf 6936804525309719674918) (lf 1204243)) (node (lf 4362543159) (lf 85766202310684) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 107764957872164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 8560199052099731406856) (lf 1056863) (lf 1056863))) (node (node (lf 10268876937) (lf 102265521045562) (lf 7674692312553558081592) (lf 10268876937)) (node (lf 581699) (lf 1117015860944044078) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 936853737799548978) (lf 7047258149) (lf 7047258149)) (node (lf 3244315) (lf 846753701934104588) (lf 3244315) (lf 3244315))) (node (node (lf 1237135) (lf 1135030264486920288) (lf 7674755369545411149892) (lf 1237135)) (node (lf 129207314800843) (lf 9298276015816687157320) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 1044943972181205062) (lf 16980484325) (lf 16980484325)) (node (lf 3391821) (lf 8560090972305744085012) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3277149) (lf 9002857866071852417044) (lf 1335429)) (node (lf 303139) (lf 1116976278524854288) (lf 936857580318883910) (lf 303139)) (node (lf 7315628113) (lf 122606687084582) (lf 7315628113) (lf 7315628113)) (node (lf 1990771) (lf 1098989367538212938) (lf 1990771) (lf 1990771))) (node (node (lf 1138699) (lf 102265520603152) (lf 882808885621522468) (lf 1138699)) (node (lf 1089971177395601554) (lf 8264843990133075312664) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2007251) (lf 1062972117002059788) (lf 2007251) (lf 2007251)) (node (lf 16712016057) (lf 846751500763168776) (lf 16712016057) (lf 16712016057))) (node (node (lf 1946361877) (lf 107214597963822) (lf 9002812842170206535722) (lf 1946361877)) (node (lf 67623924949035) (lf 7600959364060951412764) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 129755190755364) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 7453151215494289850380) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 138549404860480) (lf 8707773031077955321912) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 9298059835337991585850) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 936849883938816056) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 936825694481678348) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3178857) (lf 8707773011286746021908) (lf 4630585349)) (node (lf 127005875298439) (lf 7516569616) (lf 1098989367538188362) (lf 127005875298439)) (node (lf 114912858300559) (lf 882780300131205128) (lf 114912858300559) (lf 114912858300559)) (node (lf 16309182643) (lf 1098993770618060882) (lf 16309182643) (lf 16309182643))) (node (node (lf 7453250302387237781643) (lf 136352529055760) (lf 108857825738788) (lf 7453250302387237781643)) (node (lf 3825508373) (lf 819738702581776408) (lf 3825508373) (lf 3825508373)) (node (lf 14430036119) (lf 882786897200971796) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 8707664918298619166728) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 136352529055790) (lf 828760194145517618) (lf 5838921751)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1004418176765280294) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1062926485121433612) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 1135017068199903304) (lf 8560172059089269456956) (lf 88521223348365)) (node (lf 44535120453641) (lf 1117012562409111616) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282196222757368004680) (lf 1098981670956818492) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359035) (lf 891794094777729044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 891803990382395428) (lf 2617319431)) (node (lf 10994736874783047434250) (lf 136347495432208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465169) (lf 1098983321566609416) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 1099008059235991647) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 963877532842246168) (lf 134148203970596) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 7896134288639582126104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711950537) (lf 1062954525352886292) (lf 16711950537) (lf 16711950537)) (node (lf 141304224719085) (lf 9002857859474782650376) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450345598996) (lf 107214598438966) (lf 9002902918560800620594) (lf 10330428900450345598996)) (node (lf 516155) (lf 138546787123246) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 1062942977796333610) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 6936804511016068513804) (lf 3293453) (lf 3293453))) (node (node (lf 778267) (lf 1135024764781297750) (lf 1044938474623041596) (lf 778267)) (node (lf 128107132035269) (lf 963880278936961096) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943819) (lf 1062957271447494724) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 6936741465019331723284) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13745036271621) (lf 10939293712) (lf 882803388063301668) (lf 13745036271621)) (node (lf 61026049810471) (lf 1135024762163740688) (lf 61026049810471) (lf 61026049810471)) (node (lf 123159329751240) (lf 1004411577950584844) (lf 123159329751240) (lf 123159329751240)) (node (lf 66528306077753) (lf 6272559592575707807752) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570256915) (lf 107212853215260) (lf 8707709970787567370278) (lf 5570256915)) (node (lf 66524816023607) (lf 1116978477548290076) (lf 66524816023607) (lf 66524816023607)) (node (lf 999919527894007962) (lf 108858027065380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 974943) (lf 8560226073697495678984) (lf 974943) (lf 974943))) (node (node (lf 12416393353) (lf 109955995140131) (lf 9002857885863061717048) (lf 12416393353)) (node (lf 1630403) (lf 1135043453861691438) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 1062954527366152242) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 7305793435686459179020) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 138551552344176) (lf 9002920942854914785348) (lf 1318945)) (node (lf 1053955576127045770) (lf 1117005965339525198) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 1098987173548294214) (lf 7584210991) (lf 7584210991)) (node (lf 3539279) (lf 7231952420594004721684) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 7748515297854340235284) (lf 1335431)) (node (lf 1368227) (lf 900805692213133328) (lf 945864779573641286) (lf 1368227)) (node (lf 6241689613) (lf 630578720997998600) (lf 6241689613) (lf 6241689613)) (node (lf 7986896947) (lf 114355585384528) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885804043) (lf 109964249595920) (lf 103360267517988) (lf 2885804043)) (node (lf 3825623077) (lf 819738698689396760) (lf 3825623077) (lf 3825623077)) (node (lf 16443400341) (lf 81370236092436) (lf 16443400341) (lf 16443400341)) (node (lf 8389615723) (lf 936823494652755976) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 109962102112302) (lf 9002839863767970807850) (lf 10537312403)) (node (lf 103916399648939) (lf 900805694897848348) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 134148203995172) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 8707529812508821061644) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537050976269) (lf 963880284506996808) (lf 8707800052675719594040) (lf 33537050976269)) (node (lf 127008023109831) (lf 981894675969933376) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 1062954527768805432) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 1044912086343974924) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 8707800032884510294036) (lf 2483200005)) (node (lf 1908903) (lf 981884780365135888) (lf 1044949469739319376) (lf 1908903)) (node (lf 131405532717255) (lf 909801897895477256) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121131123) (lf 127558314950748) (lf 8121131123) (lf 8121131123))) (node (node (lf 1946296333) (lf 107212584632344) (lf 936859778536783908) (lf 1946296333)) (node (lf 7852236837) (lf 900803493190172696) (lf 7852236837) (lf 7852236837)) (node (lf 2040023) (lf 909832138022010900) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 7305739390291907379208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 837769597188259894) (lf 7305757427780161077298) (lf 12282159251)) (node (lf 68723570860061) (lf 102258876825646) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1062940778773078054) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 7231871351402665394188) (lf 3260675) (lf 3260675))) (node (node (lf 6936696433977169445004) (lf 981897979403911246) (lf 891816086486958140) (lf 6936696433977169445004)) (node (lf 57729259970569) (lf 1135030259721961536) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 909834883244310596) (lf 15638257865) (lf 15638257865)) (node (lf 3506491) (lf 81370034765844) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 1062940778772611108) (lf 9597689991)) (node (lf 1053944578863022218) (lf 981894675969933328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434513) (lf 1004384090159480844) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 6567671468958578475016) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143082815497) (lf 1008913529116033048) (lf 6936741474914936373286) (lf 18143082815497)) (node (lf 100617327796375) (lf 8265123213309972791320) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 105014500835364) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 8560172030501967134728) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84122774184073) (lf 1135014320695902262) (lf 9002956961756329164850) (lf 84122774184073)) (node (lf 1564855) (lf 1117002666804314158) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1099000916034355242) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 7674674273965792755724) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 1117012565295038554) (lf 9003056046445689634876) (lf 1319067)) (node (lf 128106595131529) (lf 981894677446475848) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 909835989198389318) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211591) (lf 9002776801278559600660) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9739988966106397196292) (lf 10939293760) (lf 97862709297188) (lf 9739988966106397196292)) (node (lf 3959873587) (lf 1135026961187029008) (lf 3959873587) (lf 3959873587)) (node (lf 15034097864) (lf 936825694683004940) (lf 15034097864) (lf 15034097864)) (node (lf 13872496543863466164280) (lf 7231790284410349322248) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 7674728331454972461094) (lf 12013707411)) (node (lf 8120639513) (lf 837755296893321244) (lf 8120639513) (lf 8120639513)) (node (lf 6510321755) (lf 122609103093796) (lf 6510321755) (lf 6510321755)) (node (lf 2105591) (lf 1044909887320719368) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 113260637044800) (lf 882806688208945208) (lf 3959660571)) (node (lf 11953940559313576148996) (lf 1116992771199598646) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443580645) (lf 1098976173398679602) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 8560172032700990390284) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 1135043458626453624) (lf 9002947964452679057476) (lf 6509830173)) (node (lf 6241787979) (lf 1008923971792142422) (lf 6241787979) (lf 6241787979)) (node (lf 16040911055) (lf 936859779543466058) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 7748461254658811691028) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p32644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39ba35cc5530aaa1ae23aec47304121c9428b85f706b6033c186881d104621bc424877b0f4a21b43ae884725aa09ec07480eb0c22184c128859100ae026c01885cd0ad209643d0879f1036214c3a1882f0f2a003c2a38231026219740ee86fb02f61a6c19752d58bee0d6c067827890871c6435085eb0a0a1b34308886510ce210a969c71d06c94b4628b872508e614b2035c0c300d6019c01652cf8f361e1a966d2b30e561c4a965c3770a4a148c1d552c9a59215e42ba920ca59342c42b890b2a58f159432485f0a58b042c24942d786b20b5a961c74d0fa94a5e1aa9296a58300b493f828f05cd4afe05583f4a57b063c0c583f4a5771f1495cc86f0f4906a628b852d03524ade40f92b590ce1dc2959c6a90d4e1592958c0ab07ed4abe0ea80e8a55b1aac37252a981560fe2952c6af091e13e2951c34f0dcd3e6e95191fd083e3e6a951c41d08463dea94ecf97248210848fc529b8a2e082c94b852d25331f34412c82710494a5e1058368a51f1a940c2831aa51b013c1c3528b8c9e1b8a0e4c63702160a5a0e3c1c703be0722944c59500ba0e52942d26910c702043c4874d90c61d3293cc045018d41663e9837e9f7b1cd43e947458fb21d143c692689a2b19bc0a382e68fdb029c3f647ff885211e2112c03d043615ec11247ed8036004c052809502d2057c0fa47df8c6a1adc14c46858d0a1a2c38947dd809a0e1a3c9c12f0cae056c34087918ed6209c42e473d8d5613e239cc3e10b8e1a1c3498712884f0de421346e98dd205ac09446e980f207d40b08128884f177405a83f681f70dd495240dd8d6a0caa03cc0fd01f607d2001c003253a01e413780350066128c7e14079a53a00dc01a92ac801316dc003c4270f21000e00180cf01ba01e403b80d1019200d4019802f0012001494e80070dd20dd482c8fbb0fba098c0618fad0ffe1e743cf87390e7a1e4c3ef87fd0fda4a8c7d58fb7043e01bc1e185a7005a0e1c1d48587091a12ac7e28fbd0c36121a3eec0350066098c7d68d150ffe1f747db5059800e128c37447dd8fba4a8a68ac3c315e11ba601b803500663ed46778cf3005e4a6c3ff879d0e721e4c3ef87ed25464154853837700d64aa2003c035006600bc00386e91f764a547e046e9800e0dd401a802f20b249e468a928f0dd1345601a802f1a2a344482e806b252d49e61ba8035005e160468a8d1120ba4a14035c1b1036e030c0fa80fb00d541660178035094e0dd49579059070e49e486583c7216949e694783c3217141661ba85e1006a00bc2a8858121b64a248658d151a224a5c85c83330d8206c40db80c307861b9c0fa813915a91ba611f90588dcf1b9c37e86e8800f00d401b929b0ffe1e7439c8793215642bc93c8007253101ae10f80c7005a06c40354007806e00d40038001255e08bc853858b079a171c23f84db154949e601a8037251642bc94682a924f24a6611f905480d706dc0355279806e00d40198fb520ee03fc2a8854f253633bc679802f255e4a6485381b1036e030c0fa806d00591e6611192788893149422447498e921e62957c009000e00042ca822f07264aae3cb87e590361f92837c6fb0c2621b43f8c86f10811fa643087e88fbb4a7c3ce47358e6a1f723f6c00700021644117442790c220da001c0cf01ba03440ea81cf006e00d40188033005e0024003800303364a7495580c7015202ac83792af0b9e095c3d087450fda0fb428381a9084e1dd442487f0a55f09bc862506f84de41ba955c035253a066c01780c7015600cc9558fb908163efa834c5cd0b9641a2955c4a325551e6e430879aa5574a7401b803525564ab613790b0a557066c94e8035006e00bc954c0c701564a9e854840b21594a961ea83868fff001c00185cd04ad1d063a087fea547002400092a18b1e0e4a41cc73910714a562c0928ea50b4a1401a802f0b02161494a529f8e721f7a94ec037006a00c40198f0b09463caa94dc26320cd1eae3c988630f554a6601b80350066001c00180010a9a154494b85810afa41dc7da90b101fe173412b879d0e721e4c11682cd052d4a5e01a802f04de4a5686c80c701564a4e861840b21a54a1601b8035006200bc9428f2b1e624a3c79a529190c61e4a947c37507ae0e1a946c57f0b0242ca945c26b212d4a2613590a0a50f1e4c431879ca50b3cac2c08f34a50721843c8528190460516424875c828305040a2802ca4ff050c09f802c827304ec09c802ca4fb1aac0c784f8a4f7033c075436786aa0d9a5bfc0ff052d2ae655c8b7f05fe0bcc5584b7f95722dfc1788ac695730bf417782fb157149e607f862d052d49de0f081e7038949d693a917f0812464a93ac40d083e45ea939c18b031e0fe2938c4212361499e0c6818b24cd49be0f181e9038949b68d382bf211d49ae9358f73083e4762935c421083a3dba934c2170449499610f8555051a08e2931d26524d2498a92dd25b24d60a74158907ca4d7450414f909ca4d349a4852829f2291499693282b5053a0ac4842526985460ae483a5263a4ca498a933c0ff005a158414c5265a4ca0aa415f9072a4cb4254152913aa4c7421c89782ad22ed49865f2846914c5497e230846508a229a292ec2fb05fa239a92dd135211a0a948b7406b80d607d292cd25924b600c401a8f0aa4b74964739803b1cb549660198039007e397292bc20b06c9) (ReplayFast.packedGroup 6 0x1f6a9b5d2810a5d4da60f78178a6cf1a941f584eea6cb49fc174443181a610c29b1c5f7269f1c742f5934ea6c307f42879358a6bf1adc27e535d82fa06aa9adc65f026e12c29acc473264d4d5e09e82e6a64717d49915355819e4d429a9c04b018d4d461b3933101d14d3e99a934da6321842434c5eb0e3214440c086a107d61b3443484ee8efb4ad43be47798d9a1de4435534ba54a4aa29a4c18509dd4d1e09e82e8a68b4b0429652afa55e06b29a1c12f02b54d0638e8366a67f083c29a47678ece055299ec18f09f54cee2d383a8a673060428486a109dd21a63e18868a65707fc9955337841a048c0e0461583321adc27d460f8c2a1bb4307533583fa4cce3938366a6631d7c3e6532f8a46122c93e532d8e520d9a995d2d1256e06b2994c8250f514c9e3948367264b4a64296532381a210ba990c14501d54c7e4238612a63b06b495b852ca6371aac27d53198f9e21323b3d2b50ecd4c5e974852e8ed71dac3e65315819203aa989c52d25d3209442552e7a4ce03aa96ec7f30eb14b4e2fd827a8eeb05143ba52c78e821f5a960c6cd107e207a950d28101d54a763d18782a537017c03081f4a5171d0c3c0528583ba20c293dc0e90c22499e3b0884c8a8f20d42a352578e36143c2955059908e18427cdc10b0c6e0a62367c83f0d9d21d636585710d991d761ae875c80d7012c03548738aee4162438c35f258121be2c192c690db086497341a983fe06a2433c035250921961aa929a90c33e6c94e48598446499a417c40f105d214e01b92dc909f0d6c974484986aa4b4a413c36f2541206e395928a86d30d541b4427986b609e212cc21b04b1095e10d825687db0dc41f64811840e49ea296c5170a590e3e1b7838e872b0dbc1ca4231843208c2117c219045d08b610c822c84f70d6c13d4289843a0a223e8c35524ad0d961aa836486c70d541b1436186aa0d82243c373090d0e461b7839087270dbc1c9439786de0e5a241c373090512161b9848489df1464277442f8a3a10ba3bdc7d10ef51f3e3e887ce8f831f443e047b58fa21ed23b6c7d10ed91d863e8876083bb209c0ee4777904e1dda3fac8270fe91f0e41388108ebf209c3af476b904e1daa007c7c3001d1e3e3e1878e8ea71f0c3a9474390361d0a40cc81b10311d5e40d87569003206c40048479092211a3d3c8490f4d1ebe42c87ae900f2164403483f90ce2192407c867101d1fbe43387ee8f73219c3dc482d90de20b23a3c86f0e8d2036437880c900b21bc40247f390de1fca3dbc86f0f6d1ec643787b0906b20fc4274817907e205a0c3c853030d205642988148fd7214c3f5475590a61d523c2c8610f091cce43087328ff321843fc46fb90ea1bea419c8710df520c643986fa905b21b437d45479062151a415c82d0a8d1e1641585468f0720d42a347819066151a0eec78303b91dfe3c081dc8ef71e140ee476f8efe07723a3c77b03b9061e3b78186801f1d1c00747438e86003a39fc73f001d1cee39d800e8e6f1cdc00747338e66003a3b8c1ff0a2e14b440f88670ee205fc0d588650d461b2c40e886f0f6e0abc18dc35706350c761ab831c895f146c25744b18a3612c2218c51d086112261b984888a57145c29545298a2e14a2982c52126094c0e1059302a5f70d7497d473d8a421cf2196c35d06594b4610492d0a52f1ca494b52bd86f24af295fc379257d4b1631b92c4a5530de495447df84461f7a947c357251d4ac61bc92b0a5130dbc944528d86ea4a323eec3750fb94a9629092a481f7013407d40dd86ba0372226c52508990e1e1ba838689eb148427a43fb86f20fea1fac37907e90fce1bc83f296ff088c5bf44478a4a111a222c5250889112e292844a85cb0d7c17242e986be0ba2175c35f05d50cc61ae833086570d74195432986ba0ca211cc21f04710a4e1118292852f088c14b449386f6124a1d4c377075112e629184b885c70d7c17142e786be0b9a14dc22305350a5611182948533088c14c425f8442097a1d3c377074d0e8e1bb83a2874b0ddc1d243f786f20fda1fcc37907f113f629084fc89f3148427c44f78a4213da27dc52109f549ce1bc92728a6b147c29a43ab86ee0eaa0e4c223039134561af8d14a52b013494a53118afe194a987c157261b20843b4c8590ed14c2e0ea81a68efb1df40ee530980820dfa983c5550ca5202641388088f6721643d95305832e1cf21d5c06f0b4e0eaa1bfc36d06fd4c0e28b87290a554c0635586e2a5ff07f419b817f03554bf60ff882903561de63e88778a5db082c97652fb8d5a0caa297c5170a5d4be61af813d05c54bde410885790b2215a97ad2f50346069472d52f59d0e067c73552f3880e10847ca52f18dfe1c1436f52ef8316030c0df52ed8a2e1ca4295929906cd4bae0ef81e702f11e8e3e187a28b4b20ec10681e7038516862d285a10e2520ee1068178865b1ab419647f190761d4640d87508f4b1fc43d252e9819e09ea973c5930c3e0b4c2a382310e9220d2197c35d065d4b961ae86ad065d4b8e0c681c4a5c31c5c32086caa5bf15b42db52db8436026c12c4f939f264b6c7be84071f414b6e7c992db080a3e0296ec3bf0ada0dfa96dc40b1f273e4c7c7841d1ef14b6620c8415080647c296bc7190d9539be1ae86290c5a0cc2417c40d081248123ecc81b0fb11e7e3ed87638f861d8a3cac41d083e)) (q (ReplayFast.packedGroup 6 0x152411c806306ba152c00d854d003a0a6ca3794871a9237c4a3b8de907f2102c6ef54879a223944a42c2ad1ae935261ae825f290a338c6ad82ad1a915216a428d1d19ca128c1578c9ca90b086c2c7836f006a52146be8e55092a173471b92690c4a1e0aa42c2ad09460b0c655546f98ae30941568c2ca79b4f342db4e19a71e16d26fec5cd0f09364601a8033193935b62a983f6885b32846c88d6d070e08f4a3783d50859378e3a087e2885b51d46f18c4100b207cc388844b18fa0eb41ed849509461284a3b8e231c32331470e8e2b257e163c079861b006615ac6fe84e10816122440187fb0ea64a7c41c80830102209c2da85b7029e0344216871f24f5520e39484ff10c951be6508d911ada51bc1c3548185263392a3fc51d01a60772a3dca0505ee2822a37d4750e2207cc1ea947708963874a37840d1bf951e60418d718e9a1e249344d6da8ea0d741af801100260054017804f009201341c182390aa615542c5859d053651e46b68cb919ea0aac6b44d6d9ada334c6628c21193a15bc1dc805924d21e1c39a87ff072535b61ae835f053635b461282ab185935b61ae835f053651dc1fc8d6d081a02746858d71077238ea6b8c21700b20dbc1ae835f053651ec39a8733072a03cc07884ab092635c2a3ec5791ca151b604d80f928da49a2a3dc78724d20aac2b78d749adb32fc67d82ab1ad951e662d8c6905563182a36c7430f19364622781f30e2251d4225870303ca36441c185352827504c92f8bcb08ae29826c8c44f070e51b46c8946f28ef1c240f59471892a13e26c8c4a328e20ffc65f823b1b220adc67d547586be51ce2d3806f047151c66668d0b056e08ec6cd546f86be0fcc1fa8553003608e2a36c71103e60d7c225839b073a08e2a35c5d5255151a62c083d72519519e04a94658036031a1c7c58f071d518e03283a8a8c32ce417c8aa2a8bf0d741af810b0c6e0a6aa2ec5d50be10f7e1ef944f80920e1a6a1c58107b61f72693cbc105f22df2691c62d0529337e2e692da9943337ca278d230556328414f8d27055a350ca2dc35f02e25166348830aa8af19cc18554558772163c02c8394a8a7128434c542580865092a28c59b0751513e1ae835f052a4f9c3168ca10586350aa26c5f70c21512e1a18848a8930d5c351882ca88f0cf41a18b88a88b0ce409b865f04fe0bbc16b88490f621f12a21c72726a3081c9a853918c6a4e42a20c6a30d9950fe7fe91a105864232a1ec5870fb950ee32b8678a87317dc2388612a727034c9c9543783321adc27c539f840a01f4237939ea86b08449dd5331a6620da2a19c17f0d460c6aa18c34b25c950be33682eaa85b13fc1f58453245550ae3949429841211bc2975427825e195c25748338f661eea3bcc5110ef11ee63dc88328f071e3c3c154258af60dfa3bcc33f0ef14dce17c9372a847051c25c4a9d8a022a72a10c20502b5507e32b867ca6e704b49b9541d831206fa084cf93105e47c42109234820b042408281f49657142c28684ff16554dce390820526e52fde10183430e3a0bec1b24bcf86ba06340fa4a6d831a0cba22dca6d08b62fac22f8bce88b7116c2388bf694db2a1c536845914c94e9e03e93a6a7b304dc9ec541b88e62f9aa0cc5c7049d505e9f39262a7470d349d1532d84164cb2a0ac6a52691504e229846908c2296aa07d40f1506119c5435411831a0cb2a07c46908d63032a06c2ef1481502e0b8816f049d502610792e2a80f081c96a872725721f141b450598a2217ac38c81ff08ce4e1c82c9344a80b07ec38c80bf275d4abe0fd875f0eee4abaa01c0bf03f611a49c39401a50203a29ffc11d024a00b23bfc77f01d14ff60fd811700fa4e940ae53f1a7e2064c14953fb8b06194a9fcc05704614fde03e815aa7e307249f88294a7eb015c94553f3822e07e40d54b2f8a16144459753f18c6a13e29f7c7050fbe0b9a9f6c04701294fae0c4811f03814fa613f928ea7cb04dc9f253e781fe0a4a9f2c51b06ae197c13f93e385ae1ed437d53e1892612a29d8c20127614d1638d9344a7bf122c38284f8a7bb0dec1bc84f6a7b706340e153d98cbe0b5a9e5c46f27954f5e00e8128a7ab1dec3fb53d380e603aa9e8c1e908911dd6075877503551de60bf86a30ef206b29e7c7690edd416641186f320b11dc62878770a79b20e4415535d82264d729e5c2f126e94f2638486e4a78f1ad412e832ea78b011c94d802ca7871da49e0c7c906d14efe25386e6a77b063c0e253bb8e5a14d29d5c25b27554ee64038820a5bb4b7421753b7901e207a9dac367035a4ece3bb87cca6db4db41bf53b18bea034493d53af8bd64e2a9d6c72d267d4eae145802ca75306240c5802ca74f04b40ad477f828a1dfa9d2c75b01d54e8e0c692e4a743062408f81c2a73f14bc986815ca73b1bfc38286e4a737097c13953998e3a0ce49a8539787d61fcc21746678cce1c4a9cac3eb272717ec21753918c621c4a9c7c8390f114e363e688250a5d4e2e06785f724f54d061a29340a5bb4b740745389819e03a29c3c50f0e3614b29c2c6ad27071cb43725361868a4d829c0c25125a94dfe383832ea6fb20fc3e3537b8d564cf29bcc121023600b29bbc07d01d54c9e1059326a62f4c5c3085375841201f49b9c52f261a056a960c72525824b429b8c1e90e791d6e3b4875aa6df07549a8536d8f1e) (ReplayFast.packedGroup 6 0x3a0c10b8579013a1e8c2a985c906e61fe43c28733090e12ac1c694aa9d23003c18f804905863a7473bc40d1d410c7e0088015005e013c0248383063e200640082ad055e39ca400ce7905863a4a18fc5dd0baa156c2a9861b06e60a6414b830d063e39cc7528e9101e60aec10d809b19be3a543d082d910021d0c747848700ba12ac1d48e9a863f17742ea82c30af23a2c9678e76801f01240178ea7001e3c242ba831f0f471e1c934431f8092013c74680f31d4e003c78482bd1dae52c4779801500261e6c3fc82ab1d721e8c1fc84df0912185c18f47a38ab6177414c8eab061a337a007c04929623bcc753804f1d1a03cc00a80130baa0fe426f800f0f361fe424494750a8a185c75c82bd1dae099c75592db061a0a62007c013009252c477985d507f2137c7538217009e3a340798383070a00bc00a83730f0e0aac15e82b71d723b5c7648267294e49a47558f070a7214ec04d848910061e8c00792db1d520c3414983050b8d52c6024840d1e0552b62ba92689d5316742cd8ea900ba3bb218fc299061a0c7ca5654af8b360e9aa56ccdf1d5521462bc85c70ce6191c6ef8850a9570ea474054a98d5613d2a53c56f24d152962ea83f6a94717741fc54a18ad236ac9c7926881330dcc07b80990e65059e0ba816703e9527e14c830d063e337c73b549d8b1e0ee402c83929bc712246f18826a93716449fc54998b1e0ee42db5497878218242da549585560af475c8ed705320c3418f8eab259f173493492cf25b5524e3379422a923152c2a48433074e523e00d83f6a91b00ec01a8e64996315ec021926899574a443c44c699b8630846348cab054a0aac6584cab99560af46b14c699b8630841358c690556316aa44d46f0cf9521e2038c92a90b07f49da547581f21894244546f8f9e217aa2fc7230cfa217c3e78368a8b71c8c1b45399840e4e623a4c7490fb530866108dc399de31841378dc2a8af10cc23c4d75a50608ba610c27d184215ec2bc948898433084664945b28ae35d464c54579992515aa2dd45b28be0b0c6ba8e50a8bf0924161945ea8db15542a685c6a8cf0114a33545f86ba0d7c15b82950c5a3692a2dccd328b60924657545b84d60ac465854578c76517c2544dd18a36121a6e3c57d0b8d35d61ae835f1a4533261ae835f27cd2a7e17b8301153d329e2f5927a98430d741af93e71b8e374462d804306da08742c8835f194e308402b83bf10a61f4c3ed87d525061d4c41c823101064b7c17981490ce60c2c6574ca786ba0d7c6538d2319b9329ea2f8cc900860db410e859104320d741af861b1aea0a4c14a8023003a156c12f8ca728ae21cc3c285cd04de335aa2bc045075a05dc04a52c3802a007404a4df187c611fa6edc0150046031a6e8cdc7008608742c8945f06ba0d7c1618293052a03bc01186170ab618b412f8c991ab638dc934836d043a08643c387f90f0a12242e685cf09be3954a358e149b8f09f41ae835f196b4f9ca4482c3196936e61e0858f00b216d4040845f072536ae2c78609076a16d26c8c58f0b69361e0318c349b0300fc6c88c209aeb0ae41618cae99430c3c6a5421d994208fc10e4d698d1e171a68ec03706fe4b0c040442d8e6a0a6e3e9837e843b0a6c10e842d0ade15b4677442d9ba215ec688421d85363284216821c99eb154c2f84ce3877e4b7a61ac04702de0f8c04a4c2d825e507c41ac79102ad1e96a2687a5109d20c62ea92b08faf016404147818ab6194a216d47506ba52342168db919de359c3c0836f042e0a94155829f1bb6369c65a8d870dba09041a88c35093e06f4133803500b2371c638946d1a9510b6a46947506be10b46888cf519ca0ec46168ce70482309401b805919c6347430e82af0552327467588310d760dfc3ed87d70ea620d404186471a930524a2b483186ba20c2671c42d291a33946168ce728b63274153826d19d530b61ae82a305420a7468e8c9d19d61b74418c351037a342c20f8c60885b20c421682a5053e09b402194751b6636ac6c083b106fe37c41208c30885b5234a3a8d691aea010ca43421d885a52343c0821d290a344210ed48d28ea20c467a8d1719ca187410e4831a91a0ab415c823b1ac11e0667782ad1acd087611e8c250b1e08741b6840719f620c467185cd1a921e02216c42d185a51ba6bbc05902a2020a616d4751ad25224a468ce51aee010c9348c19047a30b2a46c35d06be0a5414985552917007411c548986ba0d7c6ed8d231acd35a61ae835f1ad2348c6fb546f86ba0d7c7288d231ae910b62168dd11c96107471d442d885a51bca44823d186952260219475047a30e4a43c3b11bd151be216823d184910b6a3a842d1b7233d41df936d808637a69b69268885b10b46778dc39a2e10746854d49806e0ee43ec837e983300dc2098421080e3522216c58f077201641b794750e2207cc1a980351bd230646ea9269085a1e1c3c687891a961cd43a888391062209c04085b5089a117c6e1847b25bb132c23c4df1806a1d126f4c03506de1d144294ddf8f1e49a26a4c58f077201643c3878d0f121cd43a88839104e020c04085b50402034430192dc90630d7430fc5dd016a097a216c58f00b208742e692690f0e1e343c487350f0a1d4441c8827072a1894311861f010616d42db85f5284e1c7c404883085373284a3a842d0ace16042c3858506be))) (q (q (ReplayFast.packedGroup 6 0x27c61580350ade085c029837309d2351c30d85431aa617246bc80851bc1150e02a85ab053631dc2918525075609bc2748d470c360dcc2d58055053631dc04f8c2b006a15bc10b80531a82354c2e485cb1af234c2274c37300aa16ac62f8543094e13a22a1c09f185600d43a2885289d3148c29284e880ab027c61582c3056e0aac6a38d2900aa52d469b83730476150c3c687d910a612846964543813e30ac2a0c035294d139601a84879bbe20f2134c56f1bd1027e6fd8c3c810b173c2e58d5104d237d2029c5ab0b1616442c78053185638340428c5f013e34a4a6584a51a8d027e7068d6a810b16442c78053185634bc67c82b7048234a2029c58f0b2216ac60d8dbd00a60a6c54e8c771b1e52ca029c58f0b22014c6f38d4680ab148c2928d2480a7163c2c88c1b1b7a0efc01b8c170b1a14dc29f85410a86148c28a8525094a329424b837f299e34dc3e980f30ff2121c24484e109ca53442ee8055029e052c258880b0ef6014c399809f1a4101562c8858f092e34dca67853f094a32940798c1b1b7a0efc01b853706fe1f4c3fc848909ca121c3ed87530ec6305c2c685150232021404181fb00aa014c3b784b0a9970ae467c4c1b8b56306c2c785911bce12846a34de7858633e260dc4a318bd305e291852518360eac60b4d6b848234ba692cd6b0756349269bc5230a4a34dc1d58de6987b08f46974c2b8a46149461e83ab1855363e2908525080e4afca684d298a4614946c783ab1a5131de291852518ed396601a805728f12a761378c5f05362a742518c7499f3148c2928cf89c6b129462f4dfd8ea61f9a66dc2d90529330e2c287dc98bf0a6c62f8cc304de336a6bcc5210a4a02ac1fd4cc38536317c66894c10816330a6afc5cb0f09356610d85691bf9355617d8d4f82ae32f63b58364995313fc605429b997a3a4414d8ca90846343a690cd5107563482323c6bf0c8d0a6e5738cdb053615b42b58d4f1bb10a6e5738cbd19b652ec71a85dd1ab2357ca5985210a4a0fcc2e484a31bb200f414d821b1af1353e2538e58995332f457394d71952353c66d94b31aaa52ec71a54b38a4614942c8858f299535562908525042e15bc6aa8d790b920fca965c023025135e61b9879b0f0a4b6c312861b061a35e4a638e589abf0eb4a598df50762128c6ec4d55807615bc3d14d4fa956353a6a9c783294d353e211841b1c4132a665e85dd19521774573856f042e14842928d5529760fd41f98d53003617242a98373259635442c794c90f0e1e1430d841f1abe129c6a754d79d2232f26efc56f1bbd386670c9268a9ab03fc09454d3885652fa3bac1fb0ee9532e6fa83ab1a81532601d94a699f316442c78ce199c20eac67c4dc184161ca41b49299260532f66e094ca994b148c29285910b1e32941d58cbc9b83128c6e094c8a9a3148c29285910b1e34c41d58de0a7ab4f542174e758fea10ba6fdc5230a4a39d26dec5230a4a16442c784e99a5a0eac6de44e789d2139c9424d478a4614946a383ab1bf5532670384a32991533e29185250b22163ca66cd3b075637b2a65ccd1081a330aa64c4091b9d3706206841f1b81531e31694c581fe0a623a2c56f0e89530e0228094a983148429292bea97f01742ca8392a96f147c29283d508ed1cfe3a0873e9c9f0f9c26e4e3fa5ee1a023b7c8070edd383603292ca95cf2b9c7278e0d081638fa648c5230a4a52fa573cae7296e3242a5fc06507920e92573cae71c7d52f61ec944e95cf393c57354bb8a46148429283f507e6008c2ad84929c9f14842928e4f257e32422eec5210a4a02d42ee83faa97318b414c4e4fa9723a4472754b9884638fa570c4ff15c152de1378e4ea96b148c2908eaaa967148c290852507460e942a9801b07f52b9e2068e0c870b0e145738adf0a1e2b82573c5030a122b9aa58c2e7157152ae28f852508f5527e75584a89ceb0f4c73a479f8f3e0462a3ac34f0dc94ed698f8368a7634ba430947b98d4a1ee49f4536f8e4e0d8a98fd31f0f954cee9be86caa58b35c40424ed7874a0e8c0088549070d3aa63ed87531d521f5a755c37b25893aa63ea88390fb61d4c3e987350b1e36e4a4e80590b6a4ec40404c7798ee0eac6334a9d9d222a746454e918a42149473bc5d507e539d603283a4953b101420f8c7a952b144423580bf03f61c641a2936f2769214632b812f0e460c041b487c90ed2201c42b815b09620ee434044ab8d6e0664197448180de4cea1c6d2f70cf90e1654a8a9d152d0c7e18182e8801f0124027802f002a004c2408383001e186c18f83851ce6309c61280f310020aec74a8ea1034212ac1498299071a3a741fb83f909be12244018763023205244288433086a524c9c886950a621372428c4191d3d12ae7508481286e0fe42068e9c871b012473b4385801e0b0c009804f00920c7c1c2800f0af2186c01792690f0e1fe424484df07f23a0c2708e86870b003c2bc802f0f46004c0278049063e03cc07c8e790016003c00a879b25061fe415f82b91cfa39ec1c68e8b293e15541c283f91d210e1630d8383070a0124027802f002a004424084df090612ac1d48e811d0e50dc35f829310a20b3416c8e891cea163c118438d81e6013c024800f057e09b473e431f801e0124027831f071a03cc748ce83081a3a1a1c6c00f063e186c1c18049009e00bc0088e911ce6) (ReplayFast.packedGroup 6 0xee40e647b986b21ee26fed2fd0a59309e61390bd29f2436a619cc33219e3eec157907c950337f404041cd839a2a02a7dc6c90de219f2734ce691f320efc7bd460b8c1637a434154f9855e0b0c84054f7875e42baa7acea3055a3ad2a79c30105ea2e1a865cc3d219553c628783451dd153be1f193ac9beb1c7c6fa4c3d987a42aaa76c1e705d553ae0968cfe8e6f1d3439b54e78a1a539aa74c72929cf4c943e854e58cae12c2a71c7250a5d42f66138fc0985730ac85e54e187560f9aa6fc3bf0772429aa6ece9f21560efc86547f180b21fc46c854d1a9a23be2962c03525894f3e9e78156997b080c08b8341197a0562367c6cf0f8d1af635e882ca9b716541cb54d9806a15041dc805910c5535e0ad87910cf9489e0a382e89aeb35d43c34f059e0a48241d99226a9a347f41d9921a81cb4a0407253a7a2fa3b041d99186a56f041c9d3480f901e1f1a400ce8b05563ada0e6c8011d1a0aac75c415d807e49a20acc15d039a05627a9c1d3035534861568f52835f143c69092b7035d1dc638d8770a99f0bcc51e54cb958a0bfc5e054b3a1b23a941df90b0a17b42f47db82af20f1525e0248094a91b42c479b8409218951fe3908e3ea86706641984e359c6a4314858840521a9508e20e8f2a800f001c2da4a8190023a9a229ca6b08a62a02a02c20327960d9297bce9f25ee42aa9e5d46f0d010e36320838d0a5d1cee7768f0707623b8a0c3c1870e754ef603684b707514e9e1908298a70f08149c35395825a4f2a9c3c659025a1c8429788210ed21ecc42b8cff02ae0abc33e53758e2e190433e53678cb204b494253598e424d56102852ea683433c151907ca54f42249538e94a5131a84416422fa50e08ba3f2c7970fca4a22773c20b1dcd36ae0098daaa61f3a9c1d990bca5ef0ecc85a52a78766422a93ec495292548360198e98a3d7080c77351e9841638fa8f2c1171fd74c3c2974f6b80f204a277bc3b9077e47aa774d30325321f42773c729271a1f423f8c7f101013b7e26684d108f9041608284929c7f38fc2974ea98cb21a0271ad2a7080e10748604e0d81e61cca6fdd2f70a5d37d630586811bd3215c4224de78c820bf48bb4de19ed6101c7b44ddf9bbe42a42078f2a9bbf10842038f2e9b7b10247b94d8f8f62363a6d5c01b0129368e906923d08123ea26ccc4352561363e42a867c98cb0624086406b843e01aa439c36d10e501fe01a807e90e315844384c1b840e319260bcc1b182d191e2b886469b1715a4a4b4c198ae630623d2c5f70f4935e610093a69aef11aca024d71840e4d526b5c46f26e91dc619e8770994b165c6524c159836305254ec1071539150e1048542835b140c0d64d53807649a20a5c56d029535462b48daa9a8f0d6ca3f4d4181a64e5269bc18526cd34d610393889a6308249ac4c678286319a432c66f10c90c7e09e831e9a5f010ca464d2d867e50ca694c1fd2681349610793bc9a4307fc9c3485386da214a3e8c7290fa13476290927c9a370ed41dd90a69a13165c2cc871287bf16041ef4d058b021f7267fc65905ad33e60c784f899e70adc15d8ea699d3155c2a785c699c3079c0f081c0994b17442be8564990b01a40fa4c7788c211942318a8098cf08cc1744c6586c24aec4274c5f98be319460d83b9182d319662f8c151db60ed476f4c5f98ca306c62f8c1698cb305476c4c5f98360f048f24c55a1960edc85c4c17982e47ea60dc3bd183530f61d883bb216930ce61982ab05864572619d041055a3faa615cc2b055a0aac8174c2b9fce0b0c8ab4c27984e459c1618fee984f0ab4155904c98370efc1d99218982f0f041db91e8982b305477b83b11dcd30561dd83af1dd101fe6b8807e953b07b40f588d7a7220a6246ac20302ad219624b94229017235446b8564900b07f4103820314011dbe3b7841d080e471a3b7d1b5081646c23b1c27f05911d1681d90c90586490a2c5c5fd0ac9150e067847328024b42274c72910c912b638087070dbd122627f92d0835b06040d6427183fe06aa0d6c1ff035909a617b82f515c9053e390941e82970ec498441198c5a194a02ac5ab1c6a01542508cf309d20adc11d8d8a80ab16ac71a814b0a8609c402a83b10ada014c02080f306fe1f6c3ea876310720adc2db814f05fe04620a7cc650342343a0a5c14b008601541d88268829709c46328ce900aa0ec4029856d0b560a6c01c837f0faa20e42db85b50e3e1f6c3a987d30ff21cd42a180f30c7613a428a8c150482309c02c949d0fae0e5468e85f50296053c256941f01a2215442f877b105a13ac31084888a8709c424b84e9190a162c2a145dda83e163640288548b1716ac14d82b71a11150e11d8d9884e316ac71a8543008201541d8856d06fe1f5441c80b909d2014c29085b70b6a1c7c2c6946b04e2162c15b82bd1d5236141208c328b1b01541d880530ada01041bf87d5107216dc2da871f09d2346c15b8ea91b46090462a458b99fe101468745438a8608ec274454380aa0ec42b6851f0a4a16ac2528c5f00820dfc3ed87d50ea61e3c41c8dab24d233a4682847d07c635dc61344e99a7613a469685210a4a10146988e91257e35042118c6689d352dc69d8d3507fe34c4a608c671d22106c6a0409fa93a02163f2878c80ab0154291852519c101562d5805518be021424c8d36810b16ac02a829b18ee)) (q (ReplayFast.packedGroup 6 0x2f7c2818b1eabd357a4af5841308363d62af5cf5f084245f2af4d19f230610547b25213840a484aaf3c41f08223d7aaf2c3af07764702af1c15b2bc31dac1b055db8e0e1c2c25c81e709f13e362028f8c964b2c94aed55dfaba63ca2aeec71f1859576e58b8455163d2e0e096812f17054c4e39293130c215756aea9560abb3167c21c86009cdb57549994e679cce0ec473655d7877e0ecc914485184062142aead3192b5d574e84b84092135574698294a4ab9f017494555cd8aee436aae5c56f24a915ce2b9856d21b157262b785750af6482285fd0cd080e42faae3c05700fd56de19b95b688c3118423189e4ab8b45f476083bf2339570e81183bd1d115706ae08ed31d960eec76755c1ab820f041df91b2ab8346dc1de91d0ab7f016402b9106ab7b3cac1d98f2cab7700fc73f55a18ae64b22a9ed5a12a7956aead5846708c62e8298fc727263e4cd2592c46308a22c92adcc3e1049d56de0bf9484a9ff53fc26e55b5aa020eec1da917895fb0be441a4a8f951e2bf2ad9c20306025582a9ed5492a795666391959906d12a3e1808a8eab63538c2d993b0ab3716cc309551f8416080c46e426984d2566c1808ab492b7547c4ad42718302140c13855618e4e0da2a8fd5610602547aad7c7270c214ba6974860ea71b4e3494b4f8b87663e2aad6c725262d56ae5d18461177556a610595a78e5214bc94c932c8c1b1c9c30655a5a6324ccaad1c5b30c19471e8e3841107fe46c28e3d1c707fa46d2ad0d549040607f454b559f86920cba57ecafd05ea2a6aacec7ef103d2e6e19a8b9aab3709a45c2495b92b6239a367c3430d9e5462a44c583023146462049190a63b5224a8c51f5869e4ab21c6c721071937ee285852c8e1f1c846fd814e8bb31c4438785d904be32a405681f48f6b0d5c32c82f304fe1bec3da87c11f2733fc69bc1d3063520be104931c82133e4c084882f0846107c8fa480f901e34da73ace750f994c7605f850d26391b3e28886ceab3351bc33f5597a8de4dd2acac3eb1f19564e1a38a58ab233e6ca49558f80ba08c2ac6c07d02b151062f59440962b0cec19e8b14ab170d0c19e8b8eaabf1c8caaf4bf588ae2fd2ac4c6410e2e081c17e944b2b0f51bca0f5585857a4102ac1c20303f22872ac0c5d10be12c362808b0caaff2d5c19e8b3eaafb3fd489782ab210d55ee105852eaaf317bc2b246c7907e1b1aabbc46714a9539e39494e681cb0394296557585fe2afaab9cec9076646126afcd5f0f0d536ea6d8a5705fe2822a6dc2fb05fa285a97bd2f7057247fc90e83b31df5533e1778b3ca81b5034a678a56a81b0bf4a06406980d212e2a3dc05d29b52906520947b06020be451e4a4194ae285c17a8a40aae30824ab851e98e4647a2ab8c72108de38faab7c343068228a2ab6c1df0a6955ae391871f14a93aa63928ea8aad317ac5ab5567802e00940635565873a01c2a32c01128c9558e19e8b00951f2a4417b8a8eaac3547c17b88c2aabf1c5c5df54ad807652b24adc99505ea256aaaec3b11fed556e19d8b8eaab30cec5c45161a08a434c1559160a8eb1c1c3809474aaaf096c05b554585ce09041754ca981625512597cca9165d5556096895498231c8c1b24b2f965e3042654cb2f1951554e8ae82a5219d450684e9141055a4752305c5b30e3e182aaa8d28329354d162f59344a1073f0c1579082971b18b414b4b05960a2e3419d8b10aa9f1c843918bbaaa9b0ab47f854f3956e0bdc5624d27a9e6349aa02c7232809552e5d18beb06022b42aa4c20b03fe0814548550b8a36542aaa3c347178955162ec825e983330642a05543803e006c008823324fe01c2aa0ca91068e2b22a9fcb150a062ee25c0c12f025a2e02438cc6710e1497692e899505fe2332583c33506820d0c583553d958607e45874d4f825e353aa9dc129095154e6391872717d554de2be930c9bcf0d0c6f3553586820d0c59b4b0586820cd4582553386820d0c57c553186820d0c59a55298e221c1c38787012a513bfe2d98eff24420ecc901552f814e02940fa552d820e0c84149406980d20e9aa95c27f27b154a62d082389cdf39bc32954338442088c4c3943312c1549ea838940aa4b04ac17555239bd219faa90c8090f99547e46682f912855476a3787d0aa37007c1d3551983fa0d041b255178aaa156c3004f53822e0d040fc83650f921f343b487771ea520d60968659106954560d581a7083210349c955138ca6498aa88c12d1a9d543e38d81170a1e14aaa86c30117ee1904a4455038e2e540aa85c6572891540e0ff9502aa13012c0945507843e088c1725503868e540a295c1f90a56208440f8769256a3d4e7a98156aa07143c32095030a554c362cb85c690c700d443185408b1717fc2c544ed89da10ba909d30d02a936f68e58dbd2371479617d8d4e891f123c67c47918f2223526a7c2031a9d3aa6096820505e24792375c5b30dd5353e08b83411a9d1bae17b8ea88d0742e41d990ae8cff1a0c375867e9dcb3b9490983bf23c554160ff8a1ca9cf082c1a094e6aa07208440f8857107e19f437892e0a9f7215c41f94faa3d70c048f554fb8c8253eaa80d19d230e0ec48be54ff892a12e2992c7290406142c9928bf6906b20d433e47b98a321ee20d7c117035d53f6390852ea9f3008c00e80d8a5fb051c17541af868e06ba85ecc271856) (q (ReplayFast.packedGroup 6 0x29f66008a7d001e4b1cb148c8f097a1f72b14c00f1802106471e4c01ac52300420884170832597c6a19648acbf31cc2518c5d2cbb0b0c6314c01ac523004b2bc4a32cb930066e68413082a595c7214a7d8a2e146cb30965f0a2e146cb30800f09a6134456e8c010a36145c53e8bacacc729c42358bfe94fb1bdc0e886ef14f9598600786f703a21bbc28d84cb2cc22e7426684cf17b229f456556618a36118c2328a7294fb0c0453e565f97aa11945385645a61a171c2cd844aac831c2c21f84b8ac770ef4627446188c22692007d63b001e4b1cb2083c5082e106c3ee8c88ac83003c2099640ac77003c20996412c76003c1da84171bd5355e70885cf1aad003e007963b2c8959662ea8564ac774b1cb1496592c76013cb2ecccf2cb70b0c686563b870e0f1424a8deb2c7638bab2cd629258e59641c383c509461254b2d963f0ff64a7c1c78cbb058633dab2dcccb0586341ab2cc04f009a58a4b2c841918b95966161841918c55916b2296590822390ab2cc4150822595e1378c88acab09bc63156538d56593e39686e2ac8b375c1378c73083237322e7c51d0a32028c2e783ecac770e3c3f187412c7d307e02380652c75003e1dd83b5258e0eb41e0800f1b7630dc60f9628988b362415b8cf0983f33c4b228065075a0b0cb1d8cb6801f0e1c3ee944f183e003c62252c7ac524b1c2c296532c9d311624a8c44aca7594c20b82c30946333ab29c4171a19594602680c6ac9f346425182c319b1593615f8da8ac97011cb1d5639882e375a963d2c71b9a105c6eb84192c7159261378dd6ac7309bc63952c7ac5258e42088d0d0ace010c9638e2f09320b0c6674873871e1cd443956478a32146c28b8bd309962fe26abc2631aad4b1e1bf92c72c7d58e61d696392c8e0ef41dd83af189e37bc032964902de05dc66a82bb1b395926a618415191d591eb1c83ad0a92374c1da83c11b7630dc032946309820254b22c0472c8732dc1618cf0ac4b0114b1256398afa58e46eb9641882e3732b1fc61b0a32146c241563d815600b2b1cc57d2c7158ee0b78094ac731044b1bc4131c850e3e28e851b071d58d61358db6ac674b1cb18c5190a3603cc242562f84de326a080c101005958b639a9454ac5701641c85629ac5658a464d562b8832391ab14c26f1c8e105c72b56278496394ab12c0ab018d588e1378e5684b31e6c050825903061ccab10c7e729c71e3c2a053b9a9c64ee4258561f8e4a14b2a74c20b29d1587630f8448a94702d4a51561b80de5872ac3d58705860ab47f254df9f3e3e241dc83b11cd6525c7be4683ac36537c341561d8b4e0e9ab0dcea31d320ec474d55879f6a0abc83b52d3a7220a526f1d047204a101481b46338c6618bc3894a478b0a0e1a313c6290c4e1c4a3b5c2070e46561c1b446218d5a0cc2302ca770672291a069c0d325a5138e394820b06d21f2442b86570d021f34412852f025e1dac2d983010cae1ca4105851706aa11743028dc106d21f243e28769100e20b446a94e5284e188427180f300b2378a3b5c3010ed54e36acd86f50d01198e393820b08da4e32330c6630cc21592933c4710e4e20449339438ac330da40ec87c90ed24fdab0bd3c302ad55e62f69578ac2b17d422f8610a663081c99856138cae1a02183c307268d4cc699880eaa8431f2494b476ba8421dac94b54e5825e53929fbc20127ed58463b59560ac1b1c94b0646798e3e11ccb0688211046215c42386792c1f1bd4309560d841211cc297560b86024a5ab04cf0b055e3c92b03c02507f158162d18712abfb34242e35447a88e57f2ab9d573231d580e1038e6caa4716cca91959aac0317dcacd55ff840e0d9aafecba7066a2e5aacdc71f2b3557c699880e8ab6304f40bc551babe240f2a88c24b049205e2a0cc21f0ab21544a0c53cb8b661a029abc5592a3537a609181c29a6f117ca214a9d9bd2184a53ed3cb06d129ee2ed83f2947f1f243e287b30f6e34dc16b41478d56051c52847b58c9e1b9a326c71f08da56c20a3c6ab028e288c1a7864d14fa29ec39386ad14921a9c38386fd0d361c1419a82fd06c61f149ab80c501861ed454e94c50386083c1068a791422119c8f547b5946629ec2fb83572a2228fc13f8d650f6954465198a7b0bee22a4455951124fe57ea9abc6ab14f61c9c3268a7d05fa1ab4524833506c61f243d787c5028e288c1a78a330bee0d5c353869b0e0a1b9c93b81c70c76043ca628763147e57eca8841478d56193453e8a7b0e4e1ab4524869b0e0a0cdc99a817f0f8a1edc18d827d05fa09fc51f93571422353c53781471a2a57ee11d82eaa6af0c0c9ab55f9817209caa88cd831a2a20b432b8a6e8c9b1aac53d8727115222ac37e87052bf2544417686990c9a4acc17782fb147e284411a831eabf317042de92b2aa231aac37e87050c9e1a643738309060a0d3c5088a3f2a22288aafbc7232beb082c9c6405580aa2b9a9a6c727269a0d8aaf9c5971ad157c680e83b1205157be392871b178556d65878bbf0a122ecaad0cc05181e14245965501aa0256d48c083af231515ce2bd8572ab071784ad0555f8e42557aaa7c2012b0553ae38f954ea8230be4a7544318bf610c2247c6af091d489e33792269b33175c6cc434d869a5042a4ac03b2929139e28c84e6a7ab14749ea53af88d64ebaaf6cf631eb60ec47ac55eb97ca) (ReplayFast.packedGroup 6 0x34de2a685f0839f117c73641019a4e2ba2076c0470201039e07381cf01d91a0638f87c90f96215c423960f0d01343e38e81810a125212677c0d11a6d13be29693b709dd3346378831a996b0f2c226482f88d220ba650c7192881324623992e925a1118619e8460991f063c9568c8b84de0712638c5f70e4a583423993b098970564603c2032785301620c84171f012ff62ea83f897f746dc8d983b5235d2fe62de85c10ac92fce5f98f591ebe0ff47ae4bf397e645f4201917a97e710548c84bf1844209ca5e3c413032d2ea6ac391530556409a2b6c56d2b992e4e2af85510be12b9e2ae854f0be12b7e2a483a895b7154c2a585c68f231c8c09787912c2518769d481be8b9333bc30e85c9054a369a2e4c5c919de0984135826d1a9631c46ea8ad799be1e6c3c394ac8b93187467785c918e20a946d3826d1baa108c6e545c984c609ac2e4461d99de0d741af8cb51acd17266508da6853716442da419786fa218420a84111f4103c610182071425014e0298d0e813b086c04d873280ab0864ae74053832e2b9c2b78055013a0eb402994ab1c4218241378e44813b015404e8dcf2982381c28f85251986391420080f0832f02746e78055252a38840cb8e45298210047034197813a373c02a83db1985014e02a809d1b9e530470380530b6a20dc41e87350f1e49a42a08001189632446f68827085652dc710409d80aa147c292809d08f6388204ec5210a4a0ff495f8e0680ab065c6258c8b0a42149414d8dcf192237b402a8e071d223914a56878910720f7c1f98ae70a963544a5e8e2080ab0a6c6e780550af212847244055991602740cb8c4b0536373c01d821724d2172402a82c31c9117262518cd081e311f471040558f1a32446f6836f15ae03c43a1805d15b6015214dcc8b0812381c2108ade832f322c01d8b931c9215e430e829b1c0e49a43c687d90b92373c0cb837e8b9300ec9348787042e14842928e9107e652ec1fa8e450b92152c718801308360dcc1c38e210f0a0f5c0298ae695bf3a44722429b972639242bc8c8b013a0dc45d4803b042e147c292926908121e1c3c68dcf0e661d440788cd1053616045e380e115be38825e3c081075a4a325d4c5230a4a015c02c94cc9727322c5d48e0708122e4a5d4ce911c8a10845c9c4a11b9d2b7e1eb847c95b7091469d4197875a148c29283bf07662b9c0cb8dec95af129c66840f181e603c456b461d8c3a186c56bcd73296a38c253ac4672c3d293e38e82fd10921f24a7d87c68a7b1614a2e422f8a7a14e429b822f04ad14f693486290f0e14f43cd825690b715bc2a0938f293118a66ba926888c30bcc13f86590d46118442a937488c31ec43db8f92873f583494c956083a3063c10781c2801f11841cf800f0c761bdc28e81d103b61bbc28d84bb0996133c25084cd178e2fcc5d48ad70602535c03996392c0e065e2cd83a28327065c0c944618a36145c28e839f17e212f42304605808a58f228ad63b0d9113c6b188dc888c3145c63b844088872cb42388a24873f003c1cf84430e021bf422784a1092e1184b1b83ef0dae1de2221c515088613c425d84cf2cbd13c628b85190a2a110c28d8bf909822b7c1808bb28887146428d85170c0a2fe422186050a2a146428b8629176613c460246298a2a18a442d88470c0a1be428c86ef0a2e568c6024629801e18ec37b86ef0cf9181625d8bfa89e3003c31d86f703a21bbc30484f08a2b0e7c28a85190a36145c5fc872f17f9145625d839f001e146428b868d180d13f6365937d1821122e58e8117159d118622284fd08910e7e302839f0a32145c53c846108ca2f72230c4bd149d110e25e8bdc873f293c227839f0916323a1cfca4f0c0a11840f4844327be0e7a230c3ef149e18140078517089e592428a87070c52112c1cc846106f2003c2b296290b0e58da28ac44f149e14541cc844b0916576a28ac515001e293c56d844f2c920fbc1bc8b930aca161c53a4b93802e15441c38a7495b718ac27c81e703d659043134a75949e003c28a848b09f2079c0f596410c4e29d42c1963694eb293c227844b073259241f783790c0a145c2308564949f181428d85172cc51de62c185f089f71abc2b283ef09f5181625d844f0a6a0844007863b0dee14640e881db0dde146c3028a6f17562b6cb2384cd00fa293c5fe4605889e14d410881df0ef21812527c30129ad1816007863b0dee07440ed86ef0a36293c50784cb099a125c52e8a750e7a50dc180860528091de6227853503be083cb3080bf08ca003c0e886ef0a36128426584972c6e1cf4a1b85e117b61de45c956618a36288426584651631597e28c851b17560c0456d56598c5218ac67c563b90d61f3c1b35639877a0edc6dd5607ac7258ec6e944f186d251bc33d444194c211ac5f2439f83e607bc28a844f0e2613c41bb839f08820e6428b84612c0e1aba278c4b909e21112b1cc3bb078230dab1bd6392c6e3732a02d4d707825012b1cc4112c7159262ff839f089558a61bc85832cb1581e00785830b0e581c70883fd1bad581e20084131b7d064e0c9802c89fb07a422084fc97f7146c28c8bfb08d629baab6d6070ac94f4622284470e1607bc25c535f83d213f2963c9e508d622b2647c4f509ee1c1c9e84c0183324d7a53ec72d2ada4c6a357c6af0d661592007c00f180238f453e84111ba5))))) (q (q (q (ReplayFast.packedGroup 6 0x11bc45b48c78e36231a478c6f109fa130426784d30a521c6c40e8855106a26cc463d429116d228e4a385b312ad14a61ad89eb139a228c38b851b132a14a442a8835aa764dd2294c37906f620b4a2486a11acd13f6378835b0ac2153c2ae855724ba13f447394f50e2e4dd442a852911be12ec405851b129e20b4a2488c68a5353d49ba885d104a215438b835b06ee0de428b950311764f7446d86a10a0220b429485f30bf6113ca5a44fd804e23c492e85610a9e194c1a18bf70f921da427e8835121d23c62b0854f0ca653f2463c6a1118d1bc63788936906b4f744ea89e113d6140477446f1aa3a245c01344fd8686190438b837506f65434a7e82030de223c427e93dd0952043c2828834922f1c5c45f950d0cae196448b551d8982133caab8937004e190438b8343124e24c4a8e941eaaaf24dca9dc2fd004d53f6015837500320dec0cd953a93ab0dd41bd84a90976043c4ea94fb825e2352a7ac5610a9e15742ab837706f6195c32c880b2926230aa6bc2092541534631d84a891470ddc1bd86570cb2228aa66c8b7019e24da490c35b124113862b0854f0aba0dd42ab837706f6202c4ea88a713a2272403e85b309c23bfa772c37506ee0de47724995932a279a4dec0cf1261231e1bc837b118d25261bb837b1292524c4de494f8bee238a273c37706f604bc09684e6922f0ddc1bd89172926249a478c37706f6195c32c88f0906b0ddc1bd8c2d106a2724a49894e8d8f1b1c40f41cf8bea073aa5ac44511a552661a28d0ea803150c45353b386b624c26b3c9db180225b24ccc7270c2526562fb8930932310248e6498d868a4fcc9d98bf6931311ac6b34985817e150a4bec6a10e3a1b2a4a1c2fb004d24760f6871291ef199417248cd831a0ca244dc02100320252448c4cd0ca521662fb89368c1755ec01345958b2a563a273c95f29262762215c50f0a022242013c42b0c162634013899100420dd41bb84cf099a132ca61899519d23bfc4be442b88562664305898d29522624013891d132217dc44d80cf06b600841bc84cd0996133c25d899519d225f446694c3130a250c38f85b300fa080409784e71ddd182e21589992952262401380b91322247444d84ff0a85009e305842b133250044c6872d11360ddc1bc94cd017e09b447b81c7004e49bc2268707094a1b8a305d49928022634a6685e108562664a548989123a26442fb889b00420064235850704da23dc26784cd0996083c0e381c5119a025492e899519d225f442c807d0c1616cca7a5499a80226344c8889b00420dd400c83771f123df4013846b1f2e11d44be83b31cd6133c04a540191365004104891d132217dca6685e12b59260610480e8885752d44c0842b131a534447b8501293152d6215898d1136500623989909dfb02e4074498193021784215898d0e362474a6680b91dfa226a4c0c98113213bf60678209280214b24c0c42b131a534447b93dd131214044c04ae78bee4c4a4c0c91d0bee226c1048473262510ae35d842b13222b9c2f594cd0172113ca6888f727ba2624282891d06f248d41f5898108ea264444d897d0e3238c4a5a8efc8857534447b93dd1312141410786bb06ee0de429a870113222b9c22285eb24462604920842b246953464c8891d1aee226aa66c37506f204226d3cda71ae901562e58054a4330514411852c8efb04b41ac877d27e5231e46d8c01118d22ae1bb837b025a04bc451c9532926273222cc8b3113e16cc451845900420dd400c837708fa486462f838b012a1304453489191224f7445554c1a98227ac39289f2a9831c7c39089e6a977101c91549038e3e507a478c8f12926240aa5bd0d720fe0a8c84754a986f20deca54494386ee0dec32c86571286524c4c254b586ea0ddc91183b32409009e265802694fb10149204027913626044c8845f0042153c1ba855700320ddc23c897d004e266457385eb29a2486c8fe80950762136c2e39244804f226c013801906f24eb453e88f7018e262405f9594a9334f744c44efd90961d7c07344e189c23bf2a48c1e703c2070aa46c10f2c2d4f760c793dca90b480c76e83b923cd5106a5c8f9b020e1cf2a02c4670bd64c4a9efc20d179d377e6ef948ca797468486782b123a94f0e8599185056e409a9dbd01521460b0c8f053b1a7620afc6ba53b1a7623f141548faea7630a9c1609084a71f10cca52538b88de4db617e8ee6a66b12cc25452fd8b4619bca3152e9832a555a8e3c1ff0a0637f2707c4210812383a5d4d587175117462e885d30e2546462bd936ca29f471c8a4d1cf2366107c7b65081a10242c41fe90c4a103104c20090a88f03152c3c04ab7956e0bc48404573ab9215cc8588569215d42061778ac497230d1c5c84ab7956e0bec5be4fa190720a6a7c9cfc1054e42027c0c62b2c5139260ff85030a59391610494fc9c6311aca264e218cde4bf25d4cba9216534562d3823b1a2a08e26e7c4211b9e108c8a74e078866586a6f6c0af086e0fd26e7cdcf0846128c7f64d6da92210cc1c38011002635b41d34dd587ae11fa6e7c4a1084641fc16191649b9710a4a4e4da7855a0afc1618fe29aeb35d415582bd229135d680b82a51fe50c1e33283069ae7195c9e54d6783f602fc9c54d51866e4cd26a5d5911a292bfe5838b1515fd34ee2be85f08ccf09fc89745238a46199a653c719194d) (ReplayFast.packedGroup 6 0x1c9c9da402b88d611545064027804e3b2c1dc91b6804f0ecc1d88ed28043080cb0888d480330dec015802706ee0064238802109b62232010c37b08da211200cc737004e0dd444383ad0056008400c84d501290dde013873710160dec01584cd06ee211623888ae86ef05241d6802100320dda405c149004e0eb439b837b00420064236837786ea02544434375908a00ac1ba837700e6317c34b880b076645f2013c37b108a00ac26684d1134e227c104839f004d1cde01584cd005622cc39b84d511be22ac4d3844f108a22bc4de807d04024e949fb48b3889e22dc013469f877245e21bdc8c3117e0dec4228957116635e43b488210d3e279ca1580269187009c45f802b11c622cc26d89e708de22da45fc737135d22ee7b183b11eb5221e422802b06ea0ddc62f86971d7a221c75f48b7908a229e39495f4901721141ba837722f20ef48c3437b9016238c1bb837b292627440978027040600ac4228021003222cc4538073012a056c26b87692842279a453c80b11c60ddc1bd949313a204bc013884500560dd434f89e70e5235ac4d785c507ce113cafa48a39d7e0ec4762489b87660efc8c54887875e3b02422c02b09aa21141d68021003202544a188e3108a221c2d5888d08e2226a443c84506ea0ddc4438c5e9137250c45f88e3004e2114015837506ee22349338887182e1a3c97b4887805613344228859875a11fa422c9430e6e2344405c4d5005516c62fb85b08ecb1c1c371473789a200aa34fc4cd005516c6113827a8ac31994174455d8d3e1a74415454f8cb20bdc33e44eda4ea3d82273c7050dc513869018f7f081a47ca215cda325e647dc2078f828717080457e43798ede472c8dc840523b10dae39b808281d7080cab0402b804e00ac07589eb116e24dc1b5960d13e50dae01588b701d627ac1c583790666221c1b5875d13e503ae215838b06f21ab4015833301d6239c45b82010e5a132c37289b30bc211944f9925d10b257521c5c02b01d6239c45b8201126e0e2c4f584cb13e626cc999847100fa1f343af8810871700ac45b838b08e627ca1c5c0eb24ba3b9a1bcc02b066a25ca138c11704e103ae013802b116e133c4f584d31366245c394957b1046211c0a2820b13e633a442c95af0c26533407580e9081e01cc1dc8ee480570de42698379098213841c5802b133e16c4013845985fa57da1bcc37706f6139ca4984e1071610aca5483790a9e33a42ae93d10e42145c010837500320ddc04a94130ac2116462f881d041223444d789a31242251c4cd87f3025a19642fa80d10e8e13b4416455d8aba009a375c1ef089915869ac8e4511191576227854f06ee0dec273949309c20e2c4ad837706f6524c39083752af6208442b855d0c7612a408785611186238c37588d08ac3082c1bb837b29261c847f5812b025a12e4451865523d1157633e867f0cb2228a2abc2051fd5153e25e84e789c20e2c015842b0ac2153c2ae83750aae0ddc40589d109ce13743b283e70b56249c63888a68ecb52a44e4844f26b2208c42389d10e421d942f089271c62229a3b2c4ff13a20dd41bc81090172500449344e789c2139c1f184dc89cf01cc01589d109c20e2c2ae85570a9e15844058205085652a44e4837706f2119c9ac937310460514a168949088e4c5445344e18aba155c01584cf0a9e158425d880b0996267c4e885b3113610ac26784cb0976267c67494a906f2229c270807d1ddd0e2e015842b139a130446f837706f6524c4a982f9025a52a44ed88af04020e2c3b28d79097a269a1c5c8af137a14649d987b10e8e0e2c67f818504fa0d344b6402b8056133c273884509a6269a422c02b099e139c4f394c1115e16cc4989439108a215ca9d8d7289cf00ac27383ad099e0dd41bb8ce908fe317c0bb953b2a01139e21584e72952268c27f802705fa3702273c4d300550e2e48493b3115e06044de87468057139c01588df085652a446d84ff11c6119c1c5477184de1bc625281c68717009c92e84e8805700ac273865708564eb4265844f11a20e2c2f088e30b6649746fa85f7117d182e1a784fd84de071a1c5c34f0996234410794a911b60dd41bb837928ea1b9c25281c303d21134469838b07d6478c908841d242900ae273802b06ea00641bd8129117612a431d865724ba009c391931c835311a441780bf056606a2273c12f05fe195c01387230406139c9e082ff0ed2215c0ab82c10cf9139e101872305fe0dd41bd83651aaa1f24087885729a219f2215c42b13fe13f447582ff09ce15842a7865306ea0dec01387230406523425445299f5a3f4c1568fde89fb10ac4ff802705fa1c8c26089d90cae0dd41bb84cf09a627bc4dd820b09fa3b9cabd870f1c7e0d0441082c10552244c3d993d90246257c181955d1ff113f623689f688571bc427e84c1099e134c294842b0c1626cc48b877113c21404013834325d9182e26984c10cae267c2d8860b10521f3c013883586860bf43e845b188de229a215c6f109fa130426784d30a5216c441a885d104a182c215960d08de26ba215c42b2606009a305c71b0c1516c637884fd0982133c26985291366245c4638823108e051444388f10e36145c1b588b7299a08242d889f28ee30de41bd8c0127ba25cc3b8890e8b634ae41ad85f725aa50e4a26882d289203a466f85cd0b6216bc34e929c922f)) (q (ReplayFast.packedGroup 6 0xca4931871d03560d6c10f82ef0cce44bc87791192afa09dc169849f105a1a6c35084f912d1246e48a81ab06b6088c10f8221132e27d445c89d711da033c103851b11ee257417781372ac21f243e687b303ba54ac0bd832912e924661118919068635946c1829f19d9246628b822313da1ccc931491783560d6c111821f04420bbc89790ef22320b4413a81dc922b12fc47649138f8a4ae43e6835b019e081c427890f85aa07722f2c71d2bfe34a4447448992ba12242f288ee891323bc49f84890e6e2532484c719035602e49d748918636224418e48f18356088c10a821f044209fc88a907521ce451418d8eaf04aa08a42a0803504b21e1a333c2ef0ccd23b62b182230aa2544a1a6c223043e0d32475c00f1b5d239ea8f898b040a232a471c20d1bd1237e3e687f52725236e26584cd099e26dc4fd885111d1234e111821f04420cac194870529d9230e2f08272917b06ac11092c10a86224e2f095f891230954436487baace09ca434c0250abe0fdc27f850d0a162774485937b13e9212618b82d105a64a12407c20706e91f4644c8897066e223a22ecd31264e117445047a18a1e4c9a306c60d26324dba3cec5b3263d1e4610395608e67158c2a888908beb083c99e86fd0a6a04241ea847887d71a8c28283eb269110be11082730666157c01283f70bea22c44e1898f1216034410380bf01d24d443ac86ed0e3a1fcc4fa842f0e660fac4ee45f5844209cc199855f004a0fdc3b18733039e228445c888f113217d49a741cf8f2223fc48888f50bd6081c0e74791817e07ec3c885f501a233bc65389968f23271454a897e8ec70ccc3ce834b0f421d8c05f81fb0f2227144df8d0f12fd1e8645088b9115221a4447479d8f3a2284454888f1132225c283837b101e4cca3cec763017e07ec3c889bf12fe259428387272b6d1e462fa80d119de03a44c393970eb11d8e47f890511ea17d406883eb040e39d499947338e5a1aac08484f509361b7a310c3392bfd0a1e22a846b1141084623795f6835718840d541eda3b6427c1569142835707b40d5821111da0d3c49985630052154400b8733125a1cb414384cb09764c04087838727c11cce499891b04160e7c44942879236133426784cb097624d445e891f124a16cc3c84211923624cc1a08211022e22f4267892d050e34c444942878422045c45e84cf0e65084648d834103fa24cc393862106ca1f143db87cd0eee06ac183891902fe4bfc143831b0d360844399c50d12590c1e111822106964bea143c91b068207f449987270c420d943e687770446087c97f827f122a143449682110e0a0bac095813d23ca22f2108c91b068207f449987270c420d943e6877725fe08440d581ed0e5a09b436f4211835607b4499891b045e141c4969653125106ae0f6891b1276084447681fd068a0a1c3e687c50eee1edc0d589290e6e24641a88d2d0e66043c15788c28357246c0fe82870f8e20fc3e687770f921ecc3108345043e060428486a109124b844c681ab126a22f41578307099224549ec89248e67246c28892fe84230844310c91b043e0bec17e82ef117a24d41838914842308443e3883f1276246c12b8919067224cc4498621125a142c69846218d46246c19c8727099a24d432085f38bd61b22108c93b1236095c48c833926de24ca0f6c93303da08422f2c86b0f9e34a2108c5630aa2194c10884cd12591226284897c8423246c49d83430c76082c10888ed04ae246435182870f8e20fc28592d6869b0c1447b428792360d0c111821f10922fdc17682ef117a4be448a4257844608841a488cc8423246c49d9361112507b6499862103da23b4108834b1232095c4968763117a0a1c269891e850f246c236936d11a5095e48d8727099e22f48f28257025e247c261892484af246c17d8cbd00fa224a117c467045b1434993421183da24cc44988ed0446088497d891902fe246c0fe86210e4e57fc3e687772ace02fc7948f4d0556069a0f6c9330422246c44986210e4e57fc3e6875f04460d3448c834f10f6085410f822108d607b45f880b92886039c06580cd000608bc2f485e5050e1e1c934905320ca41d412b87a10f3a1d0c948822c850f088c10a821f04421e6c941873304ae437c88a822d850e08b2117c21f044243dc851822f224107b6449846b1236188439395ff0f96211c3e68825040e0d3c00f855f0ab21784368826f0dae073c30881c7038a49bc64789230be6129c0f581ed24e624a4389914f089a12244968475096a0ea2310c91b0446088419992fb066a2462108c9331236088c11081df0c422464108892d066a246c3e888ed041a22f4449847323d6234e32789348fa3088c11081df0c42246448d872702fe20bc44947638c76246c111821f05f6045c3e887c90ed21ebca7d8763124a388448a4211844608840ef8621123207dc48d89330422083c45e88ed112605fc19b8d510f9a1ddc08b80bf034d23461118fe1055a3ec2463ccd105ad230e1118d7521491cde0cc8736917f1c8c99848b7841e0702459c4b309011636b09858d29c922be055935291572fa458e850917b9227e97e9346911b16442b785b68f3f01043cf837e910f1c7499d8362908b3db48e781a1201d202e0ff81fd03f6294a39bc22304421adc198437b83fa07ec44c40e583fe143423480bf01c90dde402836086eb) (q (ReplayFast.packedGroup 6 0x1cce110887a8c8b088c11080f525f623d442a8644826306ac13a82770a2e0d6c18a8131109104ce10581ff11e904c63948725131d038e2f98951039606ac111822101ea4bec4b58253120e1ccc0bf888303560d6c10a898b115a202c4f28d51019e510c3e6800f08e21ddc3af81dd034e038c0968133026200cc1b54733817e22b22f9c5f3115a17cc4c589070446088407a92fb12d6072c0d5821f017e559c79e827713ca0e646a8446181ea06ac1ad8223043e077409584608be717cc244c223044203d497d88550e520754399846926a24c9c05f8423091121564b0817f11e91eae234872926a202fc24447338e6605fc44747338446088407a92fb112d17ce0d585f3019e22640d585f3019e223c28692ec8be717cc97688f50c8b263c392882f113112261058489035517ce2f985e103561914105850d0913122448546458a1a23d22f9c34d0a2e088c10f8e2101ea06ac1ad939d0dce0bac172831f0c7604ac17688e70e8e1f1442a932d1306053c4c944898bee119c7364461a73a0baa18ec1ab019e0d6c111821f1e7a3d34168877e8397072c18e898b120e06ac45689e525aa4aec6a8431d839606ac110831d113223d44c780cf03f61c9496a84730f524ae43af884101d2224ca26431d83560884105831d111e242c06785f725aa11cc3d492b90ebe210407488932b5d0c760d5833702fe4cb43e292b90f6e0c743798279019e08bc45841cb8446088407a92fb035623cc4b5896103fe225c067896f0bee4b5423987a9067a20943af932d25a2069407441358f9a0d8207ac0f5026a27d445c8997035617dc39382ed040e0e641b440f5826a072c07a81fd040e080c447888b04ae0c0c1848897112a118445a40f583961c7409a82ed044608841b480f50d361bcc351832b12de225c1ccc46b067903d60e5871d026a0bb41b487c50492091c0d5835b0ac6154407a830306120d0c32984890c8a0e642f988b48c8b06ac10f82210bee27c4320912304ee43e21ccc7c50e3a06ac1ad839913e217ce32c86411b6e20b21ccc7c50e3a06ac1ad833d001e20b448986590cbe0e644e944898f8e20fc3e2871d035619144aa89590bee0cf432086c90c12477a07ac1cb0e3a04d417683690f8a06ac07a85f30c8a12242fb81ab019e0bb41b487cd06b60cf4399800f08e20c140ee88c1128a04bc262894a891312244aa47338356033c3e287cd06b6088c10f833d001e11c4239882d03ba195409582eb12b225144a886570986252a322c1ab0446087c45888950bee3884469834d114a225ca8588b48be7072c38e813505da0da407a87cd0be6191444588770f8a1edc3e68777039604d41248247068623c444b873704ae22a444786f98a124fca322c3690f8a06ac1ad8645067a003c489882c8c8b06ac06783690f9a0d6c470812d03ba145c28d800f13ca273c99884c300fa26aa2f9c1ab06b61be42fb88b111c2033c09681dc81eb1f143db81cb026a092412381ab044608840bd832901ea17dc4b788b1110a0ce424488f112a91226111821f1c420d344e7958913e103d6111822102f60ca40eb81d50f8e20fc3e292b903961c7409a8249048e06ac1ad827b04f220b42c985f30912197c32b865b068603d414483151d5e4fe46558644851324fc1a6897081eb088c74b907527f21eac18a80f50511191638e803524d20d0c2ba86450d9112263e292b903aa06ac13c8223044205ec19488a512ce273c244833c8be71f14111822102f60ca43db821f1c421ccc43b88970be62252399c223043e38843e281ab06b61c740eb882d044205ec19487b7073225544b788850be70ce447843998f8a4ae40ea81ab04f2088c110817b06520cf4238845f08e60e6424484c312c5122619c83151d5e451407086091e9a09bc8a343998446087c710822102f60ca44d289c112d625441cc8339062a196489f90751d5e216c8a2433d8f96211c3e6875f03560884ad788931a69072e09a81ab0446088444c898f0bee1c640e5833d02f60ca44b0817f030a23d44c3890904e634942f0898b08e64c5a19ec1350396263c38c81ab0bee2264067848906b6088c10f833d128238841a683031306264c465851b0cae04bc942433d826a072c4c781ab1132033c2448249048e0cf447a83470be6258439b89870a3214243be88bd0ccf232c267898a8be7122443f81ab06b6088c230827f11e2264c6b287bf0612077409688ca867b1c64244887f0356088c110825712122584139833d04fe17844788eaf1e9a1ef407088472899072e44c837b040223d4465825706060c244b0894108c2264a09ac1ab06b6088c10f8915123604d444c898f1306033c2fb871924c623b428d88f71282197c09b81cb09124a1410487331315122634d86a10d4650ca0e5c719035617dc1118221039605ec19489610d4605fc9f288f505e2242499b88ca826b246c1a1871d122a088c10f926311da18ec47b89190be604d4177866706c636143e687c5122e247c0fe82070406079c0f4888f112e4f7c44541358e3a06ac1ad889510fa25544a580cf040e57fc2fb87cd0f8a1f1c0ee92b9107e04d496a884f10da122412b893e90db1edc2fb86a30636512412a86c90bce21b22f9c21f044623b447b891924c618ec48d83430e3a08840e5817b06ce0ca43e287c7107e247c49f89550d4617ca48fc2230442) (ReplayFast.packedGroup 6 0x4cc03f80f50ac615442af8559041e1cb49d68c8f089e55b4267888b040639b42f0876f01f60cf202dc61300fe03d402d81cb059e083c3968c8f13ba14640c284cf00fe03d40e582cf275a113c10381ab019e0d6c47082d1038e02e413783112aaa1dfa168c8e1021e0b4426689f085a3081c0d580cf06b61c8c1808c4b279e01f409789ab0986273a167c2070266279423495a68397081c09981ab0bee0e64999405b931e016c10482010ccd016e02d81cb063a262a0e5c019059e088413985e108d606ac0678613026601fc07a85630aa2157c2ac820f275a349493b81c7038a261cab684a302f6072c42588410ebe1edc07495d305a24a3a0e5c46b0c1e16ac0e542d188d606ac2fb80cf06b6088c10f92b90fe61d1c4278d4105a225fc4a082ad08ea0d34171897913260bb4a9142cf80fe145c28c898b1a4a261a02dc46b0356033c07a80b904de03a43ac87b7059e17a418b805b0a2e14644c585f3130d0c5e309813300fe03d4111928f130e4a8c68e9143083a126c89e405b835617dc95c884f25aa1edc43f80cf0c2604cc1ad8315062e1d1c02d82d11122250441683110e4a262a167c1ab0bee11ac06780e90eb24ae442792d50c2604cc1ad82231b6a451c33e83150e3e1d1c4c982d1059d19f6235927a8c27088411180f525f6184c05c81ab112e033c099896f08d6510c4b046138446088407a92fb112e04cc0d582730bc225bc2fb846b2c06258219ec1c7038a49cc9df81088627081c3ac814525721f2c42786ed06d10c460d580cf00fe03d41ad8223043e4eb4227939d2a4a1dfa099c07f01ea0c4c9d6844f0266088c11092fb03560cf444b896f040e17dc188433d866a04ca189c133066a04cc111822101ea4bec0d5889712de25ac10385f708e60c4619e956105fa0bbc1444133844603d44c7889900fe15442ac81cb0622262c09985c70d1e1a5c93143118b5606ac2fb80cf0446088407a92fb12c20d6c28b872508e60824309884b10824ae496a884f06260c4483781dd0492195416a95268397226418e898b099e072a18ec2090639072e0d58899019e088c11080f525f6258403f835b043e232c10081cb049e0bb418e898b041e1cb49d68c8f089e261c28c81850cfa09bc0e3810f279e12ec09789828cfb06ac06780f506b6088c10f822104e64e7437380b90d221dfca92830a863b06ac2fb80cf044211ccb0695ad104617840a28efd04e5072e44c807f01ea088c00f8017012a091ca7783e3131611cc92d413387c24eb203fc133111e072c03f81ab121617dc47a820726660cf423884cb11f5072e111822101ea4bec09988f3066a23d2099c1330446088407a92fb112e22c444c8d510f8a06ac39387d10bee072c0bf887700fe1184322831d1fc63ecc123829f2af919160148017099e04a2230c117099e222a18ec7b703560d6c111821f04423f5c6598fe31f923ecc8098e7d062e15bc02b88911059072e099807f044600a400b81cb099e222c09481171fc63ecc14f82492af9072e0998223044203d497d87d0826706ac18e813303f6033c07a807f0446088497d835b043e072c710864508c225bc4e7817f0a361ccc3a387c50cf91cce111821f1c42273c09786ef899e2382230c223035607ec06780f50e5a088497d835b0bee1c9c99987c90f8a118442b92b925aa213c377874702f605fc4b486ab0e7a125c37146ef835617dc111821f1c420b3411080f525f60d6c09582e305d60bb432a8665105a1ccc37789708e67088c18b90750492091c8a28eaf293632ac2a046ef8446088407a92fb0ddd1916111821f039638840d5831d026607ec06780f500fe088497d835b0a32060432285f70e4e4ccc3e487cd0f8a215c0ee812b05c60bac17686550cca20b435289710ddf259c0978d73118a13644b146458356033c111821f0c8a19f6aff83610e460bb447b89f08c8b088c10f8e21139e14640d5835b0f9a0774095812f05c60c0c47041cb863a04cc03f8223044203d497d8645039619f44b7895513e21a9439182f70cb257fc13f8a3e8cfb060428c81ab03f6033c111822101ea4bec1ad93330f9a077433e893f025a133c462467d835617dc99987c52572213c96a87b70e4e1464067835b0d4a4a3c416884912b20cf432b84711296130c4a241cb8c8a0c74099807f0cfa1c9c0e5467d81ea1cb44aa89f113ba1c8c17b86590d5657fc37187c90c76215c33e4645899a01fa2f9c72d255911860d585f7001e0cf218ec13303f606ac06780f500fe1cb4111822125f621544c7831d04de1b9c372939d0c761a6c35589870a3211844a085f30c9e264a2f9c9870a3206ac2fb835b0e3e4d9c244c4cf11951186111821f1c4211841a682e5130621744c982ed12050c760fd81ab044209cc2f08989017e11ac377871f063a264c167c34d1281072e0d582211312559c46141338446088407a92fb06760d044b04131854a3f1a03fc13100fe0d0403f8223044203d497d833511e504c647a807f0446088407a92fb06762582071d2f9119501fe2f980e300fe23bc4a0822f12a901fe0718223044203d497d807f11e62584111822101ea4bec117896e80ff088c10f807f04fe439a03fc1cb0356038c099827502621914244932d0f9a088c83a81ab045204cc28b835b03ba04b4167912f0e6617841248247228a3abc2b787ab00fd)))) (q (q (ReplayFast.packedGroup 6 0x150e38f81ab0bee016c1998543120e23d436593268a8706ac067805b066610c405f9443131510c6286898503550a1e23a82868177016c19989e501762794286890a86f715442b1845d0ca610bc0d585e50cf2264c4bc898f113223d42fb843106f619342a1467980b60ccc0d586190bee1c9c33c889d0d97580c2118d708cf306ac2fb805b066619e445a879d111d19e639381ab0bee016c19995ff0f9a1f2c3af88471022566c03e88e52b52133c2a1461980b60ccc0d588b113e226ac067936d0e460bf4998854300fa1bba2f2c05b04d6154422e85590b8e10bc31d83330446007c10f80170bca150c32284cf22c202541c3941905da0c2c71083a90bf620141b087cd0cf21864458895b121519e602d8333113a256c47d4619802e007c04a8eff29be22d405f890c8bf7264c4bc85b3131d179602d8333264e264c4bc898f113216cc33c4543835622b44f489e5134a262c2d985f7101d1176268845d00b609b42178551002e0e1c23f805b04d6218226dc3f90211117600f821f002e135c34884db0d1e0254127442f88ba1334217445d889e015402d8563003e1544012855f0ab2194c143842fa58e11a423388b0817b02f44d589e508de22c2143c6d3277612ec24b84cb03be078c1d484f907f2111a05ec0bd115a11b444e40bd88e211cc4d24055850e02f402a845713850a1e45880bd850e015602d8333035601542fb80bd085e033c2f285432c06510c211845c8bcb082406787250fee1fcc3b0881d108203a429684232899150e217805512fe4c8c05e81ab0e4a1794425944d0816103c2a145f58a1a26122f2c1ab12fe0824067875f01d21c94412852d081a4c8a217c899114202f40d580550bee016c199845d265a082c73687cd0fea102c9c941cf8bee082449f40bd835601542fb805b066610bc05e81cf131616e44f641cf817a10bc02a805b0666073c05e8055085e17d426785e48beb06ac06785f700b60ccc4e289970e4e580ca2195ff081e237a2f2c551017a157c02a85f1004a0fdc02d81ab085e17dc19985e51196080442189090bea261a2f2c1ab0bee016c19985b98bd6580a1bbc07d102102f61bb805b017a0d3c47f40bd835610bc067805506ee17dc02d8333017a23d43939603288657fc3e687f5081e4c8a217c37700aa016c447842f08c30d3c45c442f91321c640d585f7085e1f2c42385eb2b5d10be02d83330446087c1b18bf705da0bbc44592f911290dde02a8377085e22844568461112d16de32b82ff26e911860bf81ab00b60ccc1bd88990e4e0d9c23087cd0eee1fd4a8a442f8356033c02a805b066610bc05f9442891316dc6a48082885f016c135826d033610bc4c544318356033c2fb84cf0c9e232c3f2899287d7045c244437780aa1cdc0cd876300b5034e39b830713c502f61a7805a80ab01544f2805b0666263c434932681774c9c4c7405587d6270c1bb89f51162242c0fd81ab0bf61474442805b06660d6c1a8898f0e6e1c742f289dd1ae21f343e287c70d42142405d80bd0eee1f0c3fa92b9107e20b436586cd26ba21d499c843101a6164c30c805486ef270c1f5890b00b60d2c4b7898f02fe133c458890b03f606ac2fd805b0666238417d837718361f343af87f51a8e2044218812f025a01f42dc4621817e52621f5c55f004a016c1a783f7069206ac2a888b1138625bc2f889f5131e033c31093990f9a02e43e185f507d62772036c06d1909256e05f92ae8d931c6432082fd0d924df49b749578a1629d2407c2fd101d254ea3583f90bb61b920dfc20d25d606fa4a8c29924c5253e41487cf2c15253602c928a9297429415790749293035c016494783b2056a4a2c46729cd238e0c788e2878f160402683c7070d250e2ac859d0b3601c4016493f8a1650123f2c20100fa4b9cacd45bb869e071a2dcc7e50b2914de2dd85370b71167e2cf960492770bf4acb944a80330064abc40ed803203b249bc01917f1181600c860489f7006427d46af80321aba0c9c0190325187600c861c926b00649d4466180321982499c01926c924c600c93aa925b0064aa1458b8032162a494c0191949249e00c9378924b00649ff492380324f12035c01900d5248600c92cc90df0064437491f80324aca48ec01924fd04e600c8138828300640a0402d803200b22b2c0190ac9231e2d9943a8f631f243e287b3118d1eb60bf827f058a1eb43d888c78f6e231a48dd6091e71246602d8307069e23ca071c223043e038c4a0491798aa3a8a48ac73d06a1240e10195e291e307ac48e48ed8e324eba469c20706d1188638e8620918b17dc4cc48c386664ec245ec44f178d01be0378d1491271c7c6b948918d561b7a1cfc20b073d220e2bf95f2863b1c8c18e43178ac60c5a43fc7292af515b62bd856c81e3082c078487d8156594243dc7292bdd21c61e18d6c90db003c663485d801e3712424c00f18851f460078e248f57003c70f476f801e34ca3a3c00f1b2d1cce0078d028d9f003c63f467d801e389a333c00f1bfd184e0078e1a8c1f003c71645e9801e379224dc56f29290e6638e86ce867b07fc6fe431d8602353a18bc66910e10c4638e950c85a30bec7a942cf868e543a0d7c1f9035d072e68d8c3c82670cd458a40f581ae559203fc2ff270d016e099805b1162226403f88ad08ce56a203fc0190356016c45885f71132) (ReplayFast.packedGroup 6 0x1cac47793e911222412069c183003d003e02d81ab04da17dc0a980bd00aa007c0128333001e0d2c48c872b05122584393936f01a622444b440d38f8a06ac1ad85190302244c416869b0dbd003e0d5815301c602f400f80cf00b60ccc1ad800f132e25744ba820726de095c06987cd122214640c081dd025a04dc47484c913ad003e0d580bd003e016c199800f12c24dbc3e5884700f71c642f58e30801f054c07180bd003e088c110873704ae01ec007817b06621a6c0eb8987030223d20ebc1d70e3206ac2fb805b06660d6c9b787c5105a197c10a8183120908560d585f700b60ccc0c08901108611c426288fa80f725040c188ee801f06ac12b873702a602f400f80cf00b60ccc007898711ea14640fd85090efa01ea007c1ab0bee016c199936f001e1bdc489400f80b60ccc9b787c90f6606ac2fb8c1b04561f143e694070e32033c10a822903b6146400782d7120a22046b89603263e4cc42f382808453081c38c81ab0bee033c1ad81dd105a04b409b86a1138e132446c415381c602f402a801f00b60ccc0d5835b13e225642fb8153045225c439b89df0a32264c183872726de27ec3e28913251108a60a980e300aa25644f880bd003e09fc0d585f700b60ccc4c9872726de306c3e287b103b60b54a2489fb069e24340c1c72700b60ccc0d5846b017e35c20a9c1ab00aa27c42fb80e312b202f400f802500b60ccc0eb817b02a6264c393936f0f921f143d9822913a6060c4b8817f121a0d3c26389fb136211c42dc422983560d6c11182210cbe20b4a95869b066225c20a9c1ab0bee2564444805b066609ac4c9830b26de501c60d87c9045608a43d9815312e2060e39b825713be060448641538142074c0d58223042a09fc0c1825505ae44ec8398f4b0cba15e401d928a81c702f402a81ab003e033c02d833306b6088c10a821f1c4209ac1a680e313e222244e989930bee146c103872726de501c60d87c90f9a1f1412982550ed21ebc14281dd02f60c540bf81830632243441686550b26196c18f82eb11ca07840e0810f05920b140a98579006a4fd2142c21f044638841a689d3025604bc171830311c9038e16681ab069a0a244f88257060e24346bb89fa817b0154111821f05da02f447b92f911ca0bec4c940bd817a0bc417d8940817b02f446582ef118102f602a84d512b20bbc4c9407b89aa232a02ac05505da0bf417982ff01c5015600f802500b601ec123824904d6015405e428180ae00c404d85cd050a526c140828325150a163cb92910e860a14415437b8a8200d43c3878d0f124a0c3a881119072526c1668488817b016c1998223043e02f44c787232bfe1dac3e489cf10ae38842a78954817b06ac2fb871f017a3e9c783867f01c22a7205ec5b30ce6088c10f80bd0ed610c471084c1061502f62d986730bf6132c26984bd1316239c21884730e1d015602d807b04d609241238673003e009402a8429044619041bd81cd184e496408880bd0b6610bc26985fa885f06ac2fb814900b60ccc9b78c1b0f92015c40380830e961cd4941949d29364d6c2608430817b263c26784d3017a1862088c6750c8618fc339805b0446087c1858e21085e0d2c1a78111131e23844e7831d121504462d985ad0862044446588cf073e132c46e411180ea0442218c983133a0e7c26589ca822308040d580cf06b6146c097811110aa23d408b93ce8223080402d8333035608548f294071aaa21e4479825304aa0444945442f8c82265c4eb89f511d2138c46d89ec86f7016c19982230052087c00b810f02e204a4185834f1c42265c4eb89f511d2081c3938311825e355203dc07b00b6088c136826b0176424c79382878846423a05dc2ad2272373c7a5407b804a01ec02a805b0446087c89d909521e209b413591ad1ece52b43c3879b2506337c207827f233216548c784330836468203dc2230442444c83182ad223d007e111821f0176007c45a807b112a0b9497c865511160bfc143837a80f701ec45488b1003e22d438f81ab0bee016c19982f30cb21ee444b805b0666095c1838899111e22e432086a10a12221a03dc01f116a02ec0128223043e1cdc44b807b02924be444a82f304fe44ec87290730c860b0cae388d102de3ab203dc0bb003e22d439b88970446087c445807b05fe22541bd82e50caa0a1e02d834f11320c4445c401f81760d3444a801f0e6e225c26a807b84fe009402d822311160bc41bd913b04da0d3c89c88b90d7e44da00fc4d509a2222c05d88a9050e0d3444a8877004a016c199801f002e227404a8257112e4fa4419812d05e206ac1118215043e088413f913b1d5a444c872907305ae01ec12a822b0af249a432e8782850f02ec14384d506f7223c0128029002e222c094811711a2401a143c34d112a0bbc44c40bb9162016c19982ed11324dbc3e487cd0f8a1ecc3bb80bb116a0d34184889511160a1c44b8737060e0d2445488b9111e060437c42878f921ecca9584bf114902ee44c872705da06ac2fb80bb0606225432c828709822292143c1ab06b6146ca95882d112e1cdc18388a90d4222e205dc6731132016c111821f11160c2c71088a50cae0c741888461111d009602d85630aa21174329834f00b615442b1845d0ca6157c21780550666007c012855906f60a1c05d8431111e22b411788988863150c486843113d1)) (q (ReplayFast.packedGroup 6 0x19121ffc41907fe10447bc48d1abce466c20a8f60919f0d740fa40078b22001ca4d43bdab8a233c1e083bd2301233e75e83bb1d89232e1e08e9a91830ed41db8ea29173016402b90f4916322c46f048b58b0e0e1a25bc053096e07d2458c40f24e11e5e03889348ce30b3433846a18f2e1a8415c9040915b20fc17548a98026158a452c5770af6560c86e48a18afe1b4c2a748958e0a225244ec1651b5522662878b0c912f0ff47c748958bbe20fa0e5c1cb219653dc85c488f8c822ef2445cba70c822e92444cb2b2b41221e02983a8910b522c14b488189a2134c185487f907e0faa43cd09520e60abc7d8487790ee399c1df8f8a90eb21d479548779eee3dfc1dc8e648d6301e42714285850a2b0a335c5d30d621592291c5230cd61592072c1d501c91b0e3618bbc871b1964179838c90eb3cb41d88f348fe32dec3f88bbc840b08145044869a09640941df8e8a874f167c1d3485590aa408c74483b32059215642a83bf07623a0242ace7f0772406241fc66d0cd21592419c1b90991204623388109057176c1f5481188d2114a407d21326a91fde38f872117c91fd684490910762422a3f9cba9039a0efc61346db8a422dfa36ac6d50db60faa344c6890d2a0faa3b1cf710ec63da23f8c2f915850bd659e82f515591fb61dd916a8f831f047b647d78b9230c41df8db28f8f2fecaf291d1076246f23e1cf050f7f3bdc77083b11dd51df63df8ed30efa3b3a3dfc7bf23820edc8e847bf8efa1efa3e0d1cf081a47123bec3b507823b3234cd1731d760f048b746618cc21a62013c0270efa46ba3dfc3b923791ef62d4891e8f771cac37047b99d4a43341e090d88f6307a43d6c1e303851e9e38286fd0d311e76a6e879d1d320f04857479d87760ef475147978d423eea3c1c3b90fe11df68e083bf1d991dae8bb82c31fe91d8e1df8e628e731614a2746758cea4752244c66109111cde36b8528896f12dc1d24713a1420efc74b46f985863dd20b2c16502e607d237bc2bb21491bbe49a81f48dd303fc01646cd8d9a3cdc2b48f348d9b15bc2ba8fa48d0b430c79a840d21a504fea5c8295027e1a12365c91f0dbd1b0e1798b7a8d67064c27c46a58d5e13d2350c2b70576433a080cd2729e60402342c56105d216642e3467f8d8a1b0c9244679a86e187a192c321064a09ca33ac2c3201d02f605e8fa88cbf148414b46159f361854755465b87d61b7c1ae83508cab143c2808b1a8c3306540c8802c82d3012c0af81690a86186406381b10991191605983f88c8711b443f463f88de229a319c1e326d118be4a793588c4f369c4a58fb28c430fbc359935f0899186600785430096249c06343ab88660eaa2fdc3cb116517960f492bd24e617f4225415180b20ee40a88033010517462bb93088b7306c40fa45ad808e158a2d0c3f707ea176c27c406d83ea24d42b1405380a601b22cfc0530b3d164e02992d28ac7014c7b5455f80a617420b3c05302cd155e02988d68a9f014cafe454380a654ba29bc0530c6514a602986268a4b014c684452180a64e4228fc053179d138e02989228993014c94d449380a61682035c05300d51226029892088c3014c342445d80a61fb2218c0530e7110be02986e880f3014c03c43eb80a61c4a0fac05303e90416029863302090e6602981b11ed50d96029806d074d06ae317954480a706ac029434d8f1220e46c843318302471a18dc61b1ab10c563048e18862300f41bf430780224f5a16aca0505de2822164c04701265352144c2f90fad0a161788b7a8503011c094427f8ade015c1bd42578046124a12aca29144614045124253aac62c8a114c203062108861058657127508560c293ce83b7197c177827f147e0d920ebc12f0aad06ae0eb81ab042a10341ff94ab03b5075e0eb81ab8a42149474881ab07e5075e28f852508f6075a10ac51f0a4a11ec0eb8e01083209bc63d41db84de32020ebc1d7082e102c70041d79c260ffc71441ab8a96148429292bf07ea06ac009838703ae105c21183d51901075e0d58c9708320f5471441ab835637642118c748357107420f8c968307142c274415389fe29d2071d0830586553205ecf1f05863cda05dc2fd0c8217ac1cc405581aa035c49240298446087c18192f8804b11a42859326803f3c9c7b382ad1e95003e00f800f0306242c0fd80e312aa054c05e8055004a016c1998223131e09b413583610f921ebc01481ab04fe44ec05d9072835725bc39b830713ba18844fa40299216016c19982230052088400b824704920c244708129025a045c0e68c270a5201f429b8837107a1e6c3c785410596420c48d87ad19bd060e071800f12aa054c00f805b131e0d241a7820712de27d4a2284bf139d034e1618fe0801f038c02d822304da09ac00780d30e4a1c9c38c898b1282265c13f834f11ea19141f58ff11b9e3c3a069c00f00b606ac13685f702a6038c05e801f004a034c4a0827f03060d3c4cb86a327ca12fc4c14183861a016c1a8872b10aa23d444881fb130e1a940d580cf00b60ccc1ad831b0f761efc3de87c10f661e9c427818303b61bdc16b4183921e1bea069c00f00b606ac136815301c602f400f802506664dbc3e287cb0f6e211c069818303ae01ec4ae41d780b6003c00f80bd06664dbc3e5884704fe016c19981ab044638c42358dcf1ae1060e02d8333069e) (q (ReplayFast.packedGroup 6 0x1ef637187070f792f467b482bf1f0515b62b685790ade482a22fca6717da117c5e84bcf94ce11ac5f64bbf979e2efcad68bc2979f229c5e74ae595ca242420f91b2980b3b448da83bf23ad3006a9094e497f7427c8c891b4866f0cdc5d347df8fbe33e25fcc40d083e46c25fac5f72ba92fc60c784f6979f57546074961838e4b8ca6241ed92c207b25e3c0bf01cd2ee67e082c121b50c462b68310972f162c4d14b91a55616525c4c64b0da2167c00c4b858812431a5bdc1c90c4d00f601e8f30911b2234aa9496192c2435c152916491af1c14385870d0a4519162ea8644919f233c14b48618baa10dc46b46758cea218486782c11f752cf6a5281ba8bb7176c95849278a1613fc5dc8301181520ee493883a962b2d5417f8aa28f2b1e5477084231cc92c3614e82b119c92c0e09188a3914606fa39dc73b2bae47b41dc920a95fb31041df8e2295cb3da47b684111edd2a761048a1c951f2f9c17e8ba0949f1294373436587de20fa029c05303ea0d9406a802c8d871b0c17782fd170928fe41f93469453252c23789f69147031406181391075226e07f85568f871f0c43b8423084252121d1c3a3074a154ca47469f8d3e226c4514a23a4ee1e5e0e2926f0f2d283600e80d90205248e4918abf05e22de2502cce7054a35824ffc449137e035c1d449fb80fa082495093548a2b1c7428a49f588423b7249dc9f505fa24ea4fbd56f2b26287217cca8f15f62a4417c8b1293eb55d45d2469fa3021a7c75e48df83de237a4f9d1a720020b0c84749e193e6278456149f385fe0bec5de49dd93ba27c64f8841f084246924f8cf65083a3d821fad2e509560fd24f6d26b1ed246e421191b493c30bf4572448d93da278420e848c93df047c0d88053005927b68c191a5080a465a4f5c1fb142527a66ed950893cf192c328856493cb0314061893293c70efc8c849e1a2fe102c8bd49df8a86031a4eed18322fe108c7ac49db9d920b0c73d49d9a0ee0a8c85949d793ae0ae41518e9293af3ae414f8ea693ab44c484482ad2309274e12e856493a3467c8cd84231ebd273e8c8916a938f271c89a49cd907e0ba2486c90d2335272e41f82e493930afc8b749c7a3420ab484649c58a1229e24e1c5f72b591dae3b590869383040c14c48d189564aa23f8c7f111a245f24dfc58b088926f6ab0836929d630324ccc999174e0d1c58449bb855644f2415d437105526661a1834116451ae635c83a8917b12ac5fe4861857e561233ac67521390ffe43088bd07fd225e2358bf487ff3014902841b1ef906ee1ff8897037626624dbc4ad0f7926ce7d48d211e6d100e20192349363182485742a98552230e15f82a522a50aa685982a920ed189e4618626935f25c485049aba1b61afc86946b98d72167a4d3c4151e65268e36b86d110fd06ee20f8f8c836b06ec0da81f4912b1c2c44a498f8a924c1a48cc2992a2e155a081c103123113b693a84ed131e10147ae42af9f72431c157907a933f2e3431688cf820e040c46782948baf175c1fc482b99f20d422ebc5d710552676a3883f882b3045c0ac499b8b2a48723bcc7810ef126667bd840d23dd0ebe1d7902c911b0aa415f907c890f121c44645d9888e11140f181ef0bb1265e1af86650abd26562a48cf49327106c2008f8e931f49d47ac498d9e76373c875498ba1fa44042068f3e93131cac33049878e561b8a43fc35f10fd26168e78f97033e40ea4c1c70b0e0e18e42c5497f868a2e224bec58b089525e68b69173076245aa4bac83f126525ce2ad8d3692e325c415e82a51fdd25c68a282ab202525be4b78971215a10347954971880a1024799496f9e5e42a420f90c08c3b016c30e43ff889e0ffa4b6c4712c0106ae31b81aa918f1c7c46348f38c6a23ca4b5c1ff24ad18862fe862092d30f6439c49678122022c4b2c00f0059124e113849289370b0c24d41a98a1a06a212cc21b04b124c6111893092430af415f9006921f243c49049639f960aac874494f8d4250fa4a5c94b0686253a4b0c2bf055241fa4afc2e72a0e2472484c41908223da2296c4252b3a14b244bc90907ff0ffc44b495d957e045c5844959aa8e2c4a487c90f0822105c8c14955a11a46448be494f868e2c3a4a5cb3106822efa447c88f177d250617182e9044620fa499d507126524ee17d8ad2924b2fbc56a8301174d243e8cf917d083a466a3f8c8d1121e10647ac426984d21fc23f6c7ed22e50a1614282fb05de2ad2491c2ef05f62aca246c407232505062cc859b09ba050425c848d128524868d2917f0826466a46bc8d703e9246608381f4922745ac8b783af22d92446488841d083e324a488ce410842321a487c8d122fd24367b084032325242e485834106762e2a485cb0f066a2c0a484d22b23f210247cb413382662e42470c8e11da10cde19b8b96816302c412f48e1a3ae427c42d91be8d8f1c6c363852c912f238496c8896920f3bd48fc83bf247d24161d891a28a47148c1f54901840623fe1a18a4e91eb1a0c42a82bd004d23ce191829487eb02cc1fa48ef8e0e1b92474c3b51dd9239e0098bfc8cdf137433794fe91cb3d9c21191a68927087424948878b3e221a470d1f925b23df2455c3b91d3d195645586551646140c5f14193832613da46fc1e7016e247246ec32f0322197c19548db894a31a246ccf29213a106484f48d78326) (ReplayFast.packedGroup 6 0x4144cc425384a60cdc19f897e89df0d74099433f861a0cfc129448f97462fb41a28b1e888354d44ac43f1970a42ca188c24902ae0414266877904da091c0ab84cf099a09bc11d8311059a0c2a188cc8707e2428482990971d2e526c3a4831087e334bc2b688e682af091c136815704920fc422095c10f3a1a4463b848e8883055c2688305020a0994136826f08822664a2388cd1862071a220c15707e21344136826f05da305c484844087e3055c268847e82672bfc5838132846f4744767909d10b646f20abc10512e64fec12483f102ae091c136826f0bc208ec11b81c702460c2c26e8e2112c207dc5cb8c77179e56ac47f940e846f04144b993fb04920fc40ab824704ca09b413785e105da14b427787bd046d14b6181817108a513be63b899915c9114e5bd84a8884b0c1c1d44191804e1f5c0c843f182ae11fa1ced01d23223eea1bdc89714d21154229415782ae0414136826f12e64fec1d689a707e908de60b8bd11152252c2558b2a82af09bc1368247020a11ec25e84d312e608ec02d93fb11020d7c0ab8051038e12a4109862705b6185407a886082af09bc1368265048e0414124847b11020d7c166897327f60f2c25e84d308521cc411d844f075a016c2f082ed021e08dc16d82dd298a03d4255839d07d210d446183eb03ee1a6c0ab836d06f60d0c561888f177a2eb4a758c2c86db2efc5b885f7181d055e43d88a70a5e2eac410881f09fe13bc3b487ef084a074c0ab836d14122b1455188c90eb908de23d810f11020d7c166897327f60f2c25e84d30852113c1d6805b0bc20bb431c83e9086e24b43b28237024e047c46681f7005a0fc4b23852d0dda21ec5df871d04291d962f082130ac6004c45e8c8e8c730b34214839c89c303544a4439d92de34bc27042379446049c0e341918abe57641f54105820a13340c8847f04da0414395864f04de0bb4182881b032a1c2435686a70b2608dc63b8638846f11fc63a83f5046e2fe20c8c4d1020b17bc136805b04de04141ce864b0da21b5c0c893bb03be078c0f28497171213e44be8764832332941ce86d704da016c082826504de29140c8830b06be2e2443284dc832332ac0c84a4584da016c1ce86d7020a091c1248c5f1712172463b8afc83230c0c0c88ca72b56291419a8ae4994f305c65388a89957048c2dd4ca7921614345848b01866a2c020c8d2fb286206445c64ca5873a1b5c082824704da016c269830b06be09245c483e6873b0414132826d04760e749dd84cf0e5a139c0ca81df03c20794972830b05d63e6c44d84a897a3223460b439d84920414123826d04de0bb41ce8b9718ee11045728bd117f12e5e1fa87bdab821e74247c2bf248e47fc1df8efa87eb305c45487bd2156107c798439d84920414123826504da09bc17683ad09a622041ce848f03760fd463f8b970932071a247c5e1182e123c2dd849918fe06ea3ded191057e47fa247c88d07ea06ea1cec35f07ce12f426983ad00b617841cd839d0032312c38a87bd091e269e5728bd117f2269c8564bf9883210447954bd1a3220afc90384191f052e5e5728b059216119c5824ae595ca2fea473d26923221e1c8db90f32aa23b2a247c05b182e223493b926f0b76123c093810f2c8e01b40fb8ca5115347e48c890c8911b54f44c547bd851a4bea3b2ce77037518e633a94c5111904162f685ef04da016c082864b0c72133c18589a30b164b7231cc64b08fe11ec5cb8880846f46443de8c3c832b1c043b24105848e09b41248195075a18e4299853109761b8c38387090d5a1aac23c81050952226c31c826f04da091c12481950a6614c425d86e30e0e1c2435583ad099e11e408284a90616312c11b8763086e22a45fe476383da25bc3b182a5057e239c20f9152820b1264082843b11e9239e5e88405057e3e523b1cbf90ec518e642c81958bde0994136863909564beca1886ad03d206545fe88e70a621b8a473c05b08fe11ec26983cb06161134146858a846f016c0e3927724de049ca17823700d9230e47388608c730924136826f09ce18e4299853109961b8c62587070e121a9c11d85a908f210ec21989c103da230c5fc8c86918725bc3ded191118518e6136863909523e6c313463984da139c124844f048e016c13785e1021e12640b8830b059a0d7c11d847f08f60f2c25e84290f7a1c5437e87010b52006431c82db01ea323c9378d1d024e01b4226964703ee0fa4296c2ed06f614b4652cbf5042a325e27f8bab9756075c5604bf5866a229c5fa452d992e0854296919120b63a8486990b729364aaca4e421594a62d445d68b8b15862ecc1ad80cf025e085264bc3351b822fd65a18bf51731323e176953d13160dee5fd8c87083e0dea45cd5510fa50dee84b90f3236e3b2c2b6859111720dea643cf2923223da24c5cb051216229cad685f7167e0cec57744e192de15b48c89269131613843c385910e6a4a0ca5f93f91db132165fc8bfa89cf1bfc2734c81883e3c3a63fd5d11ced124e249801898f71cec15f8682972b17dc9a64a45948a11a45ca4c75888222324c8c9911ee92236446914098ab0804aee4441ab5637042204b85970a3ce2314c5910c51312e02d85ef1887247c3714c3da12e44f415691ba98634f9c5bf8c1b8c6a29b23dec05b0bde1ef260bd1b323224272193c1f5064e2702605c91d05d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b42fb87a50e322efa37bcb7716aa2ab49928b6e8adb30344538bc089fb019c036897305be498ca628995001e09941378a6d095619ac2c284cb13c2242c1f8850b124e2b821f8d09f0572476a16fc4fd00cd050e0a18b0705be1bdc7d942df856a0acc7e241438ed6023e490909505823ec2036c0dd00d90226007826f0246083445192ef283a023c044802c8243229c64b40b78dfe235a036c067001e498c03680931146099413793a3024101b60a184a300ce02dc22793ad066e17bc2f6800f04ca09bc9d19417107e319c22793ad282e0d7c9318f9b1a3a043c1d6800f024e12f4937927705be07dc036433793c211a4a6d42df92aa27bc22940b7816e019c164c26f094616ea05bc4cb016d0486090820d298a4f9c18b8215831607120a1c60b00cd02de07a847b24c6019c13293a3001e182ca628631282e319c1af80ff1f36347413783ad07c60f2c1f0824f05be050c10681211076230c27080b681eb03d49e582b5057242720a1c2652746505c1af9263298a15540878f9b1a3a09bc2f0800f1a96049c625926f0e2a01b40fb8143042a278448588e12b5213fc5db421588a6269c5fa89548287050c29789e112aa2fd410a4143a4c609f440e88290f6e1f3c0a182fd05fe242c55d928f1581050e1b489a708a503d69e589c92119019e26588dd00ce498c1648b25066e03d41f8876b026627dc4a5846904ca253c25583d5097a527a07ac08b0466050c07a4337899623741648b2524c6003c03385e10bda17bc41f8c6707ea0a341f883370ed50fc616484d3099623744f094db07e211a41ea894e87eb20fc2b2858b0b7e08d41cd85a887e3132c46e82c9164a498c2698213001e019c1af89e129b611a4137894f07c20f8c127805105be21842b642c98996237493184d3075a27a425194d500260b244b994c504ca12ac5fe8afd17f62cac4f089548593019c26588dd24c60b244ff84d30946003c1d685e10032312c146871507e20cdc4aa43f1a4c6535400982c9094627a4a9e821306be0eb44f094db08d20fd429783e11046093c0a282df07e205ec0d4890b2b522c4c17f8a9092170ad415890d72166107c79c43f188d24a940fa8bfd01920fc46428980866f242c582833692df0824a824955939e421a229d26d22e1019e26588dd04ca09bc2698ab912aa1dac5928b7b089e2c1425584530b0a0f6c1e2896f25ca19141ee8067049d2dee26588dd04ca09bc4aa894f07aa114a4aad26309a62ae4183941729aa2dfc16484ab24ca004c0278bfd049e25542278bf292ab0eb41f08954964b11ec1bd894e960f0adc15882b9202d2bfea2e81ba95fb0fc4276456d87e2577c15c856c87e30ac415a83f095cb3e247cf8f3310b639aa534ca41017e0be2514c23f244d27fe2df8235049d1f5e09791e48f830f9ca39824e8be314443eb40dd81ba09b413781050b0a29a494681c681bb29a446e826504da09bc00781050b0a4a34a2783870022092425d84cd099e2bf429e95810be226544b983a9061603742278ae513fe1df4592845f0a22288a06ec0dd0f822524514862681bb04cc06e89490ce92bf646e8a69020a16141c38015251a09b439686e3032a1c2435685570c4d2b964fb846513312a76afd830a94d72bac54c8345158929a626588dc94931bcc9a64811888a111c380881091bb23743768a4911ba11fc13686749493041446e8a458b0a4a3246ec4d111b9288e808909f0586476a05bc18b016d2376511873104ca09b408285852b0217c44b988dd01ba189c514829491bb128c08240dd8ba60d7406e88dd14530d7c16e855e944709b40ca84e7049208ec2f6800f020a16141ea83c50b521594511837b089611140f480d5254a0fe2511c26d020a128c1ea867493df27bc10a8335173211ac52549ef93de11a427f8a5093df0cd427f84691491269e64b8215842a14645d949919cba396c1618e7093171ec4063497f94522662422d2b70381019e222844700ce54a22eecc2718660f040e644b18cae04bc2ee84b08ddb31dc37647ad8f5a211202ac055089525be007897328ba26fc1bd472f8e5e4cfa4acc1b9036613224a4c5310e610ebe1dd83ae88a3118c228846514d5242616e832307d5239e80482c3237523361ae82929193408c1559150917f033c45f48bd8dae2e2207ec0fd026522a663d8026912f0ec4759488fa03a40f41df8e84911b2c242838b9e90cb12ec9f0481183c614d23f7c1b713dd1f5e2838c088f7b49bc93b80708bb3187c2ec47ad8346069478c47658da21b5c2a74763889617943d647498de64c4a376d2610c7311ac2338a608c2b2014608456d932246ea058c20f038a4b8c058452d806e0104739451f92e626542c196292b021132212c0c30653031401640fd80965424a6a80fd06510dee408837a866f262c453880b15390c4665a847a83232c1444641578f0222b418541058322055c107826f04da07140c581c7094a091c08282490622083c692897317fa25843b1419182ae1334267830b04ca091c0828249062209b411d84cd12e64fec4ca84cf09760eb40c8813318f612ac19b83a91d560c1c254419186be0eb4ae080270a6214cc23c93bd08760cdc19382dd03210cfe16d82dd064e23c40fa4337875a1fcc710842486230c440ab810504da09bc2658337041e49bc93b851f288d0cde0ab84cb0622) (ReplayFast.packedGroup 6 0x1b9438a81890172081419b852f10460514a6d938912872c5417e82fb155906261a785bb03121b9a422c9e524ee0ba23cbc66513ca49dc2b04649a6524b522ddc21507e211fc13785bb0c9208f413783f11b560b2400c81050bda17bc1a7805b008e25d43f88ab90c9e2622324c34f00b600641648105049e08541f886ed08fe124c07a42c98592128495145bd866a4a3a0a0c263274500661a780190dce00641a7814104e616ec24f8d1d294600640a085bb094e04220a0c2490281153e07489810ee105061a78019273a08fc4f2854f0282171455c83db07c2243a2a7c4d30281046e08d8c6481e303c41b441418c9e05040c4c4a50b75050610a80c3018a15fc2e3834f0496050425294910312070a0a0c1e3041a050200cc34f00b617bc2f685bd0dae1b4400c86491b8e54dc2a7859911e2079464546498c9224da2dec5bd018a049c2dd4763957236522dec763069e17bc2de89528ec709bc1a78019150604146e3859b0b3a085423f85ed0bde016c93b89cd04961e5c1068ab90fe119ee3b192b08c171c8c33d418983d206244a143a1908a071a10ac2150b764eb4527800f0c160854299872d171247d41a79475018a070c37287ad03d224d4354844d0742279a5c4c60b2545293e2658a4e8d1b378c34690210816406a527c479275924b6496830a8c8b1b7c5c386a90d4e24da305c60b042b085424c84a51a3a293c1a793ad0a661b9c32281c4949f51ac273c1bd0dcd085610a826f069e293a10accab024e4eb4251834f0a6607140f5926f24ee13345c484a52c9e139c353832704292e261a784a3020a293a10ac21509da257c55c4b878f4e1b7a5c2d0f920a60ab4873433f867e233a43bc1c9286e4fc218dc37306351f968e586bf239913ae2388b80863321dc21191e6830f208c0ec932081ef04bc9fb40a18406195c180945e80ef033c2fb87e480eb0c0438f86570bee033c100835b025e146cad994070f921f343e28769100e0774416815b284e028427580f7063201d403b81869703080403e872306025864998490385f6240a5bdd5a511892cc6707948718f12ca6635841f1b352c962838bb6961b47f48f7840b23f12c1e20e94ba91df1c0447748cda8a22332073d28101cd12262be84891b8d164e1f582dd0b252c1601a947881b3017c06c4b0192d2041257ec51116452b86808840d201920160f4880486b30d641aa8b7895bf39ac7cf83b91f112b2e0de89e89367107c4d945118a22141458d43e789460f9a37ccf130df23ca2559c6f528fd2a0e2c08386940b2b7c1c348e791ce425a442c5490a9a22124f7ccc3020923a64f783c111d127be91483b71e0d27ae77d9247077248724e4c4bb1dad270e266830a9377434c1dc90b6936f1b7c97889b6826f2e045658137156526be2c88230934f397c6e78eb686cb0d9444a499783d232a4b0e49938b3e0ea2490c92106822c024c2d0bf215513ce05984f311e11eee35687ba804f04cc01340e381c645a486e82ab209d229645292c887ef02cc1fb44f389e60fe24a9c05b123e261a493cb1d2b522c2205bc0b70971041e31681069243556458449158e064f22485c9bb212d0bbe17782fd170d1cee34f868305721cea458c9711f2626ba215c8b108560afc6ef48b1916236f2470c8e11efe3e9420e8f9e91c32384904841f249d2386211842124052376a1b8914919b120412748998af2219a2b8c89921b215c486d48998ade15ac2b490dc8d0316cc34046bda1aa411c15591628c07180c35e420581e208123b8c0f10ee20804529480583de043427047c183f227aa3b8c0f1040a2b0a37bc8992a7d1a3620e840720650aa61548c3c840b0824102425784ae0fe232fc8cd0cbd17c60d98128898b20145484453a30a0ab489843f184da0062072c0e5105d0e6e1ea83c5088d06462f88b2b16621414594409188a60fc415a82b121ad01b6057897c80330064033c1050942037200cc067094200640488093047a1314033858304de09942f083ad001e134426584970ef2192c2f6806d020e1bdc1fa8c7e80db003c97d89cb157206444aa4019801e019c346839b04de132c25e84a500a201b412785bf0ee2192c00c47718f0234ea036c58304de0994113823f092601b410e83e70f8252243c093fb0e6214a441f82e7087e237a346c06709a213f400787790927192c36886d7092513163b8806687371714262868d049e0f9c3e0806d0736265c437406789a2019a46bd2171dea432442d923e9187050ca62926283bf07ac0ef48a3a82e050a2f8c50d0be118e6231863891432c345024861882e264a374c2230dd105062ac8140827f18b409f483b875a537a1ccc6d91141077e0ef839883b70cd40ed47e588e21f923d6c0ab12a51b261a186c88f4b050ca6a92628ed7050c5bf92628def237c4e642f585ea2d52335d5490a5d15b60c681a503463c4227ec3e32b710db600992ca805b049c08f802c85bf1eb44c2418d9fea45c40d08f56824311a4abb4107852e0a5408392e48113089c127406d847a08fca70406781ba019a035c227043a01aa033c067011201b44b982df24c653144ca800f00ce0994536866b0b0a063438284ab04de2dfc27e85e10996048422787f08243043c93b8453038a0ba40fb82270ada12f4aaf812106da379c3208bad185a2b0a2b6c6f70ada1dac4e18a828ed7)) (q (ReplayFast.packedGroup 6 0x413c20b904885134124144841920810a260688e8d1f8a01244b483d9209e52b43c3928311be0a2481c902f289e15242a5854d08f210d423f8cdd0976133429884cf0a66025411e84c91fa213cc338859491bf03447468969081e413a068d04d126e3c8406883c107724104817887120921d46206903881a341347e280d1043e24dc79089c5209e23dc1768585147e40e42ea853d1312237c2a0878910721e343a887870e6a15bc01880e11b724b148178149078a24ea51fc9371e42103482448df91be410247bc8f7200d0a6e1dc829a938b413449b8f211f8a15043c38735083641041ea8289205e1ffe02c83b90ffe209a49bd04d11ee09ac0a148f7847603447e2452184de3c821cac00f19ba102c20b9039208202ac43e92b1255210dc09c81b511c50d3613690168537016401a8b0524d2219c42d834d04021e1c38f8c2d2c5908c61358da681a33f44068823105363c844f19027078621c46619039209e102c824429b9fa208c4068829b209e0a242109026851321c420790388463164402b8035294e1e1c94182310f1a1d4439a8073205e14841dc885b069a0e54a6c828918a90a6e7e880d10536409c46fc3d52092291c009858504da103481c838ba8ba2ff4b29847e8537164402b8035294e1e1c94182310f1220e43c687510ade0efc67180810536396438f838a89cb0f042b7803500ae218c46f94a681a341041e08fd100ae13940688f2089cb41047e8859104de413c2728d8a91bf1e242358fa0912b0a7c0004831886620c2404c1e903c607023d3d2051e020ecc91147658a1e2712088c7d30fb61f54941875302211ac61f084788c331ac426786188d631864251826f0b920d7c266830b15721ac237bc70303ca14d2358cd9b083a367a30cc4a50946172405c8dc304de186423f8627875a464230cc5c91b86308430c8e2b055a35ba30cc41308223902004c0092935181668e8215176517c62b28235147d16d62c187648a433a34419902e895f3b241568eac867f016c0818299067e18649bf433f8a420cfa248d0910c1242321c9d4b9028509fe37b95b482db24dc3d3415181720944139411b82da058c4ef40db91be225417440998b3601be2bf8d68805f164413f4001a10a01bc876809922ba036c8b380011d720f0402b802f1eaa03460708862805f421404c915d01b6459c03790ed0b22000475c826f0a8245a43c488391b15000684280db22ce02648ae800107760ed48a9915700920c540b7817701a23fca000d085023600ec7aa800104de45a2000d085023600ec7aa803f1fe6010c8a98001005e003c03790ed01b6459c2c8856f013245746be86090b6a20dc39a8151062a455ca69839322b210a4055887d01b217940db86b0862b01941e4809482a3046c842803b1eaa00fc7f98d7d02d1046e03790ed01b6459c2c890850ade02648ae811b062a45a208dc11b210a036c8b3806f21da16442b78e190132457406d91670c1205448b443ab84da498a0a8c09922ba10548a9814d8b0a0f74a2740df91ee248a06dc0db01be128c8a940df81324574208916481b742147f9824901a30adc89d4099813245a40689153083a4592068c0d122ae21c48ac809922d2102c8b240d181a2128c7f940d180de43b406d87872506165406f8f55252a459c3c68751210a034475c885b10660d340a8871f0cb2363ca0840d181be3d5404c916922ca0344205915881a352f42a583d9001e01342f880d081bf02646e791688133036c3c380df12d23ae4132911704de3d5404c8a451fe605348ab887122b210348b2414d80de43b402b9085006a0dbc04e80f3162902668428d7f1af60f0c1eb915722ce02641a640df81be046e1378f5481bf454c20f916481b7036c8b3908501be3d54a5691691962454c1eb8a4504da189a06fc0db22ce421494a8cb122a5036e842856f1afa32c42a094a71aa605748a98eb9005e3d547f983d902d2077c04a40d18156181495494c32c4a124409c811a80df01bc11e8eb880df2e2411f9167210a35fc6bd80d10132455c037848107e20eac8b440998a821e1c39a8035042e0164a6c885b10665274a2a80df01b61c7c32b812f0132212c6e79614813320240ee8099095d034611d8b89047e459c7aa826f22d218248ae8263222e173484285410f0e1cd401a8d7f1af644ec5cc915706de0164a6c8833293a096410080d1029a1dfa5ccc06f079612025c4c23f22ce421411d823d1d7215043c4883917123d541359262869b15bc2a083b906992e5e2b7834d02b920ce2b783b900b22c121d5c06f106603841d5915c9067421411f916729b220cc8ab4b89847e459c842856f10662e248ab483380de12041e583c5106645725c4c3b91b210eae24083ab078645642039152962b12548af4833882a454a2f8c2470be1077e183805f0022077c0db84c88be3021c89d801d002235f49319085056e3fcc18385f11065293e059889c92a7254c0c485bb0592006410a890f1be2123423d84290866293c20e91a31d86423c60c9188949f460475e917921122736b10949c92a706242dd82c9042a254c6f8890e92a716ec0c48ec7003246a41648215212615043c38735121e11ec23f8429079652748c647b58dda11fc8ce4311862211fa0c4c18915720d3c2dd87b4831316ec1a7805b042a1b9c328939d0c9e27844228235123e) (ReplayFast.packedGroup 6 0x70e08e90d88113234413940818b921284040835f06ba228c25187090e221c0c0f281eb0e1a09b413581c10cb5020604084a10b9102060f884c5010202241238c5681130d742438e55011217342e58d5b0c3e3852044c0891ca215043c488390f0e00d410e859106ba362c0e18c99081e385410c861f1ab5086610e83c90112394401a80570c5209dc13a8e2b0a821e1c941949b0e6a17241a98e1510e237dc1b7883329b2527412c812d04024f520e1c21d00ae172410c861901a2098c6ad874d092a385471b837101463832040c1f1011202042438e4b011238ec2118c8d0e9a0472040c24703e21bdc0408c1d090e31442118c4681031bdc26281f10102172441e83c107720b0c15688a1148e235465c8cd710e2070a46ac4a30b9122866628cc91add070e0e18c5a90c7301c46a483d898a00bc10e46f7898a186437b82c319991bde3a680810b92330c30c86f70586335a3a6c0810b921c240f580ab0fba152c4ce46f78c32102c1618cbe898b131404085c91986345c6859477081633ec05588a0898b31840f88917090f020452385c8879302242b7947c83e307c41af84cf138507c62e4804f010207c423f8d011c560b0c66241f181021bb2044c089089e020438181e50a6a1bb2044c2490111070e2078cbe81131724250808903ca07ac26281c103e2092c0bc81c30792121c040835f0dee1d342118a691c3a1d8e266847e8e9b0b0c6d246f7995e13be15c80d0898b17242c080812519121e0e180890b9231ac15b8c5b094e0ae464c43c984920f240e185c90942367c15c8e54879302042e481f384da23a20e1c5c90b0202041ae835f0492339c1c3928d002a327415094808113172468280818112020430c81e503d60fc41358ceb122a070c27740898b920f6c26285c90e2207cc381835f0e1a02241e4844b0126091c37b94530ec5022610e8227049e020430c8d81098a02241d685c9043a0d7c3a6856f090e19cc1858149078a396446d474d810209ac30c8cd3057a36ca044c26f01030fc4262808118fa23dc10e8c93011232342c88d8b107a1e3c2a08c6081130f6c2e4408191ee087402b83ad00620fc404482491222038404087530e9a20f43c488631c9652b46884863843a015c2c888631b16345a488c8f7098a0224680821d075a09240178e22811317241ed88f700e6022247bc4c511ee31041ee85c891ef172447b83c9183a0fc420d8c5091ef07cc38884c508961bde1bd84c50ded236e6128c4d1882314461c8d81294113161ea85c883f307e4aa784c4914323dc3ee45c9914209b4450826b12221722450c8db0b922284082826f1651228617689371142247a49bc2ed06ba0d7c69188a28113022410e491f99d60a7c6b148db8b9224dc48f88da926f24dc6e18c690c3231b415f8c98926f172448fc35d017257e430f8b30922f345c2118d0a89c31384223488fa46249242078f9c8a73223cae1888f078214e23d3c7950f4e3b742108e6a91ef152c1fc427b8bee09ea474c57d251a128412481428d130c1447986888abf159448f855f0dc9237e465841b0846047491f88712441232e79a88cb09463c72465c4a105863e9a08ed293023a101c20592030946128482282c324a110be0b488e8823b04747c884232465047608e91f3083a48ca08ece09009a232c81a84a72476430c46f8123023a4d4c05380a5057210bc8ca48df894e237c91d48e987b2077c9f648df95960afc8e448cba186232c91683d5287a0b0c91d48cb882e48ca36dccc90db5077e30c81de8f83104c5834493878a272210fc21f09250c9e384832682d318640b4445d8c3211723b8c72d11210c56024831483130bb40c442058ee2149c10241ff83fe1f022dcc1b70c3216e2455c20b12dd055e08c815681fb0ccc07e47efa52e26f209fc57f027d18d602587ee8a3f2e4c28f43278c6a0c9a3fbcc4b0dcd1d562c189a28ea32e44a5f474f88d6115c5e6474b881e50521f9c1d5105d01b61fc806d07e51b561f08dc687fb104c20883fd246907e60fc81fb03fa2822338c8e913d515b648b856d1182232a2b6c8ab216906362b6818d1ec2067c8004229822e08a22a4c04907ba025229cce89077639fa290cacf141611cc56844f38fee2f9c3948ba4882b08249b5854e869b2e842398ba285130b0c90540d181a2409c144904f083a4122144c521082a3a347e2828901a2409c2bd804309e649a43c3873507e203448138479047e10a41a68fd1205e0ecca5f44f3882a3a347e280d1204e278c826441585122c041cac26d02850d3606890270866102481c4289a0820344813826f082a3c82068c0d107b6099e144847f04ce31dc820426781a2092c7468581070e00441338059205e166c1d484bf0b8d099e068824b1d1a341479083951f8a4964040874b0e9e1d343cd87550f1252b48278d530a72099c7ef809b25b6030419d834c84cf099c06e8142872b038423f904085130a2482780d11a0a3c842119048851303442c08387002634147908cdd099a41242e3930d0b32265436a965317fa1d42068ccdd01a23a341448f210a9213cc23f84790fba152c0078cc3209e01241ca92c32986519c2708061041e41240fa9273081640e21cac0d11d1a0a2479085490fba152c661904f00920e5482444f3a0820a247908549198613ca2a4c0d11d1a0f6482083f109e7))) (q (q (ReplayFast.packedGroup 6 0x414076cccf083a3362054c085020a375c6e6840b1b7e1cfc63980a9115e06f41c840a9ac86021204ac00f0e7e0414042809518e6375c6e68c370d7e102c6df96252c86146428b819b036206dc28984c910261fa43fc80a92c7e03b46e4424d80c2017c2dc40958cce003c08280951c8631241268ccf080e381405588af036206dc08f84e2849b596c04240958cce0414367841d18a6041420e80951c9a09346d082b71a31025602280850082107424e8105096e37cc1f18065012a05dc15d8da08d9f1b3c33347ab883a3462367c49d020a107466c8c53186a05bc0ef467d880a38422e8c3b304ce3ef42e846678e7e041464a841d191114f6624841d18a502a605580a90a791276082867d0f56127420e885c893b021424e886d05861cca24ec73f0d9e1eac082867d010a1afc28c8517093a184cb1f840b0ffa199c40a80ab0a26066c9a9473f8e7e108446a873f010a108cb2b48db8b3a171a46ac73f11a3108c6e64873a95a33c23d1c51d0a3651ea39fc1050e7e375c08284a319b202141618d188e7f041439bc41f1c85183e6a98cf0879b150467843c387860f346e9453d9a9a173c6df44b3879612cc14e44b7876221ca217cfbd071d0416136826f010a04142179655057e31ba217c42f1a1a103467e442f810a0dbc042840d057e36b21c8d64d19e1041613683f104de02141c88105012209b42178da9083e31ba217c2bf18c6107c67843df8d9e1eac20f885c872302141c888eb057e1cca1c8c585070e004c5fe847f2ca614f21b7c2bf1b6102ce1d8838e810b021472b962f1a3e02cc6ae808504ca395a059c09b042e0e4470b80b318b20dbc6ee83df1bf2099c112c7e70f1e08921efc0b318b210bc0428e570c1e4e3c219801b295e278c729436f8722385c0598c59006210bc0428e570c1e291443880d11bf20dbc02c83df2c6203cc39f4391881a391a059c3911936183c0428e570166385c4b484091bb902ce39b80851cae183c217938f086602bc05984b708ed1cde68f96271bf2021472b860f12d237741d8838f0e6a1f4ca12442f810a0fc472b4391ac46021668f808511a23772133c51d0a3601641d98390810b021401a857504ce326c3d1860f252a394c28e8735293a37e44388e170816391a133c60f04ce394ca3480d1295a1e1c3fc963107bf125471c4267810a183c28e85410f0e1cd4a4e840f1bf221c470b408598b2099c64d8085084237721cbc0af0e6d02161338c9b007615d430783df1ca610bc70b88711bf2021411e8d44810b163c28e851b00ba49a40428396885f099c2078c9a84cf23446ee860f085e0f6413382bd2c69234620e8e46917b21f4a5e83d9085e152c95488a183a211fa3adc705064e0b9a34ec07d090e1d6c0aa428385061a749f1489da1121084849489ba61e42ca443c26b03a1220e840898490673c0c86b8833244921fe10395f09047003c046808706e1056e007843b00ca0dc20a2c07d040220844118769028a056c0ec848690f3527402c8a80896f14cc25b45a98d521b4c9cd455fa73a16a42af465f90fe197a433cab901a520f65318a87142a29cc4288a5481a721e406980d10fb30aac00040d3855a034a095c12b03e91f0661381cd10b630aa344c11704b1020604086888abf02042af433f81020cfa3c4c081113916d604085b48237020408d474d8102256239bc081149d122604084888b2702042c947118102264a386c08112111c2604089de8c6b020431a4703810222f237bc0811135014e04080528d73020435c46ef810227022ebc0810bad040e04081028cb7020448c41b5810206d2291c0810a4519360408886896f020425b439981020e620b2c08102c90e9e04083a68c53020439b45ad810216b22cfc0810b3d158e040856282cf02040b345578102155a2a1c0810a8514de04085368a530204294452581021492271c08109c5132604084c888c302042304079810201e21f5c08107d507d604081f48c330fc413945db88e656a2218c43111061dc2218c0810a621aac3b885250afe10c22e5c29f056e3fbc7f283b11fcd172642a82b70d3d1316040891900462832034c1ef00d1121e100937681ab035401643c9a14646448dc43c78c9a16cc2368ab28653083c97793a10652071a1b8c081041a1bba1afc07d02b10d7600a828b12bd0d4e04083cb1b3210cc14e84770bb612dc25a853111e10a7621983a284ef2c3413ac7c114fa48ba12cc259202608fc12c9013043a402413a9295201e086480a8fb30aea3f241258e7d006a015c68283c7075a402c93488670f0e1cd422b94be84eb3c4c80882190846405212ccfb3043a402410c901504ea39f412c900f053a3c4ca56840f0f0e09dc806873510e21ffc805429d84b2403c8088fb304ea39f401a8219202a087480494a70f0e09dc39a87dd0a96102c80688712562372c8054277843a0f5480442759f6608748048275297a161c068824705723fd213ad00f04b3086480a84172021087610c9015083a404210cc21920263ecc10e8e7d0a821e343ec826f1e260fc412c8275201e10648084275a0263ecc73e85410f0e1cd423c8429293a402c4388ae084b3214c804421d87e21ce410e421984320876804826f1e26107c808421987e223a20f8c2b1053a0acc7d74179810e05e20f5c25d04b625d20f2c2012c224fda004c5910011) (ReplayFast.packedGroup 6 0x141e88099010900160028deb000a002c2f483e102ba37cc0549295083a36ea005c0050152021400585e9001a36ec2c380fa801b00140058def01f20efc8c88cf6801703e400587330fa2052c4f1885c801702cc042815b0016367415b84a519a9002e1e5810501da02cc07c807303360efc01b851d0a32146c0b588530fa61f6c3ea87e90ff21d4c41c84850906003400585450a7e020c1f692df05fe364a0cdce07049d05ae70184070335056e08280ed01f202146898d0702b6129464f410581f201cc05985fb049d03b60a58cf10166362415b808502960412059c0f9010a02cc0a58dd319e2129465b816b1b9258c4a718802816703e404280b30fa20e44436815b01d902ce0598e3d015210742028e4d1062382a059c085094a03e40b5824302b602ca121c0f9077e464468340f981f2090c123824c848700140548245185e1d1c1218d8c848b03e4122824d9092001461d8c49015214f42028831187d0916122873307220adc4364245800a0214122824d094a32ea126c005048a0adc67b42458152090e1f1824281f300140548085048a128442e8dbb19e2019407c8c3502ee32dc15b8d88848b02142508c368487029c09c415bac66214a09cc00f01f20f3c022813924f2133c0ad8476848306f402d863481f30f3c03294c28167021428c851b10a61f4c94187f9090a03e40778cad171a0b3416c80b282d311740b49279049a4fb204ac0950dba090402d8928812b2e4c4ca8094848316d43688460812b24a42bf8dc7012a15920cdc0a904de38ca002c005029605ac6e480a904de38cc20e8e2e82d7125c04240a7814a029c3c440ed892e184a002c14b000a02140768105894a32da076c0052c621fec94f87a31a5603b41218c4481db1e8c695851d1ba6527411e8c368167526c6514005800a1f4c39a87f92c6202ca002c5190a360414b1884850906001429d837f075a0ec41c8886d19aa057407641058ff64a7c08280b381661e8c042816b033609142528ca2833733543e88d871a7905ae1338391184504163fd929f0f46099c042810502d621246278c290afe0f8434788da82d704143fd929f0f4605ac3b782450fa105ae08287fb253e1e8c0b58d3d0482344c15b8d9c82d70f8c3d1824502ba34fc20e83de82bb021434786d50b6a2652054c15d01520e440b5841f199d05ae1e1838f079a066c054816b06de38f40828deb086612ec1d1436f8152107c0ae416b871e02141b7800f02d50f7e13387a31892091469c43cd833611fc1e1c3f106dd0e3e054815d0812107c702436f815205742108736833702a41be83de8153052c054815d1b9a066c6e983c31b9a0e3c1b7826d1bad0dbe1e6823f1a56166c6dd87a306de1f9a1e6c0850afe0eb46b4438f810a0eb402d816b09650dbe3c7887282d715fc2ea816b28ba1a2c43786d10a49066e0ae819b0f165324678419b8e820214252849709e232da054c15d02960e3c054815d0a32146c28b819b17a62f5452e80bf163206860c788b6833702a40a58cb703360574042851d0a32146c1b78dcd03422c5c58d88fb081a108c6df8dd707de160ca2e86d70d5612721b7c14b0336057428e85171b9a0dbc21783cd179510be0a58dcd033602a40ae851d0a32083c0e0818f17920f3621983c3881a36fa1b7c14b1b9a02a40ae80850a3a14641b78215041e07040f4818f1792147c259436f829636ec0548ce102ba021428e85190a2e2f745e589a52cb2063c1b785830afe10ba1b7c4fb0aa6125c05b419b82962172054c0850336057404284a71b9a0dbc25980850b0602a42538dcd081a36fc219945d26ae1c0a1b7c15d01520dbc04284a7079e30dc1e683c286df021425387870fd20dbc6df8dcd093e12ce2118dd6893f10cc0428583271e517473b849f26090e3e1f888d11bad02a604280a9094e36ea054c0850152066e253885c815302140cd838f0afe02a43f3878f0966375c25b8dbf28ba1b4436e86d700b614947c0962918fe10d431440a98f4602a46958245186d12ce0cd8872871f066c1c7842f885e375a1c7c19b1ba60e3c3f18817096e12cc6df44b78fc21fac1b744b3810a160c28c851728ba1aec36e8dcd1b520694289449d88fe11e410a84350a462c62217cdd3071e1f9c3c785690c1d0e46252808486df173c2078d4d04ca375a0cdc4a7010903e631280f91ba10576042815d094a31720aec08502ba1d04b188497190505760a58c731912107464a878b2caa15ec0ae416b8baa16d469d414b89420212082c3b1085e052a04ac5d308c1021639f809502d63174b2e8084812b025424a816b020a021428c851706de33646658ccf2c7e1afc20587fd033633021b7c36f012a125408280850a32145c6838d191a1a58fc35f840b0ffa33f40cdc81510fa066c289436f858602120b5c4a301290586063816102d6150a054c51d0a3658aa04ac1050152199c04a84b706de107433e8105010a22bc0de82bf1b690dbe0548667012a12dc08280851c86101c70288af037a0dba04ac0a9012a02141c885770ba21fa43fc84c92c7e199c24e81050b72107471984b31aad16e624e81051c8638bc20384b31c0915de0548095006e02142bb849d020a1f4c1bf83ad076613242dc8e43080e515c70245b981521274082841d080a515c70844c9820a37ac20e8df2896f04143d58d0c8723)) (q (ReplayFast.packedGroup 6 0x186c1b9858f0a82085c6af4033862a098c051840901e60dcc0198315012e48941358414812f085c02c80c7012e1d0c3c694a6814700cc86890d721a643048359069216e0dcc079861b0b1e028c10d894c867f088c3ee854d094612846a1804d04320cfc1e783e91d42102c74e43e985863c0c2058ef2879f3a1c2058e82867f09ac19f43b787720edc81e433f84c60fb40639465079e0fa40c885330a620cfc2a143ed8efa15b415f8670867f07bc0f090bd067e050a1f4c9bb057a288a1e7c0d104b20f3c15f89ba879f0f3c1dc840b20690f3e15f8fb6872340141c891ac8447330c25184a104450c5618a850715f90c562888be284330f14250831509460864661822384d60f3c11182bf05823f0a1e7d0dd01a20af48f04223879e096210cc22304da128c25083e907da0e2425084a304460fa41f6821905863dd420c840d0cea10be43891cc87db10bc1f68f29081a2364438909a885f3ce420c840d219e21c486343ed85823c2c20c840d08ba21c47dc43e9885e427c7df82c121ad0e2615e82bf01a1088e2518315094202f425083150712128c1f4840d044648f21f4c31507120fb4438841907d10fb679b840d218a21c420c90cc87130c5425092530946411c16190d4862b0c5425083ed0712433c86b88710816431a1c4c38907da128c2308fbf04d60b0484f446187120fb4251831508c221c4135845c88c30e2413583ed0946102c7dc82c1213511767dd82c121390fb61c4826b07d9115e25084a302850fb6250831509460e241f6842f082a21c4068840b057a4732217c41501a20af48ed4415857e0b0c12c440985864932202c40b24610fb61358674871312842518315080a0e2420783ed081221c43a24409a0660b0c91b44058816108c202840905863cbc4388f3088133e744388f94880b3c644388f1687db432443890c087133c6c7d182c31e650c561e286ed078a12ec24083ed099e10141c4831511be106c20b8f331cd613947a24407a86e187c4cb84f6880b09ac1e287dd0a960134251844f0dda12ec2498a050036035ca3281d1041e0fe429a870108910fbe13586e687db0f142c0859b1506171c00884bf28a10fa6250924909460b0c81f43df9d160b0c78443d985722252015c02b15b2115c50a43cf8586428a1e6d1d30d7e473a1e1c3450f410e8e78c901d084240fa143c28707463c9c1d183d9287a06d40b282c104d6421a1d1c165058606d42c394bc850f25a40b294bd0b0e06d4161828721250e461619092836b0e447648969235a23941c88ec907460f640da88bd23310e8e1c88ec912d246b413588e4872342541c88142836b469c0da8cc3081646b20dac1b5234d0e461ea839123564a540f988e523590e461ea91a70722463c2a087870e6a1ffa1c8c871233209ac0dac40d1ecd059680081651e2206d420f8ff6836b06d40b283911e2106d61d181b503e6400a04ac0950c9625ca0dac3a3148e004c1e68e7b02ca3c447d890010a821e1c39a81b5081a3fea0dac3cd1cf606d47fe8871294a372c7fc43a387860e8c7fb416584de40040b28ff7083a40120b2c1b51ffa4a5480183a3287a330c068849502c90e8e0da83d51ff906d60da8f1104de0e8c80241b5883240020b2c63b200a0f3c73d94bd07b2152c05392792002102c7fd92b1086e49cc0b28549036a22f21e7cfff01a20f3c7fc887107bd0f3e1dc858f00b20f3c39a831b104e3f54214842707bf3fec2059000879f1e1c2a08fb0879b0fc439c8ff704de3c4420f900087870eb48c88fb087230e4480243a3882e40021c8c42320010e3e1c7818513b50e3e74a8cf31ce50dc692086c124850dbe121939c85eb0bd454f946086af06147df82bb21ad039e0738e44836b519403081b486230fac35785d682c3012c0b089e884cf107420990c884ab00d4add424d8942494a122c2550eca29fc2818a8484474314161903680d312e421d8068836b017c0da40d9886e03620c2c2b709dd040e810902508463c52005c6dd094209ac1ff82610dba18b41a58299288200740c286d90da6088c12281f7020637b41268267020a164c2ef82e10cda002c1274267887a1312126c3e32585091626784d308fd07de2998212830b0d2c691416b881a108c778414195360bf4548401d869e194400e86f082434a04b06401d82820072042c5390f3a0af4ae0401da98e1ec405c88ef0c9e0854316827d044618ec14c82951f361bbca208015003a02140fb82c9031209141f492bf0f5a1c540b5844f281e1bb44be84bd071206140908bad09622b0a0c2d40f0fde5664a2f87cd0f96195c4128847030a11a4537815314e506165ff8a7116c61824718416b842a05ac45387ef0f9a1f143af87b7030a34d452585bd14f106165b585bd168505ae10a824d0c0a294c5c58bbd16a22eec5618185019e0d5c2fb952302d62e8409784bd17590936297881d101a099c1418a43049a2942141c0cf0829099e59f8b4f049b13fca0a4245862211241bd8276848709bc65585ba83bb1694a4887b110450016002828283370014301416b800a1dfa0aec00503b9056e002877a8297001437d4111800a20b2082c6d90da60faa07dce350d1a0af41bc40f98dd2257a076c72b0c8902ce02b8591022102a603093ec810b04f41b84083a34e423c1569136801b030c31a400b8afe14a42b240058016) (q (ReplayFast.packedGroup 6 0xba2259c83324a112c65d38a6717d2176c5f644ab841623fa1fed2f7274d0a5e1ea903e84eb03843c1417987fa09d209dc13b02f10976232874e805300a4255408f852e023a12ac6b504b90676393819c8487083c9f541f38c9e07ca00ec2430039010e021825486bb008c1ae44af980a2fea0cdc607033512ae18185f088a70f6422944a78e562e1a051c0a3179d046e025811a893f085c1948c66893b0a8c15d8fae8927059484882c32355000606880010542034a195c4912125007e00f83d906563ce2242c07b11da210405c92b9270209ca241c50b268911de38d8dfa88c3090c3734021889e00821dbc3b72051117e2bc85752491117617d82fd15d9116e0b282bd22e9087615b82b10439111e15d82b91f850c660678c712c1a16ac18c881c882f033c10387272bfe2dec3e285ab06334ae42d8824e85f3532c17d82fd15d10bbe97c8669298909a6177826885eb0bd417e94ce85eb2ce41798b5484d32df41798bc08203290417a810105f217d413440b184c202c2013c5d70211005e176804f0096005c01384a50ec613341ff86ed05c309b407a412595fe0ffa013c0170022004c025804f008e049409394db05c211fc49d846505da129425d88cd088e009c3d384170b560efc3df83b90631009e132826d004d111e008804705da005c025804f024a049ca6d82e108fe12ec466853103ee129423c893b1572042413684470e0e1bac38282ed0eb60ba421d823f0e75111e176964f0e2226546e3873a862313dc27a81e727dd009e2ea938f17fa12acb298d3b004d0b8649d846505da0ffc1368283894a03d200bc04f00960fc41ff84cb0096013c092812707e2011c17684d129b6250c23d84a513c2113c55c89ff002e004c08484350866126427e83e1044e162414183110d960b8441f86211656020a141c0cf0e2a1cc4141866b0dce02fc40e8333257256a413d8b10882f07e4a6d894300fa033c0a080bf2b7a03a43af884b082e064c56382b116f5105e4b682fd1589105654d82fb16250e0e00b8013002200b2195c2a31e49097612e832a82bf0f644e3403d807a010c01d8f7a807b00f485540a982be02a201cc039007e00ec78d40399e6600e47df40838706020a204c6651265101e1f88478880b113c34c814d0fd9051623781452851100e32780ec87db475c2118f70829b05341f694bc87df222432a85b3165d0fb62c384a3048e050a0a6c033029a0fb41f791d908363dba1f7c41708323dca1f6d1d3239e108c7b643e9937e111c315862d10090f7e12c957d056e0a8483a43d79172214a129c253286e19521e7c3cf07ae45cc15b90a087af0acc15e9090879f059412c82b11f810e6ea0d8bea873322ac4058b0e87070bb41ec94b6867f1d74b0643298dfe1c143858a6d0aad0a5e15a82b301a10a462578e94836706cc0dc81f4851f010c2964041808200fc9064115822a13346ea41f38e5622420cec7230e3a304a0c9cae917d601f4543411587ae11fc2c0946d15b604541c38013252a064c3298399270a4e6a0c9c24907ae16042e3859d251a0e1c23f8017099e16649868adb002a064c4e588668327050c23f8531044505761618185036904561eb81f2818f045c56940a388ca118c5444021892a128410c8021001e1bb41bd83830702028c2ec84072946111427089bf0522260a051c21900421bb41f880330942125425183dd07b613442698c77066e031c11d81150146038420c841b2b7e093444c90d48147496436680bd0146105c79940a3a4d21e1c20b8fa303263e247cf80a31e910456086841b132104361ef8ea4818f05941c8841b00573d9c1618f26804300ac26584cd099e12ec01981f9014a10a4063810d107a287c5328a0b14ba293438f812f06020da401087c9022a1da440388572686539443c9612821b11ac5d18b5d17d62b445eb8b1f06aa54e41808369019e04bc05f87c90f9a218c403885702ba5394b09819d172e3cca063c46508c620f2052c4cb099a01c626784bb08a21d3c52d8455107900ae10c84a3006622dc2f281c704da086440884cb099a133c25184a10066116c015886105fe02f420c8861121a037420180bc809b04749274033818e0a5c13582470066128ca484033852e08ec01983d504d6016c063804d0942086424a84a309a6132c2688381014a01c449a8329021a0c2c02d828f12fa0dec33a432984d6031c02d8424852f09ac22b42178526306c14b40c7809a128c063826b0652128410b432987ba029a111c3eb0646155a10bc04d014a00cc1ea8675099621f41cd837a814b02944c54193a43e528492540a38b1e0c6a019c21909461f7424a854b0066028c5f88cf90e0e064c135867a8327128c13588a0814709ac25180330f62028c3ee854b2552086425085510326111c11182172825088e8e790c9057e490a10bc4a30f62128410c84cf099a0ca449681428327154410b40a38fba152c95482190942128c01982c90446330c6a1826b014652443d885510325085e13594910f62064e23f832900e208ec0a140a38f62111c1f680a303261b1420587e48327117c20240a38d7e117c20591c5058240c2019ccc309420fbc43e87dd0aa21254026803328ca064a019c04d04461f742b38495094612846a18219067e0c5401983cf012f3c0c1618ea080670c5408e803301a2410c8158fbf2066) (ReplayFast.packedGroup 6 0x407401f91ff058642aa01fc19f061a42ac2ba806d298e18b48fd901d007e06948be8cdb052a43fc16692690f0e4a0ca4d80c0834b067c18694c7203a0adc855419f81c23dec8a6830f031b09ac8d940e18bc202e41ff40c1848e3b6a04fc51b05f1026e4f082f90282250c2fa94da808f430486a840f1e65008e4ee83f113ba1fc427685d504ca11e42148433008e34ec23f872d086a003c24485250d5a15f403682e5004615541368950808f011c04d80c1083e3c9c7ad8f631cc2027c65840c19ec246248d1911d211e3b0c112949c808f27743f8840709da1fc44ee8433049600ec02388bb083e24148c4404793ba09b427689dd0fe217541f8847f072e0fe46928533086e01cc22784cd0182011c0b785628183071c0c68a1f16122c8445f8af0813713b43f88ebd230211e40da87e70f1e1504844403b84de3d64844803b04ca446c04d826d22d60fc40cf8ebd06f61e1c3c687350eae0e748c081a50182038417441a5a2d606948bf439d80da4614136916b057e42221bdc2bf29924614036918085d345f423c84ed036b10a4219949d22f1067e136916b04de0fc40da8165033e0b048c2419f84da45ac1378f5907e2092c8c0908929921e340da8165033e20642c1917f0fe213b423f85d5072e517429383f90d76137c28941b582de592c3f884ed1b56017c23f85d507f214cc69285ac811f06d425180330b0a019c010837b07aa291c00982e9011e423a174c39d0576435c1748f38873b3c2c7df82e9881a0b94174437ba19e423415d8fba85ff00844a741b58946019c0da82ff06f506d6251803300ce06d40c2838b858605920dac1851ece06d420c91a086f7469c15b80d085ff0b0c15c816485d3431c15d8fb885cb09b41c5408f80663c9c2119093094609b484384a1011d09de0d8950883d307a406882bf1ce507a615e82c11d4d05060a082ff082905e66ed810882a34224849813f883a423a09acf872436103c90741018bd6142c64840ad819e234c43f81510f8902664ad8134812b182ca37945a80e3081c0fe8a26808301047da406f9cfe0aac758406d812a139404a868f00de263c04a806f0b2e15643478adb0aaa16742cc8099094215fc2da8497049201c4036847f0a6210c42679383270a04fc17280ad15721eb4246406d937e25f49b8806c80e32b6c358807104ee0fdc39e806c80e301c41bd40ad8b5202b4139409589960f6c1f0868f0afe02541f8812502021e0428f4101820202541f8857f092e132c00783db07c216fc0f4827702f21a940c891f1080248120f4c4d307c20f441f8857f0d1e003c1ed82e903ce07a4225897d0e1618b412494b1121d0ba61ed83e1012a15fc092868f05d10406265857f0d1e025424b83f107b60f84092800f07a20314080839d0bca0ba21cec4a507d104061bd810085d34c443c0934a820309dc05585e50b41025626583d107b60f8404a83ff020209dc1bd844504d623ba080c5bf001e279c1ce83db07c202541ff8019115e132c00783d10d1e15fc2ad897d03de078c00c83ff049208fc1359511121e4e741748100873b0f6c1f0809507fe0064265837b049209ac48788af075a14b41ce451f86f64ac413b443f883a3b0a1aac34b2709052e3b4880710ae016628f934300b2052a0c3c20908de4d540c3880e82971c741aa961329ca028432b856b1b22163c31e883710721cd43c2855d104e17e40a543a78e0e10fca4783a681af1c3436d40d581ae0354404453f9696229c5ad453da4a23c0c1dc92248a770194388444d89ba086493e41bf868e1a2206ec44d0c9e0374327800f02da0d3c4c3416d8d521a9c0b6413b8246083409d81bf011a1872226c64f254501d618e8074865b0d2c19640ad815a02d4226439b87362992297c52f112e3ad2297c3b3077e455204ac3f1012914b61598c168a473d3c6e7915a8a3f080c600945a875f1f3420b875f27a5054695c815104f1072e62f81cb048e0ebca8043b587fe06ec1cb8b3c875f317c1da82b702de0eba1dacc5f075a0ac415b87c70a2e0ebea8d83af07691476b25816f060d0ed6a8d9019076a408a28dc46b29b5097e2ad828d04bd146628c846f08e22b8a28cca1508da284a28bd2c327da1d3414045118aea572a02dc05b188513f60d9830689f7166c6e344f98b32371a27acbeb06022e8a24ed219178d0fce1248a2882bf0d1c1f940d3938e057c9a0400181a6000415c849c89df11945c044e7821e0ccc0e843f38e360fcca0144e58d1e01bc4c785990b2e0412271c679294513863ca84e0879b526ca4e90fa865f562c5cd8bc4846f0f348ea400d837a016c00641b7879610ec23c41b1865e06dc0de93a100b606c406184e30c6a1094091823708fe11ec26884e4846f06dc0de93a100b606c406184e30c6a08dc12483e6846f139c091823709b90cbe0db81bd2742016c0d880c309c6133426584ef08f2098c19744e78932030c0de805b024612fc31a949306150cbe4f78249036e14d437e81b1037a0cbc25284e7018608dc0198169001e126431a84f909de317c95f944706f108de0db86950a6a1bb434b8673006605a425281bd001e0bb406189ef09ce18d446b8c5f046e19fc5f484f194ce2e9c1cf8bec89df048c016863509cb035c49644e19cd627d478044c9840e298225cc58f0b22441225bd1b721e600bc76542ef85de))))) (q (q (q (ReplayFast.packedGroup 6 0x244a167c06704da1012141c46308ca2952114c283059e133c0fc899900b208a45d38abf12ba1c6425d84cd173a24ec5d2888b185908a602c85e10e4e08a447f8b2315aa12ec18e8bda845308a42668ad2845312ec2668bd904522c82167c99900b217841a684b10e4e0f841cd84bf09aa0a9c17d82cf08e62c743eb8bd4859f287c1678a608507030402c844f0bc21cbc141846b14990a0e267846b14ce29944808a0a814b0a0c05280c084bb114412e8058850709b413783f108f20a0c033803d011e00d420f83ea8507019c20382828a43019c0e58c1f0779147e26680c08a3707dc0fa451984de008a289c47329ae5832060c3f104de1bb423f803d011e030420f851904da144a28cc0672335144e23f808f0dda030401e841f22920ac4864451188de289a1a6c34d14990bc61dd840085ab0b5417d82f114790b8603382e089ff0e4c84b44ed80da093a22ac26b00790fae1f5919a82b70d6c067815a843b087422a908f0566427a22ac2bd056e45c210ed0211f7e08740b243f98d7a0fe412f8dcf08420aac08143f99ea23c6c1558f3286f31b9c2f9872d0dca1aa41bc83f9002622d49c292a9042a24844f643798dce12849c2821512420de2147c207144902b647784ec808717dc0564041851e010c020425d84ba115452d44f584ce433206ac2a51fc9003e00780d481c3003c070416d801e05b2201c00f08051096007842489db003c2af44e7801e26da272c00f0cbd137e0078b0281db003c07641eb801e07aa264c00f115912ae0078c0a81b7003c06d449d801e262205bc00f016d0d960078364805b003c01643f5801e0fd2247c00f0d650156007805482af003c0ab4053801e014a244c00f12f9111600787548863003c3304419801e162a20ac00f1239104642a82ab06cd100684482c323090fde13595e887db55a45a943eba1920adc81d43e9860a0c2457d9395152101e603c827687a7489c2b084dc876b0fa476583b507a6398c2118ed087a700cc1e98eca87d30f4c731841f1da10f4e1378ed5083a3b421dac08f1da90d9e297915122960ee475841b584d613820d4c56f0ad2428a0a5c1f316b101660a58be500b22f7c27f81b5035203745f5814b17ca2e8c37682fd09d106a60d4807314c6052c5f28ba30e52082c02c8b1f2bd61bb424e41b597da06d40a58be514c600945d141b586862e8a0d4cba302962f9402c8bdf0dda13fc99383d31746052c3768be500b22f7c27f9327066613a45318729036a2c7c0c081a8836b0bb40c481b50b4908b632782e4829713345f5814b163e2e8c2678ad109760c745eb414b899a2fac5d184cf15a2552c10a8bed135226b41da82030296516a02cc22d099a2e8c116805917da085458f83e915a212ec5eb831d17d501661f4822d09762f5c5318059099a2e8c5688beb0e2e04bc180836709ce218a02cc3e915a201645d143e9899e08b21b3cbeb0e2e2b4410089a9135a2e8caa595ff02971f243e7814a845b2e8c1b3822d07a70d0c5f6422d86ce0ccc5318be508d21aac40d8beb0c5e2b44471822c86cf298c5f284692b510166101871d0d76123c1b387cd104a2c7c02c896b17c9016635d82030e3a123c1b387c910ae201c3b487cf135226b425d8bd7099a2fac27a8058876b12ec5eb422d845a2c7a16bc067049d0446096865d0222188c16b43a7943e11cc58f4393872600cc7944393811e428c211909e846f08dc1d38393236d08de11b91dc874f0e9c04791dc874f00cc1f64237a3ae023c11b91b6872710748eb4237883a107c8ee826f1ee106ee1c981f0824b069411b405d877e091c77c403d807a0fac7af403d9e6200f415c8f9c807b0fa41be83ff07d20df42c1812507d23cc42bd837d007a0fdc12592690f0e1cd41f886d70da217b40dd805d047a3d0a02ecf9907d20df41da8429074e3e1c0e5805d104d0e9e1d383d287ef0fa41be806d1cd2464479843eb80ce0fa41be83fe87d33dec2508f311f3a3dec25182c31e3108b62678be50dda0d041164397872e2fa21d7c207019e0ebc1b343e191fe12ac26443df817e05021dbcc15031a0edc74242358aaa08d45bf43d387a60fac25a853a854f146429041f187be07c40b282bd054e41ca1d5c06707550f6e209841121a90f4636f88f30dcd05760ae8164873b15e42884397974229845f3958917a9067e798819f21990dee3a486c686e30c940fa430f9546045c57742e985b6267a013cacb06da009a172c34b0f750afe3648343149109962f58bc484bf435479984212159023e250808e844b435479b841f2161061e03e8186836b048c0c441a58cfe0dc20cfc42321910636251803481c3097c4e98298806b00d4892826307fe030601a8265224900d601a91fd018209b48d940c1806a47f4033917d056242aa01fc9951b8d00d6855803f2366067c01a80c0807f00fc855857504d63dec01e92ce806b00d47bd818d215603840cfc2b122f9038607080351ef609ac8d990ab033e47fc03691fb0a821e1c941823b21fe526c1668799054a45320cfc0351ef609ac8d982bf215500d68558035007e15d496740e181c23b6c80e803f2156067c8fd85410f0e1e6c66f8f7b031a407415e90aa833f42ac03682c323fd038612390ab203a0adc8be403f807e47fc85580e1057245f2070c19f01c23dec18681a501fe09dc18193e6834b) (ReplayFast.packedGroup 6 0x4bc439688910dce133c10a8027042a1cb436f86a70d522244254812f04ae05e2031d2dd00b7018c02d8215099e132c08583ff1bb627a4097806d04d602141bc412f8e5a1dc425684a90a6e2192085d3bb03c6133c266805b0e5a085401084a1006608640cf8771095a1b7c01e845f089602ac53d8d5313a2223c09a878706164a0c1668595055a148c16c910b081a4432052c1ef05d1018e26784cb048e1cb429a81e303c24b0c6d5821528ce092c02d80630ee2129c37392f1095a175c11184492a8a097455c89d080c712841ff405b842a019c047943507e2016ca33851d00c61b7432780230282027c16f4063a86a0fc402d82150a3a092c39680670a6a078c0f0808f014a17b42f7849d0952018c4a08ab90451018e03188b3089612240d5952880b7016c136816c80b717bc052872d0a6a078c085826d00b6087c16b405b80b60654b24844b09020b5a085c57d2c8901ee0ad8b1300f6556c52b80bf03f6042c25d84cf17622b1c0978117034e1dcc3b484cb174a01f40aa415b80f62f0410a818f04ca0a0c197817b02b609ac45b415b80f62f0410a826505060cbc0bd815b099e06f45638a570996128c5d2851700fa1e520bdc18f254a083c26781c503a24e8413b804b018601aca629175082a2ae20adc4cf158e12ec5d8812f14ae08045e08215178a042c03d8b8f065e3284435815b16a9042e5e0807b171e05fc58984cf158e05ec0e981d514ae11ac2658ba50216043c1ca410b910e22da03dcbc102162f140cc86b714ae2d542fb80cf1aee01ec5898841257209e4128959e8217066435b873d0e5a4c6c1aa832d286217b42f786370216109c20c84e485773f0415d90da86d701cc032837d07ee45ba1b4c07300ca0eb48c8807300ca04fc039806507e20eb48c89092866f26c485842898512408a01dc3f100760f8c1ee83fe80770f741f1803b006a189c1ad403b81260da41f183e500e6091c01d833709ae027a19bc36907c60f9403982470076024c268833686d30fc41d6919107b50d6e019803504de13d2066c2f103b9032eab982ad2265000e05f8bc710fe032c066800306d504462438be90222133c56a4111822205242438be9099a2492088c11114ce01645d3872701460da2088cba700b22d842fb8a670f221f1495c884f0f921ecca03872706b608044dc89b501460dd4aea85690b2217342468673001204449e6448d80b2299c5b0848717d226e44da8bef00ea12ec5ed448794ce016427882ed090e01cc18c8b60890f01645338513019e2d821b4c20306d21f243b4894726610e9e1d38b1c89072a744a9446585da1c3a22ac20f27b5114623484671429105620a82e286af128c1ab89f2812f025c7434447830a111c86e4443894a23d20b3c1670a3510fe1df8236880f26ec75041db836253540ed43dfa9663a941dc8219217505a6252902281570f7ca6d406585fe100c0328f5904d645ac28c9089054a44c424680ab02d20af40b2416981fe259c0b4406585fe02e4011403b85fe101c01a86ed05fe100c20384cf087e072c03294c3007657a221fc2ff006a460420380590c1200ec8c1440787e2243a17fc2870946128417f42878806128c1434405809222d2201c4051d7a100c0478ec68807101475e840300663982202cec3080a10fc1378ec6880b107c730440388463b0a1f5d5ed0b9621d208ed215081a488a026c11d11960134206923886cf0a6c8c891e6854f0a7c1b342718f86042414e83fe8227044c0d341d98b661c7c0ec884d10be4e320ecc7610eda121c0ec93f6824311cc32b93b903b204820edc36d095503b637a837481cb135426683ad01ba07e407680e504e20bb40b68333054e3b9c571872700ce193c39584bf15ba1b7c1a5869b157a076c1828ab484e313341f5415988fe1152076c4cd04e201f41d680dd2a9e05b419983e901da0becaf0815884e3149c1d6816d066611bcad480ed01ca01f41f480dd051e030413840ed81ca03b41f483eb05da4ff40678b5087d7030420140ed88e22eea072c0e509aa2b0a072c3e902da0ccc07683eb0e4a0392138c16d0666045c0c38725097e07cc5d78bb5025e1d9c13840ed80fa03b41f5c4d5158903b6060816d0666193c395960d103a1edc36f80ed0d5a1aac182830915822ac49f48aba87d30374060864f07d610145848a1d16221c941f480ec880b0fac06e816d066656a417083a687d703740b68333163a2c3c51284d5152e01f454b8903025e12fc593416d82da193c03386e682db193c395816d0dc5010e393804287c30bec27443ab970607921ccc71309fd035e06b86f6820f002c08341dd824607720b0c1b102c1036605780d88237048c08d40058cba00121cac2010d3902c613180b0869b119c241429193ae0a42034c1ef00d10bc60bb82f1094209241d684cf08fe1bb410c86710ada0b0c1db42f184920eb426786ed02ee0eb426780c108fe017601a8907083a017492242e1888611b4288412188e604844c0428f901622ac147839885070fc401fc0c10506147c01f89730ef214cc03384cf075609bc1ca801704da25843d24283811e08a60338518807f147c3bc82e1018213343bc844f04520a0c060872f099e00fc167808f089e019c290816505e2124a167c2f908e2536a141c0c1099a08a4047844f00ce118c1419531099e0be416784fb04da)) (q (ReplayFast.packedGroup 6 0x694a51842a834b50dc43b861f062105c6013806b81821b9a009c079094a498c1278235094603fc02382830b1201ac3d29509002609ca035c079094a498c2518283049e03fc03582730932138c21540138022004c070823882c700ecb254079894a128c03c4133a88e50245d04079848e019c03c81b104e608ec023811f024e034c4b280b5816a10aa03cc249048e019c25284a311521b9c03c899900b204442f583c880f3019c02384a50dce128c124858906da08ec12384cb11020f9c03c813302c60954264416382c60a342a983f508f504ce166836d02660ed411b8171298a15540b1417185520f5c5c24079808e132c109888100ce1294373849903ce07bc16d807903da09cc27184f70321058e07f80e104ee1862092c059022204bc32a872729e20b44567403f8182009c01f40d38f7a0c1a023c4d30946011c0b881230932129426784d50982030406980910dce094c08883970a1e04ba069c4cf04d6030402ac47f07fd011e023816f02e208fc252873a808f05bc0b880d300aa011c03680ca80ab05bc0b8824f09aa034c036946d16fe133c0b893470e1605bc23f805524be0ff2069c0d3281601b40b88163024a1354a368b7f268e1bfc38284f9034a0d2c37041a581a6502c26a946d16fe0fcc26781231332044402c839720b204ba092c2ef27cd034e0b78171049e01b40b884cf00b218e423f80d281970a4408583b3024a0f640654047808e1a7a092c89b254e0a8c83c40ed879611fa047c4cf10b21284047812501da051c01983ad099e03340d281a70dda0b7a0d3c2e1207a0b0492341a5834a0b841e092f4834b1b9c0d281aa824b03b40a383b5006608dc0d383c1011e128437381c7024a06ae16f8b370b662cd20a3c249028d069e1d684cf08fd03b626783ad06fa31dc23f818c812b03b404a419987122ee20cac3ad05e21ed20aec18502b9063e0c6894e82f7193c395889109a22e7a0bcc0cf0a2505ae08481150099056e324960c82ab15cc250857082a70a3c5878b130e1e2c2a0a3c06d028505060c282ba826b063481f412f874e249a085c9d508a62762082c2b704b103ee22383908137026c15082b720fd026e7f6829f1f7d026650480fb1402041450a8a1308ce042ca7380990135042e50a81051426119c07d8a0103fe04bc5738a028133026450c80fb140204140ff812f142a284c53a881f256a207440680c1021628440b6864f05ca0ccc503874b035904be0858a1101f6280428185091426009c50c410b942a04bc08584671425042e07d8a010216286450a84cd141202ec50b412f942a042c50c8a0301f62804504834526c5042e50a80271426119c0138a13018203ec50081f31412536ca7340fb81f6037450c8099820a08145098a150132280a07dca17021628640828a13141220d43e6882501f5042e0828a13142e2854392818914120814a2d87c910ae042c507941f023b18ec1a78460821706240828a17040a2824a2d87cd104a284c50a932f02a62842082c105004e286450a8a09099a285c2f586c8820b009c50c8a150bd61334a6d8a1714120d0c379860d0b66132c50540fb942a284c1028956817b0bf41cf40ad869e118400e836f195649dc24140998bee24fa04bc4d100b101d621e860080c7396c741840f1d15016e97c934700164bc2023c2a70d05009e26580268073097c211942280570f5c82f4027804e192c328805b08f2106432784cf008e2ae401585ed088900ae267805b08f200ac01c802700da193c023893b0c96250ca6d82f9019e08540fc844f015603a43ac92b904f6089c12792c328ce12941aa8109053210cc1f54047804e00ac01c84bb00da133c10a802328ca519c135826f119a1a7c1bc40398942009a015c0270942009c12480670ae60bb4325865100b611e420c864f0c76133c10a824706160b3411d8047001609ac1308105036a388408488e106ca09c42198039043600ac1fc825f021e0d9a015c059111a00ac2838b5917c2297c5e98acd134201d2023c027099e08ec10a80670492016c23c86510c961cb40568433021227a407d403980724644893802f21c100e6828906d07ae419a015cb211632028454940278e5a009c033826d0fee1b8c2aa86ad1185009e267805b0e5a08541aa806308ea133425d80270dce098425180330216086408a86e706664bc4448844f00560bb40a094db05f202ac49d894318ce232c2d980cf1076510c592402b89461254019810b059a086408a81f708521b7c35386e706662244227802b0476091c27385670072496404b8099008e04bc2838147017e02f4205811d1bda1bbc61589cd1235047679789cd1f09026608a804d184e37b416d8326812f07344c882db064e10dc0b54047808e025c2118f231e5a0ee4004409787be002482f4047a4d2216c3c392832936441c2118f4080730b34227803901322b9404b813505b60c9c21b804d008e12e4934885b0f0e489408e921f063644aa09acc27217a1f04004905a81330ccc1238099025f04d450f8a21143a21440974135826a18540aa8059163223f454988f900ea2bc20aac4ef0d022a6209acb1116120764548409983f204d405f80991e362b7c4ae4135aad604bc08b82d1208a3a1c81583b9149904be5048a1514161a0430a402b8066128c0b283910056108c1ab410b87a20c2c00040278976) (q (ReplayFast.packedGroup 6 0x27e04b809f0416031423684d501ae036cb0f88290f9e0d0c5fb8d310131036e04f850b01af035c04f80dd09aa031451d8aaf05f618fa06bc09f0a4e030406b822d01b6037c2858af881bf027c28680db813e149c06080d7045a025c062846d01b628ec1e18a1a81b7027c04b85270182035c11695331a61035e04b809f018a11b429380c10e4e020c012816d0e56193c07283331436224451983311c92140c40e94e90f6e0a8494740c5813e149c06084d1012e28bc0628af126c2121c32782e5124234c4281814a818b134404f80dd0222142c268809f09aa2a9404b8a2f08e60f8204fc09f099a28d204fc09f012e17ac268820708d61334060847f0686580c8e986f304d614540cf8197058604d204fc4d1013e009c51a80e516b5027e2668b70812f28dc0628b75013e039404b409f818a2dd40138b6d0e5228dc04f833306960d3c0418af501a705fc417409f818a2dd40138b6d003a034c57a80cd013d034e5b980c516ea009c5b6801d146e0d049c5809e818b03140698aab099a2dcc5fb87c910ae16dc25d8b64818b2db403c80d315561c7451b80c5012d034e35d84d5017a133c5b640a98b66190417e8094804b020c0128b57066a00945ab8b750bb628ea012c0830d46009451b8a2d01520ce41a64025817a08240128b5308d211dc41487cf09aa2fdc55540c5a8524a645fb40258412020c35180252afe0d32012c339004902f606980c48107020c5a380bd01a62d0c2678aa116922d145158b3f0602032623585eb057d02f65a28083168e28ac0138b43017a2cfa041c08301922d22041c4cd0105032651580e509a22d02041ca2b1686020c59f40c580f22dda061c16d00ff007403f8b5f01862bdc1a780cc81872d541a08b55045e2dca03fc4d3003b250c06d80d70126037c3908aa300fe2ce400e830f03ae4e7c064401d804e03041a7895304761184056939d003a030c06284aa81bf2d5406dc0df02022bdc06d8b728203035c08040df81ae037c080c189114d037e06b862f15562a3406dc9431289035e234809281a7024c03c8b57017a2dd2065c00d02c9024e51c8a37145a0bf404989451435024e51c8a2d05fa082c03c8a3b146e0f1ca2d834f145e1f242308857097a18ec0a78a3080f301e404980a9841628b2049c079147228dc4ab88290f9e20d4516407980f22d54041c343004901e603c808315562d4c234862e810701e4104852708e6020c55193591042215c4a185b7078e02a429f408388e6082428585eb0202060c33b837a80f301e41048123012611cc06580832c1a20a43e780d301ae0bd4a2d40d781a60e3459c40d38246083409e88232b61032e049847304120bb417886410e1e0e7c064cb4b015312f45a6409396a6024c1788059044212f45b240938246083410480a9167604f4ad880730126208c02c80c9285611bc95040a985ee084404fc4d300b1020e064863300e6144a03cc15f15ee2bd4239845915dd011e0068142805b2abc54a8a8c805702ac04f803c803f01642f58110802701b4124837d004204540c7400f887611f2006c00f002603b400680130946007c08d89e8803f03041ff400d80260304251800d001d004e26584bb0932004c00f8531004e0a0c00784a3036e0a745f8802b00360904084402b823e00b421292e90d71007e00f80270506003c25184cf09760c1c1d284330211004e01382830946004c1ff801f809609ac00784cd094a133c25d83070f4a12041d4830b0b46076a009c027001e0a0c251800d801a0ffa007c047002609ac1368079094a128c007801f019609243e1401f801e004c13584a3094a00ac0858083083e007a015c00f008e128c252801300f209b413582490476138447080d3005e46444c682ad2205003e251801304da09ac054800f004600ac135810908f211fc21a853101ad00ae009826b008e09b403c84a301be003c011823b01b602a444084cb059a11ec21484e111c200ac01c80168057464401789cd21f5005e858802b21b1003e023800f002e535206dc047001e5354251801304d6036a06fc047001e5354251801300f209b413587c301b7005c12480228153004c13584a304da0ffa007c047002601e4136826b021e0d3c1a480a9049208ec25284a3023e1f0c06d93e7060a0b6c0d9800f0cb61cc429883fe81b7138445282ed11c2034c017898d055a0a6c88440d384be00e44d990b08153129425180a8816f0e7493440a9802609ac01180130692011c03c80a90b5602dca6d894305f231c44f084cb127651b4a6280ca816f011c0098383015208fc08f8349037201e4136826104d6170434386930b8a02dc11193e7098a036c21a83fe816f032c06f40a98026011c03c826b04da1f0c05484d10996536c4a182f901630c644f040a984da24ec048c4cd00a901e601d85168027011c0878079094a498c07f84a3002600ec12580a9047a14740b1803f093202444a981df0b121f7c139825101620f4c3b5855b016e137421887150046248c55b828505aa061c0ad8aa70a022aba009c079094a498c07f804702e20a0c009823f034a069c13180d30356228c12d802c835703fc141823f034e098c93b80b1008e1e5c42283d30e621c2c2e1812703d6155a0d3c273042e0ca44f240b1841e098c058855b12c106960238079094a05c41419263094603fca84849904e6) (ReplayFast.packedGroup 6 0xb404883bf083a3a1a048cfcb293639fa041c3b5046e526c1df90f280ff00b41c488e7087e0ed203cc06d008d01ae0068057028601b4016806b0806059415e916b046e0efc4e7406988f6393a02bc00d00ae01a4136806d0ae600b4020823b00f20eb42658881059a09ac93491910f0e1cd494183ff11c213841e5847b08520f3203cc26b00d2015c13683ff08fe14cc084800b092e1a443c0862d256e02940e0816711ba10dc05783fa80d301e4034919080f309ac1368023056e040a034c05700da18b495b83ad00f201fc034802d09d901a645984810b4e4ef425a806903ea14cc23f407f805a172203cc02d077a0adc29c405784d601e48c8805680f301fc02b824900ce01e202bc07f010609241448057005e08ec88182c31f95015e03f8289005a010403388a524d21e1c9418083047602441618f832206015c4d782cd03924804130837301e60274894409184760a24016804100ce22949348787010621a40688fcb2506015c2c889af059a072480f826106363f62041c02d1cfe0b0c771407f8106189c03f4083830a0e2c9e1407f830a00fc0b280fb058610042108f6680f3238401683bf09c1013e16187d8808b531c4988798805b00ec022837d005a013c123804500e60bfc202818480e33c6c8238ad71fb501160068044809f133c0274045805a00fc03981770496011413580a700d601940b2845b057a104c8c8836b027225e2022c02d02ee133c01f80450dda11fc15b82bd06d500b60398247005a0bfca4b82b100c2017c0a684fd09420612016c00d00590116376847f074500b611e92c3048e092c022802d04c609aca3394c3093e07c2016c03f005a01c41ff8023021211fc23c8531086a03641588ab90a6614a40fa89ed256e0b8a038c003007e33841ff802311c207e423f82b71276536c17c80ab004e3c7c2d988ed08ba0992022c23d1b564b0c1238071008a098c13594670812085c0f84071807e0242016c03f00e60614016406b85620412027c47f0dda0632016c9f100c900960128258805300a415e890a8053035412c40258556439a00ec36126de01c200cc5e30bce08ac9e64003800600945aa8a2d003a2a8c1008b530032009c5ab8719099612ec5a58b4d0b6601f44a18792804b133400c401d899e00660018019003a0ccc5168b530e4a009405e834f06962bbc0698082804b135400c8003145a2d4c2398725003a0ccc551802916ae00941a48aef061e143c19e81d513f6000c01640298032000c5168b5308e61c9400e8333018203740728aef061e0cc40bd401d80320074014800300f2013c26a8aa2809f000c5168b5308e602e435d802500f206bc577806b0cca0c14633835d084900a600c801d005201fc027800d038d013e35d802500f2000c5168aa3060a19941ae871b15de0c3c2878347037e061c09482811696013c2e284ae80ff006400e802900062a8c035c003145a01e438d8b39272a00b62688b4a8053006400e807900060c2409d8aef003a0d1c00c80030a1e1aec06083ed23b1007600c80030052020c5168b5316ae1c940b6801d015a01aa00ec003005200645ab816d003a2d4c3928a2d010600b4091806b95de0cec069402d8032000c5ab816d003a00b457780cd09a62d2a016c003005202e400c8b5702da01fc00e8b53145a11cc104808301820cec0bf932b0a061b9c5a7863b098251045a6846503e100a60018b57005a02e400c816d003a000c06086e70c761944325939d00d62ce4181813d00520b9c19293c680d7000c00c816d00fe00745a98a2d08e6082432c82f300d61c3c5a584c7169901ae2d99570805b00640b6801d000600b42608b4c805b05b400e800300fe2d4c51684730412583409080e71042215c2698b4b078e231c1d982b5057213fa00ccb510007027c00182fb012e03ac0168019147228bc2318680803300640138003013e025c0358b7709d60442035c019013e000c17d809701d61f243b4846b0bd60afc5af84bb01ee2d9a016c4cb0033027c0018149018a025c0498a3509d62d6c00c8af305f603ac3e48857097a2d8c2db80a1023a036a00cc09f00060bec04b80eb0f9a1d7c3bb8149018a080c1a08117003228d423580bf2616153a00cc09f012e009c00c8095147100660138003022e0bec04b80eb0f921da418e801914762da4ac684c316c1006605d80968007027c04b8019000602640628aa9004e00b2001c01900d6030c05481fd000502a6013809714362be405484d915e1000e00c806b004e54cc06180c9004e24e449e8a3b012e1c9c17e83630f92215c001889309762da2064c097003201ac05d80c3804e027c04b8a3915ee025654a8b7680d7027c035809396de01fc05e406b813e025c17e806b073e024a035c01900d60bf41478097146a24bc4958af300071e443e6875f0e4e11ac001817d0f221f343af877706821c9c23580bf0226000a035c2fd051e027c04b8727075a16cc06195190f9a20943218a3508e2025431d80a901b602fc0ac806a8187286c1088af28033027c04b80c9099e035c06d834f0032030c17e80df0b660652061c0c316dd037e04f84cf01ae036c1a788e305fa134c3768b5929062d6a06dc0bd16e1035e267809f012e01e45b78a350152134c5ad40c9813e025c4a18099155a0314554802701922aba054c20708e202a2062c01d0179)))) (q (q (ReplayFast.packedGroup 6 0xccc176801d0f921f343e587690ebe211c00c801f00522a2c576847106ed00a62fb80a32b35007e5758b3506be2a2200cc2ed066600743e58847004e06740018641001217dc2f5800f1d4a43641e086108013003c0c980091ce5005600790db1d4e43748308f3920e2526c2e6928725b5002657481171665001600a806900b20ccc02082ed003e001425f8305026e0fa40048abf16f22e84ad58ea880130164393801d0f9a20948f280992c1a2b3a002c00f002a19cc03480590666010417681110e3208ec18283590006001407887c90f8a1ebc00c8e731f863f047d582cb058a15a400482d30335006602c848b039e026408b8a1e800b003c02c85f706b21c644ae8abf12ee2de44bd8fc31f823eac09680050031007e2668015808208ec034801505da0ccc014801f061500a6279895d157e2c245d0850d0a55007e00784f301e21f243e687af104a13740978e2104fa0b14245811708a219aa00ac04106160b3411d8069004e098400a801f002d0056007802702220d44199804d092a50dc00a80291f85005600782ed004e018c00e87c90f5e044402c807f002a09f41638641018e2c8203fc2ed0006009c227803c80c7257444580d0809b161c0264041801a010201bc00f09fe0ed401b806280eb26641c984ff076a15cc01b8082808301fc03a80690ae60104267809308fe0212049c2ed00d2016411d806312420246001801b0682023e526897712f60cfc5d0401b874e006a041c23b00c501fe007807500d20e4c26a84a1011e1b9c4cc407580d2133c135806e80e3003c203405784d6015a037c47f009f1bb40274069848e003c26984d104762204166806f0066005c00680410ae6132c25e83ad00d20f2c003c267001e15cc74c90af20aa00d419b800680d3003c0348075085201c43a88e8f20aa10b4a4e4075801e3a6c82b90b907ae429a038c00f20ba1d4485c4063801e08dc03184fe80df003c038823b00de2202038c3d50042013a02bc00f00ae246a037c2cd00d700e400bc00f002e3a92031c3b520a602cc1bf405d86e21bba02bcba90842038a026c15703ce0132027c00f033d01367378350805f0d4c71a402d801e3a9c35f8ea08053003c06886bf1f7d009600789aa804717ac866401b80b2287c0218b08802b038c61386091865003e00a800f003600340f8401b801a005400d826b004a003c01182b7013632047f2401b801a006a012c29f0556059200dc00f002a12840004015802a08ec124804f003600940148161009900a6007802902c222c2014c02902c201aa014c00f077e1294014402584d6006e027823b0492019c007802d003600941da82a5134d0096006800f005225c401283bf005d006e124804f047600540068067001e00b400d805700ba1084031405d801e00b4037401b8036003c8c888c9005e258a00dc69100ce003c1d6807100ba009c2678781131e516424b84bb277a0ea4175801b0e0a20ac26d405d875a019c016847f18ee0172038c00f005a1042035c02f004b003c01282bd02610096007802480c7396c1558e5e80af003c0168800809f128400a404d801e00b41da82bd054a39e200ac015001a003c118401580ce0054006800f009e038c0688ba9055a108478740158066092411d800d002900f602c81110bee210c2f58b95173d0056007804f00ce00b40e680e3184e03441568fc71e1e00bc85e85dd10e2103c7f4400f801e00cc00a84a1001d005600a806b0476019c0078013005a128c1c482590df20ed411b93b70586106c87c8675005e0ee48e1840f085d005601e84cf00d600f418183091102003c03582192a5a07240a480670946098499b8877009a0d2c00a404d80260d44186804d0586027c1f78070809b004c0168091096500f601e802700d6019c0078013005a128c92c80b70f0e4a0c11d84cd09960c2c166805700ea0d2412188b70532156c939807f009a0b0c016809d00c6526c7e684231f9d01fe0108013005a496405b87872506024c04a816b0106108c04b407580d60b6c16e82cd001e12540338013005a128c92c80b70f0e4a0c130823b06a20c34190828b286e0a3403f82c300e2008418a83b7129211e40b382230bfa17fc03a409f9e3a3f7456b904a813b00b404e899080ff01fc7d3925515ae44b203fc0d1005a020c04b8ad70936526c871403d80d6019c0078013005a128c92c80b70f0e4a0c11d807f06160b6c10c803c813b526c7864097805a2644a4d8f46810700b40414095849a3e8c2079236807b0b34337802107aa1d1401e80930586108c14b40939336443a048c351286e0642041c10d29364442029c2db0e620d4419083230516167c029407f801e01ac033801309460204182869509a212fc38384ad2a5a21dc03f8349002b0a4c14a80150a9a0e1a03fc30504c20ccc03382ed005a084c1a8864d061a01fc16180710106195203fc0d100fe14f4041c889070a09fc1228663075501fe092895c80d7011c007826d001a03ec0c2815d02ca253c161841b1ecd015e10c800f80d6015c007800d049208ec016919100fe0af47e59023005e39fa03fc02d096d003e006806b0492015c01683ad11ea021403f80830c5a05d418184cf001e233a041c06b00ae0924006807f0d220c2c124807f005a0104033857304760b3493487872506020c15e8869012205a420e90448123) (ReplayFast.packedGroup 6 0x8e22b8143007e0c7c382939d092e123c1e781dd07de087200ac0110012023411e8003010e002c1258073007e0014135801509420bfc00081410036125418f87050c62123c95b933706ae016c1f74015801208f4001800b049601cc0028015003600dc03283bb08fe00b200dc6c304d205e4a0640158016227c23f81ca802305bc004c00d001600fc2678011002600240a34011800a0054267800b049e13042408010802b133c002800b007e000c01184df08ae005400d802982ca08740d18954802b0164547801506322992011c00b099e13cc00180050666006400a800b007e016423f8052802b016454782fd0029008601b8403077200e200ec02500461afc01a401980b22e941cd83af14c9005e1d88020801f002c00b847f0dda003a00bc0c1001601ba00ac3191499004623f804c800b019c12480048017134c00a801100160fc4036801924c608fc07f801704c6069ca84401789a6002c00885c507e2004c00a806d0032005c55c926301fe170c2df8273016a038200cc00b00da00540088142802b002c135801307e2001a008c249001713440088019002a0fc400284d312a6002c55c94db05f200ac26589e108e6007407a925b05661e0431681190052049ca628381008a022402b4011802a000c1f8800509a60f8c2658010805708cc045824e802b0fc400283690029006601d801907e2134c0fc800b000a093c00182270062536c17c80cf04f61ea43af802b017211ac074403188ae243a00cc3e3089e0fc426981f9000a093c00182270032536c17c80cf04f61ea43af80ab01d100661f880050016134c12782270006113c0fc802f00a208cc01880b904c6018c02581650582045c25e84cb0032054c51280431659012e025836d01fa4e7407c40638132033c074875906264ae413d8ac480a30fc4002800b049e00c4131800d008e07c40838885023100c61f8800500620f54028400f801e0d6a02bc00f1105014e007832a80a3003c44e404f801e1242026c00f0ad9010600787f4807b003c3414039801e422a01bc00f212100d6007908e8063003c793402f801e421a016c00f211900a60078fba804b003c8494023801e4252010c00f2131007e00784fe803b003c84e4015801e002c0028403002a098c79389dd001e00c484890930ad20f141ea908b211a0cac13a4015801e424c30c800f0066005200cc8a702a5005e0078150802b04fc844400b8076134413580050996002c00184d313ba004617c80b129b5002e002837d09420f54010818e800f003c01c8224800b091c03480050032001c005800d001e071c01980108017003c107800d038e1ec4019879d005e1a0a003c00b003a006400a800500d20c2c11d82cd0006007c00b800f08fe001a00ec019000a01a411d801c801701a400c8015000a008c11b81a90015008e266820501ba044402c8343149a1214001401f801e01641c982c9288e04441a1808e803b007411b81a9006d007601381110a4e0d0ca2381330362115200cc06900321334135804f00d211fc2668019801e0054034830b003200742268010803b001400a8019047609ac130800f0692055418582cd06660074250806a803b12ec006820f05da007c00e84a91f361fca00fc00f004e113c46087b90a6a1c5400f802308e2182404c8a8b0b1a29da011cc1315d62f0c4288c02803f00941e0802c803b0074007800d116e062c00181a1041e009c18582ed043242f42b6807104fa0b741d089490bae185c00f81c30b6609941ef401f801e4dbc5ca87c90f961a0483487af108e0b1c46286bf0c8e16bc4fe89f90a8d0076007800d116e062c0d0802706160bb410c90bd0ada01c413e82dd1292175c00e8bc30a0a2ed200ec00f033a0d8c3e487af058e1a141ef86bf18262bac5c08a888033005411d830b000a01a400c826b09ba388400e84a100a900761a48f9b001a1134254401980d200141358003001a0684013833305da00f4227802107fd00560078005099e0bc40348015059211fc37684f500690056007811100b2133c23f86ed004500261358054800b003c002800902da010403482ed002a0e6400184cd13ee25fc4a5887b028a55040218a6a802b003c002800902da01a403a400b847600da004c00f000a0104034823b0012002c01386e70942004623f879c801701a402080050476003400780090732110400584a10886263c3ce81f701da4ef425d83a900221c24138400b93ee07a40cc807d0b6629aa004c30b059a0bb402c80091332248401380908013003c11b83b509fe0f5c8294005801a003c020800500d20024005801501ca02641f481171ce63f041dc83bf1f6e08647da401580160c14007826b001601040048213000a01a400a879d0d06516402b8edf0872020200ac691001e0d4417684bf0d2a1254a1b8015064223cc040864d00e215b41c28889048a09fc76f843d0256079200ac00f01c6246c85e85dd10e2103c157400b801e0024002804100d20c2c11d801509ba1134710868300164cd200ac00f04d608ec185821300320144341801509b90066226830a802b014c7104009800a0104034826b04c208ec266800f06160b34035830b059a000c0138351061a0ccc02680150032002452c8bc5159201dc5e140098c82002403d8b1314ae2b1c5db8471019e01f408b81810a121dd200cc003004e)) (q (ReplayFast.packedGroup 3 0x46005800f000a005c00380790021005e006800f004e0024002800b2586092c00a8007008e06ec1e7898f08aa12eca318041002e0be42d98440802312ec0084017803e005c11b400784da09ac0034015899a003a008c24f090200f2004c4d5099e0034008800b0012092c039803f029200140438003047a023400a84570046011c0f8857300362e3403280cb01de00a43cf40158016016400184f3007e0014199826b00320054012804f050e002c02a401580b22a3c17e81791499004626780110012023411e8003010e002c1258073000a05cc00a81f10286115c011801b133e2e3401b804100ca53e41dd843b0059) (q (ReplayFast.packedGroup 2 0x9c0008111001200140038015094224ec00e4003805e00d436280248003004400284570022004c0028009001e005400084a1001a000c19980170432008200bc38f059e0be4a6d81410b66105c03e8ac68003003425080010066002c01f837d00e636ac024949700ca017c03082cf15721a8418b853300b9) (ReplayFast.packedGroup 0 0x2c01f800f004e00040888009000a001c00a893b0005001e005803f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32644 : (runProg 6 (evenMask 217) (s32644,get4 s32644 0) p32644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h82 h84 h86 h88 h106 h108 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u90 := (R u26 Z1288 26)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3704,(R Z7114 u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z763 15),(R Z4733 u72 72),Z7758,(R u15 Z763 15)⟩,⟨(R u38 Z1927 38),Z5858,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6604,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z164 u20 20),Z3955,(R Z7224 u82 82),(R Z164 u20 20)⟩,⟨(R u26 Z1238 26),(R (R Z4898 u72 72) u120 120),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨(R Z3096 u44 44),Z6739,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z441 65),Z4166,(R Z7358 u110 110),(R u65 Z441 65)⟩,⟨Z1413,Z5128,Z1413,Z1413⟩,⟨Z2351,(R Z6206 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3250 127),(R Z6879 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4524 u96 96),Z7649,(R u15 Z622 15)⟩,⟨(R u106 Z1752 106),Z5611,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2570 113),Z6450,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3464,Z6999,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3760,(R Z7133 u110 110),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4762 u72 72),(R Z7791 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1943 38),Z5958,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2929 49),(R Z6640 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4018 u72 72),(R Z7245 u82 82),(R u1 Z211 1)⟩,⟨(R u26 Z1291 26),(R Z4954 u87 87),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6106,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u63 Z3127 63),(R (R Z6760 u82 82) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z496,(R Z4332 u87 87),Z7442,Z496⟩,⟨Z1479,Z5155,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6236,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z6900,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z689,Z4571,Z7672,Z689⟩,⟨Z1810,(R Z5713 u96 96),Z1810,Z1810⟩,⟨(R u113 Z2633 113),Z6487,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7032 u110 110),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3826,Z7157,(R u1 Z44 1)⟩,⟨(R u84 Z1004 84),(R Z4836 u72 72),(R Z7828 u110 110),(R u84 Z1004 84)⟩,⟨Z2016,Z6002,Z2016,Z2016⟩,⟨(R u26 Z2978 26),(R Z6694 u110 110),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z268 u22 22),Z4070,(R (R Z7268 u82 82) u110 110),(R Z268 u22 22)⟩,⟨(R u26 Z1307 26),(R Z5007 u96 96),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6139,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3195,Z6822,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),(R Z4426 u96 96),Z7581,(R u79 Z551 79)⟩,⟨(R u26 Z1512 26),(R Z5444 u87 87),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2516 49),Z6288,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3324,Z6923,Z3324,Z3324⟩⟩,⟨⟨(R Z719 u110 110),Z4634,Z7702,(R Z719 u110 110)⟩,⟨Z1837,(R (R Z5750 u96 96) u120 120),Z1837,Z1837⟩,⟨(R u84 Z2688 84),Z6540,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3596,(R Z7050 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R Z7187 u82 82),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4864 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u38 Z2041 38),(R Z6034 u82 82),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z3045 127),Z6719,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z366,(R Z4110 u120 120),Z7297,Z366⟩,⟨Z1382,Z5050,Z1382,Z1382⟩,⟨Z2300,(R Z6172 u82 82),Z2300,Z2300⟩,⟨Z3225,Z6846,Z3225,Z3225⟩⟩,⟨⟨Z594,(R Z4470 u96 96),(R Z7627 u110 110),Z594⟩,⟨(R Z1627 u24 24),(R Z5472 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z6402,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R Z6978 u110 110),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),Z4704,Z7732,(R u79 Z743 79)⟩,⟨(R u108 Z1861 108),Z5781,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2753,Z6572,Z2753,Z2753⟩,⟨Z3645,Z7095,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3722,Z7118,(R u1 Z7 1)⟩,⟨(R u15 Z767 15),(R (R Z4740 u72 72) u96 96),Z7766,(R u15 Z767 15)⟩,⟨(R u38 Z1931 38),Z5865,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2871,Z6618,Z2871,Z2871⟩⟩,⟨⟨Z176,Z3967,(R Z7228 u82 82),Z176⟩,⟨Z1261,(R (R Z4902 u72 72) u120 120),Z1261,Z1261⟩,⟨(R Z2108 u42 42),(R Z6087 u110 110),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u108 Z3107 108),Z6745,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4176,Z7369,(R u65 Z450 65)⟩,⟨(R u84 Z1440 84),(R Z5138 u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2358,(R Z6212 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z6883,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4536 u96 96),(R Z7656 u110 110),(R u79 Z645 79)⟩,⟨Z1765,(R Z5653 u96 96),Z1765,Z1765⟩,⟨(R Z2593 u82 82),Z6455,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3489,(R Z7005 u110 110),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3764,Z7138,(R u65 Z31 65)⟩,⟨Z934,(R Z4767 u72 72),Z7795,Z934⟩,⟨Z1977,Z5967,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6648,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4030 u72 72),(R Z7249 u82 82),(R u65 Z226 65)⟩,⟨(R u26 Z1295 26),(R Z4962 u87 87),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6112,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u127 Z3152 127),Z6778,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4350 u87 87),Z7452,(R Z506 u90 90)⟩,⟨Z1494,Z5183,Z1494,Z1494⟩,⟨(R Z2475 u44 44),Z6248,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3274 63),(R Z6906 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z693,(R Z4577 u120 120),Z7685,Z693⟩,⟨Z1815,(R Z5726 u96 96),Z1815,Z1815⟩,⟨Z2645,Z6495,Z2645,Z2645⟩,⟨Z3542,Z7036,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7169 u110 110),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4844 u72 72),Z7832,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2027,(R Z6015 u110 110),Z2027,Z2027⟩,⟨Z2992,(R Z6700 u110 110),Z2992,Z2992⟩⟩,⟨⟨Z300,(R Z4077 u96 96),(R (R Z7274 u82 82) u110 110),Z300⟩,⟨(R u26 Z1311 26),(R Z5011 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u108 Z2278 108),Z6146,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3199,Z6828,Z3199,Z3199⟩⟩,⟨⟨Z565,Z4440,Z7587,Z565⟩,⟨(R u86 Z1534 86),(R Z5453 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2525 113),Z6298,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R Z6942 u110 110),Z3328,Z3328⟩⟩,⟨⟨(R Z723 u110 110),Z4676,Z7709,(R Z723 u110 110)⟩,⟨Z1848,Z5763,Z1848,Z1848⟩,⟨Z2700,Z6547,Z2700,Z2700⟩,⟨Z3616,Z7057,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R Z7194 u82 82),(R u65 Z127 65)⟩,⟨(R u86 Z1112 86),(R Z4879 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u38 Z2045 38),Z6050,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z3057 127),Z6724,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4118,Z7322,(R Z377 u24 24)⟩,⟨Z1392,(R Z5054 u120 120),Z1392,Z1392⟩,⟨Z2304,(R Z6188 u82 82),Z2304,Z2304⟩,⟨(R Z3229 u110 110),Z6853,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z602,Z4494,Z7632,Z602⟩,⟨(R Z1631 u24 24),(R Z5498 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2542 49),Z6414,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z6982,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),Z4714,Z7738,(R u79 Z748 79)⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨(R u38 Z2765 38),(R Z6586 u110 110),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3661,Z7099,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3739,(R Z7124 u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),(R Z4746 u72 72),(R Z7772 u110 110),(R u79 Z791 79)⟩,⟨(R u38 Z1935 38),Z5871,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2883 u24 24),Z6623,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3980 u72 72),(R Z7235 u82 82),(R u84 Z183 84)⟩,⟨Z1280,(R Z4910 u96 96),Z1280,Z1280⟩,⟨(R u106 Z2116 106),Z6092,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u108 Z3113 108),(R Z6749 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u26 Z462 26),Z4186,Z7397,(R u26 Z462 26)⟩,⟨Z1455,(R (R Z5145 u96 96) u120 120),Z1455,Z1455⟩,⟨(R u38 Z2368 38),(R Z6222 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),Z6889,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4544 u96 96) u120 120),Z7660,(R u79 Z656 79)⟩,⟨Z1787,(R Z5662 u96 96),Z1787,Z1787⟩,⟨(R u49 Z2598 49),Z6462,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,Z7013,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,Z7145,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),(R (R Z4807 u72 72) u87 87),Z7802,(R Z941 u20 20)⟩,⟨Z2002,Z5986,Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R Z6660 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4038 u72 72) u120 120),(R Z7255 u82 82),(R u65 Z237 65)⟩,⟨(R u26 Z1299 26),(R Z4980 u96 96),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2214 u44 44),Z6126,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z6808,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4356 u87 87),Z7568,(R u15 Z524 15)⟩,⟨Z1499,Z5189,Z1499,Z1499⟩,⟨(R u108 Z2497 108),Z6264,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6910 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z702,Z4582,Z7689,Z702⟩,⟨Z1821,(R Z5741 u96 96),Z1821,Z1821⟩,⟨Z2659,(R Z6519 u110 110),Z2659,Z2659⟩,⟨Z3572,(R Z7041 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3849,(R Z7173 u82 82),(R Z87 u82 82)⟩,⟨Z1023,(R (R Z4854 u72 72) u96 96),(R Z7850 u110 110),Z1023⟩,⟨(R u38 Z2031 38),Z6022,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u106 Z3008 106),Z6706,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4084,(R (R Z7279 u82 82) u110 110),(R u15 Z309 15)⟩,⟨Z1355,(R Z5018 u120 120),Z1355,Z1355⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z6156 u110 110),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3208,(R Z6835 u110 110),Z3208,Z3208⟩⟩,⟨⟨Z579,Z4454,Z7594,Z579⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5460 u87 87) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),Z6316,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R Z6967 u110 110),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R Z4684 u120 120),Z7715,(R u15 Z730 15)⟩,⟨(R u108 Z1852 108),Z5767,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2727 113),Z6558,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,Z7067,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3882,(R Z7201 u82 82),Z139⟩,⟨(R u86 Z1122 86),(R Z4890 u72 72),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2049,Z6062,Z2049,Z2049⟩,⟨Z3068,Z6730,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4140,Z7342,(R u1 Z414 1)⟩,⟨(R u26 Z1397 26),(R Z5092 u87 87),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2338,(R Z6195 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z6861,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4506,(R Z7639 u110 110),(R u108 Z607 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5505 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6426,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3452,Z6989,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z752 79),(R Z4722 u120 120),(R Z7744 u110 110),(R u79 Z752 79)⟩,⟨Z1912,Z5824,Z1912,Z1912⟩,⟨(R (R Z2800 u102 102) u120 120),Z6594,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3675,Z7105,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3747,Z7128,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4750 u72 72),Z7779,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1939 38),Z5915,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2914 49),Z6630,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4006 u72 72) u96 96),(R Z7239 u82 82),(R u1 Z199 1)⟩,⟨(R Z1286 u90 90),(R Z4918 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6098,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3119,(R Z6754 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R Z481 u42 42),(R Z4322 u87 87),Z7423,(R Z481 u42 42)⟩,⟨Z1467,Z5151,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6227 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z6894,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4552 u96 96),Z7666,(R u79 Z660 79)⟩,⟨Z1796,(R Z5702 u120 120),Z1796,Z1796⟩,⟨(R u113 Z2622 113),Z6472,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3506,Z7019,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3794,Z7151,(R u1 Z40 1)⟩,⟨(R Z969 u87 87),(R (R Z4811 u72 72) u87 87),Z7815,(R Z969 u87 87)⟩,⟨Z2009,Z5994,Z2009,Z2009⟩,⟨Z2961,Z6671,Z2961,Z2961⟩⟩,⟨⟨Z247,(R Z4046 u72 72),(R Z7262 u82 82),Z247⟩,⟨(R u26 Z1303 26),Z4989,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨Z3175,Z6817,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),(R Z4365 u87 87),Z7576,(R u79 Z539 79)⟩,⟨Z1504,(R (R Z5432 u87 87) u96 96),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z6279 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z6916 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z709,Z4587,Z7695,Z709⟩,⟨Z1828,(R Z5746 u96 96),Z1828,Z1828⟩,⟨(R Z2672 u20 20),Z6534,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3591,(R Z7045 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R Z7181 u82 82),(R u1 Z92 1)⟩,⟨(R Z1048 u22 22),(R (R Z4858 u72 72) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2036,Z6027,Z2036,Z2036⟩,⟨(R u63 Z3025 63),Z6712,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4102,(R Z7290 u82 82),(R (R Z349 u72 72) u87 87)⟩,⟨Z1369,(R Z5033 u120 120),Z1369,Z1369⟩,⟨(R u108 Z2286 108),Z6163,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3216,Z6839,Z3216,Z3216⟩⟩,⟨⟨(R Z589 u44 44),Z4462,Z7611,(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5468 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6344,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3392,Z6972,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z4692,(R Z7728 u110 110),(R u15 Z735 15)⟩,⟨Z1857,Z5777,Z1857,Z1857⟩,⟨(R u113 Z2739 113),Z6564,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7072,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z154,Z3903,(R Z7218 u82 82),Z154⟩,⟨(R Z1153 u24 24),(R Z4894 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),Z6070,(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R Z3092 u44 44),Z6735,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4149,Z7352,(R u1 Z426 1)⟩,⟨Z1404,(R Z5101 u87 87),Z1404,Z1404⟩,⟨(R Z2344 u110 110),(R Z6200 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3244 63),Z6867,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z612,(R Z4514 u96 96),Z7643,Z612⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5598 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6444,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z6993,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z759 15),Z4729,(R Z7750 u110 110),(R u15 Z759 15)⟩,⟨(R Z1922 u102 102),Z5853,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),Z6599,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3697,Z7109,Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3706,Z7115,(R u1 Z4 1)⟩,⟨(R u15 Z764 15),(R (R Z4736 u72 72) u87 87),(R Z7763 u110 110),(R u15 Z764 15)⟩,⟨(R u38 Z1928 38),(R Z5861 u120 120),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2860,Z6607,Z2860,Z2860⟩⟩,⟨⟨(R Z165 u20 20),Z3959,(R Z7225 u82 82),(R Z165 u20 20)⟩,⟨(R u26 Z1239 26),(R Z4899 u72 72),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2104 u42 42),Z6079,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3097 u44 44),Z6740,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,Z7361,(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),Z5134,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2352,(R Z6207 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R Z6880 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4530 u96 96),Z7650,(R u15 Z630 15)⟩,⟨(R u106 Z1753 106),Z5639,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2572 113),Z6451,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,Z7000,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3761,Z7134,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4763 u72 72),(R Z7792 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1944 38),Z5959,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2930 49),Z6642,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4020 u72 72),(R Z7246 u82 82),(R u1 Z213 1)⟩,⟨(R u26 Z1292 26),(R (R Z4955 u87 87) u96 96),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6107,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6761 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4338 u87 87),Z7443,(R u106 Z498 106)⟩,⟨Z1480,Z5156,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6242,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),(R Z6901 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z690,Z4572,(R Z7682 u110 110),Z690⟩,⟨Z1812,(R (R Z5714 u96 96) u120 120),Z1812,Z1812⟩,⟨(R u113 Z2634 113),Z6488,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,(R Z7033 u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7159 u110 110),(R u1 Z45 1)⟩,⟨(R u84 Z1005 84),(R (R Z4838 u72 72) u96 96),(R Z7829 u110 110),(R u84 Z1005 84)⟩,⟨Z2019,Z6003,Z2019,Z2019⟩,⟨(R u26 Z2980 26),(R Z6695 u110 110),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u86 Z281 86),Z4072,(R Z7269 u82 82),(R u86 Z281 86)⟩,⟨(R u26 Z1308 26),(R Z5008 u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u108 Z2273 108),Z6140,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3196,(R Z6825 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),(R Z4428 u96 96),(R Z7584 u110 110),(R u79 Z555 79)⟩,⟨(R u26 Z1513 26),(R Z5450 u87 87),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2517 49),Z6290,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3325,Z6925,Z3325,Z3325⟩⟩,⟨⟨(R Z720 u110 110),(R Z4638 u120 120),Z7704,(R Z720 u110 110)⟩,⟨Z1845,(R (R Z5751 u96 96) u120 120),Z1845,Z1845⟩,⟨(R u84 Z2689 84),Z6542,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3613,(R Z7051 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R Z7190 u82 82),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4865 u72 72) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u38 Z2042 38),(R Z6035 u82 82),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z3049 127),Z6720,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4112 u120 120),Z7306,(R Z374 u24 24)⟩,⟨Z1388,(R Z5051 u120 120),Z1388,Z1388⟩,⟨Z2301,(R Z6174 u82 82),Z2301,Z2301⟩,⟨(R Z3226 u110 110),Z6847,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u108 Z595 108),Z4474,(R Z7628 u110 110),(R u108 Z595 108)⟩,⟨(R Z1628 u24 24),(R Z5495 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),Z6406,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3420,Z6979,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z744 79),Z4706,Z7733,(R u79 Z744 79)⟩,⟨(R u108 Z1862 108),Z5782,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2755,Z6574,Z2755,Z2755⟩,⟨Z3647,Z7096,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3724,Z7119,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z4741 u72 72),Z7767,(R u15 Z768 15)⟩,⟨(R u38 Z1932 38),Z5868,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2880,Z6619,Z2880,Z2880⟩⟩,⟨⟨(R u84 Z177 84),(R Z3974 u72 72),(R Z7229 u82 82),(R u84 Z177 84)⟩,⟨Z1273,(R Z4903 u72 72),Z1273,Z1273⟩,⟨(R u106 Z2110 106),(R Z6088 u110 110),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3108,Z6746,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),(R Z4178 u120 120),Z7370,(R u65 Z452 65)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5142 u96 96),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u38 Z2362 38),(R (R Z6218 u82 82) u110 110),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3257 127),(R Z6884 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4538 u96 96),Z7657,(R u79 Z646 79)⟩,⟨Z1770,(R Z5659 u96 96),Z1770,Z1770⟩,⟨Z2594,Z6456,Z2594,Z2594⟩,⟨Z3493,Z7006,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R Z7141 u110 110),(R u65 Z32 65)⟩,⟨Z935,(R (R Z4801 u72 72) u87 87),(R Z7799 u110 110),Z935⟩,⟨Z1978,Z5968,Z1978,Z1978⟩,⟨(R u113 Z2946 113),Z6650,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4032 u72 72),(R Z7250 u82 82),(R u65 Z227 65)⟩,⟨(R u26 Z1296 26),(R (R Z4963 u87 87) u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6792,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4353 u87 87),(R Z7457 u110 110),Z512⟩,⟨Z1495,Z5186,Z1495,Z1495⟩,⟨(R Z2477 u44 44),Z6255,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3291 127),(R Z6907 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z694,(R Z4578 u120 120),Z7686,Z694⟩,⟨Z1817,(R Z5738 u96 96),Z1817,Z1817⟩,⟨Z2647,Z6498,Z2647,Z2647⟩,⟨Z3555,(R Z7037 u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3831,Z7170,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4845 u72 72),(R Z7837 u110 110),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2028,(R Z6016 u110 110),Z2028,Z2028⟩,⟨(R u106 Z2997 106),Z6702,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4078 u96 96),(R Z7275 u82 82),(R u15 Z302 15)⟩,⟨(R u26 Z1314 26),Z5015,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6147,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3200,Z6829,Z3200,Z3200⟩⟩,⟨⟨Z567,Z4446,Z7588,Z567⟩,⟨(R u86 Z1535 86),(R (R Z5454 u87 87) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2526 113),Z6310,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,Z6959,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),Z4678,Z7710,(R u15 Z726 15)⟩,⟨(R u108 Z1849 108),Z5764,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2706 49),(R Z6554 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,Z7058,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R (R Z7198 u82 82) u110 110),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4880 u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u38 Z2046 38),Z6054,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3061 127),(R Z6727 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4120,Z7330,(R Z378 u24 24)⟩,⟨Z1393,(R Z5055 u120 120),Z1393,Z1393⟩,⟨Z2314,(R Z6190 u82 82),Z2314,Z2314⟩,⟨(R u63 Z3233 63),Z6854,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z603,Z4498,Z7633,Z603⟩,⟨Z1659,(R Z5499 u87 87),Z1659,Z1659⟩,⟨(R u49 Z2543 49),Z6416,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z6984,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),Z4716,Z7739,(R u79 Z749 79)⟩,⟨(R u38 Z1873 38),(R Z5786 u120 120),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),(R Z6587 u110 110),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3665,Z7100,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,Z7125,(R u65 Z20 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4747 u72 72),Z7773,(R (R Z810 u72 72) u96 96)⟩,⟨(R u38 Z1936 38),(R Z5872 u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2884 u24 24),Z6624,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z3990 u72 72) u87 87),(R Z7236 u82 82),(R u84 Z187 84)⟩,⟨(R Z1282 u90 90),Z4911,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,Z6094,Z2135,Z2135⟩,⟨(R u108 Z3114 108),(R Z6751 u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u26 Z465 26),Z4188,Z7411,(R u26 Z465 26)⟩,⟨Z1456,(R Z5146 u96 96),Z1456,Z1456⟩,⟨(R Z2371 u42 42),(R Z6223 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3263 127),Z6890,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4546 u96 96),(R Z7663 u110 110),(R u79 Z657 79)⟩,⟨Z1788,Z5666,Z1788,Z1788⟩,⟨(R u49 Z2609 49),Z6463,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3500,Z7014,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R Z7148 u110 110),(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R (R Z4808 u72 72) u87 87),(R Z7812 u110 110),(R u84 Z951 84)⟩,⟨Z2004,Z5988,Z2004,Z2004⟩,⟨(R u113 Z2955 113),Z6667,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4040 u72 72) u120 120),(R Z7256 u82 82),(R u65 Z238 65)⟩,⟨(R u26 Z1300 26),Z4981,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 Z2217 108),Z6127,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z6809,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4358 u87 87) u120 120),Z7569,(R u15 Z529 15)⟩,⟨Z1500,(R Z5190 u120 120),Z1500,Z1500⟩,⟨(R u108 Z2498 108),Z6267,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3317,(R (R Z6913 u82 82) u110 110),Z3317,Z3317⟩⟩,⟨⟨Z703,Z4584,Z7690,Z703⟩,⟨Z1822,(R Z5743 u96 96),Z1822,Z1822⟩,⟨Z2664,Z6522,Z2664,Z2664⟩,⟨Z3575,(R Z7042 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3854,(R Z7177 u82 82),(R u1 Z89 1)⟩,⟨Z1037,(R (R Z4855 u72 72) u96 96),(R Z7851 u110 110),Z1037⟩,⟨(R u38 Z2032 38),Z6023,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z3013 u90 90),Z6707,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4092,(R (R Z7287 u82 82) u110 110),(R u15 Z320 15)⟩,⟨Z1356,Z5019,Z1356,Z1356⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6158,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3210,Z6836,Z3210,Z3210⟩⟩,⟨⟨Z586,Z4456,Z7596,Z586⟩,⟨Z1553,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1553,Z1553⟩,⟨(R u113 Z2530 113),Z6328,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6969,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),Z4686,Z7716,(R u15 Z731 15)⟩,⟨(R u108 Z1853 108),Z5774,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2731 113),Z6559,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,Z7069,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R Z7215 u82 82),Z141⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4891 u72 72) u120 120),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2050,Z6063,Z2050,Z2050⟩,⟨Z3071,(R Z6731 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4142,Z7343,(R u1 Z415 1)⟩,⟨(R u26 Z1398 26),(R Z5098 u87 87),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2341,(R Z6196 u82 82),Z2341,Z2341⟩,⟨(R u63 Z3238 63),Z6862,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4508,Z7640,(R u108 Z609 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5506 u87 87) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6436 u110 110),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3454,Z6990,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z754 79),(R Z4724 u120 120),Z7745,(R u79 Z754 79)⟩,⟨(R Z1918 u102 102),Z5826,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6595,Z2806,Z2806⟩,⟨Z3680,Z7106,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,Z7129,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4753 u72 72) u87 87),Z7780,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1940 38),Z5918,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2920 49),Z6631,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4008 u72 72) u96 96),(R Z7240 u82 82),(R u1 Z200 1)⟩,⟨Z1287,Z4919,Z1287,Z1287⟩,⟨(R u106 Z2170 106),Z6099,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3124,(R Z6755 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z486,(R (R Z4326 u87 87) u96 96),Z7424,Z486⟩,⟨Z1470,Z5152,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z6897 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z671,Z4560,(R Z7669 u110 110),Z671⟩,⟨Z1797,Z5707,Z1797,Z1797⟩,⟨(R u113 Z2623 113),(R Z6478 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,Z7020,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3799,(R Z7154 u110 110),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4812 u72 72) u87 87),Z7816,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2010,Z5995,Z2010,Z2010⟩,⟨Z2965,(R Z6690 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z249,Z4052,(R Z7263 u82 82),Z249⟩,⟨(R u26 Z1304 26),(R Z4991 u96 96),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6135,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3177,Z6818,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),(R Z4366 u87 87),Z7577,(R u79 Z543 79)⟩,⟨(R u26 Z1506 26),(R (R Z5440 u87 87) u120 120),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2511 49),(R Z6280 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,Z6919,Z3321,Z3321⟩⟩,⟨⟨Z711,Z4588,Z7696,Z711⟩,⟨Z1830,(R (R Z5747 u96 96) u120 120),Z1830,Z1830⟩,⟨(R Z2673 u20 20),Z6535,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3593,(R Z7046 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3862,(R (R Z7184 u82 82) u110 110),(R u1 Z102 1)⟩,⟨(R u86 Z1057 86),(R Z4860 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2037,Z6030,Z2037,Z2037⟩,⟨(R u63 Z3030 63),Z6713,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z354,Z4104,(R Z7291 u82 82),Z354⟩,⟨Z1370,Z5042,Z1370,Z1370⟩,⟨(R u108 Z2287 108),Z6164,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3218,Z6841,Z3218,Z3218⟩⟩,⟨⟨(R Z590 u44 44),Z4464,Z7616,(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5469 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6346,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,Z6973,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z737 15),Z4696,(R Z7729 u110 110),(R u15 Z737 15)⟩,⟨(R u108 Z1858 108),Z5778,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2743 113),Z6566,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,(R Z7078 u110 110),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,(R Z3915 u87 87),(R Z7219 u82 82),Z156⟩,⟨(R Z1154 u24 24),(R (R Z4895 u72 72) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),Z6072,(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3093,Z6736,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4150,Z7353,(R u65 Z434 65)⟩,⟨(R u26 Z1406 26),(R Z5116 u96 96),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R Z2345 u110 110),(R Z6202 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u63 Z3247 63),Z6868,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z618,(R Z4515 u96 96),Z7644,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6445,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,Z6994,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z760 15),Z4730,Z7751,(R u15 Z760 15)⟩,⟨Z1923,(R Z5854 u120 120),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6600,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,Z7110,Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3716,Z7116,(R u1 Z5 1)⟩,⟨(R u15 Z765 15),(R Z4738 u72 72),(R Z7764 u110 110),(R u15 Z765 15)⟩,⟨(R u38 Z1929 38),(R Z5863 u120 120),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2865,(R Z6615 u110 110),Z2865,Z2865⟩⟩,⟨⟨(R Z167 u20 20),(R Z3963 u120 120),(R Z7226 u82 82),(R Z167 u20 20)⟩,⟨(R u26 Z1245 26),(R Z4900 u72 72),(R u26 Z1245 26),(R u26 Z1245 26)⟩,⟨(R Z2105 u42 42),Z6080,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3099,Z6741,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R Z7366 u110 110),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5135 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u38 Z2356 38),(R Z6208 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3253 127),Z6881,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4532 u96 96),Z7651,(R u15 Z634 15)⟩,⟨(R u106 Z1758 106),Z5648,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2573 113),Z6452,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,Z7001,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3762,Z7135,(R u65 Z29 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4764 u72 72),(R Z7793 u110 110),(R (R Z887 u20 20) u22 22)⟩,⟨(R u38 Z1945 38),(R Z5962 u82 82),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u49 Z2932 49),Z6643,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4026 u72 72),(R Z7247 u82 82),(R u65 Z221 65)⟩,⟨(R u26 Z1293 26),(R Z4956 u87 87),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6108,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3140 63),(R Z6762 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4346 u87 87),Z7446,(R u106 Z500 106)⟩,⟨Z1490,(R Z5169 u120 120),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R Z6904 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z691,Z4574,(R Z7683 u110 110),Z691⟩,⟨Z1813,(R Z5715 u96 96),Z1813,Z1813⟩,⟨(R u113 Z2635 113),Z6490,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7034,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,(R Z7167 u110 110),(R u65 Z62 65)⟩,⟨(R u84 Z1006 84),(R Z4839 u72 72),Z7830,(R u84 Z1006 84)⟩,⟨Z2024,Z6007,Z2024,Z2024⟩,⟨(R u26 Z2983 26),(R Z6696 u110 110),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u86 Z290 86),Z4074,(R Z7270 u82 82),(R u86 Z290 86)⟩,⟨(R u26 Z1309 26),(R (R Z5009 u96 96) u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u108 Z2276 108),Z6142,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3197,Z6826,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4430,Z7585,(R u79 Z556 79)⟩,⟨Z1516,(R (R Z5451 u87 87) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2518 49),Z6291,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z6928 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R Z721 u110 110),Z4646,Z7705,(R Z721 u110 110)⟩,⟨(R u108 Z1846 108),(R Z5752 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u84 Z2693 84),Z6543,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3614,(R Z7052 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R Z7191 u82 82),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4866 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u38 Z2043 38),(R Z6036 u82 82),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z3051 127),Z6721,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z375,Z4114,Z7320,Z375⟩,⟨Z1389,Z5052,Z1389,Z1389⟩,⟨Z2302,(R Z6182 u82 82),Z2302,Z2302⟩,⟨(R Z3227 u110 110),Z6848,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u108 Z600 108),Z4482,(R Z7629 u110 110),(R u108 Z600 108)⟩,⟨Z1629,(R (R Z5496 u87 87) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2540 113),Z6407,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,Z6980,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),(R Z4710 u120 120),Z7734,(R u79 Z745 79)⟩,⟨(R u108 Z1864 108),(R Z5783 u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u38 Z2756 38),Z6575,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3649,Z7097,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3733,Z7120,(R u1 Z12 1)⟩,⟨(R u79 Z785 79),(R Z4743 u72 72),Z7768,(R u79 Z785 79)⟩,⟨(R u38 Z1933 38),(R Z5869 u120 120),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2881 u24 24),Z6620,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u84 Z181 84),(R Z3976 u72 72),(R Z7231 u82 82),(R u84 Z181 84)⟩,⟨Z1274,(R Z4906 u87 87),Z1274,Z1274⟩,⟨(R u106 Z2113 106),Z6090,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u108 Z3109 108),Z6747,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z455,Z4182,(R Z7379 u110 110),Z455⟩,⟨Z1447,(R Z5143 u96 96),Z1447,Z1447⟩,⟨(R u38 Z2363 38),(R (R Z6219 u82 82) u110 110),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3259 127),Z6885,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4540 u96 96),Z7658,(R u79 Z647 79)⟩,⟨Z1785,(R (R Z5660 u96 96) u120 120),Z1785,Z1785⟩,⟨(R u49 Z2596 49),Z6459,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3495,Z7009,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,Z7142,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7800,(R Z938 u20 20)⟩,⟨Z1989,Z5978,Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6651,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4034 u72 72),(R (R Z7253 u82 82) u110 110),(R u65 Z232 65)⟩,⟨(R u26 Z1297 26),(R Z4964 u87 87),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2203,Z6119,Z2203,Z2203⟩,⟨(R u127 Z3154 127),Z6806,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4354 u87 87),Z7487,(R u15 Z518 15)⟩,⟨Z1496,(R Z5187 u120 120),Z1496,Z1496⟩,⟨Z2478,Z6256,Z2478,Z2478⟩,⟨(R u127 Z3293 127),(R Z6908 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z695,(R Z4579 u120 120),Z7687,Z695⟩,⟨Z1818,(R Z5739 u96 96),Z1818,Z1818⟩,⟨Z2652,Z6503,Z2652,Z2652⟩,⟨Z3563,(R Z7038 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3832,Z7171,(R u65 Z68 65)⟩,⟨(R u84 Z1016 84),(R (R Z4849 u72 72) u96 96),(R Z7839 u110 110),(R u84 Z1016 84)⟩,⟨Z2029,Z6018,Z2029,Z2029⟩,⟨Z3002,Z6703,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z305 15),(R Z4080 u96 96),(R Z7276 u82 82),(R u15 Z305 15)⟩,⟨Z1341,Z5016,Z1341,Z1341⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z6154 u110 110),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3201,Z6830,Z3201,Z3201⟩⟩,⟨⟨Z573,Z4450,Z7590,Z573⟩,⟨Z1536,(R (R Z5458 u87 87) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2527 113),Z6311,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z6960,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),Z4680,Z7711,(R u15 Z727 15)⟩,⟨Z1850,(R Z5765 u120 120),Z1850,Z1850⟩,⟨(R u49 Z2707 49),(R Z6555 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R Z7064 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R Z7199 u82 82),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4881 u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2047,Z6058,Z2047,Z2047⟩,⟨(R u127 Z3062 127),Z6728,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4130 u87 87),Z7331,(R Z379 u24 24)⟩,⟨Z1394,Z5056,Z1394,Z1394⟩,⟨Z2315,(R Z6191 u82 82),Z2315,Z2315⟩,⟨(R u63 Z3234 63),Z6855,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4500,Z7634,(R u108 Z604 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5503 u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6418,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3439,Z6985,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z750 79),Z4718,Z7740,(R u79 Z750 79)⟩,⟨Z1897,(R Z5787 u120 120),Z1897,Z1897⟩,⟨(R u86 Z2788 86),(R Z6588 u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3668,(R Z7103 u110 110),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3745,Z7126,(R u65 Z21 65)⟩,⟨Z811,(R (R Z4748 u72 72) u120 120),Z7774,Z811⟩,⟨(R u38 Z1937 38),(R Z5886 u82 82),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R Z2885 u24 24),Z6626,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z189 u72 72),(R Z3998 u72 72),(R Z7237 u82 82),(R Z189 u72 72)⟩,⟨(R Z1283 u90 90),Z4916,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6095,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6752 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z470,(R Z4318 u87 87),Z7412,Z470⟩,⟨Z1464,(R Z5147 u96 96),Z1464,Z1464⟩,⟨Z2401,(R Z6224 u82 82),Z2401,Z2401⟩,⟨Z3264,Z6891,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4548 u96 96),Z7664,(R u79 Z658 79)⟩,⟨Z1789,Z5668,Z1789,Z1789⟩,⟨(R u49 Z2610 49),Z6466,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3501,Z7015,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7149,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R (R Z4809 u72 72) u87 87),(R Z7813 u110 110),(R u84 Z952 84)⟩,⟨Z2006,Z5990,Z2006,Z2006⟩,⟨(R u113 Z2956 113),Z6668,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4042 u72 72),(R Z7258 u82 82),(R u65 Z239 65)⟩,⟨(R u26 Z1301 26),Z4987,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 Z2223 108),Z6130,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),Z6815,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4362 u87 87),Z7571,(R u15 Z530 15)⟩,⟨(R u26 Z1501 26),(R Z5191 u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2504 u110 110),Z6268,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3318,(R Z6914 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4585,(R Z7693 u110 110),Z705⟩,⟨Z1824,(R (R Z5744 u96 96) u120 120),Z1824,Z1824⟩,⟨(R Z2670 u20 20),Z6527,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3579,(R Z7043 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R Z7178 u82 82),(R u1 Z90 1)⟩,⟨Z1038,(R (R (R Z4856 u72 72) u96 96) u120 120),Z7852,Z1038⟩,⟨(R u38 Z2033 38),Z6024,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3018,Z6710,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z4098,(R (R Z7288 u82 82) u110 110),(R u79 Z341 79)⟩,⟨Z1361,Z5020,Z1361,Z1361⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6159,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3212,Z6837,Z3212,Z3212⟩⟩,⟨⟨(R Z587 u44 44),(R Z4458 u120 120),Z7602,(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5462 u87 87) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6336 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,Z6970,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),Z4688,Z7717,(R u15 Z732 15)⟩,⟨(R u108 Z1855 108),Z5775,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2732 113),Z6562,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,Z7070,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,Z3886,(R Z7216 u82 82),Z146⟩,⟨Z1141,(R Z4892 u72 72),Z1141,Z1141⟩,⟨Z2061,Z6064,Z2061,Z2061⟩,⟨Z3082,Z6732,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z423 1),(R Z4146 u96 96),Z7344,(R u1 Z423 1)⟩,⟨Z1400,(R (R Z5099 u87 87) u120 120),Z1400,Z1400⟩,⟨(R Z2342 u110 110),(R Z6198 u82 82),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3241 63),(R Z6865 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4510,Z7641,(R u108 Z610 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5507 u87 87) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6438,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3455,Z6991,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z757 79),(R Z4726 u120 120),Z7746,(R u79 Z757 79)⟩,⟨(R Z1919 u102 102),(R Z5832 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6596,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,Z7107,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7130,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4757 u72 72) u96 96),Z7781,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1941 38),Z5954,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2921 49),(R Z6638 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4010 u72 72),(R Z7241 u82 82),(R u1 Z201 1)⟩,⟨(R u26 Z1289 26),Z4920,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u106 Z2171 106),(R Z6102 u82 82),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3125 63),(R Z6756 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4328 u87 87) u96 96),(R Z7430 u110 110),(R u106 Z489 106)⟩,⟨Z1471,Z5153,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),Z6898,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z678,Z4566,Z7670,Z678⟩,⟨Z1798,(R Z5711 u96 96),Z1798,Z1798⟩,⟨(R u113 Z2624 113),Z6483,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,Z7021,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3800,Z7155,(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4827 u72 72) u96 96),Z7817,(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2013,Z5996,Z2013,Z2013⟩,⟨Z2966,(R Z6691 u110 110),Z2966,Z2966⟩⟩,⟨⟨Z258,(R Z4062 u87 87),(R Z7264 u82 82),Z258⟩,⟨(R u26 Z1305 26),Z4998,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6136,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z544 79),(R Z4367 u87 87),Z7578,(R u79 Z544 79)⟩,⟨(R u26 Z1507 26),(R Z5441 u87 87),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2514 49),Z6283,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3322,Z6921,Z3322,Z3322⟩⟩,⟨⟨Z714,Z4628,Z7698,Z714⟩,⟨Z1831,(R Z5748 u96 96),Z1831,Z1831⟩,⟨(R u84 Z2682 84),Z6536,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3594,(R Z7047 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,(R Z7185 u82 82),(R u1 Z104 1)⟩,⟨(R u86 Z1058 86),(R Z4862 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2038,Z6031,Z2038,Z2038⟩,⟨(R u63 Z3031 63),(R Z6714 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z360,Z4106,(R Z7292 u82 82),Z360⟩,⟨Z1371,Z5043,Z1371,Z1371⟩,⟨(R u108 Z2293 108),Z6166,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3221,(R Z6844 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R Z591 u44 44),Z4466,Z7617,(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5470 u87 87) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6347,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z6974,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),(R Z4698 u120 120),Z7730,(R u15 Z741 15)⟩,⟨(R u108 Z1859 108),Z5779,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2745 113),Z6567,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3642,Z7079,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z159,Z3923,(R Z7220 u82 82),Z159⟩,⟨Z1235,(R Z4896 u72 72),Z1235,Z1235⟩,⟨(R (R Z2081 u72 72) u120 120),Z6074,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R Z3094 u44 44),Z6737,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4151,Z7354,(R u65 Z437 65)⟩,⟨(R u26 Z1407 26),Z5125,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2347,(R Z6203 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3248 127),Z6871,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4516 u96 96),Z7645,(R u15 Z619 15)⟩,⟨Z1712,(R (R Z5605 u96 96) u120 120),Z1712,Z1712⟩,⟨(R u113 Z2568 113),Z6446,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3462,(R Z6997 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z761 15),Z4731,Z7752,(R u15 Z761 15)⟩,⟨(R u38 Z1925 38),Z5855,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2846 127),Z6602,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3701,Z7111,Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,Z7117,(R u1 Z6 1)⟩,⟨(R u15 Z766 15),(R Z4739 u72 72),(R Z7765 u110 110),(R u15 Z766 15)⟩,⟨(R u38 Z1930 38),Z5864,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2870,(R Z6616 u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u84 Z175 84),Z3966,(R Z7227 u82 82),(R u84 Z175 84)⟩,⟨Z1247,(R (R Z4901 u72 72) u120 120),Z1247,Z1247⟩,⟨(R Z2107 u42 42),(R Z6086 u110 110),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u108 Z3105 108),(R Z6744 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4174,Z7368,(R u65 Z449 65)⟩,⟨Z1430,Z5137,Z1430,Z1430⟩,⟨(R u38 Z2357 38),(R Z6211 u82 82),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3254 127),Z6882,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z643,(R Z4534 u96 96),Z7653,Z643⟩,⟨(R Z1761 u102 102),(R Z5650 u120 120),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2575 113),Z6454,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,Z7002,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3763,Z7136,(R u65 Z30 65)⟩,⟨Z917,(R (R Z4765 u72 72) u120 120),Z7794,Z917⟩,⟨(R u38 Z1950 38),(R Z5964 u82 82),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2940 113),Z6647,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4028 u72 72),(R Z7248 u82 82),(R u65 Z225 65)⟩,⟨(R u26 Z1294 26),(R Z4961 u87 87),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 Z2182 106),Z6110,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3151 127),(R Z6763 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4348 u87 87),Z7450,(R u106 Z503 106)⟩,⟨Z1492,Z5179,Z1492,Z1492⟩,⟨Z2454,Z6246,Z2454,Z2454⟩,⟨(R u63 Z3273 63),(R Z6905 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z692,Z4576,(R Z7684 u110 110),Z692⟩,⟨Z1814,(R Z5716 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2636 113),Z6494,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,Z7035,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7168 u110 110),(R u65 Z63 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4843 u72 72),Z7831,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2025,(R Z6014 u110 110),Z2025,Z2025⟩,⟨(R Z2986 u42 42),(R Z6699 u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4076,(R Z7271 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1310 26),(R Z5010 u96 96),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u108 Z2277 108),Z6143,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3198,Z6827,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),Z4432,Z7586,(R u79 Z557 79)⟩,⟨(R u26 Z1519 26),(R Z5452 u87 87),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,Z6931,Z3327,Z3327⟩⟩,⟨⟨(R Z722 u110 110),Z4674,(R Z7708 u110 110),(R Z722 u110 110)⟩,⟨Z1847,Z5762,Z1847,Z1847⟩,⟨(R Z2694 u120 120),Z6546,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3615,Z7055,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R Z7192 u82 82),(R u65 Z126 65)⟩,⟨(R u86 Z1111 86),(R Z4867 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u38 Z2044 38),Z6040,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z3056 127),Z6722,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4116,Z7321,(R Z376 u24 24)⟩,⟨Z1390,Z5053,Z1390,Z1390⟩,⟨Z2303,(R Z6186 u82 82),Z2303,Z2303⟩,⟨(R Z3228 u110 110),Z6849,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u108 Z601 108),Z4490,Z7631,(R u108 Z601 108)⟩,⟨(R Z1630 u24 24),(R Z5497 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,Z6410,Z2541,Z2541⟩,⟨Z3433,Z6981,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z747 79),(R Z4712 u120 120),(R Z7737 u110 110),(R u79 Z747 79)⟩,⟨Z1867,Z5784,Z1867,Z1867⟩,⟨Z2764,Z6580,Z2764,Z2764⟩,⟨Z3651,Z7098,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7121,(R u1 Z18 1)⟩,⟨(R u79 Z788 79),(R Z4745 u72 72),Z7769,(R u79 Z788 79)⟩,⟨(R u38 Z1934 38),(R Z5870 u120 120),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2882 u24 24),Z6622,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z182,(R Z3978 u72 72),(R (R Z7234 u82 82) u110 110),Z182⟩,⟨Z1277,Z4908,Z1277,Z1277⟩,⟨(R u106 Z2115 106),Z6091,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u108 Z3111 108),(R Z6748 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z459,Z4184,Z7382,Z459⟩,⟨Z1452,(R Z5144 u96 96),Z1452,Z1452⟩,⟨Z2364,(R (R Z6220 u82 82) u110 110),Z2364,Z2364⟩,⟨(R u127 Z3260 127),Z6888,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4542 u96 96) u120 120),Z7659,(R u79 Z648 79)⟩,⟨Z1786,(R Z5661 u96 96),Z1786,Z1786⟩,⟨(R u49 Z2597 49),Z6460,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R Z7012 u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3769,Z7144,Z35⟩,⟨(R Z940 u20 20),(R (R Z4803 u72 72) u87 87),Z7801,(R Z940 u20 20)⟩,⟨Z2001,Z5983,Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R Z6659 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4036 u72 72),(R Z7254 u82 82),(R u65 Z233 65)⟩,⟨(R u26 Z1298 26),(R Z4965 u87 87),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2212 u44 44),Z6122,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z6807,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4355 u87 87),Z7567,(R u15 Z519 15)⟩,⟨Z1497,Z5188,Z1497,Z1497⟩,⟨(R Z2479 u44 44),Z6260,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3296 127),(R Z6909 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z697,(R Z4580 u120 120),Z7688,Z697⟩,⟨Z1819,(R (R Z5740 u96 96) u120 120),Z1819,Z1819⟩,⟨Z2653,Z6507,Z2653,Z2653⟩,⟨Z3566,(R Z7040 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,Z7172,(R u65 Z70 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4853 u72 72) u96 96),(R Z7849 u110 110),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2030,Z6019,Z2030,Z2030⟩,⟨(R u106 Z3003 106),Z6704,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4082,(R Z7277 u82 82),(R u15 Z308 15)⟩,⟨Z1349,Z5017,Z1349,Z1349⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z6155 u110 110),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3203,Z6832,Z3203,Z3203⟩⟩,⟨⟨Z576,Z4452,(R Z7593 u110 110),Z576⟩,⟨(R u86 Z1546 86),(R (R Z5459 u87 87) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2528 113),Z6312,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,Z6964,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),(R Z4682 u120 120),(R Z7714 u110 110),(R u15 Z728 15)⟩,⟨Z1851,Z5766,Z1851,Z1851⟩,⟨(R u49 Z2719 49),(R Z6556 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,Z7066,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R Z7200 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4889 u72 72),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2048,Z6059,Z2048,Z2048⟩,⟨(R u127 Z3063 127),Z6729,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4138,Z7332,Z406⟩,⟨(R u26 Z1395 26),(R (R Z5091 u87 87) u96 96),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2319,(R Z6194 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3235 63),Z6860,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4502 u120 120),Z7636,(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5504 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),Z6422,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3445,(R Z6988 u110 110),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z751 79),Z4720,Z7741,(R u79 Z751 79)⟩,⟨Z1911,Z5788,Z1911,Z1911⟩,⟨(R u86 Z2797 86),Z6591,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3672,Z7104,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3746,Z7127,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4749 u72 72),(R Z7778 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1938 38),Z5890,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2912,Z6627,Z2912,Z2912⟩⟩,⟨⟨Z194,(R Z4002 u72 72),(R Z7238 u82 82),Z194⟩,⟨(R Z1285 u90 90),Z4917,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6096,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u108 Z3117 108),(R Z6753 u82 82),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4320 u87 87),Z7422,(R u26 Z471 26)⟩,⟨Z1465,Z5149,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z6893,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4550 u96 96),Z7665,(R u79 Z659 79)⟩,⟨Z1791,Z5671,Z1791,Z1791⟩,⟨(R u113 Z2621 113),Z6467,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R Z7018 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,Z7150,(R u1 Z39 1)⟩,⟨Z963,(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z7814 u110 110),Z963⟩,⟨Z2007,Z5991,Z2007,Z2007⟩,⟨(R u113 Z2958 113),Z6670,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z244,(R Z4044 u72 72),(R (R Z7261 u82 82) u110 110),Z244⟩,⟨(R u26 Z1302 26),(R Z4988 u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2224 108),Z6131,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),Z6816,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4364 u87 87),(R Z7574 u110 110),(R u15 Z531 15)⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6272,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,(R Z6915 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z708,Z4586,Z7694,Z708⟩,⟨Z1825,(R Z5745 u96 96),Z1825,Z1825⟩,⟨(R Z2671 u20 20),Z6531,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3589,(R Z7044 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R Z7179 u82 82),(R u1 Z91 1)⟩,⟨(R Z1046 u22 22),(R (R Z4857 u72 72) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z2034 38),Z6026,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3024 63),Z6711,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4100,(R (R Z7289 u82 82) u110 110),(R u79 Z344 79)⟩,⟨Z1364,Z5030,Z1364,Z1364⟩,⟨(R u108 Z2285 108),Z6162,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3214,Z6838,Z3214,Z3214⟩⟩,⟨⟨(R Z588 u44 44),(R Z4460 u120 120),Z7604,(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5463 u87 87) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6343,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z6971,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z734 15),Z4690,(R Z7727 u110 110),(R u15 Z734 15)⟩,⟨Z1856,(R Z5776 u120 120),Z1856,Z1856⟩,⟨(R u113 Z2738 113),Z6563,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7071,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z152,(R Z3895 u72 72),(R Z7217 u82 82),Z152⟩,⟨Z1142,(R Z4893 u72 72),Z1142,Z1142⟩,⟨(R (R Z2078 u72 72) u102 102),Z6068,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨Z3086,Z6733,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z424 1),(R Z4148 u96 96),Z7351,(R u1 Z424 1)⟩,⟨Z1401,(R Z5100 u87 87),Z1401,Z1401⟩,⟨(R Z2343 u110 110),(R Z6199 u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3242 63),Z6866,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4513 u96 96),Z7642,(R u108 Z611 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5508 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6442,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,Z6992,Z3456,Z3456⟩⟩,⟨⟨Z758,(R Z4728 u120 120),Z7747,Z758⟩,⟨(R Z1920 u102 102),(R Z5835 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6598,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3688,Z7108,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7131,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4758 u72 72),(R Z7783 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1942 38),Z5955,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2927 49),(R Z6639 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4012 u72 72),(R (R Z7244 u82 82) u110 110),(R u1 Z206 1)⟩,⟨(R u26 Z1290 26),(R Z4953 u87 87),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u106 Z2172 106),(R Z6103 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3126 63),(R Z6757 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4330 u87 87),Z7433,(R u106 Z492 106)⟩,⟨Z1478,(R Z5154 u120 120),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6231 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z6899,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z688,Z4568,Z7671,Z688⟩,⟨Z1808,(R Z5712 u96 96),Z1808,Z1808⟩,⟨(R u113 Z2632 113),Z6486,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z7031 u110 110),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,Z7156,(R u1 Z43 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4833 u72 72),(R Z7827 u110 110),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2015,Z5999,Z2015,Z2015⟩,⟨(R u26 Z2969 26),(R Z6692 u110 110),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4064 u87 87),(R Z7265 u82 82),(R u38 Z262 38)⟩,⟨(R u26 Z1306 26),(R Z5002 u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6138,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3194,Z6820,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4422,Z7579,(R u79 Z550 79)⟩,⟨Z1510,(R (R Z5443 u87 87) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6287,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,Z6922,Z3323,Z3323⟩⟩,⟨⟨Z718,Z4630,(R Z7701 u110 110),Z718⟩,⟨Z1834,(R Z5749 u96 96),Z1834,Z1834⟩,⟨(R u84 Z2683 84),Z6539,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3595,(R (R Z7049 u82 82) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R Z7186 u82 82),(R u65 Z115 65)⟩,⟨(R Z1075 u87 87),(R Z4863 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2040,Z6032,Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z6718,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z364,Z4108,Z7296,Z364⟩,⟨Z1381,Z5047,Z1381,Z1381⟩,⟨Z2295,(R Z6170 u82 82),Z2295,Z2295⟩,⟨(R Z3224 u110 110),Z6845,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z593,Z4468,Z7622,Z593⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5471 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6348,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,Z6975,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),Z4702,Z7731,(R u79 Z742 79)⟩,⟨Z1860,(R Z5780 u120 120),Z1860,Z1860⟩,⟨Z2750,Z6570,Z2750,Z2750⟩,⟨Z3644,Z7081,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3931 u96 96),(R (R Z7223 u82 82) u110 110),(R Z162 u20 20)⟩,⟨(R u26 Z1236 26),(R Z4897 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z6075,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R Z3095 u44 44),Z6738,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4158,Z7355,(R u65 Z440 65)⟩,⟨(R u26 Z1410 26),(R Z5127 u96 96),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u38 Z2350 38),(R Z6204 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3249 127),(R Z6878 u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4522 u96 96),(R Z7648 u110 110),(R u15 Z621 15)⟩,⟨(R Z1736 u42 42),(R Z5606 u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2569 113),Z6447,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,Z6998,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),Z4732,Z7753,(R u15 Z762 15)⟩,⟨(R u38 Z1926 38),(R Z5857 u120 120),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2849 127),Z6603,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,Z7112,Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32644 ok32644)
