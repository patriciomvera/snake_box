import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
private def s33470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 738671707312914452) (lf 57349)) (node (lf 15100813465) (lf 1135014320695902262) (lf 15100813465) (lf 15100813465)) (node (lf 6107553867) (lf 8264925065921484406828) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 105014769532970) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3473751) (lf 909817289648930852) (lf 5033517067)) (node (lf 57728185999369) (lf 783718697226534928) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 7896161339924160348238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 129757338239044) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 117660831105059) (lf 1098979471933341752) (lf 83418980732527781374738436)) (node (lf 385065) (lf 8043483061248158040088) (lf 385065) (lf 385065)) (node (lf 121510733373595) (lf 14966128648) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615723) (lf 666609712007053320) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 774711505823563816) (lf 12550627467) (lf 12550627467)) (node (lf 3825655833) (lf 9297933718055750565916) (lf 3825655833) (lf 3825655833)) (node (lf 843877) (lf 945837291984273428) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 134148204068872) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597575) (lf 3506487) (lf 828743702276407316) (lf 1597575)) (node (lf 10773348923200854310916) (lf 1135020368882270286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730061) (lf 9150512896649229615148) (lf 5033730061) (lf 5033730061)) (node (lf 132507057873069) (lf 122607492448306) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005381) (lf 3539297) (lf 945846088681275428) (lf 3020005381)) (node (lf 96218878664843) (lf 963864884028997648) (lf 96218878664843) (lf 96218878664843)) (node (lf 14295916693) (lf 8265123247394833252438) (lf 14295916693) (lf 14295916693)) (node (lf 13724936103172250566740) (lf 129755190755398) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295408773) (lf 102265520603152) (lf 111055641034820) (lf 14295408773)) (node (lf 63225878470707) (lf 6862963498122637312024) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241869853) (lf 860285394758287372) (lf 6241869853) (lf 6241869853)) (node (lf 70926889558125) (lf 1062930883167813640) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361557) (lf 1080956280485314600) (lf 10537361557) (lf 10537361557)) (node (lf 16711622825) (lf 9150666010240467468316) (lf 16711622825) (lf 16711622825)) (node (lf 1925315) (lf 1004400584444756004) (lf 1925315) (lf 1925315)) (node (lf 1157563659344281824) (lf 8117306059743079727116) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 8707773011286746021908) (lf 4630683653)) (node (lf 100617059377319) (lf 1135026965952036954) (lf 100617059377319) (lf 100617059377319)) (node (lf 16040714443) (lf 8264961095818015064110) (lf 16040714443) (lf 16040714443)) (node (lf 7449960495) (lf 101161445670968) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301723143) (lf 3441009) (lf 1062940778773151782) (lf 5301723143)) (node (lf 59926403964941) (lf 837769590141796368) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101255893) (lf 76972189384712) (lf 15101255893) (lf 15101255893)) (node (lf 8121147479) (lf 1098989372571549770) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 878287699444989976) (lf 1098999263142838340) (lf 14429905047)) (node (lf 16443138213) (lf 9297978751853001097240) (lf 16443138213) (lf 16443138213)) (node (lf 139103053766869) (lf 990868890211549196) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050861) (lf 1062940778772611080) (lf 17249050861) (lf 17249050861))) (node (node (lf 221207) (lf 1080958479508570156) (lf 221207) (lf 221207)) (node (lf 12550774941) (lf 8855220874082240544808) (lf 12550774941) (lf 12550774941)) (node (lf 16443613413) (lf 990882084351082532) (lf 16443613413) (lf 16443613413)) (node (lf 3326217) (lf 7453313345080875483148) (lf 3326217) (lf 3326217)))) (node (node (node (lf 91269532598407) (lf 3359055) (lf 765702101170208804) (lf 91269532598407)) (node (lf 57727112241189) (lf 963853888912556048) (lf 57727112241189) (lf 57727112241189)) (node (lf 102157552558725185994768402) (lf 9298167915131978907694) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 6375915588) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 945853783786160178) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 1080981565829988368) (lf 3154468903) (lf 3154468903)) (node (lf 16711950489) (lf 6375899144) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 122610311299164) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635278484) (lf 1135014318682636312) (lf 1098989367538286666) (lf 828750302635278484)) (node (lf 65424633258023) (lf 7600815248872875294748) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 1004396185324437524) (lf 778327) (lf 778327)) (node (lf 14093889000144529899614) (lf 4698177544) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1564815) (lf 981880387217866798) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 8855392010868080934952) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 122606687125542) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 1098955282677547020) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 738671709728833556) (lf 90119)) (node (lf 319523) (lf 981891933633462330) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 7822239236948668891180) (lf 50033081278475) (lf 50033081278475)) (node (lf 9224444023324234301610) (lf 105014769811498) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3391835) (lf 1062939679261229092) (lf 13624254603)) (node (lf 11342758052) (lf 954855485616750608) (lf 11342758052) (lf 11342758052)) (node (lf 51132995624981) (lf 8265123242996786741326) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 111063492804678) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182981046451145187332) (lf 107212584452112) (lf 1062950674377523256) (lf 10182981046451145187332)) (node (lf 7583686673) (lf 9297861658262689251352) (lf 7583686673) (lf 7583686673)) (node (lf 9224371956933029675162) (lf 134153237331976) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 76970377445384) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 878301994170105896) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 9150368772665060474908) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 1004423673115541524) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 666609715228344332) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3391803) (lf 909808493555908628) (lf 1335443)) (node (lf 11611185285) (lf 1008922877850550356) (lf 11611185285) (lf 11611185285)) (node (lf 7315628101) (lf 8265105209906579554348) (lf 7315628101) (lf 7315628101)) (node (lf 1135039063399416036) (lf 990889780932476978) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 95118293049477) (lf 3309923) (lf 9003001990056021557284) (lf 95118293049477)) (node (lf 129204361715851) (lf 1116987273641295888) (lf 129204361715851) (lf 129204361715851)) (node (lf 16443482325) (lf 8855446081551400173658) (lf 16443482325) (lf 16443482325)) (node (lf 16443662549) (lf 134148203995206) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691192343) (lf 116561319460880) (lf 129749620408388) (lf 3691192343)) (node (lf 12550856883) (lf 8855211858086892765208) (lf 12550856883) (lf 12550856883)) (node (lf 53332555767837) (lf 105012756250636) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227619420) (lf 801730896981164040) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88521223348365) (lf 783720904101576748) (lf 88521223348365) (lf 88521223348365)) (node (lf 1531963) (lf 6862963506918730334248) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 90166329376804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 6789149493632830849036) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 9002956945263654748180) (lf 11074183301)) (node (lf 127005875314855) (lf 1135030264486920288) (lf 127005875314855) (lf 127005875314855)) (node (lf 1974479) (lf 8855274920576303972398) (lf 1974479) (lf 1974479)) (node (lf 16175194347) (lf 1004418177973239864) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3277173) (lf 828755796904312874) (lf 13892968591)) (node (lf 59926403915789) (lf 1116992771199516688) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711950551) (lf 122605478772744) (lf 16711950551) (lf 16711950551)) (node (lf 7986798647) (lf 1004423677276291154) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759301641) (lf 878296495538143256) (lf 990902974870536262) (lf 31337759301641)) (node (lf 2007225) (lf 9150539907251877609496) (lf 2007225) (lf 2007225)) (node (lf 123709890928797) (lf 122604942589964) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980549853) (lf 97861098684424) (lf 16980549853) (lf 16980549853))) (node (node (lf 1319067) (lf 1116999921515298860) (lf 1319067) (lf 1319067)) (node (lf 2072749) (lf 7822239234749645635624) (lf 2072749) (lf 2072749)) (node (lf 1892455) (lf 122606553202724) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 8707691942095406694412) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9740061023700435124228) (lf 3490127) (lf 801730898189238308) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 1116976278524854288) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 7822257256844736544822) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 122609103093828) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 3506557) (lf 1098976173398474802) (lf 14161191059)) (node (lf 96218744414351) (lf 1080983764853276688) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 14965850120) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515496) (lf 1098999268176199772) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3959644179) (lf 783715955829489692) (lf 9003002015344788996178) (lf 3959644179)) (node (lf 101717107859607) (lf 9150341751067296202780) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 860288693830090772) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 6979878920) (lf 2105567) (lf 2105567))) (node (node (lf 2214830105) (lf 1080959579020197934) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 8855446054063609479208) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044840) (lf 945860936248999974) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473695) (lf 8707773006888699510796) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 8707628896098669903892) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 1135014320964337722) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 9150404810258172526636) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501035) (lf 1098983323848310826) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624369291) (lf 3178845) (lf 1062939679261245476) (lf 13624369291)) (node (lf 1400875) (lf 1080956277062172688) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 8265105231896812109908) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306159701) (lf 115455096930374) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14295408787) (lf 107213658325008) (lf 8707773031077955321912) (lf 14295408787)) (node (lf 925741) (lf 6862945483724127797272) (lf 925741) (lf 925741)) (node (lf 53332555817045) (lf 666609717040283660) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980598971) (lf 1062926485121237000) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 927848736896958504) (lf 51129237020685) (lf 51129237020685)) (node (lf 66524279021593) (lf 8265069172313467502620) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 1062954525352886292) (lf 1990885) (lf 1990885)) (node (lf 1056881) (lf 8117234002149041668108) (lf 1056881) (lf 1056881)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1062930883168206868) (lf 872488965)) (node (lf 30239724216359) (lf 981902379597906006) (lf 30239724216359) (lf 30239724216359)) (node (lf 1495254456089526340) (lf 8855419034664868462636) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1135037413930598572) (lf 1062954527366152242) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 94568470126730) (lf 3260777) (lf 828753595465138214) (lf 94568470126730)) (node (lf 8633913990596238000266) (lf 927837185984806928) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1098999269653364884) (lf 9298240000213807661152) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114389) (lf 990902981514461258) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893331) (lf 123158389325840) (lf 111057654333508) (lf 10268893331)) (node (lf 8929061901273685835922) (lf 6862972505321892069400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8389369941) (lf 76972189859852) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245805) (lf 909817289648668680) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537312397) (lf 878304193461829676) (lf 10537312397) (lf 10537312397)) (node (lf 12550824107) (lf 8855211866882985787432) (lf 12550824107) (lf 12550824107)) (node (lf 7047258181) (lf 122606552924196) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 8117333081340843999244) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 1062930883168501780) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 702645106632753168) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 8855392014166615818286) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 105015709335608) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957193) (lf 3375481) (lf 93465468239914) (lf 1140957193)) (node (lf 15906218155) (lf 1116994970222805008) (lf 15906218155) (lf 15906218155)) (node (lf 1843413) (lf 105014500835336) (lf 1843413) (lf 1843413)) (node (lf 16712130775) (lf 1062964973599031378) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 878304192119652376) (lf 129749620686918) (lf 10330320810210796666888)) (node (lf 1351829) (lf 9150593950447406153752) (lf 1351829) (lf 1351829)) (node (lf 1008927827197329564) (lf 1098983321835044876) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056887) (lf 1098976173398310920) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 837765199141748782) (lf 1826977) (lf 1826977)) (node (lf 1564859) (lf 9150404808059149271080) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1098983323445657636) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 945832893065232396) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1138699) (lf 3277139) (lf 801730900605157412) (lf 1138699)) (node (lf 2751766537) (lf 783712100156669968) (lf 2751766537) (lf 2751766537)) (node (lf 133604958691475) (lf 8855401025763917086774) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896947) (lf 120959097602116) (lf 7986896947) (lf 7986896947))) (node (node (lf 7748434236364146507923) (lf 3408255) (lf 1098976173398753330) (lf 7748434236364146507923)) (node (lf 855780147877691534) (lf 1135030259721961488) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 67626072629275) (lf 115461539381256) (lf 67626072629275) (lf 67626072629275)) (node (lf 13872528070710125199416) (lf 129749620686943) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107389979) (lf 927848736091652124) (lf 9003074078436385194076) (lf 6107389979)) (node (lf 135801968320663) (lf 6862963500321660567580) (lf 135801968320663) (lf 135801968320663)) (node (lf 12987084341976450695200) (lf 122605479165972) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 111057654333448) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 1135002774548742190) (lf 2214797329) (lf 2214797329)) (node (lf 47834057990151) (lf 9298239969427482083368) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1062954526560845862) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 9002956940865608237068) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3309875) (lf 828743699994705940) (lf 1335429)) (node (lf 10773096719422698307588) (lf 981897981551394894) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1053962173196812426) (lf 7896134299634698403884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584194605) (lf 105015306387506) (lf 7584194605) (lf 7584194605))) (node (node (lf 24740957921293) (lf 3440993) (lf 909817291662245924) (lf 24740957921293)) (node (lf 90068884532267570048622626) (lf 819749693805658128) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12544308438262509879364) (lf 9298140914424935563348) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 112434676557187077582389332) (lf 122610311200838) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268876933) (lf 95668450738192) (lf 9003002001051137835064) (lf 10268876933)) (node (lf 925713) (lf 9150341748868272947224) (lf 925713) (lf 925713)) (node (lf 6241869909) (lf 1004392886252634124) (lf 6241869909) (lf 6241869909)) (node (lf 16846119099) (lf 81368424022024) (lf 16846119099) (lf 16846119099))) (node (node (lf 10478164982626875817996) (lf 963877533915988008) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 16711622839) (lf 8265123215508996046876) (lf 16711622839) (lf 16711622839)) (node (lf 1990887) (lf 1099000914557960212) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 6272631652368769122316) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1098959680724058132) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1135024766928781398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 43435743043599) (lf 9150666019036560490540) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211047) (lf 105015709040696) (lf 7584211047) (lf 7584211047))) (node (node (lf 1140973579) (lf 3244397) (lf 828753597881057318) (lf 1140973579)) (node (lf 3020251149) (lf 1008901980485435408) (lf 3020251149) (lf 3020251149)) (node (lf 12618104422856248573974) (lf 105014367084580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040563618513108) (lf 122609103339594) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159251) (lf 138546786885648) (lf 115455700910148) (lf 12282159251)) (node (lf 1466533) (lf 9297942723055982067736) (lf 1466533) (lf 1466533)) (node (lf 105181121531399715726983196) (lf 1004413776973873164) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599005) (lf 1098968476816801800) (lf 16980599005) (lf 16980599005))) (node (node (lf 8117288054694580748428) (lf 981891932693938220) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227823600260169882) (lf 6862972514117985091624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 945860936114782244) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 8707664920497642422284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3244363) (lf 747687702660694052) (lf 4764917767)) (node (lf 1384489) (lf 819738698689216528) (lf 1384489) (lf 1384489)) (node (lf 63228026216531) (lf 8265123225404600696878) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 1062950674377728056) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 3506553) (lf 828760194950823986) (lf 1812111379)) (node (lf 130303739076749) (lf 1008922871206674448) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745049) (lf 105015708942344) (lf 1745049) (lf 1745049)) (node (lf 16577781975) (lf 1098993765584724050) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 981891931351760920) (lf 990902975675990090) (lf 12416393367)) (node (lf 1098979476094877844) (lf 6346436651858344083484) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1135030266232471708) (lf 738671709124853780) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007727) (lf 990893079265738760) (lf 1007727) (lf 1007727))) (node (node (lf 1826971) (lf 954858784151855150) (lf 1826971) (lf 1826971)) (node (lf 1056825) (lf 8855274917277769089064) (lf 1056825) (lf 1056825)) (node (lf 135255904018598) (lf 860285396503117862) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375389) (lf 1098955282677530636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885804043) (lf 3424597) (lf 7453313358275015016484) (lf 2885804043)) (node (lf 57727112224777) (lf 1080949679992307728) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056162730178) (lf 9150666024534118629430) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 6980100164) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944596496389) (lf 13086515216) (lf 945857082321043512) (lf 15944596496389)) (node (lf 8781505959233624260750) (lf 6198808653873847435288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825607806998102042) (lf 120952655151112) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712114361) (lf 134155384815720) (lf 16712114361) (lf 16712114361))) (node (node (lf 12550643867) (lf 1008913529384468508) (lf 12550643867) (lf 12550643867)) (node (lf 9076653869361651826838) (lf 8043555121041219354652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304993) (lf 909832138022010900) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 120953259130888) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 981891933365026870) (lf 6509830161) (lf 6509830161)) (node (lf 12027736546106338197510) (lf 7600842279266732589100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 860288695306485802) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 1062926485121990668) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 7453223277486374420500) (lf 155653)) (node (lf 123156108116120) (lf 927848738104918074) (lf 123156108116120) (lf 123156108116120)) (node (lf 7181295691) (lf 8855220876281263800364) (lf 7181295691) (lf 7181295691)) (node (lf 16846250187) (lf 1004413778987139114) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3490135) (lf 945846087204765732) (lf 9597722763)) (node (lf 101716168335525) (lf 819747494782369808) (lf 101716168335525) (lf 101716168335525)) (node (lf 1744981) (lf 8043735292514105196622) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 134153237332036) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981046451145187346) (lf 119859854393379) (lf 909828284765225016) (lf 10182981046451145187346)) (node (lf 3154452497) (lf 8264843990133075312664) (lf 3154452497) (lf 3154452497)) (node (lf 138003407855819) (lf 129755190755336) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 738667307118723080) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111115) (lf 878296496611885096) (lf 14698111115) (lf 14698111115)) (node (lf 8120639543) (lf 7822203199355556839452) (lf 8120639543) (lf 8120639543)) (node (lf 876645) (lf 1004418175557320724) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 1099008059235991560) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204363) (lf 3522871) (lf 8707691946493453205524) (lf 1204363)) (node (lf 11611218085) (lf 981901273039798307) (lf 11611218085) (lf 11611218085)) (node (lf 7315628107) (lf 8265096202707324796972) (lf 7315628107) (lf 7315628107)) (node (lf 139104396091621) (lf 909832140035276850) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3020136461) (lf 3162467) (lf 9002956954059747770404) (lf 3020136461)) (node (lf 129204361732267) (lf 981879282806915088) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007206611) (lf 8855446079352376918102) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028083) (lf 129749620613190) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7822122132367603810436) (lf 107214866432016) (lf 115454224416836) (lf 7822122132367603810436)) (node (lf 63225878437907) (lf 7600833261072361553944) (lf 63225878437907) (lf 63225878437907)) (node (lf 68725718605853) (lf 860288693293219852) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 1098959680723648520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361549) (lf 1080971124227833896) (lf 10537361549) (lf 10537361549)) (node (lf 16711622809) (lf 9298275991627431346204) (lf 16711622809) (lf 16711622809)) (node (lf 1925283) (lf 860288694903832612) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 738667311682322444) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 9002920916466635718676) (lf 4630814725)) (node (lf 96218610196615) (lf 1080987066810892384) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893197967) (lf 8855256906177794457646) (lf 13893197967) (lf 13893197967)) (node (lf 7449927759) (lf 122607895101496) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301985295) (lf 3482023) (lf 828755794488393770) (lf 5301985295)) (node (lf 3020201997) (lf 954863182198259728) (lf 3020201997) (lf 3020201997)) (node (lf 1761493) (lf 122604941836296) (lf 1761493) (lf 1761493)) (node (lf 8121147447) (lf 1098989367538212938) (lf 8121147447) (lf 8121147447))) (node (node (lf 7896026202252887867526) (lf 756694357796782104) (lf 129749620686916) (lf 7896026202252887867526)) (node (lf 16443138197) (lf 8265069170114444247064) (lf 16443138197) (lf 16443138197)) (node (lf 121510733455517) (lf 1004423672578670604) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050845) (lf 828755793682972680) (lf 17249050845) (lf 17249050845))) (node (node (lf 221199) (lf 1080958476085649452) (lf 221199) (lf 221199)) (node (lf 16980074669) (lf 9150368779262130241576) (lf 16980074669) (lf 16980074669)) (node (lf 15906676901) (lf 1004423674189283364) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 7748461250260765179916) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271621) (lf 3408207) (lf 8117333094534983532580) (lf 13745036271621)) (node (lf 3825541159) (lf 981868287690473488) (lf 3825541159) (lf 3825541159)) (node (lf 102158438002440724053245970) (lf 9150666020136072118318) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 14965850180) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 3391869) (lf 97863514751026) (lf 10134659219)) (node (lf 3154468879) (lf 1117010363385823248) (lf 3154468879) (lf 3154468879)) (node (lf 2039961) (lf 14965833736) (lf 2039961) (lf 2039961)) (node (lf 66528440393833) (lf 1062970471157170268) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1269787) (lf 756694358065217564) (lf 9003074068540780544074) (lf 1269787)) (node (lf 11437512781245968695318) (lf 7822176177757792567324) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 778319) (lf 860285395295158292) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 111055641018376) (lf 2105595) (lf 2105595))) (node (node (lf 1826959) (lf 981891932828155950) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 9150539916047970631720) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 105014501097510) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 7748542315054057996300) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 8707601874500905631764) (lf 155655)) (node (lf 352291) (lf 1008913531397734458) (lf 352291) (lf 352291)) (node (lf 58829174300683) (lf 7896026213243641315372) (lf 58829174300683) (lf 58829174300683)) (node (lf 1941613) (lf 122606955855914) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3440987) (lf 1098968476817063972) (lf 11476787339)) (node (lf 101166412513444) (lf 963862685005709328) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327135158341) (lf 9150593980134220103758) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 111057050353734) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 89620666875920) (lf 1098979471933358136) (lf 86321931657363)) (node (lf 368681) (lf 6346436649659320827928) (lf 368681) (lf 368681)) (node (lf 9224371956933029609626) (lf 134148203995144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 909804095508938760) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237069845) (lf 837761900606865448) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825541145) (lf 9297942725255005323292) (lf 3825541145) (lf 3825541145)) (node (lf 106994141370981130044981282) (lf 105013293416468) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 666609715362562060) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1597587) (lf 3440955) (lf 945837291111743508) (lf 1597587)) (node (lf 15369347237) (lf 1080980471888609364) (lf 15369347237) (lf 15369347237)) (node (lf 6241689613) (lf 8855401020266358947884) (lf 6241689613) (lf 6241689613)) (node (lf 9298240007368016167084) (lf 1004423675128807474) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 774704907278172292) (lf 3342691) (lf 1062939679261524004) (lf 774704907278172292)) (node (lf 6862972516324592599178) (lf 1135001672419213328) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832803989) (lf 9150593986731289870426) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028069) (lf 134155384815686) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 117660831105040) (lf 134148203790404) (lf 5838675991)) (node (lf 12282388627) (lf 9150359763266782461976) (lf 12282388627) (lf 12282388627)) (node (lf 8389402717) (lf 76972189843468) (lf 8389402717) (lf 8389402717)) (node (lf 14020102025499227553884) (lf 828752495148040200) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805813389) (lf 783720897659125804) (lf 10805813389) (lf 10805813389)) (node (lf 32439015923739) (lf 7822194198753371848744) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 122606552907812) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8117315066942334484492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 90169886736517) (lf 3162439) (lf 990873288862040084) (lf 90169886736517)) (node (lf 100617059360903) (lf 1117024662070427760) (lf 100617059360903) (lf 100617059360903)) (node (lf 16175079631) (lf 9150422825756193669166) (lf 16175079631) (lf 16175079631)) (node (lf 16175194343) (lf 990896933730746424) (lf 16175194343) (lf 16175194343))) (node (node (lf 927837190347636870) (lf 3309941) (lf 8707691958588081111082) (lf 927837190347636870)) (node (lf 11611234469) (lf 1135007169977434128) (lf 11611234469) (lf 11611234469)) (node (lf 15101255833) (lf 105014366601224) (lf 15101255833) (lf 15101255833)) (node (lf 7986667575) (lf 115461539561554) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 783715955561054232) (lf 990907372917112902) (lf 18143619751945)) (node (lf 12416491669) (lf 8265123213309972791320) (lf 12416491669) (lf 12416491669)) (node (lf 139103322218653) (lf 1062954524816015372) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980484317) (lf 945853783786012680) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319063) (lf 1135014320024813612) (lf 1319063) (lf 1319063)) (node (lf 2072733) (lf 7896026211044618059816) (lf 2072733) (lf 2072733)) (node (lf 7449944167) (lf 1062954526426628132) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 9002839847275296391180) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098481635332) (lf 3539279) (lf 801730898323456036) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 1134990677302771728) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605092925651) (lf 8265069186607118663734) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 115461539381316) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 3539325) (lf 9002920932959310135346) (lf 14161207443)) (node (lf 131403384971431) (lf 1135026961187029008) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626072694859) (lf 111063492804616) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710259515448) (lf 1098999263142862940) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6107127827) (lf 878297595318222876) (lf 1098993765584797778) (lf 6107127827)) (node (lf 135802102669479) (lf 9297915703657241051164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 1004403881905946644) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 129749620391944) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 1080971124630487086) (lf 2214830097) (lf 2214830097)) (node (lf 6778691653) (lf 9150593959243499175976) (lf 6778691653) (lf 6778691653)) (node (lf 13282196226605860028456) (lf 990896932522786854) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3490079) (lf 9002920912068589207564) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 9002776801278559600660) (lf 1106053)) (node (lf 1400995) (lf 954876376337989667) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 7896044227642150830124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194661) (lf 1098971775352168490) (lf 7584194661) (lf 7584194661))) (node (node (lf 13624500363) (lf 3318163) (lf 1098968476817080356) (lf 13624500363)) (node (lf 32438747504683) (lf 1116985074618007568) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995510293) (lf 9298122900026426048596) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867109) (lf 122609640030278) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321931657349) (lf 94560953065488) (lf 9002956965054864048184) (lf 86321931657349)) (node (lf 7583670289) (lf 7822176175558769311768) (lf 7583670289) (lf 7583670289)) (node (lf 6510321755) (lf 1004384090159480844) (lf 6510321755) (lf 6510321755)) (node (lf 16846315739) (lf 1098955282677071880) (lf 16846315739) (lf 16846315739))) (node (node (lf 10477894764999764770828) (lf 954855490918711336) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11511308765289750265880) (lf 8043735265026314502172) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 1062930883168428052) (lf 1876163) (lf 1876163)) (node (lf 1056865) (lf 666609717644263436) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1409359877) (lf 3375425) (lf 1098959680724041748) (lf 1409359877)) (node (lf 30239321546759) (lf 1008923977362178134) (lf 30239321546759) (lf 30239321546759)) (node (lf 1495245658788495372) (lf 8855446056262632734764) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 1135039063399366828) (lf 1062972119552196658) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 774704907278172292) (lf 3309929) (lf 828753595599355942) (lf 774704907278172292)) (node (lf 8633913991695749628042) (lf 954858784151683088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 9298276029010826690656) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 990902975072010314) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893319) (lf 131952334995472) (lf 1062960569982206020) (lf 10268893319)) (node (lf 1515699) (lf 7822203197156533583896) (lf 1515699) (lf 1515699)) (node (lf 6241820701) (lf 122604942311436) (lf 6241820701) (lf 6241820701)) (node (lf 139105067245789) (lf 990882084149297160) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506572181645) (lf 954857689941966892) (lf 121506572181645) (lf 121506572181645)) (node (lf 12550758555) (lf 9150359772062875484200) (lf 12550758555) (lf 12550758555)) (node (lf 7047258149) (lf 909832139095752740) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 765688909446594572) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 1098959680724336660) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 756688302966505488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033618231379) (lf 9150539919346505515054) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 101162049855544) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214731785) (lf 3408249) (lf 1062942977796112426) (lf 2214731785)) (node (lf 130303739125901) (lf 1008919572671741968) (lf 130303739125901) (lf 130303739125901)) (node (lf 16711950549) (lf 105014769303560) (lf 16711950549) (lf 16711950549)) (node (lf 16712130743) (lf 1062964968028889170) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 927848735823216664) (lf 8117513259410799607882) (lf 10330428900450345598996)) (node (lf 2007205) (lf 9298167903037351002136) (lf 2007205) (lf 2007205)) (node (lf 9298167940976811344028) (lf 1098955282677751820) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1056879) (lf 101159633616904) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 878304193596047406) (lf 1269911) (lf 1269911)) (node (lf 1564855) (lf 9297978760649094119464) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1098968476817285156) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 990868890010025996) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1812045835) (lf 3293523) (lf 8707664933691781955620) (lf 1812045835)) (node (lf 7046766629) (lf 819740897712504848) (lf 7046766629) (lf 7046766629)) (node (lf 133605361377491) (lf 8265123229802647207990) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332435) (lf 120952655151172) (lf 8255332435) (lf 8255332435))) (node (node (lf 1220629) (lf 3441023) (lf 9003074055346641010738) (lf 1220629)) (node (lf 1071961176664260774) (lf 1117024657037197328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104576584825608357357961290) (lf 115455096930312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130805) (lf 129757338239080) (lf 16712130805) (lf 16712130805))) (node (node (lf 85232590957988797898440714) (lf 954870333855924252) (lf 1099008059235991656) (lf 85232590957988797898440714)) (node (lf 7010591510958326464662) (lf 7600833263271384809500) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 105013293137940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 1062960569982205960) (lf 2023663) (lf 2023663))) (node (node (lf 270361) (lf 1135014320159031342) (lf 270361) (lf 270361)) (node (lf 56630687883271) (lf 9298275998224501112872) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742763) (lf 1098983323579875366) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 990868890815528972) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3326259) (lf 7453313349478921994260) (lf 1597573)) (node (lf 10773348923201055662114) (lf 1008919579315667022) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 8634058124478159274122) (lf 8043708252224643252268) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389500973) (lf 97862910771250) (lf 8389500973) (lf 8389500973))) (node (node (lf 1946296333) (lf 3473761) (lf 8707773020082839044132) (lf 1946296333)) (node (lf 90068884478223274941366282) (lf 837764092583575568) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12544308438262509879316) (lf 8855446078252865290324) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250681444) (lf 12818645062) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14295441557) (lf 107214061027344) (lf 1062950674377801784) (lf 14295441557)) (node (lf 11216124825265393434640) (lf 9297915701458217795608) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 68725718605909) (lf 860278797688422412) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 945837291111350280) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10478164980977407000588) (lf 981877088682983464) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 101717107875993) (lf 9298140883638609985564) (lf 101717107875993) (lf 101717107875993)) (node (lf 1892547) (lf 860278799299035172) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 6789140486433576091660) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 7748542319452104507412) (lf 2483134469)) (node (lf 88859811120685952419553314) (lf 1008926176385433690) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12322920488879339946054) (lf 9298239971626505338924) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7584211023) (lf 101161445654584) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3211631) (lf 8707691956389057855526) (lf 3154255887)) (node (lf 7315234859) (lf 1080959575597105168) (lf 7315234859) (lf 7315234859)) (node (lf 16577650899) (lf 12818571332) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 1062960575552520266) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 138549404860432) (lf 1098993765584617540) (lf 14429642899)) (node (lf 1466517) (lf 7822239225953552613400) (lf 1466517) (lf 1466517)) (node (lf 123709890978005) (lf 945860934504169484) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719085) (lf 828753594659684360) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 1008900885470511148) (lf 270363) (lf 270363)) (node (lf 1532077) (lf 7600842277067709333544) (lf 1532077) (lf 1532077)) (node (lf 7852564549) (lf 945846088077295652) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 9002812825677532119052) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3342667) (lf 747687705076613156) (lf 4765048839)) (node (lf 2751782949) (lf 837753097467133968) (lf 2751782949) (lf 2751782949)) (node (lf 50033618214931) (lf 9298140893534214635566) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 1098983324787834936) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3539321) (lf 9002839868166017318962) (lf 3422724115)) (node (lf 15906218125) (lf 1080980466318344208) (lf 15906218125) (lf 15906218125)) (node (lf 16711852185) (lf 101161445556232) (lf 16711852185) (lf 16711852185)) (node (lf 16577781943) (lf 1099000918718709842) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780629) (lf 1008913529116033048) (lf 8707854105766852788298) (lf 10805780629)) (node (lf 1499191) (lf 6420223628153316507676) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1004392886789505044) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 101162049536008) (lf 1007711) (lf 1007711))) (node (node (lf 1237135) (lf 954870335063883822) (lf 1237135) (lf 1237135)) (node (lf 175930450837536) (lf 9150422822457658785832) (lf 175930450837536) (lf 175930450837536)) (node (lf 66528037642343) (lf 860288695038050342) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 909804095509413900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033287691) (lf 3359063) (lf 828752498369429540) (lf 5033287691)) (node (lf 3825541129) (lf 1116978477548142608) (lf 3825541129) (lf 3825541129)) (node (lf 8043744303020015894674) (lf 9298239977124063477814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 14966128708) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 107212852977692) (lf 990893079265837112) (lf 46731190542357)) (node (lf 3154485289) (lf 6346382606463792283672) (lf 3154485289) (lf 3154485289)) (node (lf 121510733439179) (lf 122610311200776) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249018041) (lf 1099008064269221996) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698127515) (lf 1080971123422527516) (lf 14698127515) (lf 14698127515)) (node (lf 9076653868811560468630) (lf 8264916049926136627228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 909808494965243924) (lf 17248821469) (lf 17248821469)) (node (lf 1958079) (lf 1062970465587003400) (lf 1958079) (lf 1958079))) (node (node (lf 794657) (lf 1008913531129298998) (lf 794657) (lf 794657)) (node (lf 12027736550504384708614) (lf 7822203208151649861676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 105014769516586) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1098955282677825548) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 7748371182666264117268) (lf 286725)) (node (lf 1335331) (lf 954870335869190202) (lf 1335331) (lf 1335331)) (node (lf 5302214667) (lf 9150368781461153497132) (lf 5302214667) (lf 5302214667)) (node (lf 16846250155) (lf 990896932791222314) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3539287) (lf 990882084149559332) (lf 10403029131)) (node (lf 101166412513444) (lf 837761893560287248) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995625029) (lf 8265096221399022469198) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 134148203995204) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182981044251920580612) (lf 123158389325859) (lf 990893079265853496) (lf 10182981044251920580612)) (node (lf 385041) (lf 8855139800492854706200) (lf 385041) (lf 385041)) (node (lf 9224371956933029675210) (lf 129749620613128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 747674506507681800) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698373275) (lf 783718705078321192) (lf 14698373275) (lf 14698373275)) (node (lf 31339772715033) (lf 8264925057125391384604) (lf 31339772715033) (lf 31339772715033)) (node (lf 942181) (lf 990896931314827284) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 6051198665889813790732) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3326265) (lf 9002839851673342902292) (lf 1335435)) (node (lf 11342749829) (lf 981901280086278228) (lf 11342749829) (lf 11342749829)) (node (lf 6241738765) (lf 8855392013067104190508) (lf 6241738765) (lf 6241738765)) (node (lf 132507057823917) (lf 945860937054306354) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 80999653353768227677749252) (lf 3195235) (lf 990882084955062308) (lf 80999653353768227677749252)) (node (lf 102816082649227) (lf 1008900880973791248) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510330785941) (lf 9298167937122211463254) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712114419) (lf 129757338239046) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237015) (lf 113260637044752) (lf 120952453644356) (lf 1237015)) (node (lf 11289920813158002606098) (lf 7822194189957278826520) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510321749) (lf 828739303625916428) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 747687700647411720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230797) (lf 1116985077504344104) (lf 121506572230797) (lf 121506572230797)) (node (lf 136901614182553) (lf 6420241649148895789096) (lf 136901614182553) (lf 136901614182553)) (node (lf 1990851) (lf 1004403882979688484) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 8707601870102859120652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 8117513229723985657876) (lf 10000375941)) (node (lf 127005338443943) (lf 1080987068958376032) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998050958) (lf 7822257252446690033710) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7449731119) (lf 909832140437930040) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222795) (lf 3178869) (lf 7453313361573549899818) (lf 11745222795)) (node (lf 7315234853) (lf 1008906378532012048) (lf 7315234853) (lf 7315234853)) (node (lf 14430150809) (lf 105013292728328) (lf 14430150809) (lf 14430150809)) (node (lf 7986896983) (lf 1099000918181838922) (lf 7986896983) (lf 7986896983))) (node (node (lf 1253401) (lf 878294296514854936) (lf 134148204068932) (lf 1253401)) (node (lf 1515685) (lf 9298086838244058185752) (lf 1515685) (lf 1515685)) (node (lf 139103053766813) (lf 105012756545548) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 990885382684229640) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 188431) (lf 1080971124496269356) (lf 188431) (lf 188431)) (node (lf 16980074653) (lf 9297942731852075089960) (lf 16980074653) (lf 16980074653)) (node (lf 16443547813) (lf 105014367158308) (lf 16443547813) (lf 16443547813)) (node (lf 3424531) (lf 8117396131735627300876) (lf 3424531) (lf 3424531)))) (node (node (node (lf 22541666230281) (lf 3440975) (lf 8707628904894762926116) (lf 22541666230281)) (node (lf 2751782921) (lf 1008889885857349648) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020455122562727954) (lf 9298239972726016966702) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 111063492804676) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403094675) (lf 3416479) (lf 1062947375842623538) (lf 10403094675)) (node (lf 61026049777679) (lf 1135024762163740688) (lf 61026049777679) (lf 61026049777679)) (node (lf 1117015867253227672) (lf 12818366472) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926621122665) (lf 1062970465587028060) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3959660571) (lf 878294296783290396) (lf 990907373722501202) (lf 3959660571)) (node (lf 11437512781245968597014) (lf 8264898035527627112476) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1843423) (lf 801722103908155412) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 115454224400392) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 1008901984982138926) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 9298113868637915480104) (lf 680003) (lf 680003)) (node (lf 13282160193960349040680) (lf 122606687141926) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408159) (lf 8117477196528920117260) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155659) (lf 3359023) (lf 9002749779680795328532) (lf 155659)) (node (lf 417827) (lf 1080971125435793466) (lf 417827) (lf 417827)) (node (lf 58829979607051) (lf 8264961094718503436332) (lf 58829979607051) (lf 58829979607051)) (node (lf 7584194667) (lf 1062954526829281322) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624270987) (lf 3490139) (lf 945846087204782116) (lf 13624270987)) (node (lf 12349415590) (lf 981877083783626768) (lf 12349415590) (lf 12349415590)) (node (lf 46734814781461) (lf 9298167932724164952142) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 122609103093830) (lf 2007157) (lf 2007157))) (node (node (lf 10268876947) (lf 107212852920336) (lf 8117477220718175928376) (lf 10268876947)) (node (lf 3020234769) (lf 6420223625954293252120) (lf 3020234769) (lf 3020234769)) (node (lf 9224371956382669815962) (lf 134155384815624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 990868890009567240) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888187405) (lf 878304193193394216) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639529) (lf 8855256896282189807644) (lf 8120639529) (lf 8120639529)) (node (lf 1892581) (lf 81370840555540) (lf 1892581) (lf 1892581)) (node (lf 1056889) (lf 7453151215494289850380) (lf 1056889) (lf 1056889)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 990873288056537108) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 1117009268907638868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7315431437) (lf 9298122878036193493036) (lf 7315431437) (lf 7315431437)) (node (lf 1080994218402152620) (lf 105015306682418) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 85771370446980) (lf 3178857) (lf 1098968476817358884) (lf 85771370446980)) (node (lf 8633913991695816810658) (lf 819750793317302288) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416725) (lf 9298167939321234718810) (lf 16443416725) (lf 16443416725)) (node (lf 16980582645) (lf 945866978798223434) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659603) (lf 119859854393360) (lf 945866977925742660) (lf 5838659603)) (node (lf 16308953267) (lf 9297933715856727310360) (lf 16308953267) (lf 16308953267)) (node (lf 6510321693) (lf 122604942295052) (lf 6510321693) (lf 6510321693)) (node (lf 14020088513050675347548) (lf 90164517175304) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 121506840682637) (lf 878297596391964716) (lf 121506840682637) (lf 121506840682637)) (node (lf 1414197357163462682) (lf 7895981175048344272936) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7315726437) (lf 105014366879780) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 747674510937079820) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3211591) (lf 8707854076080038838292) (lf 1105927)) (node (lf 127005875364007) (lf 1135039060579942512) (lf 127005875364007) (lf 127005875364007)) (node (lf 1974497) (lf 8265069182209072152622) (lf 1974497) (lf 1974497)) (node (lf 16175194319) (lf 990893079467360312) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973581) (lf 3342709) (lf 9002839863767970807850) (lf 1140973581)) (node (lf 130303739125925) (lf 1008908577555300368) (lf 130303739125925) (lf 130303739125925)) (node (lf 2040023) (lf 90166329114632) (lf 2040023) (lf 2040023)) (node (lf 16712130803) (lf 115455701016658) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 878297595049787416) (lf 1098993765584617542) (lf 31337759285257)) (node (lf 16443187365) (lf 9298140881439586730008) (lf 16443187365) (lf 16443187365)) (node (lf 139103053717661) (lf 1062926485121916940) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872513900345131228) (lf 990889780730806280) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319055) (lf 819750800632234030) (lf 1319055) (lf 1319055)) (node (lf 16979959965) (lf 8264961092519480180776) (lf 16979959965) (lf 16979959965)) (node (lf 7986815079) (lf 1062939679261450276) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 76970512121868) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061028098951421958) (lf 3162451) (lf 7453286336677250744356) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 756690501989793808) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605361361107) (lf 8855392018564662329398) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679219) (lf 115455096930372) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 3359103) (lf 9003001997752602951730) (lf 14161240211)) (node (lf 131403384971407) (lf 1080987063388209168) (lf 131403384971407) (lf 131403384971407)) (node (lf 50033349713947) (lf 111057050353672) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543863466164280) (lf 1099000919389798492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3959644171) (lf 878301993364799516) (lf 1062970465587101788) (lf 3959644171)) (node (lf 100617327796375) (lf 6420241642551826022428) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 105013293121556) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 134148203773960) (lf 2056439) (lf 2056439))) (node (node (lf 270365) (lf 1116988376039227438) (lf 270365) (lf 270365)) (node (lf 11953940565910645915652) (lf 9298167911833444024360) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 1004423674323501094) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 8117513225325939146764) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 9002812830075578630164) (lf 1138821)) (node (lf 1466531) (lf 954876383787122766) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 8264979109117012951084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389533805) (lf 1099000916034355242) (lf 8389533805) (lf 8389533805))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 7748542328248197529636) (lf 7453250302387237781643)) (node (lf 32438613270539) (lf 1134999473395925008) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045589) (lf 8265123246295321624660) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867093) (lf 120959097602118) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537345173) (lf 94568939094032) (lf 990893080071340088) (lf 10537345173)) (node (lf 335889) (lf 8264898033328603856920) (lf 335889) (lf 335889)) (node (lf 68725987057755) (lf 860277698176778252) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315707) (lf 738671705165299720) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 954870334661230632) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12416639145) (lf 8265096193911231774748) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 1062972117538930708) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 8707529812508821061644) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483101701) (lf 3408193) (lf 945837291111759892) (lf 2483101701)) (node (lf 56628540153895) (lf 1080981571400237142) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254456089526284) (lf 9150593961442522431532) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 1957999) (lf 1098983324385181746) (lf 1957999) (lf 1957999))) (node (node (lf 94568470126724) (lf 3342697) (lf 7453313359374526644262) (lf 94568470126724)) (node (lf 1417261) (lf 963865983540641808) (lf 1417261) (lf 1417261)) (node (lf 65426781003847) (lf 9298276037806919712880) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549845) (lf 1004423676739420234) (lf 16980549845) (lf 16980549845))) (node (node (lf 12282175639) (lf 131954482479120) (lf 1098989367538040900) (lf 12282175639)) (node (lf 12416606373) (lf 8264925054926368129048) (lf 12416606373) (lf 12416606373)) (node (lf 68725718556701) (lf 909832137485139980) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180253) (lf 90166933094408) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14832345237) (lf 954870334929666092) (lf 14832345237) (lf 14832345237)) (node (lf 16845856939) (lf 9297933724652820332584) (lf 16845856939) (lf 16845856939)) (node (lf 7852630117) (lf 909817291058266148) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8707628891700623392780) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 9003074038853966594068) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 774702701744422928) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 63227757764691) (lf 9298113871936450363438) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040911023) (lf 122607895380024) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3424633) (lf 1062942977796407338) (lf 1204243)) (node (lf 11611185293) (lf 1117005965339246608) (lf 11611185293) (lf 11611185293)) (node (lf 15101239449) (lf 105015306240008) (lf 15101239449) (lf 15101239449)) (node (lf 16577880279) (lf 1062972121699680338) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598984) (lf 963859940656201752) (lf 8707809069770579001418) (lf 10330428900450345598984)) (node (lf 2007189) (lf 9150666008041444212760) (lf 2007189) (lf 2007189)) (node (lf 1135030266232520860) (lf 1099000914021089292) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 101159767834632) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 927848737299611694) (lf 1269903) (lf 1269903)) (node (lf 1564847) (lf 7822257249148155150376) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 1099000915631702052) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 76972793823244) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2885787659) (lf 3342675) (lf 9002812838871671652388) (lf 2885787659)) (node (lf 31338833158153) (lf 954848888546885648) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953375891) (lf 8855446061760190873654) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 122610311200836) (lf 8255332403) (lf 8255332403))) (node (node (lf 15944596496403) (lf 3506559) (lf 101159767932984) (lf 15944596496403)) (node (lf 1071961176664260750) (lf 1135039055815114768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 122609640030216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130745) (lf 134153237332072) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651925158) (lf 7822194192156302082076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922144) (lf 81370236370964) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023647) (lf 990907372917112840) (lf 2023647) (lf 2023647))) (node (node (lf 6509830169) (lf 927848737836482614) (lf 6509830169) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 6715398563727063498796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 1099000915765919782) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 8707854071681992327180) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 7748461254658811691028) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1080977173353726030) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241738821) (lf 8265069181109560524844) (lf 6241738821) (lf 6241738821)) (node (lf 110016824881924623630630956) (lf 122607492431922) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3020038157) (lf 3490145) (lf 9002920925262728740900) (lf 3020038157)) (node (lf 90068884532266470469812234) (lf 927836086473162768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804051) (lf 9298167936022699835476) (lf 14832804051) (lf 14832804051)) (node (lf 13724918087124272316500) (lf 6980100166) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537312389) (lf 100066497314832) (lf 1098979471933636664) (lf 10537312389)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 51133398294557) (lf 860280996711710732) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 990873288056143880) (lf 2072701) (lf 2072701))) (node (node (lf 10478164982626875768844) (lf 981891932425502760) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 136901614297257) (lf 9150593952646429409308) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892515) (lf 860280998322323492) (lf 1892515) (lf 1892515)) (node (lf 17249018081) (lf 738667309266403340) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8117477200926966628372) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 1080983770423492698) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920488879339945998) (lf 9298276000423524368428) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 122607895085112) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3285391) (lf 909818389160558630) (lf 5301739535)) (node (lf 24741897609229) (lf 1116988373152940048) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134423) (lf 134153237332063) (lf 14430134423) (lf 14430134423)) (node (lf 8121147507) (lf 1062960569982378058) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282159239) (lf 138546787147792) (lf 120953259130948) (lf 12282159239)) (node (lf 2007219) (lf 8855256894083166552088) (lf 2007219) (lf 2007219)) (node (lf 139103322218715) (lf 945832893937762316) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 91264028819464) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 1008913530458210348) (lf 270359) (lf 270359)) (node (lf 1532061) (lf 7822203205952626606120) (lf 1532061) (lf 1532061)) (node (lf 7852564517) (lf 1004418176631062564) (lf 7852564517) (lf 7852564517)) (node (lf 3260681) (lf 828739301813977100) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 6567806592340562624548) (lf 11208351879)) (node (lf 31338833174565) (lf 927825091356721168) (lf 31338833174565) (lf 31338833174565)) (node (lf 63227757748243) (lf 8855446057362144362542) (lf 63227757748243) (lf 63227757748243)) (node (lf 7584211049) (lf 1099000916973879352) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570207763) (lf 3187075) (lf 97861233049650) (lf 5570207763)) (node (lf 1062944631225090188) (lf 1117009263874179088) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2040033) (lf 122607894986760) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 120959097700444) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393365) (lf 1080971123154092056) (lf 9003002010946742485066) (lf 12416393365)) (node (lf 31339772796967) (lf 6715371533333206204444) (lf 31339772796967) (lf 31339772796967)) (node (lf 794719) (lf 860278798225293332) (lf 794719) (lf 794719)) (node (lf 974959) (lf 1062950674377408520) (lf 974959) (lf 974959))) (node (node (lf 1564823) (lf 963865988708352046) (lf 1564823) (lf 1564823)) (node (lf 1597507) (lf 8855364989270316662824) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 105014501081126) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440925) (lf 990868890010042380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2885902347) (lf 3408215) (lf 8707691955289546227748) (lf 2885902347)) (node (lf 7046897705) (lf 1134992876326060048) (lf 7046897705) (lf 7046897705)) (node (lf 8929188018558074372242) (lf 8265069188806141919290) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 129755190755396) (lf 16443662547) (lf 16443662547))) (node (node (lf 46730922074117) (lf 95668450910254) (lf 101162049634360) (lf 46730922074117)) (node (lf 385069) (lf 6420169582758764707864) (lf 385069) (lf 385069)) (node (lf 138003542139091) (lf 12818645000) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 1099008059235991647) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 1116999920441557020) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 8855211860285916020764) (lf 1515577) (lf 1515577)) (node (lf 2105569) (lf 1004413777510744084) (lf 2105569) (lf 2105569)) (node (lf 9445859000902036996286) (lf 1098999263142838280) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10805813401) (lf 1080971125167358006) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821735768159698950) (lf 7895990184446622285868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 93464864260138) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 9003074034455920082956) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 8117306064141126238228) (lf 548869)) (node (lf 303139) (lf 963877535123947578) (lf 303139) (lf 303139)) (node (lf 7181393995) (lf 9297942734051098345516) (lf 7181393995) (lf 7181393995)) (node (lf 15772246187) (lf 1004423674591936554) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3359067) (lf 90166933356580) (lf 11476770955)) (node (lf 101166412513444) (lf 927833887449874448) (lf 101166412513444) (lf 101166412513444)) (node (lf 64327672045651) (lf 8265105228598277226574) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 134155384815684) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 138551552344099) (lf 101162049650744) (lf 10182981046450943836164)) (node (lf 925743) (lf 9150287705672744402968) (lf 925743) (lf 925743)) (node (lf 8191345281055680184474) (lf 129757338238984) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266875) (lf 828739301008310280) (lf 8255266875) (lf 8255266875))) (node (node (lf 8043618171440365453450) (lf 878297596123529256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279136297) (lf 8855220867485170778140) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 990873288258060308) (lf 876647) (lf 876647)) (node (lf 1056893) (lf 6789068428839538032652) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1597579) (lf 3359035) (lf 81368558632980) (lf 1597579)) (node (lf 15369314469) (lf 1008922871206674467) (lf 15369314469) (lf 15369314469)) (node (lf 7315480589) (lf 9150539918246993887276) (lf 7315480589) (lf 7315480589)) (node (lf 139104396091565) (lf 990896933328093234) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049483) (lf 3260771) (lf 8707854084876131860516) (lf 95118293049483)) (node (lf 129205167055019) (lf 1080958476085461008) (lf 129205167055019) (lf 129205167055019)) (node (lf 134704470319253) (lf 9150666042126304673878) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 134153237332038) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910035) (lf 113262784528400) (lf 6979895364) (lf 1677910035)) (node (lf 11289920815357025861650) (lf 8264916047727113371672) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725987057749) (lf 1004403881369075724) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619436) (lf 765702099425329160) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14832345243) (lf 1135014319756378152) (lf 14832345243) (lf 14832345243)) (node (lf 1116994424628641944) (lf 6715389554328785485864) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990819) (lf 105014366863396) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 9002749775282748817420) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 8707809040083765051412) (lf 11074117765)) (node (lf 100616656707719) (lf 1117015865977405536) (lf 100616656707719) (lf 100616656707719)) (node (lf 1843407) (lf 8264979110216524578862) (lf 1843407) (lf 1843407)) (node (lf 110620845065368920025317422) (lf 945860937456959544) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11745222791) (lf 3195253) (lf 8117396148228301717546) (lf 11745222791)) (node (lf 7315234829) (lf 1080963973643681808) (lf 7315234829) (lf 7315234829)) (node (lf 1843415) (lf 81370235961352) (lf 1843415) (lf 1843415)) (node (lf 7986798679) (lf 990907373118521426) (lf 7986798679) (lf 7986798679))) (node (node (lf 13745439023113) (lf 774708756306296856) (lf 1099008059235991620) (lf 13745439023113)) (node (lf 1515669) (lf 8855392002071987912728) (lf 1515669) (lf 1515669)) (node (lf 139103322218709) (lf 76972794044428) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549869) (lf 1062942977795899400) (lf 16980549869) (lf 16980549869))) (node (node (lf 10551960966120767406094) (lf 1116987276527599660) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1417373) (lf 6863008542915004121128) (lf 1417373) (lf 1417373)) (node (lf 134156258156708) (lf 90166933577764) (lf 134156258156708) (lf 134156258156708)) (node (lf 3178773) (lf 828739304229896204) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79790579942186610048679940) (lf 3457359) (lf 9002776810074652622884) (lf 79790579942186610048679940)) (node (lf 7046766631) (lf 1080947480969019408) (lf 7046766631) (lf 7046766631)) (node (lf 102158438020456222074355730) (lf 9298276001523035996206) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 111057050353732) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 3441021) (lf 1098976173398458418) (lf 12013707411)) (node (lf 11142328842320922066958) (lf 1008926169741606928) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1794139) (lf 6375915528) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 1062972122370768988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107144219) (lf 878296495806578716) (lf 8707854110164899299410) (lf 6107144219)) (node (lf 101717107957927) (lf 8855193845887406506012) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 1004400583371014164) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 120952453627912) (lf 2105583) (lf 2105583))) (node (node (lf 1318945) (lf 1008913530592428078) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 8855401018067335692328) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004648) (lf 909832139229970470) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 909804097522712588) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 6789167512429386874900) (lf 286739)) (node (lf 1351843) (lf 1116999922454822970) (lf 1351843) (lf 1351843)) (node (lf 99740291233317385788735498) (lf 8855256905078282829868) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722712109) (lf 1062972119015325738) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476885643) (lf 3539291) (lf 990882084149575716) (lf 11476885643)) (node (lf 12349415588) (lf 1008898681950502928) (lf 12349415588) (lf 12349415588)) (node (lf 64327135158293) (lf 8043744303011894837332) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 115461539381318) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312403) (lf 92369915805712) (lf 909828286778523704) (lf 10537312403)) (node (lf 368657) (lf 6715371531134182948888) (lf 368657) (lf 368657)) (node (lf 1810525) (lf 860268902083624972) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 76972793364488) (lf 16980599003) (lf 16980599003))) (node (node (lf 51129505521685) (lf 927833893154439208) (lf 51129505521685) (lf 51129505521685)) (node (lf 8120639513) (lf 9150404801462079504412) (lf 8120639513) (lf 8120639513)) (node (lf 1925349) (lf 122605479460884) (lf 1925349) (lf 1925349)) (node (lf 8657969249) (lf 7748299120674179547148) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1089541) (lf 3522875) (lf 81370840334356) (lf 1089541)) (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 7315628045) (lf 8265123224305089069100) (lf 7315628045) (lf 7315628045)) (node (lf 1135039063399415980) (lf 122607492726834) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 94567463469188) (lf 3211625) (lf 9003074047650059616292) (lf 94567463469188)) (node (lf 8633859947400709554314) (lf 837765192095219728) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007206549) (lf 9150666047623862812768) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712114405) (lf 1004418179181199434) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 123156241842192) (lf 990902974870536260) (lf 5838921751)) (node (lf 133602945163411) (lf 6715398552731947221016) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057693) (lf 105012756267020) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025498824900700) (lf 90164651393032) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14832378013) (lf 878301994438541356) (lf 14832378013) (lf 14832378013)) (node (lf 1414197357163397146) (lf 8264916056523206393896) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 7852597349) (lf 90166329393188) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 6789167508031340363788) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 9003001981259928535060) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 1135043458626453624) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16107962574) (lf 8265096203806836424750) (lf 16107962574) (lf 16107962574)) (node (lf 16175194287) (lf 1004423675531460664) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 3252619) (lf 909820588183814186) (lf 1140973577)) (node (lf 11611234445) (lf 1080966172666970128) (lf 11611234445) (lf 11611234445)) (node (lf 1761433) (lf 122606552645640) (lf 1761433) (lf 1761433)) (node (lf 16712130791) (lf 122609640210514) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 878301993096364056) (lf 1098999263142838342) (lf 84626873552489231146975240)) (node (lf 16443187349) (lf 8855446045267516456984) (lf 16443187349) (lf 16443187349)) (node (lf 1135030266232520916) (lf 1062972117002059788) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056891) (lf 1062947375842476040) (lf 1056891) (lf 1056891))) (node (node (lf 1564833) (lf 878301994572759086) (lf 1564833) (lf 1564833)) (node (lf 138550948757660) (lf 8855256902879259574312) (lf 138550948757660) (lf 138550948757660)) (node (lf 7047274567) (lf 1062972118612672548) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 909804095509397516) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061028098951421956) (lf 3195219) (lf 8117369123332002562084) (lf 9740061028098951421956)) (node (lf 3825541157) (lf 774704900767711248) (lf 3825541157) (lf 3825541157)) (node (lf 120410819158163) (lf 9150539923744552026166) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986896979) (lf 122609640030276) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161436819) (lf 3383707) (lf 1062947375842918450) (lf 14161436819)) (node (lf 131403384938639) (lf 1117015860944044048) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694811) (lf 122609103093768) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259417144) (lf 129755190755432) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6107127819) (lf 878304192388087836) (lf 1098999263142936668) (lf 6107127819)) (node (lf 135801968418983) (lf 6715389547731715719196) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922204) (lf 81370236354580) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056431) (lf 990902974870536200) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 1116999921649516590) (lf 6509830173) (lf 6509830173)) (node (lf 56630687948871) (lf 9150666016837537234984) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449976939) (lf 105014501376038) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 945832894541742092) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 828743699860488212) (lf 1204357)) (node (lf 1351717) (lf 963883583041880142) (lf 1351717) (lf 1351717)) (node (lf 1053955576127045770) (lf 8855274919476792344620) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930605) (lf 860288695843356722) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 3408225) (lf 8117477209723059650596) (lf 1155085)) (node (lf 58827831877675) (lf 783720896249823248) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135043605) (lf 8855419056655101018196) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 120952655151174) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 117108525703317) (lf 107213926793232) (lf 8707854095871248138296) (lf 117108525703317)) (node (lf 925737) (lf 8855193843688383250456) (lf 925737) (lf 925737)) (node (lf 53332555816989) (lf 738667311078342668) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250203) (lf 828743699054886920) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164982626875818004) (lf 963862690173468712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12416639129) (lf 9298113862040845713436) (lf 12416639129) (lf 12416639129)) (node (lf 1925351) (lf 1098983322371915796) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 9002677717688710758412) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3440961) (lf 990873288056553492) (lf 4630585349)) (node (lf 56628540137479) (lf 1117010368419266646) (lf 56628540137479) (lf 56628540137479)) (node (lf 1695823) (lf 9298167914032467279916) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 1099000916571226162) (lf 7584211051) (lf 7584211051))) (node (node (lf 1171471) (lf 3178861) (lf 8117396146029278461990) (lf 1171471)) (node (lf 3020251173) (lf 981880382318559248) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248672278) (lf 105012756471820) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 111063493050442) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 136352529055760) (lf 990907372917112900) (lf 14429659287)) (node (lf 16443187379) (lf 8855220865286147522584) (lf 16443187379) (lf 16443187379)) (node (lf 8389369885) (lf 909804096918732812) (lf 8389369885) (lf 8389369885)) (node (lf 16980599021) (lf 1062939679260966920) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832345229) (lf 963877534184423468) (lf 14832345229) (lf 14832345229)) (node (lf 16845856923) (lf 6715398561528040243240) (lf 16845856923) (lf 16845856923)) (node (lf 7315693637) (lf 1004413778584485924) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 801717704049704972) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 6789149506826970382372) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 783709901133381648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834460741651) (lf 8855401021365870575662) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040714415) (lf 1062954527768805432) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3449251) (lf 9003074050948594499626) (lf 1543675923)) (node (lf 15906218149) (lf 981901273039798288) (lf 15906218149) (lf 15906218149)) (node (lf 2040021) (lf 122607492284424) (lf 2040021) (lf 2040021)) (node (lf 16577880247) (lf 1098993770618060882) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893333) (lf 963877532842246168) (lf 9002956974950468698186) (lf 10268893333)) (node (lf 16443023509) (lf 9298239960631389061144) (lf 16443023509) (lf 16443023509)) (node (lf 1135028616763703452) (lf 860277698713649172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 909828284765110280) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 954858789453594670) (lf 1564827) (lf 1564827)) (node (lf 466977) (lf 8264979106917989695528) (lf 466977) (lf 466977)) (node (lf 16577781927) (lf 860280998456541222) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 1062926485121695756) (lf 3244315) (lf 3244315)))) (node (node (node (lf 5033271307) (lf 3375445) (lf 828752495953510436) (lf 5033271307)) (node (lf 57728185999397) (lf 1008892084880637968) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605092909203) (lf 9298167919530025418806) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 12818645060) (lf 7718199347) (lf 7718199347))) (node (node (lf 46730922074131) (lf 3539327) (lf 909828284765208632) (lf 46730922074131)) (node (lf 1071961176664227982) (lf 1135043453861691408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 120959097602056) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018101) (lf 134148204068959) (lf 17249018101) (lf 17249018101))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 10537361547) (lf 10537361547)) (node (lf 9076653869361651925142) (lf 7895981168451274506268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 122605479182356) (lf 1843421) (lf 1843421)) (node (lf 2023615) (lf 1098993765584617480) (lf 2023615) (lf 2023615))) (node (node (lf 270353) (lf 963877534855512118) (lf 270353) (lf 270353)) (node (lf 12027664488512300269574) (lf 6862972516317008347180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 860285396771553322) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 9003001976861882023948) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 8117396136133673811988) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1117005970372755534) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7315480645) (lf 8855364991469339918380) (lf 7315480645) (lf 7315480645)) (node (lf 139104396091627) (lf 105015306403890) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946263557) (lf 3514795) (lf 8117513238520078680100) (lf 1946263557)) (node (lf 102816082665643) (lf 954857684640038928) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443416787) (lf 9150666041026793046100) (lf 16443416787) (lf 16443416787)) (node (lf 13724936101522781798484) (lf 14966128710) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14295474325) (lf 107214597963792) (lf 9003074058645175894072) (lf 14295474325)) (node (lf 32439284424723) (lf 6715389545532692463640) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369947) (lf 1004396184787566604) (lf 8389369947) (lf 8389369947)) (node (lf 68727732084845) (lf 81370839941128) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86322065875085) (lf 1008913530189774888) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416524441) (lf 9298167905236374257692) (lf 12416524441) (lf 12416524441)) (node (lf 1990891) (lf 860285396368900132) (lf 1990891) (lf 1990891)) (node (lf 17248952545) (lf 7453223273088327909388) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 909808495569223700) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 1117012567442522202) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12322920488879339913230) (lf 7822239238048180518958) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960527) (lf 105015709057080) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723147) (lf 3408241) (lf 91266444984358) (lf 5301723147)) (node (lf 59926403964965) (lf 1135002771930857488) (lf 59926403964965) (lf 59926403964965)) (node (lf 1108007568553951382) (lf 105012755791880) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147495) (lf 1062972121162809418) (lf 8121147495) (lf 8121147495))) (node (node (lf 14429642887) (lf 138551552344080) (lf 1062970465587003460) (lf 14429642887)) (node (lf 12013838485) (lf 9150404799263056248856) (lf 12013838485) (lf 12013838485)) (node (lf 123709890977949) (lf 1004418175020449804) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653533) (lf 91266444738568) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778273) (lf 1080958476085461027) (lf 778273) (lf 778273)) (node (lf 2072763) (lf 8264925063722461151272) (lf 2072763) (lf 2072763)) (node (lf 6778560549) (lf 990896932388569124) (lf 6778560549) (lf 6778560549)) (node (lf 3293449) (lf 828739301948194828) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3539277) (lf 6789167521225479897124) (lf 11208417415)) (node (lf 22542605918217) (lf 954846689523597328) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222141603906) (lf 9150593962542034059310) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584194665) (lf 12818366532) (lf 7584194665) (lf 7584194665))) (node (node (lf 5570453523) (lf 3219847) (lf 909824986230325298) (lf 5570453523)) (node (lf 1433647) (lf 1135023662652096528) (lf 1433647) (lf 1433647)) (node (lf 1843353) (lf 12818350088) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 120953259155548) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416458905) (lf 1116999920173121560) (lf 1062960569982451786) (lf 12416458905)) (node (lf 31339772796951) (lf 6862945485923151052828) (lf 31339772796951) (lf 31339772796951)) (node (lf 778331) (lf 860280997248581652) (lf 778331) (lf 778331)) (node (lf 909407) (lf 1098979471933243400) (lf 909407) (lf 909407))) (node (node (lf 1826967) (lf 963877534318641198) (lf 1826967) (lf 1826967)) (node (lf 565315) (lf 8265096200508301541416) (lf 565315) (lf 565315)) (node (lf 66528037642341) (lf 91265841004582) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 1062926485121712140) (lf 3490077) (lf 3490077)))) (node (node (node (lf 5033385995) (lf 3424599) (lf 90164651655204) (lf 5033385995)) (node (lf 7046766601) (lf 774711497837576208) (lf 7046766601) (lf 7046766601)) (node (lf 8929206032956583854226) (lf 8855419042361449857082) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16443662515) (lf 129749620613188) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182728842672787832836) (lf 107214597963811) (lf 1062950674377506872) (lf 10182728842672787832836)) (node (lf 3154485265) (lf 6715317487938654404632) (lf 3154485265) (lf 3154485265)) (node (lf 138003542139083) (lf 6980100104) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 1099008066416705644) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 14698111123) (lf 14698111123)) (node (lf 3825655849) (lf 9150359765465805717532) (lf 3825655849) (lf 3825655849)) (node (lf 1843361) (lf 945860935041040404) (lf 1843361) (lf 1843361)) (node (lf 2105473) (lf 129749620686856) (lf 2105473) (lf 2105473))) (node (node (lf 15100813469) (lf 1116999922186387510) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8043564137036567134252) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 122606955561002) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 6272631656766815633428) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p33470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x157c27a44b78ac212da25cc561097110ee2b1843a887f158c21f446587ca1192944c55d0ae115be2ae856ea50f07ec93151a18ace4682916c3e9245948462fa9210a3df0f9c8f751f187ce47c28fbc68923ed478e1f391e2a37716e48dd51e987ce47a28e9c3e123a546961ea91a4a31f15148c742f387aa0bca17cc3d505f111162b584448557084c15542af84260aba156c213055914162b3850488370f9c20d441587ce1052209c3e708250dd61e9837486f30f4c1bc437b87a60dea23cc3e908f10ee61e883b884ab084412a42518422094212bc21104ad0ac610982b0a317022c8c5448187d2120223dc3e908f5093e108824e897f15a425f437387a60dca1bbc3d306ed0cc610a83308567084c159441787ce105a20cc3e7083111fe1f4847e8a1b159c28645098ace1422283c5670a0d142e2b3850aa473170c91c522987d248a290ec213243946e61e991b8a3ff0c948ff8106a50b054c941c8990fa7235c3e947e58fca071a940c04107d949fe083927da41a0fb293dc8211107227c441481f91ae207a93cc05d03c949de3278666a4eb1a74939c3ed108e232a938c0db246549be3e688caa4db175c37e526b8c3e188c2d442ef8efa0bbc0f25269818e031401643ed87be0fb2933c01b0b2602d2932c59b0042094a931c55d0f2615c2930c7930a5203ec92491eb24b911f61f4847ca4bf163405a525d83da496e0b28196a4b3123c89b5257892e123c89c487d8f1615849288453110e222447788e5112a21f42b881bd096d49563c585292492494e0f788a1032e1f8641e87e0a4a305c4384845309e9401680290832002122484245758aba15d2927c64b0c9216a2926c3d3026a0dca925c89911ab235c46a52498aba07bc2948570a48f0e341c78383161d491620f842d1fd5490e8279141091a45a2920c7650eda1d32919c3df0082041490683ec88fb1a2423e522fa46648ba91fcd991db61234743447d81de11f291ec5330a4a2e7291dc79723b617542d45239808e0b6405a52378392074c0b052358be601d42c5829b1156202e418880aa4670e2c1c08bd0a46307440ef8160a45f2cfc1bf8b18a45b03a423f522b8ad2159427252298ace15a423c45d58bae17543be4325841a0c92913c1fd02c148961f480e908f940169129005090a401a912c493091a427a8edc79723b5488e1f4847ca443173c02985e700d6487e45987bf91261efa90ec60701260ac217bc3d505ed486e2d885e6a4330bcc90ac6550ca616a27f4cfe9242a3f4c20f8ff4a42b3fa490a841d1fad485e2d883eca42b108c7f4cfe91fca10a47e75213884a108489f52118416020414e48479126211a3e6c8930f99483e1c8869ca41b21243e7c8310f9d3dd67ba8f7d09163d9a905c42908563c42904c5970b321c6a903c58f0b221c6a45fc8e311ca22fa902c78707b515ce2ae878f0ae5038e05380e300ba00b2901c5b90be6082c03a91bb0536480640287eea3ff20543e351fd845a1e543be51fb81020a6a40ac8dd102947e68fc85bd0b72451a8fcd0890b6a422a8fbc0ef090147d63dc8840a3e7011c05a51f1811210528f7c17b02ee1052406c8ef101947b62ae8573032a47ae44b87db91ca1f6a116c70d0e1616a205ac20f045902c605880150169094e1088252a3d3022420b51e78c06105c20980250e2616a28f2c16709ed478e0448418a3c317ec31651df9072227644f889ca3bb1c240b883aca3b719243be51d98ace0f4438c877ca3af125c06d8106a3ab16cc10f51d38ba6016c1fd51d1843a473e03491cd8fe21ee646f87b8a397014c0a2806aa393081c3f7821e8e231c443be51c790f623bc3e851c584f208728e1c7a5107d47063a5862ea37f09cc15b821ca37b1c8c24a869ea377081c01d82c90441210e42188b9919e22e23d6c7ad11921a7a8dcc6dd02820dda8dbc48f01ba041a8dac5bd044146ce0f781c70ae21f8c4778894a363041c8d7c7f50f9722f43e551ad89ee071c44488e50fc946ae09586c102aa1bbc8d4c7d5113e23628d3c1cd03960bdc3b98378a34b193c17b51a382521b0c1b286ef103a23bc46851a18e1e14228ced19d058a0b0c788519d9e060b1c79b517b810e02aa3d8c3e70c0e024c20b47a98b5e1ee43df87a90f62231c459869d0b12179a80ac353068a409242bc353067240523fdc81511ba231217ad19d0ff5067e1ea82f481c7067c0d480a703ca038c10880ad005a067c0d4917a900704d41cb81608f6b1ed440148539126214a425c8dd10ad1e963d2884aa33f212c8cec8dd1159201646e8804904b1ed441250cf8be617c486748718f5a21c2003c0070002466e2e783f8a333179c457c7a9115d21363d4884c8ffb1ff446f8816a32f170c8a142f187aa0bc28cac7fd11be201a319c8dd0ff504ee09d813f005918be319858f0c5d464e09e81390059464609981310059463e387817b0a11463641388ef11c13ed616282c3056e3ed28c5c21105d20aaa7d3d0af058e3e9a8c4cfc501a23d628c3d18721f610848865187884a10ac87b5185a30a444421690f6a30b109c21090fe8d3316bc3738698843b081c10e517fa2fe27ac1828934a3070c1c8c0c319155d45fe1838319123545f602e917b80be07928bcc30706322af28bbd17722f200c401a8f84a2f345dc78a803b1e0145de0198039007e3c0a8bac1fb07b5) (ReplayFast.packedGroup 6 0x49a49865373807e08629b8c09b03d60662975c0c325d5162e438858aa6df1d943b98666a6431b0409584b8a3931e140f7932123914c9e0fc80bd264e15d29b6c03504ea16f49b5c06b239a087a9b4c1f526cf054c3e988990ae94d960c287190a114c8e3c29322a6c7059438283aca6c31b2c0978364a6bf14bc0cc535d82561b0425b535b9efe09c48555359a6b209fc138907aa6b33d6c1398f2a904707d441153578a5618543829212904715d49a7882311414d568c9802d06560dda9a9c1ef02ce145c948533d87124cf28dac16503de472438291b4a6a3303c9a7c38902521b0c1b2534d858e0b147d1534ba1560b0c7fc51e582ca1c148f241bd8d824d0c46c889d110615d40de84b6a6934874109850d011e05fc15885a10059185e30b872ea68f050425f534583ea05529a1c6c10dd5302e094812b18154cf6094933ca2b73fa4472912f085a456a076c0ed01d607929a0c70525492e6e295852d0a262e6a99fc12502a92c26295852d16112e5e295852d0a4a2e5a99ec78b25a707d49694c7f8e0a1c0c63f417987a205e40f25319825e4c6299dc82910694ce604393378bfa0aba8f2c827075d064e063824b05ed053e2ae812b23ca15d2066c16503d64cdc0c980cd01a21f143e9814ea66f1f743ec87d30f66033c0a753358ede142298dc65726354cce0ed837aa6631814158532f83de4722996c7030e554cae9898196973b14ac29b8b9ca65304e41b95327887a226e433889aa64b149c0fa9323a5124c869018728a4271e14909531fa4d20bda98ec3e907ce141a98dc0c905ed4c663658362a62f1d943b39306a62b4abc0cc53138fbe20b2958c1650e0a4ac40cc5311a55e1ca2987c04501554c36150819ea617209c3d983ad024a0c741bb5309915e1fb2982c24105e60bc43b99304a60f090417b930583b60de291dc0c924754c0e2f388af10814c069019288a5ff222444b52fd83324bee3ef8838a58b4b141f652f990f622542ba52f781e6054a0bbc17502ee00b297ac22f05194bce0948154a5e319f491248639112218a977c6d50ef94bb620092eb8c8a10f2341c6830ef94ba610f92e524354b9e2f392e5915e1fc2971c1eb25724722970c62724ed4b7e3c29288a5bb059438283aea5b717f415652d983f61e4c2ba52d78e56044e45d88348217044c085802ca5ab09041bc81db23494b4e2ba928302a94b463b187670a16142490e846f24d2067a967c22f05114b3617882f70ca60ac2965c16503324b263ed889724c54b1e10f92c58ff22122961c1db02c14b06384840109ed4afe1ed928d02a94af638c850ca57718942d444698a1a142c2348558a573059429781ef112e1f6c04d8198a56f04d41bb52b5808a02b2959c29f033d4a7e30a87830a6e059c38184010e564a7c27b52b18e564abe3f088eaa55b05c438483aea5570a4416e52a9826a0de2953c2af07714a963c2852b0c36484a951c17b0a154a8638184f6a53f20c4474529d830a1c64285529b81f6065a94cc3af0522067a94bc839113a15d294ac16503314a2e3c9928aa5270224059529183324a3e8f59288a51b1f5441c528b871645d2928c64f033d48ee32b819ea46b1f3c3f4522f90e2211290cc70309e9485e45d88a8a4274a2439592039176225a8fdc89d250d47b642387e6a3cf202c3f451e58f6622528edc7af0fcd475e0e388a6a3ab16ec93a48cf8e06233a8e4c785237f14bc94451bd8c9e0bca8dac3af105e22828d9c7290b6a1caa8d3c2112475038e02280e2a34716ec8e442ef87aa0bba8cdc20b246923de2ae91b290fb1b0443e48f587aa4862479c1ef23d915c63c5857091e316d48de48ef8712468a476c55f24a12396213921291c700dc90b470d8e1a476a46fd247245d2376164920291af17d48fd48cf8abe4792464c1cf234d230e1f0919a917b00fc8da489f840e4752449c3e723cd223602091d690af16cc8df483d86a2215a10cc20704310a661058298853b082c14e429b84160a6a207c3e3081d0fd61f083f487f70f841fd423f841208fa11dc209047508f6104823c8473082411c421f840e087a10dc207043508861038220864f0834193446387ca118a1fbc3e107ed0fe61f083f887fb0f841fe445f87ca117a233c3e508cd11861f2846089ef157c27b443d8ac610f2279c55f09e51f5e41e87d6907720f441d482f907a20ba411c83d1045071e44f81c68fbf227c3ef4869913e21a2418c89f11191f5644f87d4802320c400847f990621fe23e0c8310f81206e418881a8f5f224c3d74873912621ca433c8c310cd203e461880e81c3235c070487991ae21e243fc8d710fd22ee47288e291132394444485d91ca2172414c8e51051228e47788a28f6723bc3d9488791de221a43dc8ef10f521864778860904f23bc413481d91de2072455c8bd119105ce467817290b3233c42c4813919e204a3e1c8cf0f85191e46f86469023237c40847eb91ba1faa3d1c8dd0f4521b646e886c8ec323dc3b048a991e21d82453c8f50ec122964798760914723b43b046479176191a2c5c8a70b151fb6452858a8fd7228c2c547e99156162a3f3c8a90b15071e3f581c68fc71fa40e347d78fda071a3e2c7e7038d1ece3f181c682e71f5c0b940e18f8a0382008c7b300211ebe3d780108f571eac00847a78f4e00423d1c7a3002113e62af84f889eb)) (q (ReplayFast.packedGroup 6 0x38c40218deb049e096444f8259278d37ae6f5859700860f441ea801d056633546fb8279278e0afc10e4deb80860f441e983d504a2095c12c801d278e087415a82bf1bd54f76741833d1c314f6e77a833d1c594f6642383ec83c3078473b93d5a7aa33f29ebc08705654f5674d80531b8a010c77783d307aa09c4162821d0fde1fdc3d287bf00d20344214841f1a8a3b7475b8089197a095c00993d3836e02b265ec5970b9247a465dc43707f107860f08cbd19be340c20f8ceb277e32ec2f98cd29977107c67593cf0cd219dc65d53d1915e179265dc3d307aa32ec12c824f04a200742cb8cf1083213ec2148cf699774efc02183d307aa334c67882bf043a1fdc42383ed085210b42418cf7197632fa9e7c41f00860f7c735820d0fda1fa442687f9279a096444f53cd87a60f541278251009a00742cb8ce519d6105c21b88c29cd7173c6724cbd9996078610683d107a60f540f0825904f2093c1288da71b5a37446e5804d003a165c2cc85c907be0acc6ce85f3083e36cc20b84371186213473587ec83c332f40f08e5f1b5a3a84978d2f1083e3a22978c043277e380415f821d0fee1fcc3f887bf108e22e445783ed08523a5432f8483277e38042f981dd07a61ddc1ea85e50bd618742e486e10e3a095c026806b028a15dc272854f09f612fa0f0c1e11b4e372c20f8db30b9e0f8410693bf1b3a17cc33887e70cd239ae33b8db907a60f54214842d1b7e34542518cbb89f6022423f8419003e165c12b4671a77e36742f980370b9e014c1f0820d10a61efc42388c307f601ac1f684370966051424184291bb636fc27d85771b72139433b86e10fd622b49c041e18b9e014c1f0820d0ee21dec0f081d7006a4bc465d8e7d113e19c43f787f11bf61e9445793bf07f617942228e65096619642f887eb089e19a433b84d10aee39ac2858478a77700d49dd52f1806a173c02983e125e2238c42488410f821fe445793cb80d2087418985e4a5e300d497893c9913e4f1e2e793c58fe24f0e457938ca5e3120c01a85cf00a64f043d283fb0966227c3fb87f10f7e22bc03585e7028a1b8427285771dc6124c2428d9125e23b429e0c0350fde227a9dfc3d107aa4ef6303809305654e3632f85e4997b0f441ea8e831d4e32f46e88efb07be010c3388e11085a107c6a88ec101124e329ddc8490ff2227a338c5cf00a608342f982bf043a1fbc3fb87f10f4a1fac3df88af11860fec33b86750ce201ac2f285e70c764d743c48883114d4ee69118ed6a76f00d444f53b18b9e0f843d287eb118617d42f98437082e3aea9d7d2e50bc94ea62f987eaa7471664198539f8b664b9c44f5389a39a01aa8f1cdc5050639426f9c5630186071a6f7c38314b137ae1558df69bd3036c9c44de78cee1faa6f1c7af0fed377601f814d2711376e1e983d5082610546ecc5971abb007412b4d1b8bf6478a164c2c91bb9334600e80ac85930b246f58cd11aba10ac20e8d1b1bce375e0228089036202b26cdc2db01650b266f782c919a235749d18d9b0b66375c6f48ddd008608843f787f70fe2205442388af273e122c6f9834f0686376c6ec827701be19dc19283832702378a9cfd3a31b36010c2d983eca6ff4b141104dd785924e8c6cd85b319a235746ee804304421fbc3d284a501d215dc6eb8de709f648b423d859f0966104c6f184371be3173c1fa4dd799a2357420f84211be2346c0d9874b0ab133466eb8cd1273e37ca9b9c4fb23c533466eb8cd11bd6124c6ee4cd186924ec49b993a31b36376c6f78277007e03cc0ee81cf07aa33440b0828b26fe2c329b9c34926e54e9e2bb84e4a6e7376c0a68cd09baf4ebc9d18d9b007e4e9c6f593b10fde1fdc3fa88150f9a22ac08381051bae4ea49b98df2a75307b49d4869f0d3a1e1c1c783db1bb620dc199881f1bb24d3c1924dd7a746375c6cd53b185924e8c6cd803f0442375e2df8ddc85934e8c6cd83d1056a0b246eb82bf057a37c468d874b036e0f3a9d3d3a31b3600fc10393731be616f49d393b711794e9e9b98df327524e8c6cd85bd275e00fc3fb87f50f9a22ac08388f10d3e4ec46f85373a75e4e8c6cd803f19a24dcc3fb87cd020a05349dc537399a24e8c6cd93a704e24dca9dcc3491bb54ede185821ea7631c749d853b5892e0fb29d9c1890e3a0f3a9d3d3a31b364e9c164c2b52746366c9c5939305914ec60c483d10322346c16d83cea75319b49d48dd8a75f037406d8de91bb24eb61e883d301de1a2419853ab8bf618a29d4c3d107a619a4335833101de37a2955c09725554e9e15b8dd6a74b22e430e53a3a7460d446ae53a386a637bc6f985af1be60d146ed8ddd0082125c1c383391bb14e861a986fca7170f441ea938aa73f125c6ee539d829a48829cdc76b0eee1bf29ccc14d14a94e5e1e99395870230429c9c3d107aa4b6a1c3c66d01b60e1c1928819102a1f344629391820a483e1c7869c870f0e0c1c09390870b19b406d8385064a206440a87cd118a483c0824385870a0e1c9c8c10524de1a729c7c5770ab14e3630382b2a717021c1555389820a46bc44f53878b9e4e1602983faa70704148d7821ea703173c90d42c99be20b2468d537f8fee1efc182806ea4f749ec25c537d8e0a228a9bdc81d10654de6109821105e54dde22984010a32454a343c79b0ccd1a0e3438682a6eb1c14395530d805a) (ReplayFast.packedGroup 6 0x86c15a9393056e37ea9e2ce5f0b9e1fc445785e50fee1efc72f8cdf006a4fb29b5c6590c590716164800703c20f4c1ea81c509064dac02183ed10921fe410f822104b209e415a82510b1a165c68486b50c614dae74185c10d6a48b4938c27919bd48b61648e5f0b9e081c1e983d5245a1fbc3fb87f1100a1efc45785e50cb218a431785970bf617f415a82571cca37ec02688d719be00d41848068a45b087c01a8cde838b0b2400381e1245a071445a87f9043e010c01f8e8306aa35b2916c3d307aa096413b827904a24e8c66c8d090b1a166466f8cd5069e0e9c35c8cc5028a1d1406d8cf7092648ca0e2c1c51cbe173c2f282c903c23a0c32c87471d1f170435c859f0c510716164800703c2010c10f87f7108e0fb40e28ea71d1e0d546b94e8f8b8212342498e8f1d2a19f49b541c58592001c02181e1043e1fdc42383ed0fde1e941ef820707a60f542e78cbb0bca1964916848d092649c41be81c5009a014c12b8d0919ee16342cb87450c5107163c483f907f618ec360934311b2220c43484b7038a04b421e84050f5d49c632c82c903c20f4c1ea93c5279d48b616481e1000e32ec2e78043043e1fdc3df87ef0f4a48b46629271069e34229e2c58d0b2e4eee31483c90c594bc61e883d301ce0cc2938cd0927aa33dc20e828f279948b63c480531bd601a41fd81f1071e46a609593431bcf46a40a9400783c2369c6e28dad1bce49c4003922d10aa1e943e0883f278a355c9788dd1069e368c665803705024e041c78deaa5e3355c6d693bb25e2332c0a280371bd60a040ae8da2a777355c6d6825927021b9c9f2522d83c2369c6f38dc524e2001c6d685cf27ce355c02093c510921f049168dbf09264eec12c85e519964fb6029831900d148b60f08da71bce371493880071b5a173c1e983d5245a37442e087450d7216642cf82510c5209649f5c6590bc948b69f38d5703c2369c6f38dc524e2001c6d685cf092e48b46d18ccb00a60fec25993bb073e4e9a9ddc3d307aa09449788599028a4eea9f3c1e11b4e379c6e29271000e36b49f38dbf27d6368c9ea8dd10dce4e041408ccaa7d736b46e285cf1996014c1fd84b327d305749d353e7a4e236b41aa8dd1092248b49f2c3471b4548b61e986e7270236ce1bf8c6e800f36b46e288ad11661e9442393c51aae48b46df83551ba212441f6803d000e107468a84371b664f7e2fd91e8a45b37144598847278a355c456922d1ba24f562e093d4a45b36b42e783df245a238c665522d8f4a0f7c2458db9275a367c106866d0fd636b41e983d527be095c2cc9225245a12cc27d83f5080636ca9efc5ed009a00741fc84370806105c6d953d587a60f541a787450d7216649e7c28f04a14f1602083ed091a125c2498db91ba236fc33e93c18b824dae3a286b8a4e336b4938825926d6332a9ddc3d107a648cc06a80db0662367a938c48327464bc46cf8145023649c46ab536b8b9e014c24183df11c620fc3d283f9086e210445785e50cb2134422752f187a6237c1d38da29bcf36b46e283d307aa1b8427192f10742332c1278251274600dc009801d003e165c2cc8d9f1bce120c35883ed1ba2211433688ab0d39379e1e883d50566367410680530b9e0f7c9b5883f0f4a0fe41fd84370966105c9118db31b7217d46f3536b87be238c9b586f91ba14dae248848b092e36fc6dc8d5708fe048c27d81b31b66108468a52f18dc236b46e2876b0eee368c37e8ccb006e0a04910814d06aa355a768c4fb08f13aee24b92709977010c65d821e9bd7014c0354ddb9a121b9c66c4ceb807e053413a936a8ce30344034460d8cfa03a4253922283c3078472f8e771b4e39f42e78cdf04f200d49e2821e83c307846f5866d27aa18346d68ea10ce209e497846719d42107c9e78ceb0be64efc700460da7aa18346e586711a0532ee3f888af270119c602185cf0cda08341ef805304f24f049dd87a50fd60fb41fc8491091610dc2018ee31da23aec27d8dda8c1b4f542e7866d041a0f7c1e883d307aa183466580530ce209641278251003a165c1598d9d0be6107c3f38db310a632ec20b46718b9e08341ef841f1b664efc6ce85f30ce21f9a306c66d07a20f4c1ea860d04b209e41278251279e00742cb85f30566334a6f5c1e11bd637147168043275a4e8c765825927bd37ae1ef8deb1b5a387c750820700864eb49d18e8f04b219ac245821f0fde1fdc3fa88471156238c34f8e6b27b718443f54deb9bd64eb49d1825927b6372c768804327bf122c9eed2c5043d4f6e9d18259275a173c1ef83d107a60f543068db90cd6122c9ed82570b2e1664198802301ce0acc6ab8d9d0082082c2f991ed07d94f6e1ef83d107a60f54026801d003e0cc4665859f11c60acc41f8d9d04164ec29d1c3d107a60f541278251003e4e8a306c043040e173c1ef821f23461fdc3f88847115e0fb49c085e50d2218343f541e187a20f4c1ea81e127b637ac9ee801f0662166433f82511d063a9c6848dd11df6096401b93c8a7bb37ac9ef93dca7c7014c0a6806aa7bf0f441e983d504ae166419880e7049e09649d693e527be36b474793e31ae54f966e58ed11b224f8e021889f27c3123496253df87a20f4c1ea82570b320cc407385c9049e09649d693df1b72355c24693c380820fb49e18840a7bf010c9e44deb87a60f5470c8e1f1b3e))) (q (q (ReplayFast.packedGroup 6 0xe0454c42c980864b1410e42bd806e0fb48fa806883c3010c9ee41c587921562003c2c9000e219c11181c510ce0af40f083d307aa093c12893a3009a00742cb88ef19be336466a834b069a33146848041197523be0e288ef19cb0d1471c48ef87aa0f4c1288597049e007402681c510ce0af40f0803711de32ec1a283531cb532f642987e699770d44106866d068a0f441ea82b31c7e37e46b4849705ae0fb49d8883e90a31eb44284bd18bea479c90848ef806e0f7c1e883d507a609442cb824f003a0acc2e48599003e01349d181c503c21dc40eb8e1f1c2e37dc1a5834d0416358c71a849707da20fc3d283f907f610dc25984171c4617d404087eb0f46117471292230902127428541c590ce0af41e983d5038a23bc1278251009a172465d8037050232f41be876b07a61ddc5e893a111bd2f461e983d1178e07740e78161022a046c27184df01e62d745e48bd1179a059492a4cbd870201ac3e088b50706486a65dc2d5197e0b5c2168d0291df088c43341c590ce0af472f8cdf00a60a0447781c511661efc16a8d29006219c2477c2bd19be0a0472f80530b9e219c0f083d107a60f541278251274600742cb8e19056608346fd88ef1976179c91088ad006600c46b68d2906ae0b64741866d276132ee1be81dd039e0f4c37392471d060d5c0b048ef86fa1dac1e98777028a053446f8d6d06ae1bf2433c2bd03c232ec12c828310ce397c66f81c511661efc71c8d7300660d446b641c59cbe173c1418e3904b207842f386e70389219e65d828304b20f4c1ea88ef19ca00dc6a2886719ee02bc058801d0112095c722858d0b2e107c72b83cb0c61219e4778cbb050633946a2803707be096443383d107a60f546b98e01041632f4035806f009a034412b8d2f0b32172405783530046022475383311d121b9c70f85f5243619b49844cbd829a32f26b9c76b0eee014c6f5806927420c3c1c793969a8b089465d4cf79c7e348c029867099770f4c1ea824f002632ea672c35307a60f546848ddb19ca004c112824e99cb33dc7358cbb04b2486c459884707da125c6724cf7808233961a88cc499770f4c1ea925f04a123be3e088b511de00dc0208e6b198a0d2c66c83571bb609f490d48ef90ce339465d825905060d4c3e0884907da23bc7538497197b0d446b948ef8f8221241f688ef090622d43db87a507be173c9c085e50dce376c32c8e1100a6082c32f83fb197a12cc67b862d0bea02042cf87eb0f46115406a93b891df22d41ef8e5b1c7e37e447785cf2702082c2f286910cb21fa467ec5ed0c5933de2e793810bca1b9c32c91e11d8133961e983d519c932f677d8ea10dce4e02477ce571c7e173c9c642bd83c20f4c1ea8e7711de0af46728cbc857b0f4c1ea82bd19cb16341138250857b33dc77782bd1c123a6c67e8053006e085c65d82590506478c0348ce501a235140578089083e3ada67bc2bd1c1233f401b85c3197632f412c85c319760a0c10b91e319ee3a6c67e805300d6053405881b11b1537662cb8630997b0af47048cbb0506085c8f18ce519ee082c74d8cfd00a600dc1ef83d307aa1edc3e0884907da32f412b801d016606dc76e849109263bd41ab8d8a997b120c3d285990b9232f41fc83fb1d6e100c20284b30fd61e8c22a80d524463b2a67bccfd03ba073c1e98d450572034454c838114aa0d440b04ce599fa07740e78049008e362c0b08d45029a0ae40688a5499770f4c1ea824f002602d2477c8ef05ae3bba477ce77085a0b546a242bda77e3adc15e841f1ddd219e1e883d307aa0aae1568dd905550af6166939283c3078473b85bb06a63bd20f0c5b10b5e07161a98e82800f001c0e285b30b62369a0e2ce770b7e3712003c2c903c2001c0e28e771d36010c15e8cfd00a6219c10f87f70f7e01ac03488ef19fa034416d8d4491df4e4c70482b719760e841e983d5060a30145fa878d11dd32ee1ea8881860a2e92433c27119f90af672882bd04ea33f215ece5100863a6c3b58777043e1fdc3df8cfd00a601ac67581451b160af41aa86fc857b39441e9828f11bd0716164800703c21dac3bb81c50dc20af437e85c10d5a219c916886707a60f5444085c9279d219e13b827919b10af616482bd0dc20f4c1ea83a104a21724433888104f21be4684488180864ba2433c3d505920f4c1d082510b1a3a0c66f86ad04f248b215ec6e10ed60f4c3bb83d50d1a1bf41d082510b920af466f827925ce4eda15ec043057a4ba20e2c2c9000e081c0f081c524e20f7c02182bd043e1fbc3fb87f10f4a1efc42388af1976238c24184970922122c6728cf72436179434887eb0c6e3a540298deb07f20fec0348403017a4d7421e886711013a561a38d7299ef0f4c1ea85c90b9e094412b8d731d2a0e7c009804d003e048c03480d1036634ba672c04307a60f5467285c90b9e095c71f8d731d2a004c026801f26da05140da812299cb486c3738e3f1c96014c6f583fb028a12cc9d34cbb83c2001c15e8e6b0086087c3f888af0fee211c3f787a50d1a339465d83ed0bca376c2418497092219646628cf727d212cc1fa843719a715dc22742bd80860f7c10383d107a60f5412c8279049e09449d18e6b002600742c6859719aa0acc3368cd3057a1fbc3d287eb0bea4f3215ec3d107aa0acc6698221056a0af43188cbf079602ca938d271278a) (ReplayFast.packedGroup 6 0x3bec2f982e10fd20a64190823a9b731dec3b58667000e08bc1ea8e571b5b0a1c170865f1781368e0038d5f86ba30fe170823a8fbb0cc4003822f07a21dec3b583d31abe124c24b8e051c2206dc3a483cf06920b6c6fc8e091c1a199c143835d04ba197c5e74361866216fc02180070fba357c6ed83311bee036c2df8043000e0d8461f8df9069238443368c691a8b096c10f4c6987a21fdc3fa87cd1156041c9d9869e987f001c1e983d506ba30fc17e8c0886c30cc46fb80db0b7e010c00382b505b6088470687ef0fee1fd440a87cd1156041c2148e0506c2351470843618cda0c94193869f0d3a0d741b092dd0e421bbc46a882a8fbb16fc02182b726fd0eae192832706ba0eac149c19925f64812118c0db0b7e010c1ef800704120f441ea866d0fba22f410f82b5052608cc11a8231188a0a5414b91da8fbb19b406d87ef0fee1fd440a87cd11560c94193888d020a1a7c34e835d06c20eac0f485370f02066437788d50fb90a4e1e883d307aa31a461f8293181134d606f8d349b3f16fc02182209b3b0d746abc2e1187d35160db8749271d34d633b84649a2b37cc4534b0fa71637ea466c3090479209641d88da90370c9c40d87e8872708e46d383931b46367c41283d1068e0d246ab8dd101b6010433688cd1a2a232c3e6810703122c3c1e74d158b7601041e8869f0e3a0f3c65cc18924fd233633685bb00820f7c68a8cb9000e082415a82db059e372c6ce85f305c223344788d350fd2174c6d64d3581b6001c3e7880b10360044083810505320c940b281e9025234d2466c5f30082036c1ef8007118a232c4668805102a1f34008829b05320c94083810502da04a40f484291a6b1ecc3ec8198961f374433685bb00821c7402ad2730d3d0046104807900aa0042412c3470692355c24b8dd08727345458783931b3e001c1ae837d045e0f441e983d51a6a355c2498dbf036e209269ac37d000e08bc1e883d307aa06c4412c3cf059e36741318d4487271c7474a8db907960e4c1aa86ad1a690e4e70f84831b3e001c1ae837d1ba20d642dd866d0d36011407488cd024620940a2839304d2332a74ac48b090a37443a48dbe9c3f1b8469a8d9f000e0d741be83551ba2124434a8dbf0366332c1348e1f1cd70f240584e1f800e08bc1e9828517a537162c7859f0d7134d62418d57091a125c2498db91ba236fc3a4867d1b3e001c1ae837d045e0f4c1ea86b90b1e371469a826b1b3a351614382e1176d2c3e6cf800706ba345458785850b6e16ec6e58d451ba1366e27484649a8b0f443a382db079e0d540c48d5701b601048ff4b0f9b3e34546a28d57161e05146cd838f06aa367c003835d008a3744336869d03622314091881501aa0c926cdcd9f1a8a355c58784ad1ba2366c2508db89b3719b4003835d01be0c9440a88c5241d2c3e6ab800706ba0df4003822f07a60a141318b0f02362f226a2c0f31b3e001c1ae837d045e07740e783d3199605841428263029a2c3a3b8c23b0b120c92145d3d9103108e611c833905160cf46e84331859e4e2a145c239275a0ce46dc866b051634546d3848b1a8a4bc46ab83d107a60cc400b80d5004601043b88e1f1b96346c273846510ea1f3c08381891b35387e11c93ad067236e4335828b1a2a369c6a292f11aae0f441e98331002e008c70f88f127a636fa3b8cdb9091619ac70f869f00821dc40eb850d1cd63a2642283ec9cd71c7402087cb10e2041c23281890a4636fc711c55709a2155270fc041091649ca700c2db0c6135166a2833b1aad3516079859f1a6a3674003822f03ba073c1ea83331b46098c1708ccb02c20a140a68b0c9a7718cc11e4cb7829a48ca145c239051616ec19c8da6851708e419e83391ba108e611c85bf0b7a351211cd3ad000e0a2c19d8e23008608e469d8d0f091a32dc6a883371c02348a65bce2306760a2c11c8d0f275a34ec24680dd196e010c3358e3f043e387c3fb87f50f9a22ac9c84239a75a001c11c8ecb04b612340f04e47808638fc10f4e45803a02ba6c8c017004602b211cc239066635a211cd3ad067a001c12e8d7f0086365c245866b043e1fbc3fa88050c6622ac34e800704ba0f5411c938b0162357c0db82e1056e12c45fd4239800e0ad416782db1abe364417085f305360e0c00482389c3f387c10f4e3f84b6001a711c28b1ced387e335848f01ba0f9400382090fde1fdc3fa886d0f9a22ac2318465236e041434e869f0d8204ac381852302ce07a43c086ef235623640288831038e1e8c03d84f69c0309749ee4d3587a20f549eb4cf18916391a145c33b0515227e373869c851734d4021800704c2085c9d68cf11afe38042458d97066e227c6b487f1115e001c2e8822f03ba073c1e981610516491c90d4e018086001c6edc261258a227a678cd350086001c130889f0fee211c9da8043000e098444f93ad27c23b5c19b8e4719e201446754d35800e098469a889f007e0cec6b64d359a6a337a6a2c33d1d0534d63f786331a52001c2e8826100a208f469a8e7d1a8a35ce1708dfa9a8b0f441ea85fd27ad34d600382610ba21fc44578d350cbe178a69ac217000e08bc0ee81cf07a634d47418343066e0a2c0b092471c7134d637383331c7134be034921f0bc9340e6818037006234a2681ccdf007a32fa67bcd1d277e34d265dc5cf0bc923be33e922290cf)) (q (ReplayFast.packedGroup 6 0x16ec9394ec19cf6368c75c841d09563b82753ce0d1c153a8692586ee911f1a7c417c1891689004633687cf0b760f7c44680db0d3e1a740f481670cea0c9c192852309ea04a4445888f103e20bc3eb934f00224b7274dc5650ad2156c2b3856b19423224097935d018221fc3e24e958cda1a7a741c4ab245537e609581f50f0a4a1494441019bf23ae4080841f1cf512862508d789ce301443d14b01892e122c5808d8e9cbf15942b381b70aa1395e13a8e4786ae37223d6c7ad108937662c68dd8820304047234e1f8aca159c70f854f0aa239ec38e81890b761a7c937888c9c8f3bcc7238d511dc139467238ee09b0b15942b38d849c8f37e475c841d1cf5040626c81009c631d142b28567095e153a70fc4971cf5385e3a585549c2315a42b3856b082a104c011859f090137e62b3856b1bf247c46a44e0d8ace15ac0498607083538263a485529bf337e46af8ef29bf310b473d4b4d8e9215525a2c71d0aa92c066bc8ece8203159c5808565168a1c742aa81890a9e120c255849d0952363c73d8ecf1df201042dd80dd24fa04025a2cb451de62d3473d4df78aca159c2a883cb0a9d2d366d1841f1d71030605f80c10f452d162b3856b1abe3ae46fb8b4d08022d126fbc74b160137ce08987269bb747c475c4dd18ad2159c6b14dcba4de1a7a580cee11b960f2c6e885670a2614b45804dd18aca159c58185211695372e77085651b96144c28f8b529b973b842b28567169614ac5a64dbf8ace15946dcc1b50aa136b675c8da38ace15ac8f88d5f1a9210b47794d9d88263ae23e1c497091a3be46bf8ece8f771f0c3dd4d9785c208f2458c8ab116135166a28d489b0b1d142a74d798ad2159c6bc4d7f8cfa48a26bcc0e908f5358e1f491f69a8b351413e8d27068a09cc68c4d4b836a154a6a2cd630b62351442488410ff222bc6a58d7f1a4e0d146bc48cd8bca23340344d7f8dce35541a98d79843e34626b9c841115e21243e085cf00a617946b4c31300d1358e02180411a320d446894d459abe35146a18d51090612ac1f680411a25357e2b3856b1aaf17ec2094d518aca159c3a5854e9a974e046994d45883a10ac69c4d238f0a1cba690c2db016119d633a8705064d347629586eb24964a22687c211041e0a1a67bc55d0a4e1a542b8924b0dd51c463cb8710997f0e6c1bc4c6984fe4e32622c05b047930fe8d891ba976f1c3c2824b838bfa0b4431849d98bfa18b24d5c5fb082d1ffe30384188ffb0514272477182be05640f243f98a9e05ec2ac43ab8a9e15641b0c17b0a190afe2e7805307f10a662e785e6852b1b749a34235807600d47844233847a0c6c40987fe8463096c10e4009846200241c982330b7e391a119c5bf0086120c96242318012120c1c98239000e38646948d6d04620d7471c8233052a39f411a803f0472386406d8d29066237ec15f82210fee1f34083810503d21fd445587ef102a001c336869f11e20eaa14ac0db000e0b6c1a48e830cda096c1b042338b7a08d2118c00704b600fc06d8007052a08ca004c3930472001c1188e191a5235b4198803f01b637ec0048e3f05c208ca14bc023015d08ee2de866d043e0c9440a87ee846708cc3f7821f0b0a160419287fd047508ce31988150ee100261c982331a5208e470c800706ba38e414b8009046b0d247414009800e0d7471c83311bf6082433684951ce206dc11a82b505b622f473e87ef0be6096c40286330536002411e85d31cbd08d624a8e710b7a001c10483d107aa0f3c3a58e7d057e17cc5b688bd135603ec3f78b1d0fd60e7c11a8ba4852f001c6948295866235ca119cd29176e08e470c80071a520a641ae8e39066237ec06d820907a20f54622834906423a0c11982b505b60f1c1e488bd1cfa2e0c62a87ef03da1c8c40a83aa846716f41ea89d907a2311401f800717f60d8414b829504652ede19887dd9bf60b840034361807e16f4634821e85330cc46fd800707a60f546ab4231872608e400380430b7e0a646908d0f01b608c41b08d22846308c424b87dc846308c43eec3491aa108c611c8d210462347467b80db0b7e010c003866d0fba3512119c209046608d48ed47dd98d20b4420f8d4a8463036c2df8043000e1f745db8d2306923544336823104c237a410f87ef0fee1fd440a87cd1156041c34f81e90a6e0eaa5dbc00707a60f546ce47dd81b616fc02184971aa21f741a48d228fbb001c1b0c35d04ba087c3f78633102a0c942c4823f00a232fa14cc007045e0f443bd876b07aa0cc41b082991ac637dc24984971c4e38d40db8749079e0d2416d8e171c62097471686671b590a661b087dd0532362c24b87dd1c7e3bd4003822f07a60f541a482e11ca20a1c1ae8bb68533001c13085d11abe30fc6c281b7053235a46bc83491b2d35e62df804307be001c104866d0916087c6bf87ef0fd617b42fa93731af10a6600385d104c216fc021835d043e1fbc3198815047e002c192866d053130fe00385d104c216fc02184911b2e0d246b4835d043e1fbc3198c3e9abf001c13085bf0086124c24b821f0fde18cc14c81b71dd20d2400385d11abe392a14cc00704c216fc021821f0fe622e43f78633100a1fe41ef83d105320f3c38e8db90e921d1c6d18ee29b730f441e7871d1dd21d2c77d8da3857e17cc32f861c8533001c2e88209056a0b6c6d18db90692) (q (ReplayFast.packedGroup 6 0x5bc0a28ce9006a087c3fb87bf1bca01ac026828f04a905be2e780f315d2324421c8d331b3205bc6ed8a270ace15ac20f91f1190136660798ae91922173c72185810b121da42b285690eea3aac37e86e709ca120c513804324e9365613c93b69b070d1c34c4d7d85a60bdc99c4d618b3e16443184d458d3212bc21c856702de346468d8e311b6e36ac20e8dc29a3f021c157475386861a62253c6f91a3d086e3e0885482df016425387530dc216cc2e08a2704e6179c45a87f904360adc0b78dfe8ea7129c3708699087201642b38d451a3609cc02185b3043e1fc445785e7190238c420e87529a3f05746b044a7894e344c68f86989ac312b49154d1f9cc6016467180350b66087c3fb87bf095a48ac8e58ce2894f344c02c85b30d32129c21c85670086351410f8d1b0fee1efc42383ed090638c468f84851d3248ac0a28deb19f5347e764841d1d5d129e2538d789a2709cc02c4699895e10e402c8d131ab6347c6ca86990b6635c40218d7d108222bc42487f90b82372c42b8d609afb159c68d8d7d07da10742418d851b111a666cc84391a26347c6ca8059095e356c2d98d7100861a642c88d831b920fb26c1c483091648a46c146999ab6010c6cc86990ace346c6be85b31c1e0fb420e84831aa23622707c5671a3635f41f185b3040e2c0441f88410fd622bc2fa8d611b9716cc58085fd05a609cc9f5862c9b9321243fc8d5584e6087a68fc4391a26159c2b58d551a3d359e2b3856b0112106a68fd1f11af91a662b485670cd619b46c18d631acd12be57484af0d32159c2b591f11afa347c6ca8d55883e35c268fc1b71a3d178e34e88b10bc5347e2b285671c2d325e0d985650ace12ac2a84ae98d3212bc0d985650ace15442558698895f1a6421c8d131a6636fc6a780590ef21da4333865f0b9e16b465c8d3f07ca330c0298c69115a1e941fd84af1b4612ac68f8ae91c1a0c3c69c85f1059626fc3f544af997234fc2b3866b1aaa116422a84af192d36fe6a28d2c9b47082c2d693a88d330d4434c4c9382a64a341ed46998d3210e42b3856b1a2636546c491f1084635f234cc35308720d442b38d131a3635f41f1923904b20b640238d8900b22c042e187690eea36642d78339068a359c6b586fd041a19b43738699079618bc6d186308d331b9c2d783e316021594059923d173a021c34c8d61192623126d1c6590bda4c242f1481b893e35fa3e1c0df0cee206a21cc4391abe368c3e1842d1ae122de2518d7e8f8701646d184391b7e32e42d68e0d0aca159c2b5842d1bfe289c737820b058217cc25583e51b9222dc2a7871d0f8618726d1c0591b4616c47404da380b210e46ca8e111daa38347078ddb0ace15ac20985ed1d0200f46e5883f07da10ac2458da31dcd372e1058dca9c170b841194ddb8b9e3a926e5c3e50fd619dc3358e3306863bfa6e4c5f30fd619dc3358e1d06863a1a6dfc42d085e39d26d6c03b0b660b0c139821c95d315a42b38ae89b47352477f4c8388a630c221ccda3190636fc21c4da3887212ac6414d9d8ba20144136823c95d32b6c574845315c1363e2d991c49a9716cc10e4d49836a15942b384af1c1134062fe82b0997312946bc4c938bea1faa648c5cf1b61323e0ae8e82990735f42108d709603173c6bb4439887210ac5804c818b9e3a32580c4251cd1289e2e78e62944712847644a138aca15ac435c5e50f871964227443988723ad23a9c5cf1d3110e62108e74881317f431543f389d234d21f7c5c102df1d1c5c14149a45e34d2080c5670ad647c202ccb0100b212a472840b991aa229203dc5650ace1d142aa405980b239ea039c7490a9d01665808d7f1d9e15942b380590f8612146c78ee10e92352a02ccb0100e6016402080431c8e363a039c5bf1b920d4c5804059960235fc767805901ba037c6c783431c5d01661f6883f08123a7c58085691afe3b3c1f285670ad601646418a23191e03041f887a300e6159c2b48c8f020204ac2b58c8303ea156c3eb886b029e1d4c202843c80e7159c2b5807300fe376c6a4405987da20fc74f8b011afe3b3c03d805909da36b202cc101081207d458085650ad2051427286f91caa35fc767855b00b213a421c9263112a34040a487b280b304040fa886d0f4a2c046bf8ecf07ca156c75c8e0d1c16082c06080b908c616241fd816f0ce601648d6416f960215a428a86ad192502e61f2845907dd01ee0808b010aca15a40a284e50df2395403d8d8f029a340203dcb011afe3b3c2b5856919021164080812b14260fb441f84091d3e07d41f2855b0ace03cc03d805700a60fcc0a887eb0fa217b43d984ed1b3901ee07981010ad615a4640812b14260fb441f840903ea2c042b2814509ca1be46bf8ecf07ca156c3d1816f017205443e887b300f601e47538eb8817315ac2b48c81020207d472a8b011cae0af405c8793029d102658085650ad235fc76783e50ace15ac64a8c91190a289c22d84591d3e0fbe2b3856b07e20fbc3d187eb00e210242f6841b1d712c062b285690ace3be473d8da30b763ae420e84211dc2352465c8b010aa2153c0c481b30e3a363c0208dcb1d9e0fa48fb92291c5e19a470f4dcb8cd6372c8db4cb99cf6368c75c841d1dc23be42dd85650ace120c68080371d82363c24e8ecf0cd60374765869f0e3a32e42aa4ecb9cf6340477c80370906) (ReplayFast.packedGroup 6 0x3741f688490f9e0fee08385650ace06245a683fa82970d240a543fb9a3206446e1414b87f609cc03d85b10296010c2508d270872102c1f688490ff236b2250c14b008616c4253869908164f720a5c07b029634641a68d268297052c1fdc3531b49052e008816f0b6210e401c840b07da210445785e70bca1e2442487c1107e21b43d283f301ba1a342ad834d199e014c15f8deb07f60af431d8147029612d49a180bd11a2236c3eb88a309de19cc23240b981724d0a1f9c07b0b62206c69f84390072102c1f688490ff20fcc7248dad069a36f21f9c439007216c420583ed10921fe4250827707e5128601c821f07e70d4c6de407b802201ec1f980410816206c67a85b107da2104457816f04fe284a1f9c5b1095e1a646a284a1094e3b546de8e49008609dc9e4407b944e0d4c25685b10ace102c02080dd07da20fc424886d0f9e1fe408381890cd2346c03d8675043e36dc6e183f3067a368233ac27304fa0d246d246699aaa373a256c349095917763c59352895b12b413e827f19b912b62d8816f095a12bc20593c2895b00442d8816f0bba12b49e18698895b16c40f084ad0cd216c40b783ed109221043e088af0bce1b8491581451bd6333a2eec01108161a642ee8669806e010c66745dd890a120c2d883e102de177433487a50cea1fac103820d0686368233ac16f08aa19dc1fd80530686335a334c5650ace1fbc10f87531b8517762d885ed0be2359c9e48db68837081c45e920111ad102e241840b1afe1ea401f85b3002215942b4841b1cde338c24482790bba39d43fb86e50f7e1be43fe8dea8837120c6bf803f0b6615942b4848d19ea19d413c85dd0df21fdc27287bf2395102e3d4803f090600440b785690ace15ac6748e87091e39bc23d922901aa008c334859f083639a42058ce299d31ea401f848301e600440b785690ace15ac24b923f08f648a406a80230cd2167c20d8ec51a1a102e2d9820707c2014c2ee87ef0f4a1e8c3f5840b057d1ea66748d330f5236ac24b8dd48f53120c07985650ad2159c6c18d85092e48fc3d48df49b0b120c2b285690ace378473787a9850611ec914801f0b321ea26c1c48301e6062a699cce9090600446bf8e6f1b7a16c4020834d0ceb39240798cf5246219d2674c48300221234244848f1b563a1c73a834d0dcb1b942d68d851d011b96671803301e648c471e8675a4560a040a686e1244112e642987f6831f00cc9f1418b8ed215942b4877524621bf42724011802216c473140119cc60f7c25c848319d2238c42288ab109220fc33a8db1095e372c01986e500223a6424e8e93031638849198ce90cea36c4257814d066a390a0c5c3df11c620fc4368815196e48cc0a38e0e80233aac3e788151cc60f7c2418dcb01e615a42ad85670a1e12c41f4845123ee3664710820d111a49d4919869f064a062c0c780110a5e3a6a372ce630972120c67486751b6212bc372814d069a390a372cdcb246512e633a8db1095e1b9425c8e628dcb398c1ef8ce911c62104457816f0aca15a437284e50dc209fc90d46e58cea36c434ec4af01e60d14918467599d21da43ba82170b6609e433a8e930dca3aac6ee869d1a66360c72186fd051e1b9c5f1469d8cd600d46e5848f043e4e0c3fa814511561a74370922a9bbb33a401a85b30bba120c33a8e9307ca33a43fb884711c6398a6bcc0350b6631a416288b50ff2363a372ca270cea3a4c372848d1cc51b966e586751d2633a401a82790b6637743728e211bd2087c0a387ef102a21b470746e599d209e46e58ddd066e390a33ac67510363aaa33ac5690ace0fa48fb8e211af219d424b8e628ceb33a413c93b70fea22ac01a8dcb04761fc445787ef102a19b42d9816f0ab61a7434f8de90dca1b8c9a78675103e229432e85e49af3128434c4d33887234cc34c85650ace120c6bc8e931cc612143a98e989c1f19dc192846326c21b2c93d4dcb81ba036c6e58e930d1238826f2c2790b6637740058cea9bb74ebc10f4dcb8ad2159c06a80dd09023a4a6e4c1b1261d36662b485670cd619b474991f71c4132461e580b0944f0d5434c416f82de289a3d4c255072e0e6427245dd84f2087a0b7c5cf0f5205bc24184b9892e12347558d7f1d2505be3d4858102de173c2e885dd1d561be41be85cd0b1233a425c83371c4112e602083ed107e21b440a85650ad2036c9198325028a051c1b284e51042127c4418e930972118a2eec7a900821774648834502dd2c0602083ed107e205406d8325269e48ca2eec5810b1217723d4c5cf02de16042c484af0d32324425084a700863a4c755848b0bbb49d41f685dd258d1d4e0d9855082df173c721858102de374467487531d26289c06e848d196d1d4e3d4875302dd1ea62e78e4319d20a040b78dd10b023aac3d484af192200d410f87f511562c04513848b1d251ea62e78e431d561b9c3b487750dfa33a414085650ad203cc019814d246213942418d9900161ea40354c8184ee087a580c5810b12227a0b7c5cf02de2c04640803319d132060b78b010b9e390c71080db19d232046ccc581090632dc5134c8182de320464892310ed21dd49d0922a9903173c72182770b02087c3f888af0fee1efc0b792311602388406d8ce91bba0534241922b0dc217ac18c806e82df077c3ba83770ba2173c72185810b9203cc5748c9104ee))))) (q (q (q (ReplayFast.packedGroup 6 0x14c8e752f1915a18cc62252ed82820de2974c043043d34ee69d87eea5cf1acc2e352c786322a72960d3a50fe547fe8ff828e988b174c62252bf86322a6294cd15f1ff210848a1528b914220ec945517583da48120ddc52d22ea4a220cec8871b9d066e0cd81bb03394a5e01f821ca51b07040cb527f8a5e4cbc8f5819c9cf7436473d8bb1062a2a9a93ac78d24e948c67e582c7223d02fe91880bf24f7089c1475229862248a205fd0d9017d49e602f82549f333e647ad82671e753e6613f826521712f3e58b8381179d39461858e509b3b3e646ce527583e64afa055c085015549c604480aea4df0c3c579525fa4be422284dd0891f4a108484d525f858e3e7286cc31121b1495622983f2a49714bc8c75247830a0ee274fce9f2136422420e90a6a47f3c941338f34a3ef017c8fb5231868a23c2832c4291f39367683282b91f490bd62e88d9d05ea1792793c2bb1e4d3e6616382bb1f3148b63c691c583e647123d5c6c319ed05ce0b987aaa4530c3c17e8abaa1b30c3c1858a909df71edc0344d27a05e2d3482940bf817e3bec86c8d26a43f1adc2e34d27851e2ec46938c39071a4d62693c7670ee6349c6d6520f8d8604a48eb52018f1607d42ba51ff86fa0e841ca839f1872303c594878d03e60f6c41b881f259e4d3a055c1a30155474e38188a2a32b465411e48539002214c8e951f786d209528fac5770e99478640f93609df7436405f828f1df547169a7937b07b546fe1c18b1e9df7436405f919b1df646fc2f0907b04f636b28dfc0bf21b2466c8df91e11df61dcc26f8baf03f6412c2e38383067a4adc8e251bf9df60e3c83e865f20f5466e3b387730d5e1bf286cc0bf11e13be60198f2c9807030446248f18692171a40cc3b3056116ae95c91be817f3be48cd80bf0b5510ee0f9904a817f17143b38773044e0d141a8833917621bf41808c3918061e341c68657223a43f481090d9183e125c61280bf07b6372c0f98c3309aa2ca205fc41f137e270c31a883910d21f7c06d866d092e010421e843b00ae02fc06087af0f8e231440c8107085a23c425a8326a3c743f42168fc6a3c30c5c58551df8dde476e46d91cb90760f6a8e2c317174d46c618c8a54a33716ac32f8345044e466a8d6c22f04824d428cdcbb104fa466c59484df232e30ca8cdc5c50ee61d9c37e8c39176209f413f878d04ce07cc1ed88370fa6207c9a78c0f06724cfc1bb519783f6412a877c4dd186516ae8cd83450b8a45cc8cb85ab22360d4419c905121de010424b8386a3570c6454f519b9df20d148cd82271761466e13e827f1eb9463e9439175a3be372a825c793252e372a77fd21f00d13bee18b8bb29df3089c73d4ef39eba03447e44eef8cae113a770c31915513b761838319152d3b560db80b09d9f0c645554ecb828209041bc4ec1848232fa75cc4410f613a9e20f90989d4b1b0c3774e9f9d3e421421190809d3f107c21490969d3703743d14e7b86320c5c53f4e57a49615d2460c6610dde23544604e55954e0c146014e5186222fba723ce472102109c7ce4e47885a107c7cf4e43810e02ba719d14722c610847fe4e31888247a2717c041092e19b48ea4e2182564b4a70fc66d01b60c9a1fdc0db07f52336028883f1092210431987c1115e2332071c21101c51f0e1f287c2987f00ec61f4cb78b6232da5e8c3e317a1385e9bc930c829f07d40a742c18582466a44fc5af113d33de3c08cf698d316b46344e158b6e4f1a707d34d2695185e3c186169beb07bc9af43038f0a4c9217dc30305f51ea60f787a88ab7145c2ad4de9807e087a0a5c489029537862d892808e230f443884ddd81864bb26e7c171258115c62ae85709b370b046cd4d33827a34ca6c7c0351b1d32fe09a8cbe846b010c11a48e387be238a46bc20b11ad22f610388bc9b971e4c8ba4db185a64ce2574c0f315d126062b3918e86070c0c17f898085f7243c17d89149b5b4d64137827d1e69366e03a85f30535366627d84189b0b14449434c818b62010c6404d838d860d8a6bcc0870106067a6b3c023002e06b40564d5582f6142269fc7730ede1a2c9274d33848e0de2693c6fd0b8a33a613d9358969b124424b904a944f0e641d082509427036c25649578ba208f24aad12922561c8c892481b8baa095409992788ffb07cc0a947a98a2e4a223a9c95512ae16a2372c1ed03ee07cc528451d88a6147482246758122140420c4673810e0ac2334c7670ede1d322f3c16303aa4a622adc16709dd154e0f7819689df07bc0cc44b583da4a52253c31106322a92250c78b2685100e1f087a50fd6100c15f440b9d8a383470a43858b5e1b9c1c2939c87f719b419243f38f1607d497c935c829703746cd407b80f60fec7408d4500f60fec74083f31b5616cc40d8e6f0296102c06e84a11a5a1d1c25384ad807e46c410f44a78aca159c0c481911cea12a42a944a180f60fcc6d5881b1cde0fec740814b007e03742d98207002205bc671805309421edc3f788ad2795128600880530ace346c73483e10f4a0afc20287a287f701ec1f98dab02de35e467143f3895e102c0a5807b1036004473780dd19c600cc1a68e3d029a4f8c3de87cb0209052e1a9807b04e636aa03dca2706a6052c1f9807b0b62102c02080dd07da21243e787f9043e0fea0a5c353029609dc1f9807b0b62346421c80390816) (ReplayFast.packedGroup 6 0x1fc9e7807f1382270e9e98a54938301fc8ff93c2937f492c5554913860a2db2468c52d25110656079819491831ab437e48a58bee18aa432c211042a0dd240ed28d02a51f0e44488a88e030d4414746138aee44622edc035239e363a278c5f70c59131603f82ed8cb24e720b9c3cb187501fe32782ed017e27044e2921526321dcc03f817316523b0460784c51856136c61c84f109aa30ca278caa703ee1e4c1c185750ea222620b9c64f02e61344619417389ae193c8ff8c3880ff193c1768aa7184a01fc2ed40fd8f021a54375407f8c9e0bb426f8b2909ba193c1768c390cae307c05e80bf1382271490a93190ee607c42638c2b02560e3c03f8c3b094e303c3c686c10ac61dbc31a875110ca1f14452843d02c613c41ff9353186101fe05f864f05da27044e2921526321a543c086c1025607c432b864f183e02f42b189c3137e18d43098c0f07121d448d488650f8a229406c80fb01fa10fc21e807f0e061c141f881728c271dcc25345db817e4c6417685db0c9e27044e293fc82a314a407d9263250605422edc6570c9e307c6198aa7017a18d461c81f90f1615d444a8861087e228441d8899103e27044e292150ee6176c5948ec1181e0e0c6e545db9872096416f8145235a13942598c45269e303c0a08613052902ce00d802701650bb617684dd0bb5177e2368d548227044c1ed45db85da4d7c17683191dc24fec55091ab071e195c96385630632244c05f86550ca64e543c882ed2632193c31a8773094e4afc31689c914de500436085df02561a5430a86eb1182236446885db11062074451937d26ba360c38087c2939304a41c781f30f222722a00cecf0d4e152c33444a7872a129a8d5c4d123551d4646a87510d1a4d0a9fdc4c705d9184e344837a894f0904a00446b8ede1dcc23586a90d150bb617684a68bbf177c30988c0a7931d449e44ecb84820e541464c93808a048a4e4c0fb1925251e120814106f6272414a42eda63202fc1768ecb09c6194c32a93f9128d3b2e1768ecb27f550061968374a7ff0e0c8cb53fba632194c32a80bf0ee63b848d893951d824afc361878f063207ec1c18aa126fe226446a87510d1a1baa765c2ed26321dcc2678b2b232e0df41c18ecb163d0bb69fd82eca7fb48549fcc7670ee60e849fc53fb8ca6195405f87670ee64e548cb837d27f31a9437e539586324fd2176c2ed232e4b361c7939485db4c6412080bf0ee64fe4982837504260bb41968329242a009c96653f9872a4c624e4c21507d21a242d449c786a60a3a4a3c947129216a24dec9c7139216a24ddc9bb137a16a24d9c9b3136a16a23a8c6cb025e1dbc3b9887f103e1d429fbc32d256d4c663278e7a8bc317849f946f1825207d437852d382560fcc9a1848f26cd478611793608ea312dc98c8451063a1a2a378d1e10ae91bb637887510dd94786969889904ca47829fac917122a16a29f9c6c10ddd36b66748daca7db0c045fd53cf95520c1460253c3a79e2a92825c78527d9220605184b4817f02fc3278881209602fc327927b27854fc638293c58d2a1ca293dc39f24f5220612c888127894fbe06581e497a32f4417353ed8a5615ba2adc1ef24c6225c05187db0ab54a160fa8525092e4a12431cdcf10c637729f5c50d03a612fa9f4c1f502524a12957d2af032d4f9e1c79204a6034c049ba53e5893a143212dc27304b63cfa9f1c78525a54ce645d9338a7af09fc132827120b53d1e15b8f46a6731e0434a93389f6b22ec9964d9d9f6a36729e4c83707b5412e05f844d017e193c9eb904b27c22a92825c0bf0c9e4f5c9f193c903ea4f9417e919b20962af29f2c1f52336412c55453e3a7ba2952181c1f519ee1a543ab8302a7c30bf455c53dd85fa295a9ebc30f017e4f2432793cf27a647fc9eb53d981f6066a984d30919754f5e05f864f060a30148cdc3a123354f562a292a297f30c145fc4c07860a301a9e9c30516394f3e1828c009bcf379c37553cd8f1615d29e5c023003e032a942d28524c54f2605f864f278f22049e193c586160c0454b53c3910229fc17e8a8091030c541878880a77f0ca454253b982820dea9dbc50d093a15629d9c2712011348e9808d22a76304bc25b5253a4a64a225e5c12902562f2a9d6c78b17dd086e0299387043601a282fd05f1f360adc7d7505f85860ae482f4c4590a631129d4c7850a4e4a229d3c30f14cd4e961c7838118f14e861c18ea4a73b48a476e428784820e5414340bf817e39ea0ddc79303f606ea9cbd08704e23da2825c38f20954e460948d828f4f01a43dc87a6a71b465c5d751ff871e10ea8e2c50b0a0a05fc91140bf817e170c14783a111e202fc2e18289048247148ff9383045e0a3c1be926f061e4e3491684df14cd4e3677788f0a7070c3c56353818f16208a9bfc78f0ae94dee296929091831e2446051ff8622471605f91ff017e170c14783a111e202fc2e1828904824afc32b822f051e0df47708789089e47149afc4df23614d4e29e850aa3ff170c8ff53518faa1ff29a6d197164d23c69148edd1ca904fe09f8256817f02fc10b8e7b11e20a3a9a5c5cf273d4bc69788cbaa68f014c77fceff19754cfe36183890ddd4ce6298872ea64b0df48cb530f8f264b4a8c2d1851f923ef420f8fc09d373a6c3f74f719efe3dc42138f0ea61b0e3c58e43fd8ba60ff297cc0351b1e)) (q (ReplayFast.packedGroup 6 0x2ce61828b38a82f14fc9515415966a2992a09c78d15a62bc45628acd03e6158c361937d10664a32a08c30513cd503e3e788b4a81b088c144540b817a02ec6264c5f98be2bba65fccbf05aa0a22a04c7051599326629b85210a663262a03c28f06d20a22a02c57722e1500618c9400a8070c146325401860a31429ffcadb060e2aca9e6c1f927994ff645d8724a73b0c649ce53fb8f164b3c4114b89860a2e229fbc89b2511485e90b83c70171485e90b80b898cf0c146334c078f16301a9fac30714e103be077847ea7db14f43a653eb822a489a9eec0f306b1477e361838323bd0ff602d83fc988b0b846224aad955a2b1a6f7d3dd071e37ba9eeca6907022b229e4d353231e2bba499c30712654e761828c42955b0c1c5564c57957e0c1c57a419b8fbe066a570cc5715c22ad29c1d39d2705315e1828c56a73b0c649ce4c578632315a9c1d38315d92b861838ae0966b0c1459a4c5f860a317a9cec30518b945e69ce9179060a318a9ced17915e54e569ca8319060e295a9caca67060a2cda9c1c30715714d7e00c80250159485e90b8cd1802633429a9caef15ee14bc53d53398ede1dcc9f542e781860b9a57fc38315fd4c661c1894e93ff0e044ff5301883a10ac7f3423380b608ca963c52f26014afe2e08628a3c7478c88d51e5a3ca20ca947d30b10654a363c683daa50703a4091527f8c2a45c2937c4212061477e3c691dea3a3173c6344d33806a474259ec383167931c636086c318e131d69168c748c0334cc9aa42b38c020aca90bc22305120a3c1ca8cbea3bb084c10782dca31b02e47a3c39f1d43088c1474cbf8ef61dbc3bc8767197d34fe2ff8416861b021404181e4817302e498c80b9278d0bfe18682ff15111eae7a38f36817302e426f807f0f563bbc9144cbf8baa095a5fcd19117f200b2658c1ef24fd23de19c83b88f5702e426f864f017201fc05f877b0ede1de43b987ab104a23dc65f839b05fa3a849fb91a691ef193c03f839f11ee34fc1878cb1155a372c41b881f051a08bc9b084cf15691eae324864b0c9e02e403f80bf0ee60e7c47b8ea10f564fdc43285a88f5701fc05c864f104a23dc69f84d919620c3c0fd87aa9d430c3c48d47ab957e2ab43d58ab29a7f0c3c55c4cb1861e0e0c5564ab7825e1d42558c5ff23d1290e0118122928f12a424e8d3e90630e248ee41bb871e06ea181c38f1b0502e605c807f060613e618793dc860702e427c83028bbf46349ba430380fe0bf403f9229104a02fc3b788311236246455f924f06062ae4226922886070e3c9258303231e29c455985150bbe2ada418c30f00fd13e603f830f11ee01fc05c8825245202fc1c784f908764f8227cc38f0f1a07cc48c891b249e1934558876f0ece1a9c1df8aaf07b620e44198831104e13e455b853d0cc61d3247bc2fd00fd209617e830f15791d4628b816711ed0c36559830d177913167ff82bb201511ae297928f1be902e603f864f01723a849d340b988d63a84412864f00fe49bc329877300fe193c73d80bf098a02e490a838f061e07cc3c684c715c2129c35393c92705194e1878aec88d711ac3278ea100fe49bc1c7830f15ea07cc9f3883711aa194c2688ada8ca71e3434a9343098e2b82235cea1104a193c329865500fe02fc3b98caf148a290c6588781242a0c2c1c781f317d20f6c41b88d5128e207c3c0864f0ee6129c63a86c302520d8c3a8831d08d6328a4a3c78119361a5407e93430d86328c4a38c7489e3193c27848d381fa4ce446951dd8f0247728fac2c505863e528eec1e901f61a5460f51cf815e3672728c04722f52096327807f104a3a847288b5506162c5c3278773094e4ffc59e4e519d422094327807f0ee647fc72884a7274a10ea8d6cf3704fe42aa808c2c5056e40428d5c33306720a3a2efc5430bbd3a86188807e980f4f343608ea0904b193c03f80bf098a485403f864f01711316188830f126502e6188830f126901fe05c807f27f246b4262407f80fe4f1a05cc0b909b220925fec76f0ece198c8fa49c18e8a18c2412c82509be02e2412c82500fe4f3a412c07f278602e42628825070601fc3b991ad138226ca5fcc10d02c1209605c84c5154e20925fbc11503fa200a4e0c39727ed26ce5fa8305153123ae0fc8574904b01fc05f8c232356192c32489b30ee60e7c9fb93ff18111316262807f1ca919fe293918e817302e403f89c28c2707b40b9d205104a03f205cc07f279e2704268838f1382473c0b9864d077a0f2c03f91a9278e18d460387810c262fe42b1853101720c145fa8bf70d861c1490b93f081730e5405c46138f022a6c29893f111d620ec0f983da81731a543c0807f017e18d45fc85630a62184c35c867f23720c145fe80b917ed05ce2628c25022705cc0f9878d0a620ef460b811327e1473e4e084d1071e473a3e1c5631b9e1c243e151cf80fe46a48e7878d23b920760f4881d07b5477607d81e907b620dc41c87d30fbe054c0e08533032d46b6325864900fe02fc9fa91ad060a26a28e7c91314dd46b6325864900fe02fc9fa924f135b0c144d651aba7da2eaa8d4cbfb060a2a7a603cc071555360e07d81f30a6a481440ec83710721f4c3ef881c983f04a43618de689f310040b8870923ba13e4228831d1a7d2a9e292918e939314ac8c7413d86ee0dd409e825281731c1436080b89383) (q (ReplayFast.packedGroup 6 0x5fe0bf802ca5af4b5c1ed52fba5f60f6aa2ac1db097d514e0ea850ca8a31c3c28652bd830a4af2389c7130e2e16a20b4c2db02d151162dd9444a89f00640148122948700545214e1b8676386aa26c5fb0b5117d62b1855f010217d4207544b803e048aa24c2b5016105a60228168a88f1fe46ca544589160fb491794438abe1584335845e9be3158c2b08df0a88348bca1fc55f0ac20374230543d8f4a4e1a949c05307ed0a763fc8d8e82d306c4949407d900a01f414e81690f450c9633b8324a66f0b3499b42318b7e08c2a1dc03100d150e61e986d30ef94aee31092ba8fff024c3ff4297802e0a5a8bed17d04ad479e106866d07c6173c8f35331876a4cc233dc64f234a19ec179531382ca4b749899370a657059499592dca86f4134818841d208150d600e80c504aa4692a19c7b1284e105aa18c2cf01611a0634286810ef91b5636a877d0d0a12faa17c4872105427e245909ea85b467c65d542b85b63b52a14c9ab0f62509e062819e9fd73fac7fb841d1fb119ee06282b08cf319ec33c877ca84b043c08e9268a38f03ec0a991c7096d503e36786cd0b5150061d08ea080df1e6c93586cd0d461bf2036d40f020d0006037800100d92f0692b8bc1060a2a429ffd40127fd495e18c8307150145ae8b592571a4d508e549831917dd508610882f8a83f04d40b051af807e087c8d780fea83b1a548a7541b8cfa11e2a05d40b06320c3c612541395e60c3c61c540b95b60c4454f516ba2d64512a01c60308254f5e3b787630ccd4f562878570821301ec02c41038212000c0814eff80a6197c2d6827f1dfd4f263c88319152a4dd454241c3838610f2870c0dd01b643829cec497203921f6288887ca53716fc94d51e583664792822c60b2089129e36b84a6a7230e249c8537b8e1e4f52976c6dd25d938c62ff8e30a5a34c7496844038b9e100a68ec7811a394d4e1c5838d16914b9e32b83e725ce34fa98cca35147a114c51552f78bfe104a973c025242949ce2478fd0a2d745ac24690528d4316ec020849724e61a8205ac5c301692d461c68b50a59b0ccc1bd4bc987062f228f3c5f523ce235a40ec79110394b2e3c892aea58b0a542724f059e1e09ac78252af81f6207291fcbb307062e9a860cb0b071e2eca7a0d0c11efe09ac7a050c1850209a48605233979a0e0c5f5505ba0b63cca84ec491090a3dda82dcf2d08563c0a12dd3d704b648fa82bd09d11ae419a80ecd9f0b7e010c9624f358b7642b2792d017204a122c80e426181ba1234919425da0ae097479a8f2504d63caa12ec26104ee097479f426184c23d6a82bd057050209a413a905aa0af4abc82b826d20f54abe13c825f21714a6e2db85b121554a3e2d985b90b7e450a130c2611e75485e130939ea22700dc8ea50f9a1f2125c2469112a1f3440424790f89e9719ac3368f4a9e37485c78c8f1b09163c8a90bd217092e12347bb52179eda123c7b251e5808a129494151d78cd61a7a8dfc37b074d0e1601983848d13010424b91d481df1a24077518d807e3c628bfc5b9043d41162db91f89fd3089c9734e5783de4b2a44dc89b25d5319e10782250059307e96691bf16552cc61c48c1e95ff2bfc5984c5181da11ea57fc38f15fd27fe5c789fe989b4114245902c8aa7059c28b85529897088c113862c971f0e3c98c4b89868a0a3259cc03302a52c0e0fd81f303da2c0a59ac70502ca4abc3954b31971e0e0458342338ba608ca4ffc9ff12bd2bf62368558819b46340664ae190c24baa56ac3610a9d2b463c58e5709412b360e981db012a464253dc5ff0882104a52bc319280523960b282e383f20b8a393c6950a4e4c8a2d5cfe922b62394217842b2265033605c83c701720f2406642e381364dea066c0cd089a0b8a0a7c167029d08fe02d823e85c70b8c2d58b3505c616ac52b80cd0c9a1c9c05c83bb0ee607c4a05838f060a2e146238c4d02ca1c142b19205107220cc0e3812918820e5498545ab81721c9c17183bb0f1607ec53d8b39060a2bf42d58b3094f747fc3934a57860a3182171c727019a193431a877314f60b8c5328ab915e229dc5668ad30dca0e3ca0981650e0a158c0619205072a4a3a171ca7b0e4e033432687730f1607ec8ff8a5114ae296c5358a5d01861c140b2852f0aba0b8c925472798be1c9c5c48c6714f64cbc18292b9189529ee1dd80b88e4f317c05c80cd0c9a1dcc55e8ad501860eec5688af70e0a29ec0b2879326a607ec2ae93c905c74a241be8def26162252066c0b9078e02e41e4939505c64e748bc921701720c6406694028d6f14d494d46a98a6e1ada066c395077607c48bf8773071e0c145c38c49060631449028833104e4d8c354831d01e6033235bc16526e103368dc837715c204942b080cc85c702e41e49395273a315c0f991790f1a02e41ca83bb0d6e29e455d8acf071e481499d82e28d6f45e49fa838f01720e541dd822322f2485c3b9872685c7059438286350ee64d8c96e831d05c646e41bb8ae1024a158436091d68d531dcc1ca886504464d8c96e831d05220dd41ac82dd04921adc35485f70b511c9e8c1870503e61e3490291e5106e20cc41a82910fa6209c45d82dd26c6182c18e872706ee1a3409292f706b1506630a93748bbf177c96e51e5860e48148c191e514e14e7605c939522f22ab41c4922d045e5032556d39d1559) (ReplayFast.packedGroup 6 0x232646489a2a96b1e14235543da87a20faa59c5bf043952c631e863b143e52bea4589ee919318544d3423f8ba608fa19fc1350736090492688c902c20cfc142549794020a5451c545187ce0fa4a285495a92a525c4bf453d8a7a2edaa56c36b04a952ae04b9294a9531dcc17954a792b24af44a854a583121552a51c9fb052a28caa50c4011429527e48f8295125513be05184eea93b1e2c2b7549ba936291c3c78a4aa9371e243c58a44a92f525c524549992da0a544ba54978a2e29025dbc3e707d22edaa33c70528cd5256a4a85230a5e28eaa4ac9790a2a25daa49cff701a23df2a48c09b2529523e3b19276a91b047c258453f8a7e4c72a45c6572915499e9339277059a46f2a45c3e701921112a44c3e707d226744cc899108a610048a94987930e0c54180891a930f24441828986a90f0f9c3268444a90b0f9c8ad531d82f64c72a41c5310a3229024d6c9ad122e0bf448d49ad861e26b2a40c3e70b5551fe19486708b0716342cc8582a8fb1a1423c52ffa1824bfa2f3c7050bcd51ee1878a8ea13707f40bc4e479c8e426aa3cc31514dd4cee96e933b22e951de3be850328e151d639f87350ef951ce3c582e2a8e31a0423f546f860a2efaa36c1650a5a028c948546b83de51a628b92529727144c29685251725519e29781ef2425519627e871aa10741a469a9082a84314ac2928be4a833140c25854138bee17e43be53ef82520e249a253dba49629b29dcc30d27dd0b262df82c8a5370c5c94d53afa31e2a3a9c9c31515e94e2e90a85a90bfa067a989ca9306162aa2977d2ef162d4bfe5d78b5924962ed297cc53726254bce53c8305170d4bbe18a8a66a537294c18c8b16a51f0eec9de527da51e4a6c84485ad210d1aae35186ab0b512bcea118317062a2bca770d41306223b8256dcadb062a2f828cad31b0f6145ce1ea80c50122079287cc2b5015d2ace180831515650ab62fe82ac9e6b0c5c180831515750c9e33683269e4b193c0664eff87062a0a156cd01055a022c17b41e18b7e0782776c745257d3b9e2fe82d30ce53b763cb92769d9349f40814e9980fe199a72ac6dd277103be27d80ee9c9f03b427d849d18a2393c25e859f1d31204621690e3085a437475a8f488947128c72a4807900e204418d4eb5806233ea74cc67503c939f630184ff08311ffe3ff923b082939de0468443082939d627f94029ccb16d433593db23ad395633e8e4f89f611fa71cc24105ed38ae1c092f29c3309e497c4e0d862e381e18c8a949bf7042433c4ded8ad24bba6e1c4bb0dbd369e2c886289aff17043164b55a74a2d523ebc1290fad332e0038265199513de289840125124bfc27b4d7d8b860a3a6b6c75707592ade3c58ab69a8709a413686ee9a531e0ca0c4d038b620af2672d0f91e49337e58783ee864b037c1924b1d963a4772621c5b70b6216ec8b94ba58b623cd2597c38b16a92c762d185950c512c3e2d085930c5126ce10994208fbb0f543cf864f0ef919c6369837686570cac1b94583a49e199a1f7c5770b550f4633882391c3234a41e887dd0b060fbc73e80070ef61dac1e983d51cee199c32f8c4306ba38e416a8347001119c61e8858307de001c04b82dd0ce2098c672467187a237ec1f78e7d0fba366c40487bf012e001c66f8d0300a219c21e8c3311a520f541e893bd1cca0fbc2138e7c8b070fbc73e8583058e0aec5878d288b070fbc2c18e390ef60f5476e89b30d0e39524d9c3d307aa23769e783831365160e1e883ef1cfa160c90e938b1a52109c732458387de37ec3ee83471cfa0d146d388dd00110fbe00383ef1bf61f7466f805104ca2c7415a82db05ae34a468185831b4d2c7666f83ef0fba37ec00381dd039e0f4c1ea8b1d05720adc11c8da71c320d441a28d6d02c238e40a6835d165d2c760038cdf04ca01441f787dd1bf62c741a28da7006a0d1c2c18008963b0f4c1ea83ef0fba2fd40038cdf04ca2e9411781dd039e38e4142838106a2058458e43ef85a24e4a145c1f303ee299202dc3ef1cea0a2c6e184af008201640b785b107be0fb441f88451156016c6f681091dda519444f8e4f0506350c75a8e0d1abe381c6d18ee69a870a2c6e18421083e350c91c8ee680b739d43bc81e30ace15ac117805b00e2105475a8421083e02046a18ee71afa381a1f7c28b1b8612bc73a848307de12346bf8eec816b0b3405a405b9cea0a2c6e184af008246541ef82090f46016c74c4d89841601d43d14d7f9afe3b2267dc0d11dfd0a2e73a8a230cb233ec2df828b00b2344c0b793af1b1d288e2b2856b089d0fbe24b848b14463622145d4671c560fbc1458e2b856e381a145c28b0586350a145c087056a39d41458e2b07623404a33428ba8d23bb48ca9465056a519c24b803f0b7a34041d4828b064d51a615a8d890586350c0438dc8a8cf0b14773519581ba036c8ca54658cda19ac8cace2b1ba23b22691c7851a4534ee06e848f0b0f19ac232458380ea161c2c18581232a0a6a2c3c21d1a761fbc2c3880505354b962d982791b1e4b9414c4d3b9a7608728e4c52f239136162888d8525fe23b228dc51b11d94a460f79290a8c714f48d0417f830605fa98ad3150e5151863cd87970d71517e9f8945d8706239c46a80fc8c270e0c309545b8ab24d92a2cced3091a39fa988d31126e1515e29a93110d6d51361f385c12899)))) (q (q (ReplayFast.packedGroup 6 0x150c98e4463813e001426889791492291c3c0895b0b4a164c2d0859b09ce0e3ca5b81f3078e0f6c4dd88350c363ed2218c4c31465100e1f486c10d86528a1f8c937143e02eca5743878ac2157c518409f800a027c2688a48847b0f9c66f41c3817a02eca5f409f800a134404f419587ce0fa4a53409f8f0e07b429b818907ce256c523838f07b620e441988350fbe209c45d809f0776282ca6292dd26ea025c148860b230a049e1a282dc813f06242d285930b42166c1f383e91376027c44094c10aa9027e2c985a10c6202cca42400f81660fba002c3e707d215b468e83f1000a0624007809f257a155425880f3024e06ec51f409f801e0fc4002852f0f0a07bc944889711761f6c44a88270312120c92581bb141e1c1494a936324ba4c8c8d9809f070d05b61f489f5052a285a0b5c3e9293d049e297878503de4a2444b87db0aa5003e1f880051a3a14bc3c281ef2512225c3ed81890ada0f9c1f489092922026c4a892bd12b215540b38195096100161f887851a3a0fa40028941023e12c4287854312b21c0c00789530ade22544438dcf077a2542007c95f0aba16942c985a10b36522c4a684c30ea6242436081f925122254451863d08922572002c3f11a3a0fa4002897d023e12c42878543147e003c2618a36801f07d43c29289112a2184381812b024e1d740078a1f09ee10040e1400f83ea1574a4589ef126e02ec3d98171001d049e3c292890e0622542ae8127143e228ca5884491495049e3c29289112a221c6e7800f877a283a002c0050fa62264900400583ea0fc43c28d1d09060f741f383e902da0a541c7823d023e12c428785432512226444a88d5110e001435e86bf0d822404518800f0dda1a4c093934502a600cc0b587c70f961e943f58845080e0fb49c2912082d7041c8db816b2431003e1f482950d82240435f86bd0eae07d43c29289112e22ec44a888707ba1b8c39285ad0c22049c3f59345115a31a2002c1f50f0a4a2444c88d510fe0fa414a83e70dde100c002800f041208344818901025637e49909345020e1f1c3e587a5108a0afc471840121be42f41b390f688071e140fa92891132235437586930d1e1bbc44a888710fe0f7420187590b96049c9a28153006610c49ae8a31243213cc06c8407246a041a218c0330b9603748db87c70f4a21b43f584630c7e0afc990412787ba07040958127146248649508463080e162a201c78503ea4a2444c88d50dd6225443f889d0aba100c320843102aa04ac319464183ea1e1494488950aba37e4319d1d31461100e9ae8403146110c6019889d01ba46dc3e3886d0b0e100e38188a6847b07d43c2848307ba0fa447d949912ea04ac9a2815301e600cc258850f2512226444a887f11aa2184990935d0cde1bac37785cf00a6037434991b70f8e1e9443687eb0f46230c2c3840d018218fc21e416d93fe07d43c2855d09060f741f4823d0962143c9448899112a23540b6888727de05544b688ff024a070409581270a8627dc4fc84bf0e064a8490c86bb1146101c33786eb0dde172c23186930b1508f6079811f02a604a44b6416d83ea1e142ae83dd07d2207c0b6866f047a04a43619391267e4d3c0a986eb041a036c2d7826d0ba201440798033236e12c43e3850f0c6620543f5928912ae200444a864126f908f63c2816d0cde21fc0fa848307ba0fa44b688ff023e12c42879289112e217411e80dd0066041c3e387cb0f9a21b442288cb08c64c8425093f30b9e37843498e65080610c2337c66f0d1e1baa11ecdf9299905b640f887f03ea4d740b68153025253320b6c1f50f0a157424183e901e600cc258850f25122254450823d01b2041c3e3881502da23440b894cd10031b0c9c883270dd505b61ee83e707d24af42a1896f11f625b40b68e71269d08f6443850f0066120c1f383e92432234495e854312de52644b6937d0dde4e443eb934f05ca172c06d804f04da08f408387cd100123462618a3087e3258452781f50f1623442879289113222543e9887f11aa3bec4bf854314825344261896123b607d45278a3926ba116c1f8838f16724d12a68c97f02e20ef45084efb87ce0fa477d816702ca290495e8a109df725840fa8a4f0f16234428792891132235443f87d3112a534407a80f909860fc64b091db149e1e2c0fa89070aba0f7451c932129a627cca458a21071e0fc43d9934527e602f4060827f1df5534e3d980bb127d53460fa878b0a1e494a468c96123b6293c0fa8d1d07d212c4079811f12fe234444c87d3292f0e3c0a951db87d204ac09494969a3b347452789610d1a476a468c78b03ea2342a67c78b07d2533a8edc78b03ea0fa41c791db299f1bac25093e78d86525a68ec68d27ce12a40fd94cf29a22504a4c838f1a3953461f383e9249614bc991838f0dfe1c0c2828958a99f0f9c1f4897d0a5e4c8c37f87030a0a28faa66c4c313ed52f61f489cf052a277aa4cc3e90d821b0ca4c4d158c8a34529f3c68d095214ac943931d0f0a225c45088bb107653340fa93e7297a28faa66d31d12b21c0c39454cb871e4a32a64ca31052a27e29fed3fd112d4c8e8e4932303ea2502a63c7930f0e2922a62c979096a282aa61c3091255530695e8a0aa97f286ca4589e6a97b1c0c3c38728a5d316fc97454bb8da60dd2a5cc0dd235d119e2b0855f08cd52de524851f1475) (ReplayFast.packedGroup 6 0x143c510856f1132225446a88a30c7618fc32183832742533c34b86910fda22bc49f83150bc9152e0b8819b12fe4c7404f853f14921e2c2ae850f08b613cca4589f30ade225445184490c7a293227bc4310a9513d62b881f5099e258222dc3e707d21bfc38483611481066e27a870502e2062400284f70aae14f42d285930d72027c013801b0336289422d846b88d602b41f3823d1fca112ca50446b813624a222dc4f5013e1e040b28005145207bc963846b0c16025c22d419b8f020f9c1f4869522ba45a48a08729084212340cd88e889eb05c40c4800509ee155c520870909ea00145178a41031200ac00d83e909be048c4b080fb0a3a152e2638a388a83137c4b0453d8a6e14cc51744f789ee05c4013801b031202b4226823c89ef05c400283f10dfe13d6013801b031202b422d860b02ca05c404f800509ea28a452489310a661e0434a931089eb05943c581ef05c64b1c49f445b800a05c40c48559290105c622d83e902e22604486830f0792259a22dc09f0f1a05c4a2881630a7a116c498946d0792245a22dc5a50b2616842cd82e3061e116a0b8c54109ee00140b884f5088e009c00d8189015a14841f48a15124e026c2bb854b08a63fb227ac54102e2148427b800508020624015802700360f9c056857709be3f94091809b0bba24a20b8c541000a05c428c84f48c2326d4187892882e305c400284f5879625ca0b8c54102e21c2427b84f50c21152e22384c7142d13d62a5809f000a137c223844d098e13d42299319063224aa27ac3e707d213d48a9888b080221fc50b935d12a518462a084f7000a137c015801b024615dc2ee8401088e25c22eec3e707d244bc8a9848d2079162e3c6838f255d151e31d87c28a83150451e83191259150622684f782d61e5c27b85411372189c4968315038626722a0c30f125913de0b584f70a264a1c44a88871b9e112404f8005142a21f40b68383231d13de0b580051452146422489310f2e16942c985a10b36286c43189e7061e4b844dd443188a64ec20b5c09f000a0fa425a8431291605ac5158a45147a27ac49a887d0aba05c405d81f9146a4f3414a88a113fa1f5c267895c82d712d4218948b09ee05ac4f38309126105ae0b887090abe522ca4d809f000a0f9c289856f114222740b588a70c6a18f422289db123602dc43e81f9297a277c3eb84cf129905ae36086c3297a0c240b544f793c60c2449644b5886e113a22cc3e90d821b0ca644431a936027c0028a151436287450c855d10fa1444384816d0ade1b0c44c889d114e235432e93a0879b3f4c7f6848b1fed027e49b84f7126e0c3c22c809f148e0014516852503f2498c44b88bb10ba1f6c1f383e92916287c3c983cd086a100451f92bd141e12d49ba897d26f6293a1e6c9370b42164c2d2859b061e26f404d897d079a24dc04d897d013e291c3c9830f08b216842c985a50b3626f40028a2d0a4a07e493188971176293c9ba843088b324dc22c84f7860a27ba22cc5a10b2616942cd89bd126e0c64525860b291e3b74a458a1f013e291c49b8005145a14940fc9263112a221c013801b07ce0fc42a78a3f22b6373c05684318782283a1f8c3e707d214341fc85048533467c14c414fa4064cb204fc44d000a28b42d28593088e287c2bb84c7146e053c51f8bb70d72027a0a7c3e707d24dda04fca4b000a28b41f48a4f161e14c430a8057a2ce44fc2459170800b015c04f8057029e0fc4002414f80ae24dc05e84d1148e001602b84d912be00142a08a3f07d21e4c8cb89ff052a18cc51b814f12f9015e26c84c309a210c402b80050b4a164c2d0859b0ea6116451a85411462480444a88870a2613dc51a8a171b9e281c1e18311136d13dea4594c313bd118e2d88de10b9e47b222cc4d1086216842cd80570b2616943a981f5000a1504518878b08b2143c2a6928912ea22540b38861089224ac50b80bd080213dc3ac843c88b31504518848307ce112450b8513080245248978f6f08c64562218c43100af136402b41c39e4a199a02bc0050c82015c268895b1282242404d854112b217744a040f58f161ea202bc641000a15041f4812b0d6a015c4bb81e901ea1f4444a81c3096203cca4b41c38a82143c2a38571147503d600285410c82015c4bb887b26ba150407a84d1147503d638e8483071e1e2c0f4812b26ce2b4460380f50b0e16bc43688c523ad015e0958057071e49d202bc057000a070c3e887d511b221ec9ae845926421b0438e84830f1a0e3c37586ef04fe16bc34f88c7115e32ec18c84d11261070e02b8005025619042b0858b0d6a0fa41c787fd01e612c4287854712f224c40b381c30fca1f6c9b8445b879226ea02bc641000a07d43c5812b0ac2015c079920108b6059ca34405783ea1ad4095856107d212c4287857100ae116e44a890d08b61ecc05e80bb12e2522c4b5445b82e20efc4b7405783ea1ad41f484b10a1e15c444c887f26ba116c22c878b0256059c3a881f50d6a0fa4258850f0ae2226443f93210e3a51cc47c838f00ae07d409586c109060f743088ad1180e03e42d7866f18061a7a337c5af10a2230a2a0c541176d190600286338a9a0fa435a948c8c230fa43c581f51bce054c34687d3096222649ea458b83d207c448644f387d21b049f34463a87a238a04fc4d1148d001626c8005013e13444bc84631476)) (q (ReplayFast.packedGroup 6 0xfa48979153091645720b8c01b01ea1d241aa85dc816706cc059401b803605b6226800e803703d4002801b02d7143c0b88bb70805006e01583e707d2006c95e8a0b02da0fa41f392bd005626044b781ef28a2058c04f878b0ade225c3ed819b056a05aa0cdc3e907ce4af44b789b1014606620b6c09f00560fa41f3801b257a282c3c5856f112e22ec00780f5000a0fc450886ff0ec61dbc34a87250c16199a00dc00f0892006a02bc449001d006e01580050336006c5018a1902da015a0cac6c307061baa02bc09f0f1603d400285a50b26015c35c8a210d2a1c0c1ee914080af00ac1df8a02803700ac2008a09003627e40ca805712ee0efc04f845901ea184c52040578056282407a80050b4a164c2d083c113720f1435c8a410c62186c02b419580562824002816d877a154200dc401125a100400d8305062a278c19f899c8037003c01584490036254c20081948037027c0078449033603d400d81bd080249540b641bd800a0fa496289f8833728ec2008a1a8037027c1c486c3001e196407a802b07d21e2c2b7933d10464fa444c80f7103e2354400933f0dd6350c40b85af091e125c4578cbb2245003e07a802b013e00141f383e9001e283495e8a3d0abe14640cd949b148a06f498c829513fa1b0c2b788951142006c27584ed0802228c50e8635088a133c49a80b712ba07e43eb401b813e03d4007819b293629141f483e70056283495e8005037a4c6451e85190ade226446a846b0036126c89741bd801e0fa40de8a3503362914a4d801b01ea0f9c0158a0d257a28f428c809f000a15bc44c88d508d644dc24dc3c50a9d11ae1f4829513fa1b0c267895d02520e2494286ea837b003c0cd8a452936006c07a83e907ce00ac50692bd147a146404f86c108d615bc1f981bd113225741be887f10f212dc24d812501e6489a235c695078a29320cdc00f0336111c50e419b801e0fa41f3802b141a4af451e8005080213cc07a800f07d20f9c0158a0d257a28f428c857722a5006e007846b148a0fa41f3802b141a4af407a8005004e006c0568577147a14640cd84f3898e4c62235c00f07d20f9c0158a0d257a28f44bd816701ea146404f8005004e006c2b6878b0aa202b449a819b01363f4c24688f2880f0f144d844038a7a14c427a897e87eb461c7e2419b87ce0fa48a9913708423fb20b5c02b02d5003e015800f062205aa0b8c5250a3228ea0b5c3bf079226c2007c00f013e03d400285a50b260f9c1f486b9161e05ac95e94830a9e05c402b86190776272a02bc3e900ad05c634a927e82d716942c980050d72027c3c480f500560f9c5058a110a561a5430a9163228e45c41ee854f0dfe0fc2007c0f50056027c00285a50b260f9c1f4800f0d722c3c18c8171257a284434a853102d505c62d28593000a1ae407a809f290624fc34a816b8c2a5012007c00f00560c64491414fa27a3f542129130801f164c2d083e707860f14316800e81eb00140158a0501ea28bc1e180050c2103d60b880f5000a00ac502871d07d20f9c95e8a250a3e009c00d81890aae11aa07ac0050056281404f878102d60fa41f392bd144a147c5148171029e03d20b8c005005628141de897282d70fa41f392bd144a147c38e860b0c3626d40b88a290a9e16ac0b5809702ce4a420b8c60b07ce009c00d83ef02e2062405641718c3626d40b5c3c112e500ae0158005033605ac0b889730b26009c2d0801b07ce0fd41e38631015e16aa1fac9730b2616841f381b7078e18c41f7416b800a066c0b5809f0f0200ac514852b12e60fd430d83c713690fd651483eba6ea47ec47443dd8a56107c07ed3fd209500ae0b5809f0a6200ac07e845b08061e0422d93f128ba27ea11ece33248a44d42138fd881fb027c0b8819b02d600ac11e853f0b4a164c00286b901fa14c434a86c10d7a1afc361845911fe15dc1ee40fd8a621a543c093f111ce235407e8383171e27e426584f713ed08f629887812932517c4b6402b82d614c404f86950b4a164c00281710d7200ac00d83e9047a0fac98e92430246137c27943eb8aee0fa414a816b0a62027c34a8781000a05c42ac84e5026a116c9f88a3311ce23549a1837d27d50f761ee83e722ba45048a78401080e0fac65e83f4847b05ac298809f0d2a16942c9800502e21ae42d083e7047a45748a08421083e3fac7009170847b0fa414a816b013e16942c9800502e21ae42ab854f0a3606dc11e451b8896146c496830f078e26e228dc5310d2a1e0427b8a171b9e221c47093f089ef14c438283e707d2114c28d913b22ae221c20f88e10e4913ce0cd809f02d625e4002897308b71c140fd872682d705c41f4816b052a28e40cd897f013e001451784f508b6290443e88ed08a62924445887f26ba150222dc171000a28bc0cd897f09ea0fa40b582951472158422d809f09e60f9c29f83610a9629243b68a210f1615bc44c889511aa228c32289f309ee258476089a7062a24fa27bc1fb0f160e3c96944f58a1e4c74a41416b833605c44bf8005145e05ac524853f290605c40cd897f02d6292429f8a41013e00145178a01088e28842798dcf111621fc27b419d8f12151a0b5c171013e0014517856d0c6629040ce8a21089205aa0cec51110fa28e427a819d112918ce04f878b0aba05c4500819b12fe116c2798005145e241c1ee931d0a96) (q (ReplayFast.packedGroup 6 0x594997852f112a463c41387b306be0eb20c2c211042646f2097c0c90cae26ca014c59501f2084498d8213237a4de43b782f103aa169c9738215077204bc2bb85a70052083c108850b09a2137c263847f289e096c144899b1326265c4a1896301f61472097c76f041e0844a0b84d1098e137412d82891336264c4cb89a5131e262c4d085190d82067207cc0f913520c3c48c40f9825e0f1c4b481ed12324d7c04d80f913e21e1c1dd89d12562182c8ee40f981f2189c8ee412f878e25a407c853713e2189c9af91dc81f30f244f883c712d2061409789e9077627441ee80f912960e7c18b898481f307b4902883711aa1e4410a821101f2273472a8399072a27744f685e1130903e60f692051066209c96e93630e0a059441a88bb10721f7c41b881f0f2223f4102831f064204a41e280f90a6e066439591b300ea366c16088090d921ebc11b8364878b07b490288390fbe0f121eec1ed240a20e43ef8215041e0d6407983c58a6e49720c2c3c712d227c40978215041e08441be8359030a252c1c78381078a27b20c2c3bb13a20594079837d03da0854108811b249a275c4e685350706065c4f687e1030a13844f2412f825e0f1c4b443c5a9762732097c9e9079227c4346879103da04bc4f081670a461c0c1e2412f83da27a41e489f10d1a1e4409789d102ca1c1429b83c5a62a025c58e43639ada0d8a0c2c1ef0a5e228496f412f830a04ba1e0c72f0e9e1cb21d4c6f30dee1df21c4c1b3070f022495a433f80a6174c1328e0a860f198c3328678837b1b3c2ec416b9e963d4433b8f76825f08541098719077103f679a8bc0813f1434283870f0ab1009e56d8319062e2a22010d29b25dd00160139197013e001426e80210b4a164c2d0859b1376500418b899e816716ec1f6409f8622008202bc79b24ed008600284dd004216942c985a10b3606f4498830f280226ea010c057004e00140b5809f004227f405980fd09ba28d44ae8a45025e4c3a010c0050f3600842cd8255130e499c12d409f800a138c04f416b800a138c04f8057060e001426e80b302d50c1e4a78065123d05ae0b5802700ca24ac49887930de1027e00284dd004e251421d899e80af00141cc809f00ae268c18a8934813f015c07e80050da60f4c01385930b421e6c183801b0ce208bc932948b0c9e135c26e86fd24ee04243be87310c620d049ac809e860f076ca4381df000a1e6c36983d3004e164c2d0859b060e1df426b84dd0dfa199c3988631013e4d641a082cd24a204f204fc3e9052a0f9c4a28995133e027ca1092bd0a9e5222183c64f130d05c6167933080af05c402b80050da64b5415a89ac80af015c52281bd804e465a0b8c1bd02e227120dec0050da6271c07a419b8d9610c20b6c52b07d5009e0b6800509c6009c484802702e20c3c4a44171a80200120b6c027000a138c4a2816b862a242207ec4e3000903d63cd86fc81770594a2b40b3899a0012015c7951181009e002802700560e2c04f879b2802244418c89a2813f001426e84d7099a0fa4a00898d133226544cf92611b0a1e4c4b2899d263a260428789a707d6261c30592771191009e4d6809f0056009c2d082b106fa4c141c0891f061e26ba04fc38b12220c3c4c1402b87ce0fa495e8381071600ac4c489f9123e027c18289ce813f522c4fa809f13fa1134002948b13ea027c4fe879b24ee182c48f89fb0f2623ac44b885d000a144c2008435013a50044d7409f923e1e4431d805713f61004993402b800a00ac1c583e907ce4af41be947f06520efc09281db297602ec12080b300ae531c04f8445077a03d204fc00528fe074c19480270b42027a07aca1914361d444b840b3800a0df41c5802b016602ec26e83e907ce4af44968005077e531c19494bb048208bca3f812507d20f9c95e8295070e07cc1d480f51466279c4828a490c8a1c0c1de8979292a059c3d987e50fc6345417e88e11112203c36286c723662f4446740f5800a0efca63947f024a1d440028329297609041dd83bd12d60bf44b340bb800a0df4a3f8125077e0fa41f392bd133a269c3c380570176267a059c00500560e2c1be80b328fe0ca41df8125297609044d380f509ba267a07ac78707d20f9c95e899d01771d441de8964816700ac1be800528fe04941df83e907ce4af402b94c728220c144f18751077a25aa02bc4dd000900ae1c5838106fa0014015948b00ae02f44fa899104820ca4a5d40578702247c1c0838b00560df4002832929760904488402b86fa00ac02b80b7000a009c2d083e7017602f44ea947f065202ca02bc0b700ae521c48d80c3124d015e01580b706fa001401385a107ce246ca3f832900ae02ce0e98445013f1dbc1dd92a680af030c1838a1c8057273c05d891e80371b4c1bc400f8916452a002c0f5000a05b40b5816d003603d4015809f000a16942c983e707d2003c35c819b0a9e156495e83f11416284437f878b0d2a03f48ab9135248a12340d99042801f05b400d80f5005600141f383e902e2066c059800f13624af42038550801f00ac007801b0f2e05b404f86270786282c02b949d14062254430927725d6274a059c3e707d20ad40de912d226a123c81480b31f9e028c1df83cb12dd06f615a83e707d206f48ab8497207602cc7f1842d0e9645520dec2b507ce122c246904301661d2c11e419b87ce) (ReplayFast.packedGroup 6 0x3fc08280110d3a120c03d8059095e0a042f08b190f821b9c42488e31d0d0826082814d095d041603d8d0d00b22ba4373807b1a1a03fc241814b00b612743488cf50cd61ada008c0ff090601ec0a5805b00b212bc00886e7093a1b1a008c4af00f61dd41a287690dfa016412c869d01fe120c0ef8209029a00cc1f2833906ee38dc59f80db06ba041400887c90f72063a1f2c345095e08240a6803300b209642d7922125ea0042104c05902de01ec113822304b203fc2418d0d0b5e082400883e107ca335c106866d113e178c46286590cbe1fac67e8d0687cb016403d8d0d0b5e05bc12c80ff09060c7435a866b113e4664463420980b201ec68685af02de12bc3ba83450ed21bf4113822304b21a7407f848303be08bc1048379183e1b2435a83e50cd6227c2f188c50fd617b4307936b1a0d1b26336835d07f61fec44f46c79a1a3a1c76d80dd196d03fe1a281df0aca15a40e8869701fe058427240ff8d2e052c02d85650ace03fc91546ab9a1a33d42458ce28d2f0d1403d87750ed21bf207fc1150aa101ee02c814b00b612a41a284af15d209ac71e834515d212bc13586970296016c45b8e6f095e03740a6807b04da102c019814b00b615942b3806b0f7a1f2c07f81891c111a5e1a284af15d2338c135c1d103be058403d816f0296016c45b85650ad201042d886970d8e337467a826b091a1aac27246c7808207440ef816102de15942b4840b04da1394370921b11661efc423806b11c605342468e488d8b037442487cf294a041a35fc14b1aa2016a35ec5bb1d751ade67191d51a191ad62b4856719ae358c67a425fa39a097a355c6e126060fb234bc14b0952016a12fc03500a2097c03545e1850200cc035818f0bc11a463488041006e3322348cd710066338a347c35d064919c62de8e948cdf19ac3368dbd1ba23682321c4d709b20e9a320c38d1b6518fe01f92168c7b2b5c2938aea8bc3014400845a39bb209520ecc12b26d106462cf85910c59052e51187790ed2199c0ec856b0ace052c2098e6903b215ac2b3814b082610ac0c88d38881701440298010832301642d8856b0ace104c0b78659032236dc13980430bca22cc45a88470ff20fb442b84930922351420541d983b210742118e8084cf511c45a41d9884a36fc0a5819100b205bc20e865919c636ac13880350b66376a0c8c5c305b23244318414b8bc217f42fd85970b3e168c2d385470296380c0c881d91d1a06c413344e980263912133c5e10d32165c2d1859f0a8e169c2fd814b0bfa380c0c880590bda15a42b3829709023abc2448e6907c2082c0208de108c6212433587f91d8a215c1a98db683b3165c2d1859f0bc2151c2d385fb029617f470180b10323143c2b281d103b2159c69c8439057203cc0c881b917362dea0a5c5e1084a36fc20e83e30bc201642fe85970b3e168c2d385690ace37fc105808102960a5c0178045008e120434c8ce31b5639bc73180531d36215a0f1c66b0cda39bc6e88e1c829710742f085fd1bfe082c0f192510b2e167c2d185a70a8e19642b285690ace0a5c0578481003a39bc274814b1d0e04241708c590a56316a0a5c3e300b205bc2cb85ed0b5e19ac3f587e7115a21cc2f2814b04b209cc13384af04a641622f0c5e10c7a3afc20e8e808c7b10a42118e688bc3159c2b591f10bc23a042178d2c8bc310a42158d4e89ff1b3c36687730b4e1a1a195c4ff28310bee967831e85830a1c12084a7044a089c195854b0bc10a6636593b0847f1abc3528512840b0c1418a8bbe83330b3c0d5917a824b4e1c140829880ab16fc021848b00a900961608449004903e6094812b047d009601283050051009601289210776081448a402580520c1407c8641058218fc014802500322494497856301860c0448781250c7a24ea092c90b02ca07bc10a8211265e066444a891d072a04943d940f981f20bea320c029060a08141e389148c7f1134160463d8c4e02b48ee463382ee06e2309c0930c0e0aba308c383251917ae15c88071b350b9e32282e68bd31dcc3b386fc847f214c11f45818bd616042f44005800a4e2a300c0050d55160e00285828bc3001498f45dd800a1c4a0bfc00502fd05de002817680df001403745db800a503a2d4c0052849169e00292ba8b4b001456645a1800a319a2cdc0050c0116560028bf88b2700144a3455b800a385a2abc00526a9042e002810a8a97001490a4547800a49aa2a0c005249d14fe00291a68a7b001447a40e3800a038a28ec00523f908b6002822c8a3700148c94519800a464209dc005027500b6002802c8a2700142d44363906e20cc40f882706c513ce2798fa68a0f1ec43ff92f7284d13de095930e89eb0b0c1628fd689e70b0c1628ffc89db08541088399297513ae3c383ea893707bca5a446b800e37ea118c0430461116618b92568877010ca5944319c7e332a203c64f1c71100e2df8ba4851707ec14543f18aca1f72195c13906550bee17d802882e3021c0b843e9800a0b7c014926887cf0e3c63a43dd83de494a0a8c1e902a10f16289855a875b010c8d1435f83d21ada190c2790bb50c7e1c0922c85fb1e349d042c180520c144998028846f43944088fb6840b0bf4014419d9bc636520c2c4231ecd04be3c28574824b04941b940f9841e0844144402981f204bc0148185089d066638281fb0aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cdc3e190889047208c40d85d49047451c8b1841d22e1206e24b8495227d12be16f802905d20a942574817855a0bca407c5fd0a2520261ea82e91002340408088078046050a175c2df00520f542fe82eb02111cbe18783110e5d20061d9808f1a011ffe1e5862e8ff71cdc3a081048fdb324431747e98dea1bec08247e7839a076c34e81608fcb1ac437e47e38ed61dec33347e1806e16c49a3470b8c621c2c28947dd8f3608fc3eac5db0df91f460ab815b020111962b284650c61126e0b2849a8f970e045634751812226aa32ac6550ea11f262f486868f8f170c20447c39ae6238a3dec5d729591ee63cb8667017e02e42a086a30bd10426084862a8f5f0c449d347a98dda0c4c6f7436f845e001c0ef836f0aca144a3c8c5550ab217749f2477da23e445c24a90228ef302e49fc854a8eeb1db43b186fc8ee3037491785868ed306b40d281008ecf3ffc83385e120b91d6627186de8ea7078c8ec854e8ea31dcc3b380bf017217dc45286010df91d3e91d844e8e5f0c7c563472d8b822702395c5c10c621c46311879700221cc438841098bb60422257c519095d099e2d9826719751c9e17092f08e2f01442e88d2e8e270c3405747118296144a386c1770201039e073802c8e1308b43a64703860a2fd2378ca9907062aa2377c5dd0a091bb69d28b3d16a91b8e1808ab88dab0b1415d90628d9316f46f446c78bba142a362c18102fa00b235fc227044618c235bc89b265d04e609c80f08d6b073496146ab87a604d408046a1873a4c1234ec10d02320fa2208c4110e2e514c222469b872e4faa34cc27104e63e0234bc53500ed1a4634a853507811a0e02f805d02011a062d793b48cf309e40f0466f8502063a31fc49703c1183e2dd92808bc709fc2e888cc8bc3125c446920d016517562ea85e12092124481545e1890a121c81945d5989a413a2cdc7370c6115ae38291c8860f0e542cd401180220c1a1d4c011075115a600891728acf00449dc45658022504a29fc01128ed14760089470895f004484d4465802251d221cc0110ee110360088e4e8817004462843e580221b52186c01106190bbe008868084d7004433c4261802245f212fc01128710796008881a83c7004438841df80221a0a0bcc01102f103b600880ec83a30044177419d80221c320b7c0110a7d052e00885d481c70044071410980221472082c0110ef9040600881e480f70df46d640778f024f12039c1650e0a4c5202dc1ed25f6497202ccf6f1ec610ac78540558c264a72008c0550022338c02c8cc300b60784241825e80b7344c0084059802201dc137805519c6016400881e108421aac7088cee80b3052c02d84a91a9201ea02ac10100e601dc0088275006a0df402c92e90fee1efc02a8105028a37ac75541058ed21dd4084405580ee004413a81e10ace15940a5805b0202153c38e807306fa1da43ba8055092e04140a281098dfa48aa082d2e90fee1efc01a814b00b637ac7498cb91aed01662b385650296016c080854f0e3a01cc03b801104ea00d474381e30b7a087c3fa88ab0d361b9c02c410180e601dc00882750296016c24184ab03c235c4743814d00ee00449b6840b00b10156335805480e7052c02d8d4900e501ee0e881df00ee0df40b080112456016408486990dc205bc31f40738296016c03b801104ea15942b3807b03c2120c039407b802201dc6b8814d0209004602c8011199e01dc03d8d5b029a098203dc01101e610e42f08d1880ef004403b8dab0202004403b8d19199e01ec0ce86e10df210e46ea866f092e444a0cec101002201dc68c8ccf00f601641f28d5b006209840a285e280ef1034135840d006a01ec0a5805b00ee016434c816f04f205742328e8280ef103401a8207020200440a5805b0ace15ac2578d571a5a39a41f180770ad2127473780dd00b2102c0ce45698202004435f84af8296016c2b28567095e120c254849d1a5a3a0474391f91cde46ec0f180dd0fea30fc455888e895f052c6fb805a881b338c0808cc3084210b46778d5f1a0d0406080814b00b6097c24e8cf5095234343358ce30022333c02a814b00b615942b3871d036e155212fc14b1cbe016a080c01100f6040402c840b02de15942b484af0bc21a4434c85e3040e16cc13c8d9504be1fbc3fb87f910da103427284658dc24e7a206c3e30296016c24184a9093a3a1c73781e301ba11943f4840d0f5d178e0a5805b0aca159c6d585b10bc6120c254849d11c637546de8849108a19bc06e87cf11561a7c41781068bc7052c02d85650ad2159c272854f0dc21be438e86a11ba917860a58c9700b512be02c840b00f600440a2815d0d221a64130827927123652130c14b00b636ac2d882611b7a22dc6e88dd50d7a36821f2c14b191e016a080c101002233bc7348db704d7016412fc5bf0aca15ac0b782791b2a1fc4457886a84131fc40c5c8af197503fe0b3946a80f701ec66e80111b4a38f4079805904f209ac0f08483031501ee0088da519ba052c02d85650ad235ac255807b09ca051471e80ff1cba041602c810904be365207fc14b00b632e4724848b03c209e402c407b8dc200d402c816f04f24e7a008c01101fe052c24e805a80230d140088e490296016c2b3856500f60d140088e5d01fe120c3358e3d0b7612ac34880b3108a22ac34f871d0d8a35aa008c6970412) (ReplayFast.packedGroup 6 0x17406285150b4203c41a982250506170c31e80770c9e113422880d505be00a40009251056a185c1e785a90312182c8de8241048a017406281cd03aa196412c83d510121b843cd84d7099a1f7417784790bf602bc15e850f05720c3c1ec865505d629941c08ac485d74b641f5889910fe0baa32aca5b07022b02175cae505322b2a15cc65505d60ae42c0804111661f3408384970db5202605784758372127427284750a9d185e03b800124a2075430b92770ec646ac1dc4791898a401415b82c51036435a3bcca5f07022b0a30bc61700ee0004928863d873e1f9a30bc61700ee00048de824524a2075416f80290b8623dc2fc87150a25185e03b828f06fa113400091bd04820e843bc42c79bda1b64289419995b2185c8cb4001856a01dc28a8199058e1e5c93b85c30bfa0b7c014864f07aa1cdc08285db0dae1964226844928521cdc15a88010e96142c1f781450e8e0d4412c8345077e0f2c26c8d01099e008c23d83c510f23c6c2ea916b000203444358feb0f5248f492c400180021f0445a8581070621ac0518a72878b0c3c53a8ad7078a2b62163c79724ee170c2fe82df0052193c1ea8737020a1b5c1a283bf07960a348c58245048600146f68809058315fc10141998a2a0d4415a8077058e0b041a2828d0486091491b8353044a089c42992770eca3b043cf87630c9e096426c8449099e06643d8863d077a07f40dc850f0a9e0d84228818b061e185c3c88af105522bba3c8d287113221fc3a18ae305322b223a1c3831582116c56542a98d2a08f20c5c2a9031648c424b87428c7b0b7c01487910b55185e56e838315850b1e32782df00520f54343879b0b8617f42ed8105076a19ec141835301e90b0628a8077044e18f43cd82c083170aa430b92310e860b1c2dd818a858314541a2822505be00a415a807710a611243d88e430582461444dc30f1bdd214e28a8227170518f65c192768a2b0a3c1d0839f10a5144631e85110a2a2b7a429c077089a0a24120828f06fa1de6187919714ca2bbc17d8ac4854f0bbc2584077856a214c03b923b05be00a41a882270ef20d1416082f3033e08bc35a82a709ba113a447c6010bd1049637381248317442487f8f5d0316446a445cfd71e223fe40c58fde910f03440004617855248c47de84970c2d1df67e48fc108463f123acc5cf26111d0e7a990f521fe43f47de803319f50fbe0238e428213175478d814d19c901de15a807705be00a442983450582089c3bc822502120a34117824505d208b43be84d910a60d140848227044a0ad416f80290ef20b0403b828d045e0ba4122822d0efa0f2c8bd83bf243a0f541f785ab0e86041417784bb0eb10fbe15a8853068a089c11282df005201dc1468243048a08b41e5917b077e48749a481090b560fbc2a84881a28e1b9c8a1486b8e5e1ea47ec86e71fa91ea624684971fe11df61e58353068a0d441ea877d09ae0a9a3bec2b522f6502c3be8743054a04143d484bb0f970bbc3d7c0ed24451ea615a917b28161f2c3d7477d8e9a1df43ca87a88f973c6c672814d0e5e0b1c818904709164152397cf891f2e122c7c746538e8604121c2cffd1fbe3ee47ca8f11070a3fe230bcfbd1f8e3c1c7df8c43031515e6937904086233e247ca841f1f190aa67c382c720450a960d785790405066616f80291af206642ca40eb8766068c1e7407785be00a4429834505820d4c15a822506a20f54146824305d20a9403b84e309ae1ebca0584dd099a03ac0bb81af0202050c0768ce5061e0c443e54077856a214c16f8029068a0a3411782c11dc2220415a885305be00a44358ee10e5e0d1416083530212502c34a807709be1ea49184077856a214c16f8029044e1de4152940b1dc21cbc2878345051a090c122822f058208941ea87a10ca60a9c2ac81fd077a165490e82a90a260bbca4e8897117601dc30b86ff06c1185e34a80770c2e31fa397c30f06222bd2153c2b50e5e3b82152c86b10a60d141468109056a221c27184dd01d60ef490e85aa81d70ba4121824506a6089c19c82df00520f541e78203054e0a941d983b50202144c2ed85a101d61a2a444c7b10b55221e4358853068a0a341218245045e0b7c01482c106a60ad4113877906720d4408483d51dc2221c3d484df246e133c3d088890b420a941e781fd037122260118131266203c408282ef0dbd221e15a877d2816220626c872e8efb1df41638fcb1f0e12547e2487d85de03c243cc87910f721ec2498495220121ee87d8497223121e680a901710e7124480f486b90a60ad41128e4285733ef415c90c28db73f2c15c90cc8cab432415c8fc685d73e1c15c900e82131b6c1468245056a0b7c014865510a60d442e183d50672089443582eb09ae04240cf859f0bf617e426681d503b60fa407884792382142a435c853044a0ce436d828d0482091415a82df005219541a8886b033e07540ed83e901e218bc1ea87370e8204141778dc290d70ad442985c313b1218e672916b0dce490a36dc34510a51b5e36d86d70a250af62ee817f0a15062e02988e3057a2104189818a898b40442624857852e02bc0a1830c8c07180c0824853851e0e84144828f056a3b84120822f073e1cbe39787ae8ca70c4432944f589ea497a428c59f0dbd21162c78672905f47d47c282c720150f9e5a783e7195d1f0e93e90ab2122)) (q (ReplayFast.packedGroup 6 0x184c075919d1c1e391c16282c304ce3f7a075c2891a3e50c4075859703561a0c23a826081430ad400080a1278d0e1600e880682130bbc91140a180020284117800706d604243cb87370296009430f85150b860ad41a287dd0172041436b8257003e00742a382ef104a1d2c1e583bf06a60af4224844d135610e42828187070a080c26c8b9310c60f12084c5150b860d141a980a1045e001c1b582b50cca11346ec86bf1706167c2fc85fb0aca000421c80a1057a46ac2d186d30da2135c271825709f2007c911865306c2153c084830f0ef2465a329c2b5079e0f0494e81090789168e15a85a306e216a4913923707720f3a2d4c8250b3610e22d1c82508721b7c267859ba3fe13e228ac001051e0e84412839f09f20dac22691ff087111d6a03856688730c3c9f0440b8f1651b21d9c01301561a0a1d8c7390e1e500c2d54385829609821b5c00124510ade16282b6861708bc003836b073a02e408241b58f560b14793416f8e72194a051c3c10b5502865c482888003028433d925101460db4000867b089a02840da92770f2e49440ea816f014506d6050867b24a2028c18581b506db073434e88028617193c16f802907aa0aee30f87970c461cdc152c6d7020906d6050867b24a20754051844d000205be1d9816f0f860ef41948b0307721bfc952416f861651ea062c399047e1bf2051c0010146028486c9251237a017412a858d1036175c2cc83d5018a36740b78001056a028486c91bd24a201742d140c58146028400082b521b246f4928805d04aa133c2cc85970b1a03140ed81cd0c9e48ec6e4944923e650cc76a80af052e05840c484d9005e0d24199922307960aec3188e9f0f2211d415b41a187aa0bcc0cf805d0c2d05e602e82548147028400082b521b246f4928805d04aa16342cb80a30f360ed42cd92768147028400090d9237a494402e82550bae16642c682df00520ad41d388df014605e41e785a90342417c1a985a30616062a0d0c00121b2113415a91f3101105e605091bd05be00a41ea82b50f7205be39b816e8147000446f83a7014243648de925100ba09542eb81d50c9e0ad40f180a320be168c19c92770ec60ee2051c3bd2891028633d80a324ee1e5c3b282b50342028409a869b079e0ec43f440a1834219ec05192770eca193c05082f703b64b341bc40a180020ad4174867b014649dc3cb83b30c360684205879f0f360f5422487b10b560a941e0818902f206d41b6814106d213948c28483095208f41c2809d014215e49898881071e1a4c76443c1879e15642aa849d25790686205867b014649dc3cd864f00021d9c1e081a110450ece18585148343000417482b50cf6028c93b87970f36102c3b383c103421e7c3b183d50892133c3d884d9087106860e983b3079e06841a2922688731f4421c884503fa06e4913854f026249e41b08599244521162ac85aa87830004051867b24ee1e6c20587670f2e1e7c707919d04fe1454707919d04fe51ec295861b028a11243d8904b112e13d493e8e47117600dc16183c11fbe222c34a922090470bdc40dc69d068a1ad23b3c3a711be1aae22487b12309102e3b3840b026a1a6ca18440b8ece0ad433d80a324ee021c3cf864f00021aac6e4840b05ee096c35a932528f5102e15a8087014619ec93b879701d61d9c6e480010d561e7c3b183d505d250c47218ed50892133c0fe80130f6210e426c8255254636b4205858d0b321454a3d94610c3614ac74f916d209a208c7bd8de5222d1d9e15a867b014649dc3cb80eb0f3e1e6c000881b0d5650c40d5884504b61d9a422c67b014649dc3cf879b00020f54174810106d2202240dc0010cf6028c93b879b074e0ad43cf86ab101336b43b346ab9ca247cc1de88448cf7000486c417982f2040490e84cb834e16aa23ac27326b50ed632782df00520f543cd85db0209028e15a85fd0002028c1df87410e6e340400e8e7b05be00a41ea864f0c4611d433d41bba5f22f5a051c2b51bb218bc40080010376028c1de81fd1a0203143559434814706ec15a85fd0c6217042e185910c5e193c6ec880100020f541e783b1076a199408284cb06161454051947a8997080427084cb0dbe0e5c35582e92499028e1878a6d01462724658837d27b91fa61cb92b683770ad4317800103760ef422687c386161454a3d830f05164d045424767856a51ec1878a5323fe4c4a0ddc2b5079e0ed4317864f07aa199408285fd0c62170c00081bb0ece096a0ddc2b50c5e19941e783b50c9e000428a81bb089a51ea0ddc30f0376294c12f89c907022a0a0ddc2b5061e4c4c53681bb14a51d9e6d6836b0fd20e9a36dc38117a51b565b58b1b17e606ec5f646178296095228ac30f152911d6082814b0dae095215cc077210a125484540778926125c854400180ee0004928863d05be00a403b800124a20ad430b82b924ee1e5c1e785a90f3e193c34391bd00ba03140ed81cd03aa46ac28a82250b4203c487c847485770b1415d876720c10ade3e182b703c2434a32ac655092a124c8a382c52115195636a83eb903645c21ecc4930ba90bae2ea849724850ae603b8001237a0914928805d018a076c0ea864f05be00a41ea91ab05721e5c2a383cb1a420bbc15e80f107d2168402542bd86a20d1c14742b980ee000492881d505be00a415a8617079e16a48d581db237a) (ReplayFast.packedGroup 6 0x402286c17f0a1917560d581a302010f6673d91a5278d0bae17585d5092a0f622bcd0f52186311485843f5a30e0fd4488841d1f810c461888579084e10b4814490d800209cc16448ff86f6104a20cc37b0831180e3ca86fc8bff349c48688fe86f717fc301432f865e0dea449cd3f1125245e27d847a84bf097c30b491587a61b4c2b24911a30e3ef22cac595076d243e28a86d48077010c01d490d9a4e2d34249916e854b0f4c152490b87160dfc5a04909a51e049a449c893020923e615188f88e2f1b4c2ab46698e2e19a22adc9090ab62c5a484c38d165d00ee01d803f1f1123d62e788f4920f0f1c0e246ef88da1bba482d19717bd1bde37986f70aca4afa481cb6717e22fa4a338bd892032da45f58bf3236a2f6a2adc38f17dd064e0c9855a91ff451424a913c918707a446148fd8296144a47dce5509c923e6126851291ef167c6d348f584e64e7a1b3c36703be2332479d131203a42620a4d081212a41b42d8814907d923b6475901d029d23ae47588ed210a10947ce48ed883a10847d048eb9f3e4204215909690d741e47cd842120ed0016012800490cb07a4432468180821a022f0c0410bc106563c6819490c7000474c453d804a14f218dc0010635194643588628823194420847c7859a1f1a118c00104612006168880091b3188c30f88d1804a144a0a5c22f029501f6105807c90cb04ac8e3433f80020cfa17ac26d05e9155e432855680ff000403f416d82da2ed2467cbab062a2a7a466c625004a169c2a085d891972e5c28a8bec904b2e5c4128531173d23265cb88251729231e584852d0a560e2c5b544c5898a430244fcab315120c145de451b86ee219428d488b913e222a403c8070da9230e29980fb16690f6624483d92275201e28a918f16ca2f5c0b288069183007412948b797c60e3c589489f87162d42445cbeb071e2c52421c8430c3908ce86190f5046642c2440cbc917c521e620f910c90d7098c0034863800e099466c48579eb209fc88a48539ea610b47ae4845884e4432417cbc707062f6a36dc6db16350ede1db8818904b14cc29b8c9c900f201c8ba81ed0a6e4bf2411c2e10bd5206e212805890332fb458a8bdf1b062d92404c78725ad201e5c2830116c9200e63b82fb19651fa63c38df324091f962ee868a8f931f24785841f1e211f2621684211ee50bae92182eb24b217523e1d3b70aa91eae9258b5e8f2314ac2968b8b06022daa3bcc27f0edf09c485247678f0a4ff494445839a1e01bc68787970fc64dbc2c187c9033a18023b1cbb513922eba3a1c31d26c51ce6593838f186908ce17082328e330ffc2d5436b8f2e08bc003821106d50b1e16381048db31e6c2c144158db22c9a048c091082913f627e854e8e2f0e2c1bf8b1e8db31b648c747158da61f9236cc52b1659043e087811d00591b3e3c6878718791a6e08c810d00591a4e1c6837f182113161c6838b165505de0bb84c48cf74b04110466996160e045d3416d975e2ea43c2816c80df01bc367802a8cab1924325823f0bd1194e9b2847d017116a611782510297001c0a544cba3de132a0e9c5af09e502560e980950a35145629585148b47008c4d543b7962a0e045e6417b876e0f3c0bd92068b430f3c2cdc3290fd11656296852516c509ae13586b88a8f1c641e745158a6e2d92288c6d90bb11416285850d093a488a27cc49307d513d65b4838316b90ee61e78329077113ce1368716898b1b141e744818b1a166435c4475879e0ccc05c4439873213b41f7c79b0b064dbc33386fd0c9208fa1e2c08f00590ece5e9838317e50ec619c834506ed0dae124822d8c3e188c11682a48617083c1cf82250b290c1e36b92b685ff23dc1e742c5891e448a161c08f10310af699991a4854f09ac15342b782ba0a120e7c1cf03ba0582157cafd0aa906d62dd85bf208a42ba0ccc0890889062e199834701e1060636e830682230444016417d8e2a0ee2075c3b10e9902fe93686fd0da6095a05cc719248d02ae3cb8666814706ac42b40a186720ee40c0817d0b41000605182b501420dac01287b9068a0284051836b0f2e199c32582b50172009432486010cd21ee426b83471daa1dbc00084f3036a13d48ce8e0f105e0abc24b827f05fd028e1b580a1004a0ad407580a30f36160c33380bf068a19243ee40a3856a0dac05080b90cce1d9400093c701461e7c21c82c31049028e000836b01420ad405c86670f3e4f1c15b85a90ec6028c16280ab04b210e441280eb057a0ef41a984d903160c3c3a18198858b0f3c8d582bd246e0ee2055c00106d6028415a80b90cce1e7c21c882501d602c40d581b1068a02aca0f859a815700041b580a1056a02e4333879f087202c43b18ed501d6011c057808925460c3c9e382970fc606ac1a2828d036202ac1a9882504c216a42cc84cf09b212040cc851110c5028e051800106d6028415a80b90cce1e7c21c8825278e1d94161d1ab0fd2166a051c0a300020ad49e382b7051a0ef415540a381d60dac05082b5017200041f786130cce1e7c05142b7868a03aa157c289051e0c2c12b41b5856a004c00e82af239d03ae00082b5278e0a3c1a480eb06d602842248d9d00020ad49e382890fc602c40d583b30346159ca0382570b2e47a40da81b1098a00cc76a82590caa0adc74f40eb80020ad41b580a1278e096422487e30cb2))) (q (q (ReplayFast.packedGroup 6 0x982447ca6b06322d5a440c3e9033d023604689aa865f14f417881db065e0fa233acc7118f21b2c65345a388f2488c2d191c4888719d422147358e6a1a14a3247a98e1e51f23c8c4030b7a16cc8a244f58f2213d43d4486b91d608d46cf82210b66053a433c2ef244920be263844711ee488c9e587ae8f7314cc2988b6a8f5350bc8454791a152427c842472fa2de44f424591648e2742747b284871ed91a7689e8ff308424562320c8fb074d15ae89e901d21491466009944a89eb124424290a287b31db43b98777058d045e08b922687671084216915e83530e34583410b8216489a08ec0b1023a06a438941a5835a06942b342f5a4163dac2178f0881f32d8c5448bdf17ca4b8c5ea406181f2138c03083c700c203e408a80f90d6a0a341ec4267851a48e212ec72f0f5249cc7ec416f8c822202090c01d1a010186146812102de189c33180f9004a4f1c1ec83d5039a076c03086b482df04841e48121004a1ee2090c0f909be21ac14680f9004a048412e816f0c161884312851912420ecc91984f50a2a1e140fd809b256220bc433826682df0974090886b051a03e40b7865926de4aa449083b309ea136428a809b0ab23f4c7d58ff31e1a099c2d882df05e90976090828d01f205bc32c844904ba198c26c855907ea1ec4a14894b0f2215aa12ec0f902de1a72090c86b02de09740908f99125a0b5c485486b81f2137c14680f9111e21ac9e3836d07b1242e2168f40911f0a3407c816f09b211242ac83f5278e1ec48de486b80021a4a34ec69d12691c9e552809b16f505be690816e8ad751bc43d416f81f221ac73580b105aa03e435a80b1051a09740b791a526de4aa4133c4df09b222041dd856a82df02c415a816f04ba1964224894704ce256c4a5416f81f202c40b7872710d74ad404180850fc61f420b7c50f012e03e4a1580b1051a0b549b78dad0aee4aa40b784f52466395c1dd882e82df03e4a15857726de50c40e7865912ae38c40b7869c8e4f189c3934867853e46f22b5c4f512420ecc919882f12521a542b5469f8c361a7a393c4df0d3b13642ac45198dae4aa21e2cc090706309a17cc519244d018634e810d023201841e282f881f3113407c4269926209a2340c38118dd14fe25d853e8a2303447b34473a3d221e20dec00127a503e601280f90f3611cc28886250c421f540128655037a08fa288c0f909e700941f74473851a000407c83d903b6006c3348f992719110e221810086f30094324864b111d028e057801d01450cfe57d838116dd0cb64338a5484672c9c1c08c0c81f3009407c8233051a237c19f86210c4a1b5c1ba832d11990cfe07c828d11be4dbc1bc81db234a0dd419c8dad125609a2190c42d1ecd06660418198846703e4146819d8002131207cc6591f32242c07c82b5033a0c8419f8f5304663ef219fc5b1067e3cec7aa87271e850cfe2d8833f01a23ea44ac8fae867f00dc2d887e109e642ca190cf5b21723f1c88390c901a20cfa0cec19d121603e415a82cd08e643f47a98fbd129a41dc068832088e7242c07c82b5033a11243d882cd0c4e18943318f99004a0fd443582c9090613942a785590a2217741b084730b4d03e60ce890b08923e64146800114fe2ebc5d98b0b0f1603e48de93c681f317f43d883f50e5a25047e38f071f7a3ea47df8fcb006e16c407c85e30d024da24a0c0d11ea610847ab490b833a242c8de82db051a4f1a485c28d033a3e6416986ab80024e322bcca8f14da2a54a338a84833b0a347cc8659124e06748f189350d563bcc2bc84b309ca120c255890b12823d4c75a90f4833b0a347cc84490cb225748de93c705aa06744ad8946833b0a347cc844912ba46f432c895726de1f8c8f4819d278e025c4a581b70776201a4aec2cf0f623b5443c495b885243f44ae8f529297252c85b82e1218d255e4ab911b21fe42ec7ae90cb123a25624abc95712b643f44aed0b1218616b44ac495b923a107c88790b5218a256617082f484cf49f432c87b1128e099c4abcf5312a7107c7ab426784ce43f483b90f5053b0a7465d4267883e443c881826720f1249e8cb8a8e90f72a3c9ed8a948af315e42168fa91f7e31147d7423381a2249c119487390f6405c439902490a7214c783482381a2208a4a8c7c310f1026604c8afe812b076c04a494f95520e3c52a494d9ea60144858494ba1f644547ac90b70b620bd249ac935129610ac216911692973f242148fc4929312ac2ac493f898612ec56a4879929224fc2148878929343fc88b841d222111be2378d54928f442488d8f5d04ce41f24a2c1eb14c9250e0fc81ef14a125068f1890b1f790a7614e88b4927f43ec21190f69277080c49bc30d015924d687f90fb085e3ef2499c22b0b8d242e48e826d07da210445785e50ba2242c7d4492b92560e3c49448b7a6a622da498c38b071a29a2497c64f032524b6131827b1e7924ae1828b0c92530c145e148438b6e210c1f649279ea609948584925a582087248fc01f123d1a4e349923e921710b485d46db92161b6a491c44d0c5d248677f8a9284d3294c1c78a9282430484782828104d23eb248fc01d030e1a0a48ec5b10b6e446a136c03700823c5a090cfc71e0e09b47d441118242044248dc4a90ab11fa634a87e892232444843491987f6438a488d1452262434420d902e807700ec11043c5878a) (ReplayFast.packedGroup 6 0x2560c5801105b60b4446f806b0aee111c2bf84c701fa15a41fa406b889e48ec07e4011878e062c0358625012a0d5431381cf0022136427186b8812b113458184490cc619940c582d71b5a01ac1aa833d0d1a0eec313865905b60b443058025123615e40258061045e11ac2d3814b0bae1bfc0868095049a0ffc08c84d701f21ee4481946e823315e44878366821b2c0c08684d70b2a178a086c90f11be25da035c1df06560464168810d0cc6220433284df0c4e046c2ac818b0c421894012833b060e051416d82d7056a36b4030889f045e093c003804d10ce01aa195c2d70316077c1dd862705b6182c26f8dad09b223220efc02503161c4c0ef818b05ae36b431086270c4a196416d860b004a1994331844d0daa1454581894912ee237c44582a50dfe484a0efc2d7031636b4313802503161c4c22686d50a2a2c0c331866505ae0d641dd82db0c16018446493a303be169c0a586ff2412484c195888b12b60fd20c5c435078e062a21ac62707c9062e1f2834903150cbe3b78f788317062c1a383bb065d0abe157852d0a6e2bc21b3c43512525274a37432f8892198c26f862105b60b5c30584d9271e2324197943300b10abe53b852b14f9062e1f2862705b60b4416b860b004a0eec1e3834706660d24025818b055e193c928923b110207540ed808d01e20d9c26e855911922094466436785a20f948de9251018e1ef41d3824d0b4e1a1423b83f109c90abe0c58349068e0f1c1dd83e5055e189c16d82d70c161134197c89f0bfe24c446442af8c4e11342ac418b85b60b5c1a3804b07ca1894168802509ae0e9c157832f24a224bc126836903aa169c238818a855f0d241a383c707760f943138025074e0f4c15784b109a2080c4be859908da247c1b3497d855e0e9c1f2866507ca00942d385c90c4a15041a483470962120c1dd86210c4e196416d82d7056a0a9438d8503080621ac47687f112624f42157c02507ca189431083a70dae0d2419983c70c4e25f42cc84d1055d25f628783e50c4a11341d383c70c42189c1be860b0cca00942a082a50dfe25ec36a8301231e31824bdcb03101125e60a5825692071d9c42bca95060a2f122cac6db0b2a1d9c1db45e38ab2209442b89768bb316c42f1458b8e9e1a742c589028a4314542ec8b6a8a3f14845cd8b9f0a3e2e6242ec55500b110d644b885d112a218421a894101364bac5b048c98ab215e407c85898f72524c2c484970a21209641288c880b30164466c8eb04e61a723f2cb9d174614b465945d98a5a2fb21b3c6250c421b5c26886650cc60d9c2ec88cd055e0a9a1b3c3d30cca198c1b342af8aaa0abc3f249779eb2441487d911523121f82433c4cf10cd1cbe139827f1e291c4e31286210def176c07a44f58f1e0762276c6f71d1d003e27a87130e5e4b94892800f229d08b61e9822c818b13b406246398c3e18e22f1c0370bc5148629685208e2f0e6438b47358c4e324236cc5f90e6911be2a1846e8b3b167436c49758a1e16aa073c21501cd203e109880e8e570094968471184221caa116c7970459132e0d184ca818b1b4c062463984221c421b7c21506dd118e1f084628c6f18dc31c87ea92e71b9c39749719d9e30ea2b8c9430ae114462888fd2861300045b6830916f9025604a837692df2df44b6c31914dd25ae03f82f311e125a655283191865250e0fa894292cf308c6049381184d25961f489638a96067a071c22f000e038a1ecc76507b12586586838f1785257e34a8af280d713d411a82190fee1efc03587138e263dd2290c5370a4125364a6831916cd14f6706939317e105f629e82f103aa05f23c8c57d0f41100e3c88403211616bc843495da006235c7ff495b9606182c287880880cf00d4033491f923e094a4acca5718ad206e7db842521bd14862908cac80b3256402c881b083a3c224acc27111d5255e8ca93bc8d331a64856827f1e7125365368a87152a2a4494f8a8c929709fc1398f329283026c5ad48f59e8a03447d8458b81a2162a3a7cf67203a3cca2c5cfa11fe624347e943e58e9e137c1a482d105ae1d3c1f28289066603f417882f303b61dcc26e91be87cb0f9407e83e500420b4491d83c911ee0b6c16b874f0c160df41e3834703e6137426384d115e6009c2bb85ff12620bac3dc85a30dfe162c3f48b6a911f2444417c27f04e63cb22c4cf1d01a23e4212ecf1b01a209721f2c3e5045e001c1e4874f09a24ffc2bb857f105e0d1c17543e5878e0b4491d824104b208bc16d82d707921d3c1be83a1068e131c26885770afe0f942b4c9ab070a15a21f2d17724760f944a389410bfe23ac298939f11ea16248a791250d1240da1f2c88f07ca0c7c4a5488f91ee182c17585a30dfe1b943f4888f063e31ec18c8aca92972d1c18c8a5e928f32d418c8af692832b7418c8c9e8bc7178c471492da0ba235c836492b806e010478a474f85a21d3a1e6cf7501a20f321f2cac3063231b209fc22f000e166409f83e4814f029c054802c8e9f0b6c3a7480390062d4a481c8eb0592449470c8f668e9f0d2416b834707760f1c1e4892d0c160df49c78903073e0a241d08395045e1d3c9c19395125645e2481c0270bfe24c443d8319120524c6139827f20b524b616b84d909ae1d3c9c180fd272a45e41448395045e24ae9c08aac92171114227432fa9520cba47dc289073a)) (q (ReplayFast.packedGroup 6 0x12740b58432809b0f2415a8483009645dc09387b11c8e16ac188823d03c2086424e8e2321c205c43f784e70a1a21b402685871a6603447e841af9606472c42f416b83c20fb441f884110da22bc65d906b1a6a42320a4c4030b8e120c304814911e60f8c0b5908721c63da4868902f224e081c10c80db0102014c6f1416b83c2107c85541498cb2120c0a48e9f03c208643fa87f1115622bc65d912b21ba255433841498cb2120c24e8e230d16139c28985c90bca22b445988b510da211c3fc83ed043e420a09cc00927ae0f2422487e326de134426b84d9056a120c1be8345078e0ccc1dd83a70b8e2c0c09c89270daa14540a4874f01a2201c93b877f02d505261be83c90daa14545818025093a164c34581050efe05243d88127012e05ae1ed919710722f5c5b287df2529052601281af0f860af447c81d524a104e60048345056a120c0e8901d029204e421491ac82930ad4241800909b2135c224834503a240741d3825b06d20d6c1e382c108060d1c19983c90fc6127471184e7039e24dc01783ed107e20540a491e90bda05ac8388325214105ae13f8f2f1e5205ac78a820d08c505260a481d1905e4e5a0a4d01d02923a9c9ad414984fe052420f8f36839f049c3d88e4704e609c47b841af90f6465ca3741a79f0610a47be418b8316178479084291e39062e7a784291e9906167b581851ec505ee214841f207905c67b58f63084e3c220b6c001279d028e03f8e3911e100261a4816d02e2028c1a38009001e0644223874b0e6e131c2d182eb28150026051834500120e7c1d0834702e205b400784e5051208bc003874b281601fc17584bb0ff505b6004839f02e2028c1d08347068a0e5400784d10e9612c422884c302d905c6051805882db00040b68319020105b60008ee1181e046617d8b28814700241d080a282032a845548a5507e62a92051c0090146188c30f8025073e04041a28289045e001c331844d09ca0f643fd41018012028c3cb8345051208bc00386630e961cdc0a58347054e2362051c665068e028c004839f072a198c1be8345051208bc0038119001e376422486630512060c4918001045e05c400384e50c16040417584bb020a1bfc1458aa702da0042080c663001e248c0bd876d0201060ea1485fb1aba105a0bdc3f9045e001c0008dd90aca04143a986d9027e12fc12e81cb03b619cc928826082e3259c592410d800246a2051c009001e112449184d909860d1c0c18dd91ac20e5436f86630cb209640128345051208bc0038565020a1c4428984b10146140c20940a3880608bc0038001090637641be833302f604340c483bd082a302c051818b02e206ac13082df1222069c367828b07b6465c41c8c0d182a4d4425680d901b60d8a0d3d06920fe422c84091e720c1062e2c588eb10d623b440d87f1115e32ec509902681470624117800703c223ac0b881ab0146098401782df07da20fc42488050f9e415c4ae888d1259043605885470219060e2548dd91ac20e5436f84830cc6060c144822f000e15940828e750782150c1de871a8307170c19a86bf08ca17e42fd81d7000e0f443e1818903063bd42ec8d088307001c0c185d919aa178466241839c5a17846c54101927e4e3a004c1010cc6002400781830316009430f86230bb61fea0c1c00907321e6c00786f50306062e1ea93c6830737643318105278e50d4998815fa4a205e41794159951e2a4c53f840b1509050654c8aa3154a2a8455b8aa8827f2a6c5528aab08b62aa2065c08301950166007862e8013003c02c80b10ffe003c02c84e9016248e404b844d089219943318ed5034606c40d58009027e05642b3839707960ef46ec8255102d04fe91c81b10356068c9ef800f09d20df430583a706920f2c19983bd1bb23b9c0af84e50c821b740a0825303a21bfc000813f082a465c0f98c3702db1fa461a415f801e182c241813f80024f1c16f816d000204e44478001203a1074798827f11e504e600087790e9d04662e0826a80b30164080c00f1cf5016602c800f004a1e5c331861f0c461cdc15283a702be0efc9e383d50342205c40081e480b3003c317834506fa003c22684490cca198c08093c728520164355410d8a3e21742c54101801e37641a3833300964f1c1ea942907820ef40d381af102e47dc341810104aa1ef41f481050db204e2007c3c9001d00761ef83e12241003e0079401003a003c16b83e5051d0256104821c803b003c16b801d051d01ae2ae85610ac6321a00ec6630cca0ccc1a3800f05b60b4416b80250512012c1178007003a4944440824503aa076c43e85a6803b003c16b8289045e001c1cf83c7089a080c331866508920e541be83bb0c4218943058025012a169c12b8261027e007400f818709ca105c377850f00d6043408c8705002104668c78305188d04368cb940900210256144814b0dfe01ac8cb82af100614dc1828b8480d725ec008d1971005003e007801105a2137c035400f878e003c00882d1012a137403540958792004408684d11d1d003e00784dd0219003e04a83d30792062c16b8dad00220b6c15a810d0aee111c2bf84d1098e23dc08c858f030609a445b85890f724894a498973001d060e47b80fd07ea141c046841728521ebc0c19334823323dc31493ab0bf20fd48e285a3004e09a44a68c990799043600882d100d5) (q (ReplayFast.packedGroup 6 0x3c03f8329016a170c1a290db041e38d47a88351107a0aec19a830717ee48dc2fc83b8866b03449cc43298652170c1a2820f0dee17ec875842121cd0ca61a2836321b502d61a290db0bfa000405a86bf066a0ca4045834521b6000405a82cd077e4b6c203858306c71bc419fc0d11ea10cd62fe834521b6000462580b486530d1486d8001016a17f462582cd266e0d1486d8001016a17f42e1820f01ba09141208f510fba034437840b5859a17f42e1820f016a005499b8d0126620efc31583b50d260c1c26243098f2e39ea159c54b05650b0e2dc892483b319cc0ec42af8446237a0bdd43702f640b4211902883b30b0c0dc419b8eea1d320bec5330a5a308a097c5370a5a30da095c07f0d0e23c206ec5c301ba13c440b40dd8b860d1419c83bf00c21f1c0be406d81ba01b41df8ee681bb011c2e180dd1af202ba06ec64f114901b602385c3052e13c4440406580ca0d9c5bd406594de244c0958a6f03f2066c5c0812f114220ec44b88bb113221fc4b68b7d07aa2dbc53781f900ca18445bf406580ca2bec1b18b6f17021e142b6807f0d0e182c03686d116ee14ac2758b7109b60372036c06515f60e943cd8b8100fe041407a86ff0d1a136c0368724825729bc0cd831516b2019457d839b026a29bc1e78329060a04ac1b9419b866a25b45be92d9114220ec53781f9060a2db41d38b7f251a0e0c7658b6e825709045b640dd96ea0a640cd845128b62de2032c07f01ba0de45bf812b073a1b4c983806482570514095406580ca0c24537412b867e0f0206ec06516fa0c5c5ac406d855e2dd2032c37916fe0da41e0837916fe0d9c5bd83b3170207d43cd837d00ca1aec3ab875d0dfa1a343588b75055e1d9c3058a6f06ce2dec1d98b810f0a1124058891b16e61c649934065889204ac1b38b7b07662e043c281f50aea226443f84b708a20de45bf88950f3629bc2ae807f16e602f426b8b750ab2114c5bc936516e24df43d9864502c62db404f942924ed018e09580650f0a07d42ba889910fe4c8446a83f30d82388460381d9094233dc03185af19760374036406580ca0e449f143c186ce465c5bd43b394de0c545ac896f06ce2dec1bc8b7f074f4c942c1437986ce47fc5bd4369899a2dda1b3c44d12dd0c762fd8d7e82b305643c793ac82b32fa43c48bea827b0d7411d4117822e04f4549411782b22a2408b84c315150566370844d151e4dbc0ac831d06fa248495b8329150a116c0008a95079229fa18ec44d124d05663708269089a2a3c29293ae827b045c2668a8a822f11341b48a8f022e2a543cb866724ee193454092d9150e225443092eb07fe1004546937b14da0f241df8158822f0da438e813d0cce0d9c529936f151e4b6444a8827152614ac9d7837d12424adc2cd8135063a2a149b1845b14da045c5444369a7ae1e6c2ce866724ee19343248a81150e0de454a8369089a2a3c3c284d7284215bc44c889510fe21849758ddd07fe2a341b0845105320314541436986d20de63cd86670c92167401283790c020df45fe892686d329b43cd86670c9a2a1c93b8a8127ae2a542268a8f265e1adc44b83ff0fb6135c2ac8401151a142c94e81630af2109c6fa413d8c6a2a541d38369027a29b21d3c89d089a412c547436995261b043c08561114e1c141de8a84827b2a4c36087870c9e192c31a856126de0da41d388a706fa248438293bf02790e9e8ba883906d32274997844d151d0d9e0f981450cb21dfc3cf879b151e2a4c13492d903b2301c56884f7113200cc2d7887f268e4c821b1c00106690d6e5658af7063e29aa19ad47916b1015602a80b8865f197c18d41d38066074a195c4bd0f5d0c961f080530f4d0b1624b82c482e31f240b840f1a83603c2168c88905b90af689e865f227d053e34e9301029d0abe15785290a4e2e020dac1b523f10abe61b853516f509866788e5a84a718647fa4219845e001ca0f923704c1079638791c483bf0fac82641d78b5a16bc8a340918a0202420e7c3b3084e44c20d7c5bb0f59069e0d38fd51ff210a47f941a7834e450c215916c834f10bc216913c831716f4699414992960cba0a0ca910c2a2a52080c1e9128901360a08a6e802313640048011089a135c0268001068a0a241178395004a0ccc2e3810106fa10548cb8c35063e3032026c02500120ccc1a285c70202004422684d709861124026864282034f5c3cb874d0b26199a026c001068e0ccc1a2837d029202c476a81890962062c20a84510202019402681d082930df41ad93d7068e0ccc1a284830096069c26583bd0316218c9e381490a0e150c39541a786b64bfc0a487b1077211d4048418b882a2ebc8ff8bb282d70c145ff4149a2ee100c7238311047a407411081710fde09e440a8918827341442168f92809b062c0d3401186fa136426b84d102720e5400493d726de1f8c79281050efe0f1c0d78b0309860d1c19983c90892088c2018259056a19642418025009a025c1678d9119a2050c49d802f02920ffc8f491f10bda139c008816b039e421c8a2902f0866438c3f280db23be08ea0e7c1e1215610a4852416b8906143c24e843303c20fb480490ad0ee24282008c259090605ac0e781d704321fc400888af197625520ebd06920fe422c106866d07c21d620e7c25903c20fb442088af1976004484990910e46423a0b5c4830a1e) (ReplayFast.packedGroup 6 0x41c2e5920e809f013c03c87a281831b0c09480db041a01041ef882b105a20a440f88d5038e22a4580933f0182172c32d85ef05ca191a0b4c16526ea4ac42ef88e91b12013c0e34039807200cc0208f08820f1f5c46d933e820706bc05940f79552088c54940d989a22f5a06bc577036e0dca04fc02712be14f2033c5b910ea21b43fc88c506f2088200bc169083e109c7ea800b82d2107c15981b7286243440408067005e073c2dc8045205e000411087f311721fd445587ef1096002c8a28577074a120c1d3400b8566035c0b4841f039e085c0e88169083e002c89c81cf0566019c022902f1ed200bc2dc82210be212a43f988b90fde212c00a8577002e15641d285510e3a1acc3538081013e4af416190d103aa084c32c890a802f15dc3fb87cd0fde081c0c4810301ee52e2005c169083e073c1598067008a40bc7b48017005e16e4110800b09521fbc3d2820707c6041c477400b8016036c871833719d643f206bc2b51da9019e0008067039e16e40b4841f1ed200d411087f311721fbc42581c5228a0acc2bb84a9015a01c41d24067839e16e40b4841f1ed200d411081c50566108c0d9902f228a3da401a87f70f9a040c0c482710fee1efc3f78035228a39e4103857701ee46bca5c800b01ae036424c806710ee034c06787b281ef120c3d283e3028a053407b90fd0df21394083c4b3224e014c3d1840507ed040e0c481070206036c0a690e3066e43f20e2c2b3036e02c40b4841f039e0acc1c9902f07360ad445e87f5115615dc0e283a7839e05a420f82b30b7215dc24e913906c2475c2738b44874b17c42ac85510e3a139c30e840f0cb212d21cdc5b90be2120c2bb81b70ab2154438e84e701620ad445e87ef0fe6212c45c861d0cb2113c056843700e2103a1c9c169083e0acc0d98d91095606cc1e8815702450e466c88c9286f3186c8eb42b382d2107c211913c839f05a420f8423227a05a420f908702d2107c21382b31fa905a60b48fe70c16073a1b7c57b0e7a15620b4d131085245641b7857701620ad40b4903f05aa42641b9939d22c10dce3a4891a86df44c421481b722b105a602281b306de36440b4436f8366011475b815686c316d4335848f1a7621d443687f9118a1a7c45e42b385aa3b52109c213056504762d88cba801b003408e42e18f320b82036c2d900d9075e2d881d6820307bc080401d87c60072127c2550b3208442c68963049d0d7647d828e86971db449f43318a7e0422192c02512c903fe3c780fe85c31c3c9f642cd8a5e0afe9979467236a225c30582910fb652ac16e429b8012199a118c3a10ca9086e00088ce81ab4dcc27d859f1cee11fc6b380ec817f40cc06a90550852413c2bb8f232072414c06a9055206602fc0eec65f096a0ada06ac00f0012035405f8177851e39ea06ac3451e46409413d9033006e414c0bb82d9059a3e5c80980d1041601d4210842b2086413c81c805304360c9468184b301aa115c2418917209105de2e19033017e18bc31685fb208610743a5904e817f3c8c05f905502ee3e5c8298eb5207105de0bb9043017e415420f903282ef0afc806804705aa49c205fc0bf1e4609fc82940bf801e414c0008f230cb202fc14d900c817f02fc7cb804724e2410c819841d1daa413a05fc00f1e460afc806800101a229fc17082830cca409403f80010b86089419c80bf04820914378832d01ea1b3435a8004817f409405f86f109c60cb205fc025048e09240ee822d017e05dc4a78bf704624ada170c001171229fa15fcf2320a61964000829a812b010c2d9800104e6025215bc5b104fe50b415f429b853a40e2130c5fb09f6366453d802308fe14742c8873f0cca4eaa11dd33906c211143b6945483871e7c0e1405f845e001c668805d00be1da211cc009051e1e5c30f80250c4600241a88663051a08bc003874b0e6e0a9c47e42318eda35845c183b90dbd07768dc836f25d902fe3cd80be827b06c416a80b0816b0e3c5b4400d812e00341a88392801b00340d880b0801b06c410b800d012e08e41e88355008a0ad4218843b0fde205426f82c9000e120c9418123068e098406a813d016a1a3c76b413d8086001c245813d1c4900360ee800d07aa001c117837306a208c48f2877706aa12ac1a384bf27361392118c2b701f905a62558122801b025c1a8839304720f441b98355000e0f4c1ea800d068e05a424880b51cb60d745564169812e0d441c9800106960b241e8400d8662001c1e882310fde201400080430696025c11c83551dd2389c70282e111ae3ac40b48ee3068e17cc725829b06ba003411d434b88620d2c32843738ef61dac3338007045e002403043698a6234a21b3c31715d90d8e3a284a90e5a35846ec85f727820cfe2e0815b0751069627481a50161056e2fc870a82af056c0ab89368653125c307421f8b7a00d413a821e816b0ca405a833f1f7502d687880b50cbe43cc32c8335801e1fb205ac0b520ea43c413985b30002439c21d87f1115e32ec87443299ea202d483a800121e23864874430780a650ea14ec5b304f20a72104c5b304124a5a15dc6d30c0502d605a90f3057620447dd42bb85aa011c05a90f31daa02bc8768089084643aa05ad0e7016a3eec16c942b21da011c938841d21d502d600082bb05ae01fc05a834521b60d4441e8f51066a1ad40cf88f08577))))) (q (q (q (ReplayFast.packedGroup 6 0x19e6958067091a34f42bb800b0cfa02346a6841f1a6e128c27d8ed10046153c25d873d07a502362bb867d0e8a0f849e084fd0cc60e6a033c067198101c620c8de080cf34c4695840b0f4a20fc6f08d468017049404684030016019c03881571a5639fc7398495090e35bc736813d1b52038c3f7821f068e38ea071c7a501c6108c73340e381d20114938838701c639841698dde82af01c4033800b024a100c24884131a8204f46e081570fde1e942058e9682af087c1a38e4c80e3002c046815700e206cc1b084291bae107475e43618016055c03881b3011a0e4477241b38016055c0338403036602341b08d8682af002c092808d0806157c2ae8d2b1cfe39cc39184231cce02241d687ef112214e40c48387015a02c46b78047056a055a1d6c7a500ce102c7304391883e375c75943618852364a189cd8d027a371a0d9c1b3062610a474b4313811a3a8a0d9c40b23860ca2033c00b011a019c6704071824a02346a684291a81019e67c84291a09002e03381b70016019c03c8d6f0aee100c0468e7f0b6a157c038804719c236a40d985590e3a0c4c3f787f310da22e469d8e6d000e399c2f880010c3a197c73c4313880609c436441b38016019c03c8d6f0806011c6d4808d1cfe157c24e83611cd9055e45e8da880e3002c03380791ade100c0468e7f0ac6157c0ab8e670be206cc038840f10b61fe405882b5117a0b546d441b3815a019a0abc067011202b2005c067001601e602281b30956055c1c8400b80ce100c1d6944507a2100c1d694450aee002c18980791b010c4e24b832906260ff441f400b88060eb404680b3092e002a1fec7a5081633ca059cd93083e35ea005c08d080602cc0058ef087a315dc04684031aea3a4475184970626107c74543ad806e01046634067824a34ac0338d11024a010420184971a6202cc6a343138abe157424e84fb1929019e092808d1a9a0d4468b80671a7a15dc189841f1a6d0c4e25284fb1b71019e0218125011a3534201848b00ce510a169c5630ac20ff2092c08d024a39fc7308e791d6a3382092c2d3080616ec01e808d0ac210b47518d050166049424b8e59068e364a169c08d085a3bc2046c403080e003c219808d05a600f4210840d288a3ab42fd862d1d9a170c6dd8e9119e637c413c87a507590b4e69e9445006e3302046c403080e10cc04685bb0ac200246928d471a62049466041e583ca11e2046c403001e10cc2dd82d3081a10ac0c8856100120234223831309f63b7c74b8cf9024a3932046c44f011a1344263857f07a110362b1855d081a1124226809d15a50b4e16984330842003c317842b0e963aca219c4030ac239e47308ce10b5e04940048e3a858f01fc00085630ac2157431686310cca0094219870f058e30642258c288867158c2af855d1836112c61744318cc6199419840b3816610668e18df0880f0b6c20344138922125c6c344078fda0b4e000840c82ef0b4c0048db100da000420681768807342c7548ef70806374c6f8944710a9100e2018efd0002101c206c5630aba1134224800f1839101e2018efd05ae100c77e85c313b2384c31685fb1d8600042fa885b1016235c16f88f08627157c2ae8c2f15ce0c4c6544403880e374c2068d531d0a107c2018ec2881b10b4742440b8ac6158494944079d0a342c2dc8ea907ef000402185630ac209c4029821d09720fda202c65f0129100e68584291dd6011c2db8089015a00dc0d980bf00f23b64246943f10e23a22200cf031e5a10b479b43fb8f3e199a06ac89f00022fec1fd802927fe13fc06a93ff080231541fd802900022fec9ff8403001e0fba201c37d13910fee9ff83fb0803113462743fba32e314c1fd838f16650fee629838d177a00047a38bfa87f30d244e343eb8c0a0e6a1f4c1050e1e0ee21f2c2410519026660f80991bdd0f8e0f6806481ab0e840154007800e03520e2c007038901e6003807884c3001c1304157800e055a0d2c00703490d8e00383628657001c19543e1800e13b2198c00706610f56003844286bb001c1ae4109800e04221e9c00708310f4600387ae8783001c2ea43bf800e224a1bdc00706f50ee600388fe84bf001c12f42c7800e0b1a135c00704d50a9e00382a6876b001c3e843b3800e185a1d4c0070c710e9e0038710874b001c232439b800e0ea21c9c0070ac90de6003840c861b001c18642ef800e0bba076c00701d9041600381048563001c3e54087859e138c04383791b8a0ac21bcc3bd016109962498264867f0c5455542ad83e638aa0f1c2f30f2e078c1569276866f001c19f80f48567225c3ed8895104e0acc94a42e5800e07f438642b3a5564b7213ec14b0519098e9d98f1e84b70b9412d826304fa0aca131c25b1e7e098c15942e584b609ec159c3451f31099624880be84271c143c3821306fa2022109d375166a238407988270e860d62106c20d071e0e0c59d420d8d022d22103c64f1ddd07a600b9142839f001c3a284ec800f073c003822f07aa0d140f4828901f907a63bd876b0535073e003822f07aa0a3403080fc838b17042a083a88207045c548404f8b6a19b4019810306521a24390871f107e013c42041af8082125c081410780a6174c1328d96818300442274079893a0352027c5e10d7a07a440a8e1f02ca0fec33680db041a125c02083df01820ebc2f987eb009e) (ReplayFast.packedGroup 6 0x1e6c012837d038a195407a8915072617e404640f5833a00941be8655038a1e6c0e380f50eea1b4c046c3bd0119071e1d381c586fa01820cec3c7033906fe1c6838f163506b6399873d020906960078056834712a400841439bb20cda065c2050dc62a3a006c4e30016003402b81a30892032c26681a5052e02c4279839d02860f020d2c1a3001a0b540d2839d051d068e005800d09d23344343864b00ae0b540d581a306b906960058057197e1a1a006c00d001613ca006c4d7001a0f1c1d1800b001a015c2ce8a2704b60f241be844d103220948c7400d852e02c427483a30732002c3cd8449089a1be426684d7028600342ce92770cce4f5c12881a515624a8c23d81ac8367092c38b41ad87420bac1be825b120901b6554806d154900d601a918c833702a402541778002043412083c4809f0c649fa402985be00a42a540038006013a0b4c00302d1055e001937c824b000c985412180061f12083c003038d03a6001876081cf000c45140e381ce146a06fc1fd246e06e2059c795033502362d485d704aa04840d04079954a0c545d74071826a0b92036d1ff14a901ae03f8e7b06120a6a033c37d231d002e012800b00ce1a8c39881c480cf003c00585c10f361bcc1c986308017003c274879b00121bf43ba86d300160a3c1d9806080171e6c16c806d24720d1437e87750da613a44bc828c8007000c7308003001601e4033834f1ae9019e03880031b5e3a74059806b1d22019c74b84930cf1019e001800b093e19f403c86f900ce4f0406f407980063a7405980670016038c74b84a900f235d40358e91011a037e00380de81c7000c7208e9d016601c46d780e31aea124c6f240e38006002c07180670c1a12f4214800d001e3a8a071c0031d3a02cc0388daf1d22121433c40df9d16107c75140b38006339a035c48d2882238a001c00300d639b40598dbb0b7e0fdc67940b3800601ac0598ead01be3b4c679840b0f4a22b48e88ecc81bf019c00585c50bf60b6416340b3841e000c0358e6d00ce002c20f8ed305b20d8c20e8ec680d701ac670840b10aa1ed44278859016639fc3d288ad23a239e2059c00b0cfa019c0bb8dfd020e17d46ef8e670422346c2fd944d0a06087c0a5406b80d6002c06f80e319fe21543e087f901664ba4729834d1b8d037e035800b19fe037c729834d04e2371a06fc27b19fd02ce033818f25d20c4a035c0711be221543fc800b016601ac666834f1902336a059c0711be21e9441f88550ff2002c24f806711c636540598d5909263704003808d1b6a107c6e640b39be221543fc8d9500e2002c24f806700f203a46e08429083a37346da843105a501c61a9800a80d7002c24f8067198e01c42498cf9000e0234676841f1a09000e001806b016635ba035c0df287e21bc426800300d5037e0018067001602cc6b7848901ae39ca059c0031c36037c437884d00d7102c670400380061214246848308a201ac09280de80d7019c0ab80370816014c42a87a50f821fe445682d7036635946c3821500d6011c6ac82791b1e35a408e406b8aee019c2b1855d00d60a540d681bf01660d8463541bf80161a342af81bf0eaa157463984cf099a2d2c5988caa835b15dc20587a50b9e22b4005891b0e8a31a46c940b3882206b411d83d5011204ea035c57700ce002c2af85610aba01ac6508449039e328c6c980b30c2a02246528981015906ce0d9806685af019c6c681b380f2002c1a18e2882af019c663807919f1000e001883f0f4a038a001c55f0ac20494230845f000616141f6412590de2134071406782ae15dc033812508560b5c6c381b3024a3b7c0388e968367049400581b309263a5c76f8df110aa1f043fc8cf90cde39341a68d951b8106ce16b812500ce10ac6c3415782ae06cc1b9800a82af06cc03381570892158c2ae8b9101362b4a0abc391056a002c1d6831d02ad0e460d980670aba1c9c007815683670e440ab800b0e8e0f440d943918366002c1c8874507a10e460d982d7024a019c005855f0ac2157422483d3194210b41c88d9308820f842a687330e7a325408284bb28b10f862ae855f0ac23284261854e87a706cc22483910a8a150c0d984490a1e019c09284fb085a0b5c092800b0d1a1d7c3ad87550aba364c751945900e2326c64e8661117e1c920d9c2d7024a019c2b1855f0aba32241e9842d07c213ec2a18545190a06cca2c8d928367019c0d9800a87c3019c0ab840d089d0f4e2af855d0ac6322409280670016108421683ad1d7a150c20681ce87a3112402c43ad824a019c210842b1d650e46092806700161084216842b1d7a04f475943879b8a105a1b0c00b0d1a158c0df87550aba133c2668b431662322a16bc35500150b4e007831c843f170439d86650c5106ce2fd840d257d055e0928067085a10ac772413d8e8a0162092c0671cc239e46f8884f10b2049473387a5115a173c670813d18d239fa09ec00b0b8217ec20693ba824b002c2fa8427084a37f473f8e730b821d145c140e39be2102c67f40df8cee037c23340678016019c1aa8d1080cf019c241800b01c621c4a1f849f1a79038e69581251a8210a46a687f501c634ac2df8001252e09cc6a340e38016038c69b85fb0b82345c16b82c6824b019c254800a81c7019c00580e309523502071c41d1a55019e6a380671a8234c4695849300e1)) (q (ReplayFast.packedGroup 6 0x654156934f03a61ff2033c0671866046405184d101c5028e03580a306da23c2071cc2500ce30cc08c806b072a081c61c802516520e3c08980651b0603ec61d800714861464009928301c600b40c086bb01ca05cc6154113840e30e41c781128233047c607806b07420e7c1a281191871047e08f8b2900ce137c619411f80ce30cc26880671866303c1c08145023e019461280fb000e004c941812301ca13742638d83185619d461d817390ca518c641411f80ce30cc4788c0f09be2ca41c081f3079630ec3c381ff00fe081c61c8173184a152408f83bd182e0f6c18f8833045e209c4b585e70522076490e92ad0c0a142c61841738d86019c61984df16520e040f983cb02e630ea103d0ef00cf019c103827b18720a4c607838109b62ca2149c27b187201ac14a807f052509ee13d8065040e0e3c1c18b2917ee303a14ac37d040d09ee13d8b2909b2019a13dc52d028a062413d8c390ae2228441d81ca84f7135c033415182a2034496493d880cf09ec271820700d63094292827b00ce01fc5948381181e0a4e369930711e109ee4788c3900d6081c1c783831652303c31e80a2840f463c103852d00c9081e1e5852b1875033610380cc84f309cc1e58279028609ec298844d0a7909ee13c8143089a009a13cc27304f214ac2688a8f061e0f1c5d7427989a22fb47038bf109b2465c58d837d071e1b6c024879b0e2909ce139826d0f722d8c29b8be484e709b4268852084db0f2403542678a6e0a4a131c27f04e63cda0adc2f51e1a0c847bd4071808e02bc0418025016213a403f8e43052e2204000800d02b6002c03888dc82b702c40358227068a011c0578083004a13a403f8e43052e22041e5927104c619946ec86bf02b60e4c133897906e20f02131c1b710f104ce1ce82ba808704cc0b04035808600d20e5c1f32995043e0ed810e831b131c1a5416b80024f0a0afc64f02bd0446000816a821f072c1954049a84600642268bea803301145b4801917b605940248bf30f0a0b8c54940498f2601ac549804516d20f0c4728bda808b0f1c0354019877601aa009c049068e0a3c0c6804500920d541a380130032005408781110d3603cc13683c90776003c16e829104c60fbc2268449120203e43d882a90da909b61a380491b59098e37280270a7a08d4127826196ce094618c8a6c849f14d49954235950a0c645ec41af849e0bc20c6c347009208520bad133228e106c869416982ea08d479680311f39051e327864b0c9a230469f403d8cda00f41ef842b01b606bc19485e11c5e1af441f818d0f02051c40a81691c3d0936000824d264a30d2126c06b06fa0e541a2800104224d3417d806a8477009400a8d790c6508b6035822d07423b82116c21b00d60e7c1ca8345043e4fec107c001041e2a6210fc00123622ca210dc00112d10856147806a8423465c606420f8632303a102c00112e1078e373934a813b026c04e80648083010c495403f808200fc77c41dd926a47c443c41cfa61a30120e3c3cb1cd5071637d87a0837b005c8b64143a8422fb42988bde80b31d2c02c410782ca041c41683ae818b00044e140799d6a447a003d0172042050c00390231e2e03147c3807901a209fc210901b0bf63bb40de8d0300a640620dec079000e408c241826119c9050e0628f871e2e1964068827f0fc24062062c079000e50ac811400784da3c5c8108007108222bc8e8901880f301e47c3901f0856405a03cd01f202e01e480b901f001e1fb422493df083a406a03cc4292045001e2db83ed000e120c05f9017085a107c2148f872036407c0448e7d1c620e6c2bb90191e2e4084305865f03ba0adc0558437070d001e3468483202e3394439842d083e3e1c003901a80d701e41848e7b278e009403f86670c3e188c035822d049a1b5c0f1406b80f239ec184807f0cce01ac03f80791cf6187c9e384492866031400086930e6a1d2c1fa40c580f20c2473d802500fe199c004806e80f339ec00081c70f2607ec2ba8899103e03140a182051cf601e43cd807f0002199c00484e3099a018433491e11759050e73d80790f36009403f86d30732050c33340c580f200043c981fb0aea0c5444c881f04b60314117820506fe4d842668aa0818b01fc73d879b278e096c333824d122a031203cc1cf1cf600040de8bb3176a01e426281c7000215b43b140798d2a000453f81f71cf6083c03c845b27522ea444c889711aa22ec0ca8ba70b360ef403286910c164dba0dec001037a083c03c41bd837a0e340e2867f039d083e2268e7a840b00045d383151531073e0e784d90435073e00084c51cf6465c0e3c44d00f10716000833e837b0c54989419d84a2096a0bac03d006e010c78140f58e5e098a046cc21071e2c8a005c08d00160df4750400b8002002c04680f51d9605b44a7838f037903d60058c1f1136002e1e580f50016167c2c88631001e03d2005c0f5001e002c07a83cb1bb1002e26b80f5004a169c1be8663066e1db404681c50da61bcc14785c3101e0ef41e586bf0bf6089436886bb0016182c14681c7003e05d412b8005039a06e42878577033a0a2c22881cf000208ca0e7d263113221fc00081cf181612dc61684eb1825073e59684eb1641071e9118325033a0bac08641c586fa1c04046419d8aee0eaa07ac02506fa0fba046c37d004a06741f7800f033a) (q (ReplayFast.packedGroup 6 0x18dc3f583270e0e03a2044c4df15e22bdc3c6808511b6221456580770d86133c26c918f0dd62b9456f848705310216565807715ee20ec6e581cb15e2137c535407787062bda020c1f714ed00d60208035030100560018009002a01dc00681c3008901de00a800d000601dc1e3839f0499020e8cb816a80ef0114001401580060054022402f862a0d9a00ac003078e000400183cb036e06c40d5837d09d201fc10288f100ce08b430a823b015e011c143820f07423b8436188d309a2502a001c0b10792000a008d0a7209a4e748b8400380ee000c041802f002a00441a380b105aa0ad4a18800906920e7c1d08395036a070c04282df2476503449982450f2215dc04a8e9f02f602240d481850fe222bc0f4817523a2197c8678955032902561df885123d1022674f817b203a4e7413284f9083e457203bc003002202c416a943107760d241d0839f0162042407c400380220d1c05882d528620eec1998349098e0964058800324761124090400381620ad4004844f018219642ac88250462000c8169007012a40da001c0891e6642a4853908520de01dc0014089841244949ce914e810702c41dd80ad0022020c1cf8395070a0b041864085a72a2ab417d9178810702b40538349068e00d4008825901620b5415a8009036a08743f888af01620b5400481b500220e840448085010650c46688395019a02c426380f9889e48ec09040cd84b2196492893d703860a2423482570aaa147c2e485e50379029e00883a1015a022404280b105aa002474f80a727ae070c3e140a7815a022400480b105aa3a7c00883a10aee113c0668198807f2e34582831f1741004600880b1079200fca1880fd2476334a01fc44d03461562008c0b105aa00241dd8349068e029c0ef801104e610a40e840118292002405883c903be088402480b1056a0024118865f007e016c74f8011089a082407c9125092e453a118c5ff0ad500fe01f80b1056a197c02d8011089a112407c91e9057217b4104941d0585088611090071e3a40b413881e10bfe101481b422184e610a478c82712001077e11881df209a3c84110900a846345c48578f83044309c413941df81620ad40ef90a7273a44fa0efc22104e5029e00680b1069200241e4834705aa14f426b80270bfe14c44a5805b0c2a077a012c025014d084601282f88417009411841e5804a1b120d6c0250e11063601283d882ff0094152417d804a1b1a0b9c0250fa9053e012823e827700942ee4135804a05fa097c0250b4904b6012813a805b00940164121809e05cc4ac938303b2047a08ec2550dba155a087c77d085e2112085c01d0d0d0376000801d00ce037417641098022139207bc13527d5038600e936e81bf447c08c911c816b007419a4081895206b42ac407d892e000a031c063071602d2037c01d0c5d007e3828696803b112400786590012182c331866504f609641478d7d00e20004226801f03060a4c06f814f00ca01bc5c18631025e17b41f1801d154a2aac03e8d2309c61b9c07b407d929e2454196401d803a0004288809d11ea16c47ee8f0d1fca082c04080530b9e04740678037115a22cc40287a50fd61e8c03e87bf24224e1c191845d025a04840c780e080df0004004828f00e2060c06f8065089a19943318061004a01bc11c836b075205f40008177183e1bc426783cd05de079200fc74b001201840078d7d074a175c3b686bb0a1e00041178d610c6217ec00f8109031a042c26b84e3122a0eac1458451082a302c1088365104222744419263053230a2085c0091afa35841d285d70a1e1b7c120837102d605b49f5878b0ade0a2c8e588a0821318c42fd8d61000215643e1806509ae058c0ea800502d605b4a3989be803f01842eb876d051e009400f84c309ae136436f800b048e1f0c2aa822502fd007e3b6802507561564084810f0046007c085800a852717ec3a88d57135618c48d0802304720cc206fc0df001509ee007806a842b0024007821482131d9425d810881c7038c7964267a5da11f4994922280332c448ff801884c7429c7d0842d2109093e88a865f222d0886131935a841b429c7d2842b2111081e00b929883ff0a3c02441f982ca05620f8cfd50cbe3f5a0ecc1ef057d037e08a80de83a7430c7d7842d2195060e49a83f50bf6003c035807f051a35f431686310cca11241b583e90bae060a0d4c035044106562dc867a830300fc800417392b214dc02741278012049a0acc09b04cd04968cd80288117022c049844480c706a457c405b83022a440ac8b1703e2018c5f08173078e0eec5b38bd90f0e03ec29a830302ca1c14127925b00b6012414887d906fa2f3c07e923b0da62f7405e812482e7019c1878a9082b305640228b6682b32a440ca817317b2059426f8be902b20b8a0cac17317b213845f48a9125c606065f8800107922ec20b9c00107762ec2031c06303022fc42688be915224cbc03592b902e5018e0ca84d7009213445f4818117e22a441c784c300c62f9a0c0c4d70302065626c8b168303012438e8181152213445f493cd113221fc0fc848309862f9c56883f3180e4c842d791d7116232ea0c0c1450ab505ce1dd8bd882df05bc00083c482df08347a3816e824749748f59286809f013c979411fa30631241828ace8233197c089c00100cd038e78a84971e71028e1c7812905fa) (ReplayFast.packedGroup 6 0x3a8404e8039011a007400591e2811b00e40588449003a081c00083ff034e143c22691e300c2027c032802b0119027e26b80af0ab102360468739183e498c120889515c2073a04ec071051d00a67a9809d1eba00a404f809d00b23d7204fc183013a3d741e5809f05b202c204fc09f1ebe3d6424880b6813f027c05c80b31eb102e604e80291eb9027e05c809d1eba0d5c0038493013e3d6205cc353016f3cac4868f5a81670a3c6d68278813b02dc04e80b30712254a059c09d01663d4c16a84291daa3d62059c001013a3d4c00380b3016f10a47ac40b39e563d4c06b939d1ebd02763058852808f011c056408f807202740c4808f14a9027603f831900ce11340858068811f02dc033809d0f2e023a04ec0b700ce019429986e506fa02749ec87db106a0f6c05986ce813b01941be809d1b062aaa05bc06501f614cc1be881c816701fc08540af80020f243ca808f07960f2403284e309ae0014356801b02660e84055850f2816019c14580af24c61e3c450883b07b6083c1c080a6815f2c9c11992ca81571ab40594077862e01da053c039043d028e01c80c48143007476e409f803a04f204ac01b15e5023e00e886281174c5c0424089842a41ca042c01d24ed015e00e805680e700749eb406f89ba0012034c0390499015613b81e28087006c04f4041822a084201cc039073e01aa01cc4e3008601ac765825900fe00040a28055003a13641468449051e18f41218071033e01043d88207230a0c440b8835303ae05dc3788039047a0344373849724423f3202ac04300d601fc02a863d033d015626f804300d618f4146824300820a3c112927b099e1364271807f000201541e581fd042212bca058791027e35e4158826b04b9015603580430002019c2718ecb00ca00ac770820f04364dfc450883b0c2101361f5814e808723c4035807f003a1a1c0e18043022a48dc034828f00e206e414680f7244e1ad40558001044a0ef41a982ab025e0de426c810d04ba04fa021c06b051e0004478801d26de4f5c03f80ab00d61a1c0e18069051a16841a883cf0672010c10c8161246e02841858599026204dc309808b0a0a01540268a9701862a72034c1e7040205ac002807f11e202ac035812b02da1e342ba8895101a0a3411793d7051e07f40e681c900020bfc1488613088a01a454b82e7153901a60358201000a01fc47880ab03fa07249eb828f05fe184c19c83cf00ab0014095816d0f1a0004032816b00d204443e1805480d3059c1714041802604541da808f01ca04d40f28186805707bc0f58aa4804707b40fd8040800b0854007800504f60164011801d00fe1d043a5873706a2041415384c301ba23c40a58ecb0dbd008e26b8005801e00740008067063200040078aa5000a29540fa801d00ce1e3c015807f00d600246be802300ca03ec2949249112e1f6c034806f0aa62a8a037c70f001235f43a0874b032e09f40b1817d0a1217ec17788d080d300ac007801d0002019c552878f000a295401180652492225c45d860b0c56102455585fb11862a6c0348aa301724af423e8691099a2aa2034c02b001e00740008067154a001452a80fb01fd0016007806b003a00244788005048a0a32002c01d03220074478806b001235f431e800480b3003c037402b801e0074a054029803a0162011c3cb00dd007e00d806b003e01240118029031205940158a8103d60f2442b878d00d22efc4a0827902b201cc4b0869509aa0352034c01f00d600ac1e48857150200a497180228053007c03583c70051008e00f806b0776008a015c305003e03f400e84590205007e18a830100d60f241dd83c71e6a006c5388abf155e2af41c69175107220d444e88bb003e035401584c1265e032a015d17510722274419801b157a1e3400e8ab50d82055c31a932f07f62ae2014cb5b060a29b2011cbb9060a2a1200dc06901fa006c1a2806b078e01a4014805b04a2006c1d1802100d2016c00d837d09ae009c07d84dd099a01dc27a80228053006c1a3801b073200a40e8806901ea125c321802680531be434c402386322a2a00dc02300361a9435780290735008e26b80230036138c034806b07761bfc1a980270a7a0084346806b1b5a016c11a8783078e1b9405d825080471db4015401b89c601ac1dd85e900d60214114822b0036008c04a879d00d20224017828b0efe00849458574812b17a43ba81a1054605ca044c069046a01ac2f4801b010a08a401180450111008e0d9802303250226034805b04a2059403583c909ae016c128853d0f06008401388cb076e03ec1ee408580d236b402d801b004201ac1e4853d0bd21dd41dd83c7046a09443728165010a067c14892dd236a20b43ef835f004e134c03b408580d2016c03580c704be1e741668076803701a4010806b079214f42f4825b05e60bdc1dd805b052202dc0ed823500361c141e382510dca041c8da8129179613245e6407786322a3a034c01d00ee01a408b4077803a10e400e859d00ae0672034c06b034a0c142248bbb017a1e6c00e86670c6a1134065879303ee09e4944889510c210f41ff84d7001a01ac48385aa80a3038c7be8f1d273a3d9a019c085159601dc49e8af7127202241ad8a6b039620dc40f93910fa604a40f9878d11b61b0c0a981551d4a1bac05180db00a2350c01985d10b5e19b403487b7102a)))) (q (q (ReplayFast.packedGroup 6 0x185404c8a650f06111c52e863b0166297c05a8a5b0e0a0da42ef88e10522039c36086cb14d22964350801a816b0a7c32940b38132134453240ab8cae03240328783010e294491d92b30522177c52d40998042021c4a18a5104460eec1668a5a810f0f1c018c00114a9009600390ff092e447a001c57700060024000806f09be003c05a818300621312001c3cb004a1e640018447069203aa012c4df0172026401284d10f320f2c1e480ab010e4bb40598353050a01aa059c0b300f502e604c802509a20f2c1e48355067649041ba84dd010d02661e583c90162060a012c4d10f320f2c05c844709be02ac1e480b100d6021c4e3924105c20ee40124087816205bc57f8087183e02642998252817309b405c824901760d4ca0340bb8f3202ea05cc79901720ddc19e826d049202ee7f481ac817309b44e39240816f098c217906481671d343d482ea8117067c0d78773256d00c60008c1f1d96020a015c08b00620bec015403f80b61e0c297932f0072225c45d87290e0a0eec04b400b801600fa057c00b01bd02b600583e68153002c08f405b8016016a053c00b0459029600581188147002c08940678016019a050c00b0435027e00580a6813b002c1074097801608d204ac00b0389010e0058042809f002c0274091801614f2017c00b005d023e0058140811b002c4ac408b8016251a013c00b004d021e00586ec810b002c04a4083801623c2010c00b004102060058ee080f7002ca05407580162ab2039c00b27fd01c6005939480db002c9c14069801645e2032c00b14cd018e0058ace80c3002c59b405f801629e202ec00b18c5015e0058af480a3002c55d404780163122020c00b18b900de0058b868063002c5ab402b801631ea00ec00b18c900666d681fe802f002c22740138026002c18b831514f1004e130800b802e01ac15a80130016005c00e865902e2081c13f810301a20064723829d00d900661a280130032002c00e9184804b00c408791168033004c0058017003a00642268025050216ac070801f003601ac32780490dce08f41e38080804b004c00580648033002c009801d02e1004e22480190f62004c00e800b05b900661a28061002e051c3d880e1003e50cc928859703b60ec40bc4013802e01aa006cb65151e06ec5f6400b802a003400984d9089203840398017003e0fc403580610026002c46f864f038e005c00e82cf033e057c0ea805d0b2e00948f4895080170184009800b002e007c125806b05aa03840398017003e0fc4145806b038e007432c8dad020609e401286d50032463c0fc8b64804b00940db846f03b9006603586d507761eac06c400b802e007c070807307e201ac0e38097001600dc44580631b5a0eec4638e570031004e0e38017003e193c009802b010e1f9c0cf402b802e007c03580850efe071c226802b004600740208063006e222c13488b7104a01ec1dd928905c61b5415981c102a22c42020c017003e004c042802b038e371400e844906de11ca015c017003e01ac009844d0c9e35e40548041008e01840e38dc5005611248f4402b838e120400b801d10f2017c08e84e4802700ac00b801f0c9e35e403580470026015c00b806b003e193c6bc802b008e004c01b8001089a071c03d8143033615640248097111622dc03181bf0776395c0288cb1029a2c42023c0ad0082002a015c017003e193c6bc802b008e00a40158017003e193c6bc81c7089a33a448292b50ab221ca02bc6b5059e4942015c045002f00ac1478017006f0b54038402b802a005e0158057002e020c141844d00d20b2c8de4017810600ac02b808b002e088c03a4017805200ac16f8259003a19648c284490f62074c00b90ff1f7a03442f54017803a46140c1802b0892141c27d87b103a600a400b82590cb20f7c48e8037011a3efc7e48fc30b9e32ec45688b30f4a368c423938708aa0fb2046c037003a247400b82590cb210b406893472211020e147837d02d2007493e802b010a1dfc02b80a1089a0b7c00b82590cb2000403482dd053e11243d8817112ea391c14e8d4b0fe61fc48c78813115e0c6c2c085e5019e034c94685cd0b9620e44198869087e31f40ab8c8c80eb000401c8c1e805700ac105810a80db00747ed8fcd083e3f7a015c01d089a020c0158345073e0e54144822f121201b2015c01d0b56143c041837d089a0d141cf8395051208bc0159197282900ae8cb8c5f00560c7c562406d800205b40b580a300ea01b2041c28f0446028c0b6838f089a0a3c111808280eb4e0438140318a1e043c3be8425222100ae8c78305282a310418f8c5e802f023400a801d002e112404682070f62049a00bc08d002a0004046801d00563fe40d380171faa1134787803700620d147d14031811a068c00e8ff908921ec47d985f304b2196416482c30e3a153c27d8fef09160d247fd402b8892007401587b1040d00ae015842d224e023412c86591ed2434402980310506208c85f403184b2007493e908701a234ca015c01d21aa00ac03a818904b200747bf915101a200c405287bb060d00ae0158065803a081a015c449011a1ec40158507014211d2015c4490f62000403283ff089a023412c801d0cb2023c0158ff9034e3c3c7d980911cea3f542f980370592210c7d1871d05fd00ae032802b01361c9c54b8a9d0f2614b49fb92ea811b) (ReplayFast.packedGroup 6 0xd1490f83c909a202541a283bb001e0b74008800b000600fc75c80050c0e255c0498e7d02fe197c1179197015900467a3803b00220b541a984d90052003c03c83c9008500ee1a28011878e0042011c029004600ec674828f008d00460078f47002200a4011803b19d2011a008cf4709be005400782dd07920a441dd8011232e00ba00ec0650039010616f804080a30b7c041404f810e007200cc0190039007e16f801e8007000c2004049864a0072022cecb003900fe0018e46807b0b7c176403b800641ea01bc243003900d6122801c80670ba400e403185460072015c2a10039008e001907c802f000c79b400d833e0072005c003016e0832004c0031f4a402c8578089007a4222002c003068a42ac03e90868007000c013800900d6008c004800b002e1ad41e3800d059e334400f8009000a022a006c0090046085c1e483c70776005c6d682dd0522137c02d868d001a004c01f8e0c8017085c01180050015008e011800900d60eec0108397012e0d2400480b104f2006c0358217078e004c1e4803303da023c1094023801201ac10b801505ba0a4401b40118122004c99d80968017009c1ac40098076009c1a4800b0012000412c8023042e0784050848304ca0f1c1e4938f0021008e00a800b00123dac7eb80d10002450c70c91288017009c00a800b0046013c216800106920142011c00b1ed2002c1a48fd5228a0004068912700a6017a005c34904b2008c005802b085a18fc789402b885a3c02005c023042e0a24117834904b200d48bf87ef102a0e541cf83a10012001478c80451e923db4052865f0a1e387c1e383c90056002c0ec85770159008e1a48259042e00d48bf80231c2a10b47c5863f1fc1008e10b8289045e096401a917f0fe6204c3f788150012001402a823700ae10bc05083c707920eec018857700460b7c0244031824e0a4400482bd0a2200c202bc00106920e541cf83a1001207c47ec80671c3e0f1c1e48127077600ac005829125f200c2011c217004501567c480a50cbe034409383bb052200c2028d39d1ff5013e0048139205d0126068832e808f197c02d4005804e001200bc2171b5a0082002c33d000a005410b8dad000a00ec010806b059e137c00f923b002d00ee10b828e800b0ccc0028003000201240274005808e00ec001c00500060162023c27104de00a201dc001042e06d401d87f70f7e00d410b828f008e016c01081f1028a221a024cd9f203a1fdc0248483108e09d40c1805101de3392027c001042e00d42df821d0fee211c028804f000e0ca4053405186220ca411e404f8592012410b80350b7e08743fb88470f7e0994241804f031e0ca404c80ef229d013e1328483017e04e42458055206a03bc81b40498906056c0b880ef1e35011e0148f6d1ed201547b040459e123dac2178f66808301c403a8069009e023441880728047008c036808d009e0afc054403784b201ac1378315062e01141dd83c900ad00c61be83c9078e015a010c02109ba00c2010c0ab04da2a540108049071e07cc90288351176000453f805b011e09e41dd93c8806300c40108037071e021201bc279231d00c603b805a803b010426f801d00a200c200ec01d006e000c0464037808e051404e8001180200741e4805c803b011c0a2809d006e007418c804700022a5c55e84d101aa0c0c1e38a7080bb018c630405186320072023c4dd0083026c01bc01d06322ae200ec0a3006e0f2400e4037814601041e380368083010403080a300a2007ca00805d039620e41dd87df0d52011a020c71d00c60102023d181008d027603491ff00e1026e031809d0632026a031c09b00c60c6400e409b80c62afc00083c9152d018e031809b00022a5a04dc06300a218541e38a7128ce0eec557406380c60f1c041406380c60c6401b40638136126c18c80470776028a020c4df0081017e138818a80af017c031933b00ad029e7e5911f085a4402013c02700d61c04050c0830032029a013c3470e0202c41a880f301420eec059811502ba046c0098dad004e2a3c5428529024502ce1a880a10162021401083471b5a47fc54740b1862a02ae18c805a8143006400f4079a216447403c8fca810f0df41f2808680ff02c4013401980321374263800300b215f42bb8447014216ac3d8806b00fe0bcca1982450482167c36f837a814315dc00c84df088e000c02c82d1068a088c0c1809f8166021200cc0ab05b60b54050809f09ba137c0018577002a00641478dad0f72016c12780b3871e0082058c013010a02441818020815702c4050c3c700d60fe400084d109be137404f83c700d606dc0d882eb002a21cc60f84a70482099a04fc4d100f6009c16a8015051d027600083c900cd0266162914d091a44aa043c8df055e0a3a040c081013e02849c0809c80fb0d241a38333215a402403e907080cb4fe4092403180ca021c528803114c6059c04c80b514ca04042b988970fb602ac2778a54815702ac05940b5800629ac032803114c6021c528929f088e2972055c0650c2a02640188a63010e294494f809f00e202ac52e40998062298c0438a510a2e148c532800314d500c60188071013202ce1e48a6a8133026453284c701322994059853b016a0eec52d40b594be2984032878306d2239c47088d509ba29a4360869502ae197437440b394c2021c528853700ca)) (q (ReplayFast.packedGroup 3 0xc003800100ce01ec0578025092e197c87e4009800600040028045065a000c000831900cd0016028800380060014111801a800b000c00480051b5a5004010400980060e8400d400589c6000e001800506fa3a8400f400580060014027809e800b000c0078f47010a02c41eb838d02060f241dd8e0d09be2a149ab8a8e8007000c008800f0046088c00f8019078e0f240024003804e0d2400183450022003c1e383c900fe0e540208019040624cc00a8289006e0064272800f05ba012c018802b006600b4096818d01da12fa001c349002a000a002c0210122004c925802e8007003c1a283330006002400b4003801e) (q (ReplayFast.packedGroup 1 0xc0048007051a08bc00280450101001e013828f044a089c146806f09ae133400383410d4a001401a801d009a0e6c0068049027607540ed80f0800f) (ReplayFast.packedGroup 0 0x800300d50006001803900060284001800100ce001401e8018800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33470 : (runProg 6 (evenMask 217) (s33470,get4 s33470 0) p33470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h72 h88 h90 h94 h100 h102 h104 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s33470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R Z7043 u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),Z4468,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1873 38),Z5323,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),(R Z6314 u99 99),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3721,(R Z7249 u98 98),(R u1 Z213 1)⟩,⟨Z990,(R Z4769 u72 72),Z990,Z990⟩,⟨Z2135,Z5817,Z2135,Z2135⟩,⟨(R u113 Z2952 113),(R Z6564 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z481,Z3950,(R Z7651 u98 98),Z481⟩,⟨(R u32 (R u24 Z1187 24) 32),Z4916,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2330,(R (R Z6020 u68 68) u116 116),Z2330,Z2330⟩,⟨(R u63 Z3126 63),(R Z6713 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4190,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 Z1400 32),Z5087,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2509 49),Z6147,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7115 u116 116),(R u65 Z27 65)⟩,⟨(R Z889 u26 26),Z4648,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u38 Z1931 38),Z5395,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2783,(R Z6416 u99 99),Z2783,Z2783⟩⟩,⟨⟨(R u38 Z266 38),Z3764,(R Z7280 u116 116),(R u38 Z266 38)⟩,⟨Z1052,(R Z4793 u72 72),Z1052,Z1052⟩,⟨(R u108 Z2166 108),Z5853,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2991 u26 26),(R Z6594 u99 99),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4002 u72 72),(R (R Z7733 u98 98) u99 99),(R u90 Z505 90)⟩,⟨Z1248,Z4940,Z1248,Z1248⟩,⟨(R u38 Z2357 38),Z6050,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3188,(R Z6746 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u94 Z703 94),Z4242,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u90 Z1435 90),Z5190,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2535 113),Z6184,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u96 96),Z6913,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,Z7150,(R u1 Z44 1)⟩,⟨Z948,Z4708,Z948,Z948⟩,⟨(R u104 Z2006 104),Z5439,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2821 63),(R Z6459 u99 99),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3828,(R Z7395 u116 116),(R u15 Z318 15)⟩,⟨Z1086,(R Z4826 u72 72),Z1086,Z1086⟩,⟨(R u108 Z2269 108),(R Z5955 u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3024 63),Z6626,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4052,(R Z7765 u98 98),(R u79 Z557 79)⟩,⟨(R u90 Z1323 90),Z4990,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2380,Z6087,Z2380,Z2380⟩,⟨(R u94 Z3218 94),(R Z6777 u68 68),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4302,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u94 Z1534 94),Z5219,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u113 Z2572 113),Z6219,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3359,Z6974,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3680,(R Z7192 u98 98),(R (R Z139 u68 68) u99 99)⟩,⟨Z974,(R Z4745 u72 72),Z974,Z974⟩,⟨Z2105,Z5505,Z2105,Z2105⟩,⟨(R Z2880 u40 40),(R (R Z6535 u98 98) u99 99),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z429,Z3873,(R Z7591 u98 98),Z429⟩,⟨(R u24 Z1130 24),(R Z4891 u72 72),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u108 Z2287 108),(R (R Z5991 u68 68) u98 98),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3071,(R Z6692 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z612 u68 68),Z4120,(R Z7816 u116 116),(R Z612 u68 68)⟩,⟨Z1356,Z5065,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6112,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4350,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5295,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,(R Z6256 u98 98),Z2665,Z2665⟩,⟨Z3458,(R Z7008 u99 99),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z7050 u116 116),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4496,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z5345,Z1886,Z1886⟩,⟨Z2750,(R Z6338 u116 116),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3735,(R Z7255 u98 98),(R u65 Z227 65)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),(R Z4777 u72 72),(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2143,Z5828,Z2143,Z2143⟩,⟨(R u113 Z2958 113),(R Z6570 u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z485 u26 26),(R Z3976 u72 72),(R Z7658 u99 99),(R Z485 u26 26)⟩,⟨(R u24 Z1192 24),Z4920,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2344,(R Z6026 u68 68),Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R Z6721 u68 68) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨Z1404,Z5100,Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6156,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z6891 u98 98),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R Z7129 u98 98),(R u65 Z31 65)⟩,⟨(R u90 Z907 90),Z4660,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u38 Z1941 38),Z5404,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2800 u102 102),Z6435,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z290,Z3773,Z7289,Z290⟩,⟨Z1065,(R Z4797 u72 72),Z1065,Z1065⟩,⟨(R u108 Z2174 108),Z5863,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3001 90),(R Z6599 u99 99),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4024 u72 72),(R (R Z7739 u98 98) u99 99),(R u15 Z518 15)⟩,⟨(R u90 Z1262 90),Z4949,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2361,(R Z6062 u98 98),Z2361,Z2361⟩,⟨(R Z3200 u30 30),(R Z6751 u68 68),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z708,Z4254,Z708,Z708⟩,⟨Z1447,Z5196,Z1447,Z1447⟩,⟨(R u113 Z2540 113),(R Z6195 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z6920,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,Z7162,(R u65 Z69 65)⟩,⟨Z952,Z4720,Z952,Z952⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5451,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2834 127),Z6472,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7431 u116 116),(R u79 Z346 79)⟩,⟨Z1095,(R Z4836 u72 72),Z1095,Z1095⟩,⟨(R u108 Z2274 108),(R Z5960 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3036 63),Z6660,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z573,Z4060,(R Z7772 u99 99),Z573⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5040,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2387,(R Z6092 u116 116),Z2387,Z2387⟩,⟨(R u94 Z3222 94),(R (R Z6808 u68 68) u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4308,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5240,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2594,(R Z6224 u116 116),Z2594,Z2594⟩,⟨Z3413,Z6980,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3686,(R Z7217 u98 98),(R Z164 u36 36)⟩,⟨Z978,(R Z4749 u72 72),Z978,Z978⟩,⟨Z2110,Z5591,Z2110,Z2110⟩,⟨Z2912,(R Z6540 u98 98),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R Z7604 u99 99),(R u65 Z441 65)⟩,⟨Z1167,(R Z4895 u72 72),Z1167,Z1167⟩,⟨Z2300,(R (R Z5996 u68 68) u99 99),Z2300,Z2300⟩,⟨(R Z3092 u44 44),Z6698,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z630 15),Z4130,Z7839,(R u15 Z630 15)⟩,⟨Z1375,Z5071,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6122,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4358,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5307,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2672 u36 36),Z6270,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3464,Z7014,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z7080,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4512,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5350,Z1911,Z1911⟩,⟨(R u38 Z2761 38),Z6346,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3742,(R Z7263 u99 99),(R u65 Z238 65)⟩,⟨Z1023,(R Z4781 u72 72),Z1023,Z1023⟩,⟨Z2153,Z5839,Z2153,Z2153⟩,⟨Z2968,(R Z6579 u99 99),Z2968,Z2968⟩⟩,⟨⟨(R u90 Z495 90),(R Z3984 u72 72),Z7665,(R u90 Z495 90)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z4925,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2349,Z6031,Z2349,Z2349⟩,⟨(R u127 Z3154 127),(R Z6729 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,Z4224,Z689,Z689⟩,⟨Z1414,Z5168,Z1414,Z1414⟩,⟨(R u113 Z2527 113),Z6162,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6897,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R Z7135 u98 98),(R u1 Z36 1)⟩,⟨Z922,Z4676,Z922,Z922⟩,⟨(R (R u38 Z1945 38) u40 40),Z5409,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2804 u102 102),Z6442,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3797,(R Z7333 u98 98),(R (R Z297 u72 72) u102 102)⟩,⟨Z1074,(R Z4805 u72 72),Z1074,Z1074⟩,⟨(R Z2187 u98 98),Z5870,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z3007 90),Z6614,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4036 u72 72),(R (R Z7745 u98 98) u116 116),(R u79 Z539 79)⟩,⟨Z1287,Z4954,Z1287,Z1287⟩,⟨(R u38 Z2365 38),(R Z6067 u99 99),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3208,(R Z6756 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u94 Z714 94),Z4268,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1478 94),Z5205,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2544 49),(R Z6200 u99 99),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z6942,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,(R Z7170 u116 116),(R u1 Z91 1)⟩,⟨Z965,(R Z4733 u72 72),Z965,Z965⟩,⟨Z2083,Z5491,Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R Z6482 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u24 Z365 24),Z3858,(R (R Z7450 u98 98) u116 116),(R u24 Z365 24)⟩,⟨(R u94 Z1111 94),(R Z4847 u72 72),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5966 u68 68),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u127 Z3050 127),Z6666,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4076,(R (R Z7794 u99 99) u116 116),(R Z587 u44 44)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z5052,(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R Z2396 u102 102),Z6098,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3233 63),(R Z6817 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4322,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5245,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6230,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R Z6995 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z194,Z3703,(R Z7224 u116 116),Z194⟩,⟨(R u24 Z982 24),(R Z4753 u72 72),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2119,Z5640,Z2119,Z2119⟩,⟨(R u49 Z2927 49),(R Z6554 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z455,Z3882,(R Z7631 u116 116),Z455⟩,⟨(R Z1176 u88 88),(R Z4900 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2315,(R Z6006 u68 68),Z2315,Z2315⟩,⟨(R Z3097 u44 44),(R Z6703 u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z634 15),Z4160,Z7851,(R u15 Z634 15)⟩,⟨Z1387,Z5076,Z1387,Z1387⟩,⟨(R Z2477 u44 44),(R Z6132 u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4366,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1783,Z5311,Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6286,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,Z7026,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3560,(R Z7109 u99 99),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),Z4632,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1922 u102 102),Z5391,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 Z2769 38),(R Z6410 u98 98),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z261,Z3760,(R Z7269 u116 116),Z261⟩,⟨Z1045,(R Z4786 u72 72),Z1045,Z1045⟩,⟨(R Z2157 u44 44),Z5846,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2986,(R Z6588 u99 99),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z499 90),(R Z3990 u72 72),Z7684,(R u90 Z499 90)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z4935,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u38 Z2353 38),Z6036,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3166 127),(R (R Z6738 u68 68) u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4232,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u90 Z1424 90),Z5183,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2531 113),Z6168,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3293 127),Z6902,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R Z7144 u99 99),(R u1 Z40 1)⟩,⟨Z938,Z4692,Z938,Z938⟩,⟨Z1990,Z5415,Z1990,Z1990⟩,⟨(R u63 Z2811 63),(R Z6454 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3813,(R Z7340 u116 116),(R u15 Z302 15)⟩,⟨(R u24 Z1079 24),(R Z4809 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2214 u44 44),Z5887,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3012,(R Z6620 u116 116),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z550 79),(R Z4045 u72 72),(R (R Z7756 u98 98) u116 116),(R u79 Z550 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4965,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2371,Z6072,Z2371,Z2371⟩,⟨(R u94 Z3213 94),(R Z6763 u68 68),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z719,Z4296,Z719,Z719⟩,⟨Z1499,Z5210,Z1499,Z1499⟩,⟨(R u49 Z2548 49),Z6210,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z6969,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R Z7178 u98 98),(R u1 Z103 1)⟩,⟨Z970,(R Z4738 u72 72),Z970,Z970⟩,⟨Z2095,Z5499,Z2095,Z2095⟩,⟨Z2859,Z6487,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z411 1),Z3863,(R Z7575 u116 116),(R u1 Z411 1)⟩,⟨Z1121,(R Z4885 u72 72),Z1121,Z1121⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z5982 u68 68),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u127 Z3061 127),Z6671,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4104,(R Z7812 u116 116),(R u108 Z601 108)⟩,⟨(R u90 Z1338 90),Z5057,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2400 u102 102),Z6103,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3238 63),(R Z6825 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4343,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5255,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6242,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3451,(R Z7000 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3710,Z7230,(R u1 Z206 1)⟩,⟨Z986,(R Z4765 u72 72),Z986,Z986⟩,⟨Z2130,Z5650,Z2130,Z2130⟩,⟨(R u113 Z2940 113),(R (R Z6559 u98 98) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z470,(R Z3894 u72 72),(R Z7646 u98 98),Z470⟩,⟨Z1181,Z4904,Z1181,Z1181⟩,⟨Z2321,(R Z6015 u68 68),Z2321,Z2321⟩,⟨(R u108 Z3113 108),(R Z6708 u116 116),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4176,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1392,Z5083,Z1392,Z1392⟩,⟨(R u108 Z2493 108),Z6138,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3260 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4452,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1788 u36 36),Z5319,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),Z6302,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R Z7034 u116 116),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,Z7045,(R u1 Z5 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4484,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u38 Z1874 38),Z5324,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2743 113),Z6320,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3722,(R Z7251 u98 98),(R u65 Z221 65)⟩,⟨Z998,(R Z4771 u72 72),Z998,Z998⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R Z6566 u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3954,(R Z7652 u99 99),(R Z482 u26 26)⟩,⟨(R u24 Z1188 24),Z4917,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2338,(R Z6022 u68 68),Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R Z6714 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4192,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1401 32),Z5095,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2510 49),Z6148,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z6883 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,Z7116,(R u65 Z28 65)⟩,⟨(R u90 Z901 90),Z4653,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u38 Z1932 38),Z5399,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2790,Z6418,Z2790,Z2790⟩⟩,⟨⟨(R u38 Z267 38),Z3765,Z7282,(R u38 Z267 38)⟩,⟨Z1053,(R Z4794 u72 72),Z1053,Z1053⟩,⟨Z2168,Z5857,Z2168,Z2168⟩,⟨Z2992,(R Z6595 u99 99),Z2992,Z2992⟩⟩,⟨⟨Z507,(R Z4004 u72 72),(R (R Z7735 u98 98) u99 99),Z507⟩,⟨Z1254,Z4944,Z1254,Z1254⟩,⟨Z2358,Z6054,Z2358,Z2358⟩,⟨Z3194,(R Z6747 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u94 Z705 94),Z4244,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u90 Z1436 90),Z5192,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2536 113),Z6186,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z6914 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,Z7151,(R u1 Z45 1)⟩,⟨Z949,Z4710,Z949,Z949⟩,⟨(R u104 Z2007 104),Z5440,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2823 63),(R Z6460 u99 99),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3830,(R Z7424 u98 98),(R u15 Z320 15)⟩,⟨(R u24 Z1088 24),(R Z4831 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5956 u68 68),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3025 63),Z6627,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z562,Z4054,(R (R Z7766 u98 98) u116 116),Z562⟩,⟨(R u90 Z1324 90),Z5032,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2381,Z6088,Z2381,Z2381⟩,⟨(R u94 Z3219 94),(R Z6781 u68 68),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4303,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u94 Z1535 94),Z5220,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2574 113),Z6220,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z152,Z3682,Z7198,Z152⟩,⟨(R u24 Z975 24),(R Z4746 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2107,Z5506,Z2107,Z2107⟩,⟨(R u104 Z2888 104),(R (R Z6536 u98 98) u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R (R Z7594 u98 98) u116 116),(R u65 Z434 65)⟩,⟨(R u24 Z1132 24),(R Z4892 u72 72),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z5992 u68 68) u98 98),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3073,Z6694,Z3073,Z3073⟩⟩,⟨⟨Z618,Z4122,Z7817,Z618⟩,⟨(R Z1364 u31 31),Z5066,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6118,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6840 u68 68) u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4352,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5296,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,(R Z6258 u99 99),Z2669,Z2669⟩,⟨Z3460,Z7010,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,Z7051,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4500,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1887,Z5346,Z1887,Z1887⟩,⟨Z2753,(R Z6340 u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3737,(R Z7256 u98 98),(R u65 Z232 65)⟩,⟨(R (R Z1020 u68 68) u116 116),(R Z4778 u72 72),(R (R Z1020 u68 68) u116 116),(R (R Z1020 u68 68) u116 116)⟩,⟨Z2144,Z5833,Z2144,Z2144⟩,⟨Z2961,(R Z6571 u99 99),Z2961,Z2961⟩⟩,⟨⟨Z486,(R Z3978 u72 72),(R Z7659 u99 99),Z486⟩,⟨(R u32 (R u24 Z1193 24) 32),Z4921,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2345,(R Z6027 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3151 127),(R Z6723 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z678,Z4206,Z678,Z678⟩,⟨(R u32 Z1411 32),Z5101,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2524 49),(R Z6158 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R Z6892 u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7131 u98 98),(R u65 Z32 65)⟩,⟨(R u90 Z908 90),Z4664,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u38 Z1942 38),Z5405,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2801,Z6436,Z2801,Z2801⟩⟩,⟨⟨(R Z294 u72 72),Z3774,(R Z7290 u116 116),(R Z294 u72 72)⟩,⟨Z1070,(R Z4798 u72 72),Z1070,Z1070⟩,⟨(R u108 Z2175 108),Z5864,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3002,(R Z6600 u99 99),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R Z4028 u72 72),(R (R Z7740 u98 98) u99 99),(R u15 Z519 15)⟩,⟨(R u90 Z1264 90),Z4950,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u38 Z2362 38),(R Z6063 u98 98),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R Z3201 u30 30),(R Z6752 u68 68),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z711 94),Z4255,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1464,Z5201,Z1464,Z1464⟩,⟨Z2541,(R Z6196 u98 98),Z2541,Z2541⟩,⟨Z3321,Z6928,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3642,(R Z7167 u116 116),(R (R Z87 u68 68) u98 98)⟩,⟨Z960,Z4724,Z960,Z960⟩,⟨(R u104 Z2064 104),Z5452,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2837 127),Z6478,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z349 u72 72),Z3848,Z7432,(R Z349 u72 72)⟩,⟨(R u94 Z1107 94),(R Z4837 u72 72),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u108 Z2275 108),(R Z5962 u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3037 63),(R Z6662 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,Z4062,(R Z7783 u99 99),Z576⟩,⟨(R u90 Z1328 90),Z5047,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2390,Z6094,Z2390,Z2390⟩,⟨(R u94 Z3223 94),(R Z6812 u68 68),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4312,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5241,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u49 Z2595 49),Z6226,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,Z6981,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3688,(R Z7218 u99 99),(R Z165 u36 36)⟩,⟨Z979,(R Z4750 u72 72),Z979,Z979⟩,⟨Z2112,Z5628,Z2112,Z2112⟩,⟨(R u49 Z2920 49),(R Z6546 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,Z7611,(R u65 Z447 65)⟩,⟨Z1168,(R Z4897 u72 72),Z1168,Z1168⟩,⟨Z2312,(R Z5998 u68 68),Z2312,Z2312⟩,⟨(R Z3094 u44 44),Z6699,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z631 15),Z4132,(R Z7841 u116 116),(R u15 Z631 15)⟩,⟨Z1376,Z5072,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6124,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6846 u68 68) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4360,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1729 38),Z5308,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2673 u36 36),Z6278,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3465,Z7015,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z7081,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4621,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),Z5357,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2765 38),Z6347,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R Z7264 u99 99),(R u65 Z239 65)⟩,⟨Z1025,(R Z4782 u72 72),Z1025,Z1025⟩,⟨Z2154,Z5842,Z2154,Z2154⟩,⟨Z2976,(R Z6580 u99 99),Z2976,Z2976⟩⟩,⟨⟨Z496,(R Z3985 u72 72),Z7677,Z496⟩,⟨(R u24 Z1198 24),Z4930,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u38 Z2350 38),Z6032,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3162 127),(R Z6730 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4226,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1418 u26 26),Z5173,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2528 113),Z6163,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6898 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7136 u98 98),(R u1 Z37 1)⟩,⟨Z925,Z4680,Z925,Z925⟩,⟨(R (R u38 Z1946 38) u40 40),Z5412,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R Z2805 u102 102),Z6444,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z298 u102 102),Z3799,(R Z7334 u99 99),(R Z298 u102 102)⟩,⟨Z1075,(R Z4806 u72 72),Z1075,Z1075⟩,⟨Z2189,Z5871,Z2189,Z2189⟩,⟨(R u90 Z3009 90),Z6615,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4038 u72 72),(R Z7746 u98 98),(R u79 Z543 79)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4959,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u38 Z2366 38),(R Z6068 u99 99),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3209,(R Z6760 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z715,Z4286,Z715,Z715⟩,⟨(R u94 Z1481 94),Z5206,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2545 49),Z6202,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,(R Z6943 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R Z7171 u116 116),(R u1 Z92 1)⟩,⟨Z966,(R Z4734 u72 72),Z966,Z966⟩,⟨Z2084,Z5492,Z2084,Z2084⟩,⟨(R u127 Z2847 127),(R Z6483 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u24 Z370 24),Z3859,(R Z7451 u98 98),(R u24 Z370 24)⟩,⟨Z1112,(R Z4879 u72 72),Z1112,Z1112⟩,⟨(R u108 Z2280 108),(R Z5970 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3051 127),Z6667,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4092,Z7804,(R Z588 u44 44)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z5053,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2397,Z6099,Z2397,Z2397⟩,⟨(R u63 Z3234 63),(R (R Z6819 u68 68) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4324,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5246,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6231,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R Z6997 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3704,Z7225,(R u1 Z199 1)⟩,⟨(R u24 Z983 24),(R Z4755 u72 72),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2121,Z5643,Z2121,Z2121⟩,⟨(R u49 Z2929 49),(R Z6555 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z459,Z3883,Z7632,Z459⟩,⟨(R Z1177 u88 88),(R Z4901 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2316,(R Z6007 u68 68),Z2316,Z2316⟩,⟨(R u108 Z3100 108),(R Z6704 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z643,Z4164,(R Z7852 u116 116),Z643⟩,⟨Z1388,Z5080,Z1388,Z1388⟩,⟨(R Z2478 u40 40),(R Z6134 u99 99),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3257 127),(R Z6861 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4368,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1785,Z5312,Z1785,Z1785⟩,⟨(R u49 Z2707 49),Z6290,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z7031 u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3561,Z7110,(R u65 Z23 65)⟩,⟨(R Z886 u26 26),Z4636,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1923,Z5392,Z1923,Z1923⟩,⟨(R u38 Z2773 38),(R Z6411 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3761,Z7270,(R u38 Z262 38)⟩,⟨Z1046,(R Z4787 u72 72),Z1046,Z1046⟩,⟨(R Z2159 u44 44),Z5847,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2987 u26 26),(R (R Z6590 u99 99) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),(R Z3992 u72 72),(R Z7685 u116 116),(R u90 Z501 90)⟩,⟨(R u24 Z1205 24),Z4936,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2354,Z6038,Z2354,Z2354⟩,⟨Z3175,(R Z6742 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R Z696 u30 30),Z4234,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1428,Z5186,Z1428,Z1428⟩,⟨(R u113 Z2532 113),Z6170,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),Z6905,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7146,(R u1 Z41 1)⟩,⟨Z939,Z4696,Z939,Z939⟩,⟨(R Z1998 u40 40),Z5416,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2814 63),(R Z6455 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3820,Z7341,(R u15 Z308 15)⟩,⟨(R u24 Z1080 24),(R Z4810 u72 72),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u108 Z2218 108),(R Z5915 u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3018,Z6622,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),(R Z4046 u72 72),(R Z7758 u98 98),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4984,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2375,Z6078,Z2375,Z2375⟩,⟨Z3214,(R Z6767 u68 68),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),Z4298,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5214,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u49 Z2549 49),Z6211,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z6970,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3670,(R Z7185 u116 116),(R u1 Z104 1)⟩,⟨(R u24 Z971 24),(R Z4739 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2096,Z5502,Z2096,Z2096⟩,⟨Z2860,Z6490,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z3864,Z7577,(R u1 Z414 1)⟩,⟨(R u94 Z1122 94),(R Z4886 u72 72),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2284 108),(R Z5983 u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3062 127),Z6672,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4108,Z7813,(R u108 Z604 108)⟩,⟨Z1341,Z5058,Z1341,Z1341⟩,⟨Z2401,Z6104,Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R (R Z6826 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4344,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),Z5256,(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨Z2652,Z6246,Z2652,Z2652⟩,⟨Z3452,(R Z7001 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3716,(R Z7235 u116 116),(R u1 Z207 1)⟩,⟨(R u24 Z987 24),(R Z4766 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2131,Z5651,Z2131,Z2131⟩,⟨(R u113 Z2943 113),(R (R Z6560 u98 98) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,Z3902,(R Z7648 u98 98),Z472⟩,⟨(R u24 Z1183 24),Z4905,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2326,(R Z6016 u68 68),Z2326,Z2326⟩,⟨(R u108 Z3116 108),Z6710,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4180,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1393,Z5084,Z1393,Z1393⟩,⟨(R u104 Z2494 104),Z6139,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3261 127),(R Z6879 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4456,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1789 u36 36),Z5320,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6310 u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7035 u116 116),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7047,(R u1 Z6 1)⟩,⟨Z811,Z4488,Z811,Z811⟩,⟨(R u38 Z1875 38),Z5325,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2744 113),Z6334,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3724,(R Z7253 u98 98),(R u65 Z225 65)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4772 u72 72),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2141,Z5819,Z2141,Z2141⟩,⟨(R u113 Z2955 113),(R Z6567 u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3958,(R Z7656 u99 99),(R Z483 u26 26)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z4918,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2342,(R Z6023 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z6715 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4194,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1402,Z5098,Z1402,Z1402⟩,⟨(R u49 Z2511 49),Z6154,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z6884,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,Z7117,(R u65 Z29 65)⟩,⟨(R u90 Z904 90),Z4656,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u38 Z1933 38),Z5400,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2792,Z6426,Z2792,Z2792⟩⟩,⟨⟨Z268,Z3767,(R Z7287 u116 116),Z268⟩,⟨Z1063,(R Z4795 u72 72),Z1063,Z1063⟩,⟨Z2169,Z5859,Z2169,Z2169⟩,⟨(R u90 Z2995 90),(R Z6596 u99 99),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z512,(R Z4018 u72 72),(R (R Z7737 u98 98) u99 99),Z512⟩,⟨(R Z1259 u26 26),Z4945,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u38 Z2359 38),Z6055,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3198,(R Z6748 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z706,Z4246,Z706,Z706⟩,⟨Z1440,Z5193,Z1440,Z1440⟩,⟨(R u113 Z2537 113),Z6188,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z6915,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,Z7159,(R u65 Z66 65)⟩,⟨Z950,Z4712,Z950,Z950⟩,⟨(R Z2029 u99 99),Z5447,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z2826 63),Z6462,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,Z7426,(R u79 Z340 79)⟩,⟨(R u24 Z1089 24),(R Z4834 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u108 Z2272 108),(R Z5958 u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3030 63),Z6628,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z565,Z4056,(R (R Z7767 u98 98) u116 116),Z565⟩,⟨(R u94 (R u90 Z1325 90) 94),Z5035,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨Z2384,(R Z6090 u116 116),Z2384,Z2384⟩,⟨Z3220,(R Z6789 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z735 15),Z4304,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u94 Z1536 94),Z5221,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2576 113),(R Z6222 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3405,Z6978,Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z158,Z3683,Z7200,Z158⟩,⟨(R u24 Z976 24),(R Z4747 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2108,Z5507,Z2108,Z2108⟩,⟨(R u104 Z2899 104),(R Z6538 u98 98),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R Z7595 u98 98),(R u65 Z437 65)⟩,⟨Z1148,(R Z4893 u72 72),Z1148,Z1148⟩,⟨(R u108 Z2291 108),(R (R Z5994 u68 68) u99 99),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3082,Z6695,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z621 15),Z4124,(R Z7837 u116 116),(R u15 Z621 15)⟩,⟨(R Z1366 u31 31),Z5069,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6119,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z6842 u68 68) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4354,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5297,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6260 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3462,Z7012,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3536,Z7052,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4504,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1891,Z5348,Z1891,Z1891⟩,⟨(R u38 Z2756 38),Z6342,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R Z7259 u99 99),(R u65 Z233 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4779 u72 72),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2145,Z5834,Z2145,Z2145⟩,⟨Z2965,(R Z6572 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u90 Z488 90),(R Z3980 u72 72),Z7663,(R u90 Z488 90)⟩,⟨(R u24 Z1194 24),Z4922,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2347,(R Z6028 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3152 127),(R Z6727 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z682,Z4208,Z682,Z682⟩,⟨(R u32 Z1412 32),Z5124,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2525 113),(R Z6159 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6893,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,(R Z7133 u98 98),(R u65 Z34 65)⟩,⟨Z913,Z4668,Z913,Z913⟩,⟨(R u38 Z1943 38),Z5407,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2802 u102 102),(R Z6438 u116 116),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3793,(R Z7291 u116 116),(R (R Z295 u72 72) u102 102)⟩,⟨Z1071,(R Z4800 u72 72),Z1071,Z1071⟩,⟨(R u108 Z2178 108),Z5865,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u90 Z3004 90),Z6607,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4032 u72 72),(R Z7742 u98 98),(R u15 Z525 15)⟩,⟨(R u90 Z1265 90),Z4951,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u38 Z2363 38),(R Z6064 u98 98),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R Z3202 u30 30),(R (R Z6754 u68 68) u98 98),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z712,Z4256,Z712,Z712⟩,⟨(R (R Z1470 u30 30) u31 31),Z5202,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u49 Z2542 49),(R Z6198 u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6929 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7168,Z88⟩,⟨Z961,Z4728,Z961,Z961⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5484,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2840 127),Z6479,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z356 24),Z3849,Z7433,(R u24 Z356 24)⟩,⟨Z1109,(R Z4845 u72 72),Z1109,Z1109⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5963 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3045 127),(R Z6663 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,Z4064,(R Z7786 u99 99),Z579⟩,⟨(R u90 Z1329 90),Z5050,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2393,Z6095,Z2393,Z2393⟩,⟨Z3224,(R Z6814 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z744 79),Z4318,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u94 Z1546 94),Z5243,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2596 49),Z6227,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,(R (R Z6992 u98 98) u99 99),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3697,Z7219,(R Z166 u36 36)⟩,⟨Z980,(R Z4751 u72 72),Z980,Z980⟩,⟨Z2115,Z5635,Z2115,Z2115⟩,⟨(R u49 Z2921 49),(R Z6547 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,Z7629,(R u65 Z450 65)⟩,⟨Z1171,(R Z4898 u72 72),Z1171,Z1171⟩,⟨Z2313,(R Z5999 u68 68),Z2313,Z2313⟩,⟨(R Z3095 u44 44),Z6700,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4140,(R Z7849 u116 116),(R u15 Z632 15)⟩,⟨Z1381,Z5073,Z1381,Z1381⟩,⟨Z2454,(R Z6130 u98 98),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R (R Z6847 u68 68) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4362,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1736 u36 36),Z5309,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,Z6280,Z2700,Z2700⟩,⟨Z3467,Z7023,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z7106,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4624,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z5359,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2767 38),Z6348,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z244,Z3758,Z7266,Z244⟩,⟨Z1031,(R Z4783 u72 72),Z1031,Z1031⟩,⟨Z2155,Z5843,Z2155,Z2155⟩,⟨Z2977,(R Z6586 u99 99),Z2977,Z2977⟩⟩,⟨⟨(R u90 Z497 90),(R Z3986 u72 72),(R Z7682 u116 116),(R u90 Z497 90)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z4933,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2351,Z6034,Z2351,Z2351⟩,⟨(R u127 Z3163 127),(R Z6731 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,Z4228,Z693,Z693⟩,⟨(R u90 Z1422 90),Z5174,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2529 113),Z6164,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),Z6899,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3615,(R Z7139 u99 99),(R u1 Z38 1)⟩,⟨Z926,Z4684,Z926,Z926⟩,⟨(R (R u38 Z1948 38) u40 40),Z5413,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2806,Z6446,Z2806,Z2806⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3800,Z7335,(R (R Z299 u72 72) u102 102)⟩,⟨Z1076,(R Z4807 u72 72),Z1076,Z1076⟩,⟨Z2203,Z5872,Z2203,Z2203⟩,⟨(R u90 Z3010 90),Z6616,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4040 u72 72),(R Z7747 u98 98),(R u79 Z544 79)⟩,⟨(R u90 Z1316 90),Z4962,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2367,Z6070,Z2367,Z2367⟩,⟨Z3211,(R (R Z6761 u68 68) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z716 94),Z4288,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1482 94),Z5207,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2546 49),Z6203,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z6944,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z7172,(R u1 Z100 1)⟩,⟨Z967,(R Z4735 u72 72),Z967,Z967⟩,⟨Z2086,Z5493,Z2086,Z2086⟩,⟨(R u127 Z2850 127),(R Z6484 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3860,(R Z7486 u116 116),Z406⟩,⟨(R u94 Z1119 94),(R Z4881 u72 72),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 Z2281 108),(R Z5978 u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u127 Z3056 127),Z6668,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4098,Z7806,(R Z590 u44 44)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z5054,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2398 u102 102),Z6100,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),(R (R Z6820 u68 68) u99 99),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4340,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5251,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),Z6232,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R (R Z6998 u98 98) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3706,Z7226,(R u1 Z200 1)⟩,⟨Z984,(R Z4761 u72 72),Z984,Z984⟩,⟨Z2122,Z5647,Z2122,Z2122⟩,⟨(R u49 Z2930 49),(R Z6556 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z460,Z3885,(R (R Z7643 u98 98) u99 99),Z460⟩,⟨(R Z1179 u88 88),(R Z4902 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,(R Z6008 u68 68),Z2318,Z2318⟩,⟨(R u108 Z3107 108),(R Z6706 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4168,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1389,Z5081,Z1389,Z1389⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6135 u99 99),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),(R Z6870 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4440,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),Z5314,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),Z6292,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z7032,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,Z7112,(R u65 Z24 65)⟩,⟨Z887,Z4640,Z887,Z887⟩,⟨(R u38 Z1929 38),Z5393,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2775,(R Z6412 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R u38 Z263 38),Z3762,Z7271,(R u38 Z263 38)⟩,⟨Z1048,(R Z4791 u72 72),Z1048,Z1048⟩,⟨(R u108 Z2163 108),Z5849,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2989 u26 26),(R (R Z6591 u99 99) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3998 u72 72),(R Z7686 u116 116),(R u90 Z502 90)⟩,⟨Z1235,Z4937,Z1235,Z1235⟩,⟨Z2355,Z6042,Z2355,Z2355⟩,⟨Z3177,(R Z6744 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R Z697 u30 30),Z4236,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1429,Z5188,Z1429,Z1429⟩,⟨(R u113 Z2533 113),Z6174,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3296 127),(R Z6907 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7148,(R u1 Z42 1)⟩,⟨Z940,Z4700,Z940,Z940⟩,⟨(R Z2001 u40 40),Z5417,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6456 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3823,(R Z7354 u98 98),(R u15 Z309 15)⟩,⟨Z1082,(R Z4811 u72 72),Z1082,Z1082⟩,⟨(R u108 Z2219 108),Z5951,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3019 63),Z6623,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4047 u72 72),(R (R Z7763 u98 98) u116 116),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4988,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2377,Z6079,Z2377,Z2377⟩,⟨Z3215,(R (R Z6769 u68 68) u98 98),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),Z4300,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5215,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u49 Z2550 49),Z6212,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3355,(R Z6972 u98 98),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,Z7189,(R u65 Z126 65)⟩,⟨Z972,(R Z4743 u72 72),Z972,Z972⟩,⟨Z2099,Z5503,Z2099,Z2099⟩,⟨(R u24 Z2866 24),Z6492,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R (R Z7588 u98 98) u99 99),(R u1 Z415 1)⟩,⟨(R Z1125 u88 88),(R Z4887 u72 72),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5984 u68 68),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3063 127),(R Z6690 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4112,Z7814,(R u108 Z607 108)⟩,⟨Z1343,Z5060,Z1343,Z1343⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6106,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3241 63),(R Z6827 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4346,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1659,Z5289,Z1659,Z1659⟩,⟨Z2656,(R Z6254 u98 98),Z2656,Z2656⟩,⟨Z3454,(R Z7005 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3718,Z7236,(R u1 Z211 1)⟩,⟨(R u24 Z988 24),(R Z4767 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2133,Z5683,Z2133,Z2133⟩,⟨(R u113 Z2946 113),(R Z6562 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z474,Z3915,(R (R Z7649 u98 98) u116 116),Z474⟩,⟨(R u32 (R u24 Z1184 24) 32),Z4906,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2327,(R (R Z6018 u68 68) u116 116),Z2327,Z2327⟩,⟨(R Z3119 u116 116),Z6711,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z656 79),Z4184,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1394,Z5085,Z1394,Z1394⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6140,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u127 Z3263 127),(R Z6880 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z785 79),Z4460,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1791,Z5321,Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z6311 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,Z7036,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,Z7049,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4492,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1879 38),Z5326,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2745 113),Z6336,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3733,(R (R Z7254 u98 98) u116 116),(R u65 Z226 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4776 u72 72),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2142,Z5824,Z2142,Z2142⟩,⟨(R u113 Z2956 113),(R Z6568 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3970,(R (R Z7657 u99 99) u116 116),(R Z484 u26 26)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z4919,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2343,(R Z6024 u68 68),Z2343,Z2343⟩,⟨(R u63 Z3139 63),(R Z6719 u68 68),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z669,Z4196,Z669,Z669⟩,⟨Z1403,Z5099,Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z6155,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6889,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R (R Z7128 u98 98) u99 99),(R u65 Z30 65)⟩,⟨(R u90 Z905 90),Z4657,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u38 Z1934 38),Z5401,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2794,Z6434,Z2794,Z2794⟩⟩,⟨⟨Z281,Z3771,Z7288,Z281⟩,⟨Z1064,(R Z4796 u72 72),Z1064,Z1064⟩,⟨Z2172,Z5860,Z2172,Z2172⟩,⟨(R u90 Z2998 90),(R Z6598 u99 99),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4020 u72 72),(R (R (R Z7738 u98 98) u99 99) u116 116),(R u15 Z513 15)⟩,⟨(R Z1260 u26 26),Z4948,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2360,Z6056,Z2360,Z2360⟩,⟨(R Z3199 u30 30),(R Z6749 u68 68),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),Z4252,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1445 u96 96),Z5195,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2538 113),(R Z6194 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,Z6916,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,Z7161,(R u65 Z67 65)⟩,⟨Z951,Z4716,Z951,Z951⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5450,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2829,Z6470,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z343 79),Z3843,Z7430,(R u79 Z343 79)⟩,⟨(R u24 Z1092 24),(R Z4835 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5959 u68 68),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3035 63),Z6659,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z567,Z4058,(R Z7768 u98 98),Z567⟩,⟨(R u94 (R u90 Z1326 90) 94),Z5039,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2386,(R Z6091 u116 116),Z2386,Z2386⟩,⟨(R u94 Z3221 94),(R Z6791 u68 68),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4306,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5235,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6223 u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3412,(R Z6979 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z162,Z3684,Z7201,Z162⟩,⟨(R u24 Z977 24),(R Z4748 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2109,Z5508,Z2109,Z2109⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6539 u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R Z7596 u98 98),(R u65 Z440 65)⟩,⟨(R Z1155 u31 31),(R Z4894 u72 72),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2295,(R (R Z5995 u68 68) u99 99),Z2295,Z2295⟩,⟨Z3086,Z6696,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z622 15),Z4128,Z7838,(R u15 Z622 15)⟩,⟨Z1369,Z5070,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6120,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z6844 u68 68) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z758,Z4356,Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5300,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2671 u36 36),Z6262,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3463,(R Z7013 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,Z7070,(R u1 Z15 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4508,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1897,Z5349,Z1897,Z1897⟩,⟨Z2757,Z6344,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R Z7261 u99 99),(R u65 Z237 65)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R Z4780 u72 72),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2146,Z5838,Z2146,Z2146⟩,⟨Z2966,(R Z6578 u99 99),Z2966,Z2966⟩⟩,⟨⟨(R u90 Z491 90),(R Z3982 u72 72),(R Z7664 u116 116),(R u90 Z491 90)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z4924,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2348,Z6030,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R (R Z6728 u68 68) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z684,Z4222,Z684,Z684⟩,⟨(R u32 Z1413 32),Z5125,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2526 113),(R Z6160 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3272 63),Z6895,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z35,Z3596,(R (R Z7134 u98 98) u116 116),Z35⟩,⟨Z917,Z4672,Z917,Z917⟩,⟨(R u38 Z1944 38),Z5408,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2803 u102 102),(R Z6440 u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3794,Z7292,(R (R Z296 u72 72) u102 102)⟩,⟨Z1072,(R Z4801 u72 72),Z1072,Z1072⟩,⟨Z2181,Z5869,Z2181,Z2181⟩,⟨(R u90 Z3006 90),Z6608,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4034 u72 72),(R Z7744 u98 98),(R u15 Z531 15)⟩,⟨Z1277,Z4953,Z1277,Z1277⟩,⟨Z2364,(R Z6066 u99 99),Z2364,Z2364⟩,⟨(R Z3203 u30 30),(R (R Z6755 u68 68) u99 99),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z713 94),Z4264,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5204,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u49 Z2543 49),(R Z6199 u99 99),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z6934,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,Z7169,(R u1 Z89 1)⟩,⟨Z964,Z4732,Z964,Z964⟩,⟨(R u104 (R (R Z2080 u72 72) u102 102) 104),Z5490,(R u104 (R (R Z2080 u72 72) u102 102) 104),(R u104 (R (R Z2080 u72 72) u102 102) 104)⟩,⟨(R u127 Z2841 127),Z6480,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u24 Z359 24),Z3854,(R Z7445 u98 98),(R u24 Z359 24)⟩,⟨(R u94 Z1110 94),(R Z4846 u72 72),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5964 u68 68),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3049 127),(R Z6664 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,Z4072,(R Z7793 u99 99),Z586⟩,⟨(R u90 Z1330 90),Z5051,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2395 u102 102),Z6096,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3232 63),(R Z6816 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4320,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u94 Z1550 94) u96 96),Z5244,(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨(R u49 Z2597 49),Z6228,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R Z6993 u98 98),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3699,Z7223,(R Z167 u36 36)⟩,⟨(R u24 Z981 24),(R Z4752 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2116,Z5636,Z2116,Z2116⟩,⟨(R u49 Z2926 49),(R Z6548 u98 98),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3881,(R Z7630 u116 116),(R u65 Z452 65)⟩,⟨Z1174,(R Z4899 u72 72),Z1174,Z1174⟩,⟨Z2314,(R Z6000 u68 68),Z2314,Z2314⟩,⟨(R Z3096 u44 44),(R Z6702 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4144,(R Z7850 u116 116),(R u15 Z633 15)⟩,⟨Z1382,Z5075,Z1382,Z1382⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6131 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z6859 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4364,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1782,Z5310,Z1782,Z1782⟩,⟨(R u49 Z2701 49),(R Z6282 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3488,(R Z7024 u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R Z7108 u98 98),(R u65 Z21 65)⟩,⟨Z864,Z4628,Z864,Z864⟩,⟨(R Z1920 u102 102),Z5360,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2768,Z6402,Z2768,Z2768⟩⟩,⟨⟨Z247,Z3759,Z7268,Z247⟩,⟨Z1032,(R Z4784 u72 72),Z1032,Z1032⟩,⟨Z2156,Z5844,Z2156,Z2156⟩,⟨Z2979,(R Z6587 u99 99),Z2979,Z2979⟩⟩,⟨⟨Z498,(R Z3988 u72 72),Z7683,Z498⟩,⟨(R u32 (R u24 Z1200 24) 32),Z4934,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2352,Z6035,Z2352,Z2352⟩,⟨(R u127 Z3164 127),(R Z6736 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4230,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u90 Z1423 90),Z5177,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2530 113),Z6166,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),Z6900,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R Z7141 u99 99),(R u1 Z39 1)⟩,⟨Z937,Z4688,Z937,Z937⟩,⟨Z1977,Z5414,Z1977,Z1977⟩,⟨(R u63 Z2808 63),Z6448,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z300,Z3810,Z7339,Z300⟩,⟨(R u24 Z1077 24),(R Z4808 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2212 u44 44),Z5879,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u90 Z3011 90),(R Z6618 u116 116),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4044 u72 72),(R Z7755 u98 98),(R u79 Z545 79)⟩,⟨(R u90 Z1318 90),Z4963,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2368 38),Z6071,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u94 Z3212 94),(R Z6762 u68 68),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z717 94),Z4292,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1483 94),Z5209,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2547 49),Z6204,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z6961 u98 98),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,Z7176,(R u1 Z101 1)⟩,⟨Z969,(R Z4736 u72 72),Z969,Z969⟩,⟨Z2087,Z5496,Z2087,Z2087⟩,⟨(R u127 Z2852 127),Z6486,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3861,Z7488,(R u1 Z408 1)⟩,⟨(R u94 Z1120 94),(R Z4884 u72 72),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5980 u68 68),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u127 Z3057 127),Z6670,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4100,Z7807,(R u108 Z595 108)⟩,⟨(R u90 Z1334 90),Z5055,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2399 u102 102),Z6102,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3237 63),(R Z6821 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4342,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z5254,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2635 113),Z6234,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,(R Z6999 u98 98),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3707,(R Z7228 u98 98),(R u1 Z201 1)⟩,⟨Z985,(R Z4764 u72 72),Z985,Z985⟩,⟨Z2125,Z5649,Z2125,Z2125⟩,⟨(R u49 Z2932 49),(R (R Z6558 u98 98) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z463,Z3886,(R Z7644 u98 98),Z463⟩,⟨(R Z1180 u88 88),(R Z4903 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,(R Z6014 u68 68),Z2319,Z2319⟩,⟨(R u108 Z3109 108),(R Z6707 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4172,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1390,Z5082,Z1390,Z1390⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6136 u99 99),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3259 127),(R Z6873 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4448,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1787 u36 36),Z5315,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z6298,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z7033,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7114,(R u65 Z25 65)⟩,⟨(R Z888 u26 26),Z4644,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u38 Z1930 38),Z5394,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2781,(R Z6414 u99 99),Z2781,Z2781⟩⟩,⟨⟨(R u38 Z265 38),Z3763,Z7279,(R u38 Z265 38)⟩,⟨Z1051,(R Z4792 u72 72),Z1051,Z1051⟩,⟨(R u108 Z2165 108),Z5850,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z2990 u26 26),(R (R Z6592 u99 99) u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4000 u72 72),Z7687,(R u90 Z504 90)⟩,⟨Z1247,Z4939,Z1247,Z1247⟩,⟨(R u38 Z2356 38),Z6044,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3182,(R (R Z6745 u68 68) u116 116),Z3182,Z3182⟩⟩,⟨⟨Z702,Z4240,Z702,Z702⟩,⟨(R u90 Z1434 90),Z5189,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2534 113),Z6182,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3298 127),Z6909,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R Z7149 u116 116),(R u1 Z43 1)⟩,⟨Z941,Z4704,Z941,Z941⟩,⟨(R Z2002 u40 40),Z5436,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2820 63),(R Z6458 u99 99),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3827,(R (R Z7359 u98 98) u116 116),(R u15 Z315 15)⟩,⟨Z1083,(R Z4812 u72 72),Z1083,Z1083⟩,⟨(R Z2241 u99 99),(R Z5954 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3023 63),Z6624,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4048 u72 72),(R Z7764 u98 98),(R u79 Z556 79)⟩,⟨(R u90 Z1322 90),Z4989,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2378,Z6080,Z2378,Z2378⟩,⟨Z3217,(R (R Z6776 u68 68) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z730 15),Z4301,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5218,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u49 Z2551 49),Z6218,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3357,(R Z6973 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3679,Z7190,(R u65 Z128 65)⟩,⟨Z973,(R Z4744 u72 72),Z973,Z973⟩,⟨Z2104,Z5504,Z2104,Z2104⟩,⟨(R u24 Z2872 24),(R (R Z6534 u98 98) u99 99),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R Z7589 u98 98),(R u1 Z426 1)⟩,⟨Z1129,(R Z4888 u72 72),Z1129,Z1129⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z5990 u68 68) u98 98),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3068,(R Z6691 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u108 Z610 108),Z4116,(R Z7815 u116 116),(R u108 Z610 108)⟩,⟨Z1344,Z5061,Z1344,Z1344⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6110,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3244 63),(R Z6828 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4348,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5294,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2658,(R Z6255 u98 98),Z2658,Z2658⟩,⟨Z3456,(R Z7007 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3719,(R (R Z7248 u98 98) u99 99),(R u1 Z212 1)⟩,⟨(R u24 Z989 24),(R Z4768 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2134,Z5699,Z2134,Z2134⟩,⟨(R u113 Z2947 113),(R Z6563 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3922,(R Z7650 u98 98),(R Z480 u26 26)⟩,⟨(R u24 Z1185 24),Z4908,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2329,(R (R Z6019 u68 68) u116 116),Z2329,Z2329⟩,⟨Z3124,Z6712,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1399 32),Z5086,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6146,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3264,(R (R Z6881 u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z788 79),Z4464,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5322,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6312 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3501,Z7038,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33470 ok33470)
