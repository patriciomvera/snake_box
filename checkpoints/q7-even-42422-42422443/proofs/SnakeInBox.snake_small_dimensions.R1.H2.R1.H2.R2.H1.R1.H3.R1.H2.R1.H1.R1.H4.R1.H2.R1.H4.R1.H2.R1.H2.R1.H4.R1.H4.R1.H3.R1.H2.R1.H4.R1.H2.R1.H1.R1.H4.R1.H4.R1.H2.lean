import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s15923 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962874132201524) (lf 57349) (lf 57349)) (node (lf 11745452175) (lf 8707908128071660404772) (lf 11745452175) (lf 11745452175)) (lf 942181) (lf 3522845)) (node (node (lf 1400971) (lf 747678908379611156) (lf 1400971) (lf 1400971)) (node (lf 35737953542185) (lf 9003056051943247773766) (lf 35737953542185) (lf 35737953542185)) (lf 16040943819) (lf 3490145)) (node (node (lf 18143619751945) (lf 8707529810309797806088) (lf 18143619751945) (lf 18143619751945)) (lf 1728707) (lf 136905641205941) (lf 1116991671687872528)) (node (node (lf 4362346525) (lf 7231952420594004721684) (lf 4362346525) (lf 4362346525)) (lf 65426781003847) (lf 9445872513900345131228) (lf 837768490630152232))) (node (node (node (lf 1089541) (lf 864791188845625398) (lf 1089541) (lf 1089541)) (node (lf 8929061900174174208146) (lf 8560118005998136262698) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7047258149) (lf 3424567)) (node (node (lf 3154255887) (lf 1062939679261188132) (lf 3154255887) (lf 3154255887)) (lf 864792845495992472) (lf 7584211023) (lf 3539313)) (node (node (lf 12416393365) (lf 8707610875103090622472) (lf 12416393365) (lf 12416393365)) (lf 40136939708425) (lf 2039929) (lf 864774695634141208)) (node (node (lf 319523) (lf 8707854076080038838292) (lf 319523) (lf 319523)) (lf 136354475983000) (lf 2023663) (lf 864793387331960872))) (node (node (node (lf 1006706695) (lf 1135012667535720512) (lf 1006706695) (lf 1006706695)) (node (lf 16443154611) (lf 8707809056576439468082) (lf 16443154611) (lf 16443154611)) (lf 15369543845) (lf 3162439)) (node (node (lf 10403094675) (lf 1044936275599810616) (lf 10403094675) (lf 10403094675)) (lf 12550840477) (lf 1657395039200706664) (lf 3383707)) (node (node (lf 1279039888305635348) (lf 8707745983091911983112) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 182526178721866) (lf 9445854497302812360888) (lf 9150404799263056248856)) (node (node (lf 88859811084653856798556166) (lf 6789203550022498926628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6241869853) (lf 17249018097) (lf 138546787188776))) (node (node (node (lf 22541666230281) (lf 9298276019115222040654) (lf 22541666230281) (lf 22541666230281)) (node (lf 7010591510958326464662) (lf 8707773031077955321912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 62129453998121) (lf 3293523)) (node (node (lf 99516339658901) (lf 1062960569982378058) (lf 99516339658901) (lf 99516339658901)) (lf 1564855) (lf 16846315699) (lf 1116976278524854288)) (node (node (lf 188431) (lf 7453223277486374420500) (lf 188431) (lf 188431)) (lf 12470404365078690807826) (lf 9298289549712696230074) (lf 1080949679992406044)) (node (node (lf 57727112224777) (lf 8560172045895129923620) (lf 57727112224777) (lf 57727112224777)) (lf 778331) (lf 3457297) (lf 864786790799114286)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298086853637220974644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959233624260750) (lf 8560054953404329705510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1892581) (lf 3178789)) (node (node (lf 11476885643) (lf 909808494965243924) (lf 11476885643) (lf 11476885643)) (node (lf 66524279119913) (lf 9003056054142271029322) (lf 66524279119913) (lf 66524279119913)) (lf 15772246187) (lf 3195235)) (node (node (lf 10330428900450345598996) (lf 6567779555349635563528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 47834058006599) (lf 9298276040563618513076) (lf 1116998268757737488)) (node (node (lf 6509830169) (lf 8707691946493453205524) (lf 6509830169) (lf 6509830169)) (lf 16577650887) (lf 1007735) (lf 963869282075574312))) (node (node (node (lf 2483200005) (lf 1116992771199664182) (lf 2483200005) (lf 2483200005)) (node (lf 31339638579221) (lf 8117513241818613563434) (lf 31339638579221) (lf 31339638579221)) (lf 7852564549) (lf 3375425)) (node (node (lf 11745222791) (lf 909818390569893926) (lf 11745222791) (lf 11745222791)) (lf 11585104751532957909034) (lf 16175194347) (lf 3252619)) (node (node (lf 12416393353) (lf 8560054936911655288840) (lf 12416393353) (lf 12416393353)) (lf 6107553867) (lf 113643749955258445950943288) (lf 1008889885857480728)) (node (node (lf 1368227) (lf 9003074038853966594068) (lf 1368227) (lf 1368227)) (lf 138003542139035) (lf 8658067569) (lf 105557948629032))) (node (node (node (lf 9597689991) (lf 1135020364117164104) (lf 9597689991) (lf 9597689991)) (node (lf 16443154597) (lf 7305793459875714990136) (lf 16443154597) (lf 16443154597)) (lf 7047274535) (lf 3342663)) (node (node (lf 14161240211) (lf 945863680263340100) (lf 14161240211) (lf 14161240211)) (lf 16980123829) (lf 1974509) (lf 113254932742179)) (node (node (lf 10537361557) (lf 9002902895471056437256) (lf 10537361557) (lf 10537361557)) (lf 13893198023) (lf 8389615707) (lf 9150449835259330035736)) (node (node (lf 819750800901554310) (lf 8560090981101837107236) (lf 819750800901554310) (lf 819750800901554310)) (lf 68725987057693) (lf 3162371) (lf 981902372551442472))) (node (node (node (lf 79791760605864921497911300) (lf 666607518017028104) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076653868811560468630) (lf 8707908139066776682552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 108807751456828358694338600) (lf 3473751)) (node (node (lf 6641530511650192507012) (lf 1062964968028889170) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11806492703664705568800) (lf 68727597867061) (lf 105557411561488)) (node (node (lf 1319063) (lf 9002749779680795328532) (lf 1319063) (lf 1319063)) (lf 16309248211) (lf 68727329366109) (lf 8855247889082935050268)) (node (node (lf 837765199679471754) (lf 8560181053094384680996) (lf 837765199679471754) (lf 837765199679471754)) (lf 1827035) (lf 3195157) (lf 9150404814656219037748)))) (node (node (node (node (lf 1335429) (lf 8265123228703135580212) (lf 1335429) (lf 1335429)) (node (lf 16107700398) (lf 8560118003799113007142) (lf 16107700398) (lf 16107700398)) (lf 1925351) (lf 3326245)) (node (node (lf 10470113412) (lf 1062930883168165908) (lf 10470113412) (lf 10470113412)) (node (lf 66524816023577) (lf 9003074078436385194076) (lf 66524816023577) (lf 66524816023577)) (lf 8389533805) (lf 3309929)) (node (node (lf 84122774184073) (lf 8117306057544056471560) (lf 84122774184073) (lf 84122774184073)) (lf 98531217821732469624815622) (lf 7986667575) (lf 131948912115728)) (node (node (lf 10805813401) (lf 9002893894868871446548) (lf 10805813401) (lf 10805813401)) (lf 1843415) (lf 115457138689183988937637950) (lf 1116991671687872552))) (node (node (node (lf 10000343173) (lf 1008908577555415098) (lf 10000343173) (lf 10000343173)) (node (lf 64324987412501) (lf 8707691962986127622194) (lf 64324987412501) (lf 64324987412501)) (lf 16443580645) (lf 3506497)) (node (node (lf 149535729000462) (lf 882798991828877354) (lf 149535729000462) (lf 149535729000462)) (lf 12550824091) (lf 16040943791) (lf 3506553)) (node (node (lf 6107144219) (lf 9002812823478508863496) (lf 6107144219) (lf 6107144219)) (lf 1053955576127045770) (lf 16712130793) (lf 6715425574329711493144)) (node (node (lf 88255274414891845003001860) (lf 8560036937906308562980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 138003407790235) (lf 8658034785) (lf 1116998268757737512))) (node (node (node (lf 11208351879) (lf 1080983764853276744) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 8707746009480191049784) (lf 101717107957927) (lf 101717107957927)) (lf 16040911047) (lf 3391821)) (node (node (lf 10182836931263069331474) (lf 1098986069003329604) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 138551351525556) (lf 7852679219) (lf 131948912115747)) (node (node (lf 1319069) (lf 8707908112678497615880) (lf 1319069) (lf 1319069)) (lf 13893165199) (lf 16980599019) (lf 1080947480969412632)) (node (node (lf 31338833174565) (lf 7305739405685070168100) (lf 31338833174565) (lf 31338833174565)) (lf 139103322218715) (lf 3285391) (lf 1008926169741606952))) (node (node (node (lf 9195012228) (lf 882780300131205128) (lf 9195012228) (lf 9195012228)) (node (lf 31339772813337) (lf 9002902928456405270596) (lf 31339772813337) (lf 31339772813337)) (lf 136355549880548) (lf 3178845)) (node (node (lf 10268893319) (lf 1062977062656868447) (lf 10268893319) (lf 10268893319)) (lf 2105537) (lf 139104933028083) (lf 119852807553040)) (node (node (lf 1269903) (lf 8117333085738890510356) (lf 1269903) (lf 1269903)) (lf 2007251) (lf 14020088513050675347548) (lf 1080949679992668188)) (node (node (lf 7315218469) (lf 8560199067492894195748) (lf 7315218469) (lf 7315218469)) (lf 1585337444088922204) (lf 3375385) (lf 7600923348458071916596)))) (node (node (node (node (lf 1204363) (lf 9298167918430513791028) (lf 1204363) (lf 1204363)) (node (lf 102816619602099) (lf 8707664936990316838954) (lf 102816619602099) (lf 102816619602099)) (lf 1876069) (lf 3522861)) (node (node (lf 1278084) (lf 909817291058266148) (lf 1278084) (lf 1278084)) (lf 106115288719513) (lf 138554573168874) (lf 3441009)) (node (node (lf 12416393367) (lf 6272640657369000624136) (lf 12416393367) (lf 12416393367)) (lf 1035941177349128326) (lf 16577880247) (lf 7084252369413516525592)) (node (node (lf 15100813465) (lf 8560199058696801173524) (lf 15100813465) (lf 15100813465)) (lf 15101255833) (lf 2105535) (lf 100060390408232))) (node (node (node (lf 1351813) (lf 981890277923422272) (lf 1351813) (lf 1351813)) (node (lf 64324987297813) (lf 9002893911361545863218) (lf 64324987297813) (lf 64324987297813)) (lf 15906676933) (lf 3195205)) (node (node (lf 3422724115) (lf 1098983324385181746) (lf 3422724115) (lf 3422724115)) (lf 16845856923) (lf 13577380161132323242088) (lf 3391869)) (node (node (lf 14698127515) (lf 8560117987306438590472) (lf 14698127515) (lf 14698127515)) (lf 7315480645) (lf 16712114361) (lf 9150395792063801491480)) (node (node (lf 125355399856260) (lf 8117333094534983532580) (lf 125355399856260) (lf 125355399856260)) (lf 1810525) (lf 8657838145) (lf 119852807815208))) (node (node (node (lf 13356032135) (lf 1117024657037197384) (lf 13356032135) (lf 13356032135)) (node (lf 135802102669463) (lf 8560181064089500958776) (lf 135802102669463) (lf 135802102669463)) (lf 15503777959) (lf 3162451)) (node (node (lf 86321931657363) (lf 1062958370959122502) (lf 86321931657363) (lf 86321931657363)) (lf 516151) (lf 16443662515) (lf 810731499300257808)) (node (node (lf 270359) (lf 6567779561946705330196) (lf 270359) (lf 270359)) (lf 1966286) (lf 16846315707) (lf 9150666008041444212760)) (node (node (lf 57728185999399) (lf 9002839860469435924516) (lf 57728185999399) (lf 57728185999399)) (lf 15101304989) (lf 3326217) (lf 1117024657037197352))) (node (node (node (lf 2885902347) (lf 990866691188293640) (lf 2885902347) (lf 2885902347)) (node (lf 66524816023607) (lf 9003056050843736145988) (lf 66524816023607) (lf 66524816023607)) (lf 7181262891) (lf 3375457)) (node (node (lf 14429905047) (lf 6789068426640514777096) (lf 14429905047) (lf 14429905047)) (lf 680003) (lf 139104933028069) (lf 138546786926608)) (node (node (lf 1564823) (lf 7305712375291212873748) (lf 1564823) (lf 1564823)) (lf 2007237) (lf 17249050869) (lf 95662343831592)) (node (node (lf 1433647) (lf 8707809048879858073636) (lf 1433647) (lf 1433647)) (lf 1585337444088922144) (lf 3375389) (lf 9298023803242437673012))))) (node (node (node (node (node (lf 155653) (lf 1116991671688036404) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 9003056033251550101540) (lf 16040452267) (lf 16040452267)) (lf 942183) (lf 3359007)) (node (node (lf 1663115) (lf 801722103908155412) (lf 1663115) (lf 1663115)) (node (lf 35737953542169) (lf 9003074066341757288518) (lf 35737953542169) (lf 35737953542169)) (lf 16040943787) (lf 3514795)) (node (node (lf 31337759285257) (lf 9002677715489687502856) (lf 31337759285257) (lf 31337759285257)) (lf 11953940559313576148996) (lf 16712114357) (lf 1135006070465789968)) (node (node (lf 6509830173) (lf 7305739396888977145876) (lf 6509830173) (lf 6509830173)) (lf 12618104422856248672278) (lf 1056891) (lf 864790088797028392))) (node (node (node (lf 1409359877) (lf 8265006136212335362102) (lf 1409359877) (lf 1409359877)) (node (lf 8929061901273685835922) (lf 7305793452179133595690) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7852630117) (lf 3359035)) (node (node (lf 5301739535) (lf 1062939679261450276) (lf 5301739535) (lf 5301739535)) (lf 1116998273120780468) (lf 7584210991) (lf 3178869)) (node (node (lf 101715631349897) (lf 6789167505832317108232) (lf 101715631349897) (lf 101715631349897)) (lf 57729259986953) (lf 66528440393833) (lf 83567715876888)) (node (node (lf 352291) (lf 9003001981259928535060) (lf 352291) (lf 352291)) (lf 51133398278219) (lf 2023615) (lf 102259413696552))) (node (node (node (lf 2617319431) (lf 9150593972437638709312) (lf 2617319431) (lf 2617319431)) (node (lf 12416622757) (lf 9003001997752602951730) (lf 12416622757) (lf 12416622757)) (lf 9003074085041038983332) (lf 3211591)) (node (node (lf 12013723795) (lf 1062950674377728056) (lf 12013723795) (lf 12013723795)) (lf 16980074677) (lf 1974511) (lf 3506559)) (node (node (lf 10478164982626875818004) (lf 9002893888271801679880) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 1695823) (lf 2056315) (lf 9297978751853001097240)) (node (node (lf 88859811120682653817520134) (lf 7231925407792333471780) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 68725718605853) (lf 17248952545) (lf 963883575726948392))) (node (node (node (lf 40133852274697) (lf 9298276023513268551766) (lf 40133852274697) (lf 40133852274697)) (node (lf 9076653869361651925158) (lf 8707809059874974351416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66527500509225) (lf 3342675)) (node (node (lf 10537345173) (lf 1098989367538212938) (lf 10537345173) (lf 10537345173)) (lf 1564847) (lf 16309182643) (lf 864776894657298448)) (node (node (lf 778255) (lf 8117306064141126238228) (lf 778255) (lf 778255)) (lf 12470512451469747699730) (lf 2072701) (lf 1116978477548240924)) (node (node (lf 57728185999369) (lf 8707745998485074772004) (lf 57728185999369) (lf 57728185999369)) (lf 778327) (lf 3490065) (lf 1008901980485648430)))) (node (node (node (node (lf 1106053) (lf 8855401024664405458996) (lf 1106053) (lf 1106053)) (node (lf 16174817455) (lf 9002812839971183280166) (lf 16174817455) (lf 16174817455)) (lf 1925349) (lf 3195173)) (node (node (lf 13624369291) (lf 945837291984273428) (lf 13624369291) (lf 13624369291)) (node (lf 66524279119897) (lf 8707908153360427843666) (lf 66524279119897) (lf 66524279119897)) (lf 9224444023324234301610) (lf 3309923)) (node (node (lf 10330428896601853558792) (lf 6789140484234552836104) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 98531217821735768226848834) (lf 2023543) (lf 117653516124176)) (node (node (lf 4362346513) (lf 9002839851673342902292) (lf 4362346513) (lf 4362346513)) (lf 14430036119) (lf 1007727) (lf 981883680853491752))) (node (node (node (lf 4630683653) (lf 9150593966940080570422) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 8560280135584721895466) (lf 64325255864371) (lf 64325255864371)) (lf 7852564517) (lf 3408193)) (node (node (lf 13892968591) (lf 990883183862710310) (lf 13892968591) (lf 13892968591)) (lf 11585104751532957909018) (lf 16175194343) (lf 3408249)) (node (node (lf 6789122479188201341064) (lf 7231925392399170682888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 99740291233317385788735498) (lf 13872528070710259515448) (lf 1080947480969150488)) (node (node (lf 1400995) (lf 6272640672762163413028) (lf 1400995) (lf 1400995)) (lf 138003407855819) (lf 8658067553) (lf 927847081589604392))) (node (node (node (lf 10134560903) (lf 1008923970718318664) (lf 10134560903) (lf 10134560903)) (node (lf 9002839869819446395028) (lf 7453367412465659838520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 6912794663) (lf 3162443)) (node (node (lf 14161436819) (lf 990899676537126980) (lf 14161436819) (lf 14161436819)) (lf 16980123805) (lf 1974505) (lf 113254932742211)) (node (node (lf 1286299) (lf 8707809033486695284744) (lf 1286299) (lf 1286299)) (lf 16040714443) (lf 8389615675) (lf 927825091357114392)) (node (node (lf 1035927981531652258) (lf 8707664933691781955620) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 8389369885) (lf 3187075) (lf 1008923970718318632))) (node (node (node (lf 79791760605869319544422404) (lf 738665112055087112) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1515577) (lf 9003074058645175894072) (lf 1515577) (lf 1515577)) (lf 131957033582820) (lf 3490135)) (node (node (lf 5838675991) (lf 1044956066809110620) (lf 5838675991) (lf 5838675991)) (lf 1441222253865320480) (lf 13724936103172250681444) (lf 4832165904)) (node (node (lf 1319055) (lf 9002758786880050085908) (lf 1319055) (lf 1319055)) (lf 8929206034056095482002) (lf 14020102025499227619436) (lf 9150395794262824747036)) (node (node (lf 1053944579064422562) (lf 8707755005684329529380) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1827031) (lf 3277077) (lf 8855274923874838855732)))) (node (node (node (node (lf 1597573) (lf 9150566944242804670516) (lf 1597573) (lf 1597573)) (node (lf 1966272) (lf 8707691956389057855526) (lf 1966272) (lf 1966272)) (lf 1990887) (lf 3162407)) (node (node (lf 1130628) (lf 1062930883168428052) (lf 1130628) (lf 1130628)) (node (lf 66524279021593) (lf 9003074085033454960744) (lf 66524279021593) (lf 66524279021593)) (lf 925805) (lf 3285391)) (node (node (lf 10268893333) (lf 8560027915313891016712) (lf 10268893333) (lf 10268893333)) (lf 98531217821735768159698950) (lf 16712130791) (lf 136347495497744)) (node (node (lf 12953329821) (lf 8560181044298291658772) (lf 12953329821) (lf 12953329821)) (lf 2040023) (lf 2105595) (lf 1135006070465789992))) (node (node (node (lf 11074084997) (lf 1080966172667084858) (lf 11074084997) (lf 11074084997)) (node (lf 31339638464533) (lf 9002839868166017318962) (lf 31339638464533) (lf 31339638464533)) (lf 15638241477) (lf 3522881)) (node (node (lf 1224996691971784712) (lf 945849386612178986) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 16845856947) (lf 16040911023) (lf 3539321)) (node (node (lf 6107389979) (lf 7231952413996934955016) (lf 6107389979) (lf 6107389979)) (lf 1053962173196812426) (lf 16712130745) (lf 7084360455804573614104)) (node (node (lf 125906229436549) (lf 8707610890496253411364) (lf 125906229436549) (lf 125906229436549)) (lf 8191345281055680184474) (lf 8658034753) (lf 1135012667535654952))) (node (node (node (lf 13355835527) (lf 1135026961187029064) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 9002893914660080746552) (lf 101717107957911) (lf 101717107957911)) (lf 16040911015) (lf 3490125)) (node (node (lf 10182836929063844724740) (lf 945864779774967878) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 138551351525532) (lf 7718199347) (lf 131948912115779)) (node (node (lf 14832378013) (lf 9003056017858387312648) (lf 14832378013) (lf 14832378013)) (lf 8781650092016033906830) (lf 16980599003) (lf 1116976278525247512)) (node (node (lf 22542605918217) (lf 8117396144929766834212) (lf 22542605918217) (lf 22542605918217)) (lf 16980353243) (lf 3293443) (lf 1135026961187029032))) (node (node (node (lf 10201669766) (lf 891787499385962504) (lf 10201669766) (lf 10201669766)) (node (lf 66524279136309) (lf 8560199085085080240196) (lf 66524279136309) (lf 66524279136309)) (lf 7315742795) (lf 3244381)) (node (node (lf 12282175639) (lf 1099008059235991647) (lf 12282175639) (lf 12282175639)) (lf 565315) (lf 16712114419) (lf 123151745089552)) (node (node (lf 1564827) (lf 9002776801278559600660) (lf 1564827) (lf 1564827)) (lf 1810629) (lf 14020102025498824900700) (lf 1116978477548503068)) (node (node (lf 20133003300) (lf 8707773020082839044132) (lf 20133003300) (lf 20133003300)) (lf 1585320401457348640) (lf 3408153) (lf 7896071253637961613364)))) (node (node (node (node (lf 1335435) (lf 9150666023434607001652) (lf 1335435) (lf 1335435)) (node (lf 6863008549520194945170) (lf 9002812842170206535722) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7315726437) (lf 3359023)) (node (node (lf 1171471) (lf 945846088077295652) (lf 1171471) (lf 1171471)) (lf 136901614297241) (lf 138554371817700) (lf 3457393)) (node (node (lf 88520954912905) (lf 6789149491433807593480) (lf 88520954912905) (lf 88520954912905)) (lf 1035945575395639430) (lf 16577781943) (lf 702645109585575960)) (node (node (lf 15101075617) (lf 8707773011286746021908) (lf 15101075617) (lf 15101075617)) (lf 2040033) (lf 2056439) (lf 1008906378532012072))) (node (node (node (lf 1613957) (lf 1008911876090298432) (lf 1613957) (lf 1613957)) (node (lf 12416622771) (lf 8560181060790966075442) (lf 12416622771) (lf 12416622771)) (lf 15906676901) (lf 3260741)) (node (node (lf 5570207763) (lf 882806688410271800) (lf 5570207763) (lf 5570207763)) (lf 12953542837) (lf 1657386792662171752) (lf 3416479)) (node (node (lf 14698373275) (lf 8707691939896383438856) (lf 14698373275) (lf 14698373275)) (lf 7315628107) (lf 17249018089) (lf 9297969744653746339864)) (node (node (lf 1026919682161262724) (lf 8560054952304818077732) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 6510321755) (lf 17249050873) (lf 123151745351720))) (node (node (node (lf 1122313) (lf 1135039055815114824) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 8707755016679445807160) (lf 100617327796375) (lf 100617327796375)) (lf 9076870068535266164902) (lf 3195219)) (node (node (lf 99516071190675) (lf 945866978798223434) (lf 99516071190675) (lf 99516071190675)) (lf 516143) (lf 16577880275) (lf 864774695634010128)) (node (node (lf 270351) (lf 6789140490831622602772) (lf 270351) (lf 270351)) (lf 1966304) (lf 16846250203) (lf 9298275989428408090648)) (node (node (lf 57727112241161) (lf 7305793448880598712356) (lf 57727112241161) (lf 57727112241161)) (lf 139103322218653) (lf 3375377) (lf 1135039055815114792))) (node (node (node (lf 5033517067) (lf 1044909887320743944) (lf 5033517067) (lf 5033517067)) (node (lf 31339772715033) (lf 8707809067571555745862) (lf 31339772715033) (lf 31339772715033)) (lf 16846266603) (lf 3408225)) (node (node (lf 7896026202252887867526) (lf 7231790284410349322248) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1614019) (lf 16980582645) (lf 864790088797028368)) (node (node (lf 8191210140627507527822) (lf 8560090972305744085012) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1613973) (lf 17249050861) (lf 1008901980485435432)) (node (node (lf 11142328850567594852366) (lf 8560280132286187012132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1843421) (lf 3391773) (lf 927840484519903284))))) (node (node (node (node (node (lf 155655) (lf 1135006070465953844) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 9003074047650059616292) (lf 11745419407) (lf 11745419407)) (lf 942187) (lf 3473695)) (node (node (lf 11476787339) (lf 882786897200971796) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023605) (lf 8560235117180634153034) (lf 66524816023605) (lf 66524816023605)) (lf 16846250187) (lf 3539297)) (node (node (lf 84626873552489231146975240) (lf 6125057697579801018376) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 15369543813) (lf 16980549861) (lf 102259413696528)) (node (node (lf 2214797329) (lf 8117396136133673811988) (lf 2214797329) (lf 2214797329)) (lf 12618104422856248573974) (lf 1056879) (lf 98960878764072))) (node (node (node (lf 2483101701) (lf 9150449851752004452406) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 8560172049193664806954) (lf 1482805) (lf 1482805)) (lf 7315693637) (lf 3391803)) (node (node (lf 5301985295) (lf 1098968476817285156) (lf 5301985295) (lf 5301985295)) (lf 1116998273120780440) (lf 7449960527) (lf 3277173)) (node (node (lf 10805780617) (lf 7231889363602151653384) (lf 10805780617) (lf 10805780617)) (lf 57729259970569) (lf 66528306077753) (lf 927825091356852248)) (node (node (lf 417827) (lf 8707908119275567382548) (lf 417827) (lf 417827)) (lf 104576584825608357357895706) (lf 9445859000902036996286) (lf 1008908577555300392))) (node (node (node (lf 4764803079) (lf 963883575726948424) (lf 4764803079) (lf 4764803079)) (node (lf 16443187381) (lf 9003056040948131495986) (lf 16443187381) (lf 16443187381)) (lf 1892455) (lf 3227975)) (node (node (lf 14161207443) (lf 891820484734795844) (lf 14161207443) (lf 14161207443)) (lf 16980074653) (lf 16175177961) (lf 3539327)) (node (node (lf 10478164982626875818004) (lf 8117459179931387346952) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12322920488879339945998) (lf 8389615731) (lf 864774696171208728)) (node (node (lf 100617059360903) (lf 7305712384087305895972) (lf 100617059360903) (lf 100617059360903)) (lf 8389402717) (lf 17248952513) (lf 1117005965339246632))) (node (node (node (lf 40134926016521) (lf 8855446081551400173658) (lf 40134926016521) (lf 40134926016521)) (node (lf 9076653869361651925142) (lf 8560280143281303289912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 108807751488355205487820872) (lf 3359063)) (node (node (lf 99516339626117) (lf 990907373118521426) (lf 99516339626117) (lf 99516339626117)) (lf 1581121) (lf 2007157) (lf 85766739034128)) (node (node (lf 86441664369572614215221262) (lf 8560027921910960783380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 12470512453668770955282) (lf 68727732084829) (lf 7084360458003596869660)) (node (node (lf 1400875) (lf 9002893903664964468772) (lf 1400875) (lf 1400875)) (lf 778319) (lf 3522833) (lf 7084369478396991160372)))) (node (node (node (node (lf 1138821) (lf 9150548929844295155764) (lf 1138821) (lf 1138821)) (node (lf 1573038) (lf 7231952430489609371686) (lf 1573038) (lf 1573038)) (lf 1990885) (lf 3260709)) (node (node (lf 13624500363) (lf 990873288258060308) (lf 13624500363) (lf 13624500363)) (node (lf 35737953443865) (lf 9003074072938827055186) (lf 35737953443865) (lf 35737953443865)) (lf 1941613) (lf 3178857)) (node (node (lf 10330428900450345598984) (lf 7231862342004387381256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 98530627489893313900199942) (lf 8121147479) (lf 119852807815184)) (node (node (lf 6509830161) (lf 7305793440084505690132) (lf 6509830161) (lf 6509830161)) (lf 16577650839) (lf 974959) (lf 1008905279020367912))) (node (node (node (lf 4630814725) (lf 9298276005921082507318) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 9003001993354556440618) (lf 29140480991253) (lf 29140480991253)) (lf 6778560549) (lf 3440961)) (node (node (lf 1224996691971784712) (lf 1044926379995160614) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 11585104751532957843482) (lf 16175194319) (lf 3424633)) (node (node (lf 1269787) (lf 7305712368694143107080) (lf 1269787) (lf 1269787)) (lf 129207314800843) (lf 13872528070710259417144) (lf 1116976278524985368)) (node (node (lf 1466531) (lf 6789149506826970382372) (lf 1466531) (lf 1466531)) (lf 120410684874907) (lf 8658067521) (lf 963875879145439272))) (node (node (node (lf 11208302727) (lf 1080981565829988424) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 8117450199120411656248) (lf 1499191) (lf 1499191)) (lf 15638257863) (lf 3244363)) (node (node (lf 1220629) (lf 1044942872669577284) (lf 1220629) (lf 1220629)) (lf 16980025501) (lf 2105585) (lf 123151745351715)) (node (node (lf 14832345243) (lf 8560280116893024223240) (lf 14832345243) (lf 14832345243)) (lf 13893197967) (lf 8255135803) (lf 981868287690866712)) (node (node (lf 1035923583015338118) (lf 9002812838871671652388) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12839492374438441861148) (lf 3195139) (lf 1117010363385823272))) (node (node (node (lf 83572078723204) (lf 747672311309844488) (lf 83572078723204) (lf 83572078723204)) (node (lf 35737953558581) (lf 8117459212916736180292) (lf 35737953558581) (lf 35737953558581)) (lf 136355080093924) (lf 3539287)) (node (node (lf 5838921751) (lf 1062970465587028060) (lf 5838921751) (lf 5838921751)) (lf 1581241) (lf 13724918087124272316468) (lf 113254932480016)) (node (node (lf 1564833) (lf 6567806583544469602324) (lf 1564833) (lf 1564833)) (lf 1810643) (lf 14020102025499227619420) (lf 864776895194464284)) (node (node (lf 1053937981793255562) (lf 9002902910864219226148) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 1827023) (lf 3293461) (lf 9150422829054728552500)))) (node (node (node (node (lf 1138823) (lf 9298140896832749518900) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 8560280133385698639910) (lf 1466419) (lf 1466419)) (lf 1990891) (lf 3391789)) (node (node (lf 1278090) (lf 882795693293994020) (lf 1278090) (lf 1278090)) (lf 101717107974297) (lf 1024109) (lf 3375473)) (node (node (lf 101715094462601) (lf 8707601867903835865096) (lf 101715094462601) (lf 101715094462601)) (lf 1035945575865442498) (lf 16712130775) (lf 138546787188752)) (node (node (lf 15100813469) (lf 8707754996888236507156) (lf 15100813469) (lf 15100813469)) (lf 1761433) (lf 2105591) (lf 837769590141796392))) (node (node (node (lf 13221568645) (lf 927847081589669952) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864357) (lf 7305793456577180106802) (lf 64325255864357) (lf 64325255864357)) (lf 15638241445) (lf 3547567)) (node (node (lf 149535729000456) (lf 1098971775352168490) (lf 149535729000456) (lf 149535729000456)) (lf 12550758555) (lf 16040714415) (lf 3187075)) (node (node (lf 10537361555) (lf 7305739390291907379208) (lf 10537361555) (lf 10537361555)) (lf 8634058124478159274122) (lf 17249018101) (lf 810731500642664472)) (node (node (lf 98967120789636) (lf 6567806592340562624548) (lf 98967120789636) (lf 98967120789636)) (lf 9224371956933029675162) (lf 8657969249) (lf 113254932742184))) (node (node (node (lf 11208417415) (lf 1117015860944044104) (lf 11208417415) (lf 11208417415)) (node (lf 101717107859607) (lf 7748524324844804292664) (lf 101717107859607) (lf 101717107859607)) (lf 16577781959) (lf 3359055)) (node (node (lf 10182836931262867980292) (lf 990900776048754758) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 532543) (lf 16577896691) (lf 702645106632753168)) (node (node (lf 1286293) (lf 9003074032256896827400) (lf 1286293) (lf 1286293)) (lf 16175079631) (lf 16980598971) (lf 1134990677303164952)) (node (node (lf 57727112241189) (lf 8560118002699601379364) (lf 57727112241189) (lf 57727112241189)) (lf 14832853149) (lf 3211529) (lf 1117015860944044072))) (node (node (node (lf 10201669764) (lf 909801897895477256) (lf 10201669764) (lf 10201669764)) (node (lf 35737953558569) (lf 8560280149878373056580) (lf 35737953558569) (lf 35737953558569)) (lf 7315742763) (lf 3293533)) (node (node (lf 14429659287) (lf 6051198663690790535176) (lf 14429659287) (lf 14429659287)) (lf 581699) (lf 136905641320629) (lf 131948911853584)) (node (node (lf 1826971) (lf 6789203541226405904404) (lf 1826971) (lf 1826971)) (lf 2007261) (lf 16980599029) (lf 9150666010240467468316)) (node (node (lf 20133543978) (lf 9002920925262728740900) (lf 20133543978) (lf 20133543978)) (lf 12987084341976450695200) (lf 3424537) (lf 8265006135112823734324)))) (node (node (node (node (lf 1597579) (lf 9298239976024551850036) (lf 1597579) (lf 1597579)) (node (lf 8929061901273753084066) (lf 7231952432688632627242) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7852597349) (lf 3162419)) (node (node (lf 1140973579) (lf 990882084351082532) (lf 1140973579) (lf 1140973579)) (lf 136902151184565) (lf 138554573168868) (lf 3482023)) (node (node (lf 10805780629) (lf 8117315064743311228936) (lf 10805780629) (lf 10805780629)) (lf 8486466157489704943750) (lf 16577650871) (lf 810731499300388888)) (node (node (lf 1008911880453062808) (lf 9002920916466635718676) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1843353) (lf 2056431) (lf 1116992771199516712))) (node (node (node (lf 11074183301) (lf 1080969471201968192) (lf 11074183301) (lf 11074183301)) (node (lf 134702591025331) (lf 9002902918560800620594) (lf 134702591025331) (lf 134702591025331)) (lf 16443547845) (lf 3293509)) (node (node (lf 5570453523) (lf 891813887665029176) (lf 5570453523) (lf 5570453523)) (lf 12953542813) (lf 1657395039200723052) (lf 3539325)) (node (node (lf 8043618171440365453450) (lf 9002839845076273135624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 7315628101) (lf 17249018041) (lf 7084369463003828371480)) (node (node (lf 1026919682161262724) (lf 8707628904894762926116) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 68725987057755) (lf 17249050865) (lf 131948912115752))) (node (node (node (lf 22541129293831) (lf 1135043453861691464) (lf 22541129293831) (lf 22541129293831)) (node (lf 135801968418983) (lf 9002902921859335503928) (lf 135801968418983) (lf 135801968418983)) (lf 66528037642313) (lf 3227987)) (node (node (lf 99516339626131) (lf 990902975072010314) (lf 99516339626131) (lf 99516339626131)) (lf 1581247) (lf 16577880243) (lf 83567715745808)) (node (node (lf 778273) (lf 7231862348601457147924) (lf 778273) (lf 778273)) (lf 1728595) (lf 16846250171) (lf 810733698323644444)) (node (node (lf 31338833158153) (lf 7453367401470543560740) (lf 31338833158153) (lf 31338833158153)) (lf 16980353181) (lf 3408145) (lf 1135043453861691432))) (node (node (node (lf 1171595) (lf 1062924286098661384) (lf 1171595) (lf 1171595)) (node (lf 66524279136297) (lf 8560280150977884684358) (lf 66524279136297) (lf 66524279136297)) (lf 15906726091) (lf 3440993)) (node (node (lf 1253401) (lf 7305577260705321746440) (lf 1253401) (lf 1253401)) (lf 1630403) (lf 139104933028021) (lf 98960878764048)) (node (node (lf 2214830105) (lf 8707664924895688933396) (lf 2214830105) (lf 2214830105)) (lf 2007189) (lf 16980549869) (lf 1135002771930857512)) (node (node (lf 11142328850567594819598) (lf 8707854084876131860516) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 2105569) (lf 3473693) (lf 981883680853655604))))) (node (node (node (node (node (lf 155659) (lf 9150512901047276126260) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 6789167522324991524902) (lf 16040452263) (lf 16040452263)) (lf 106994141370981130044981282) (lf 3490079)) (node (node (lf 13624270987) (lf 891794096455729172) (lf 13624270987) (lf 13624270987)) (node (lf 31339638497305) (lf 8560280153176907939914) (lf 31339638497305) (lf 31339638497305)) (lf 16846250155) (lf 3162467)) (node (node (lf 10330320810210796666888) (lf 6272631650169745866760) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 125357547602052) (lf 16980549813) (lf 105557948629008)) (node (node (lf 4362346521) (lf 8560117993903508357140) (lf 4362346521) (lf 4362346521)) (lf 14430134471) (lf 1056863) (lf 927840484519739432))) (node (node (node (lf 4630585349) (lf 1008906378532159542) (lf 4630585349) (lf 4630585349)) (node (lf 31339638579237) (lf 8560181056392919564330) (lf 31339638579237) (lf 31339638579237)) (lf 7315693605) (lf 3350935)) (node (node (lf 11745222795) (lf 882796792805621798) (lf 11745222795) (lf 11745222795)) (lf 1116998273120764056) (lf 7449731119) (lf 3309941)) (node (node (lf 12416458905) (lf 7305676339897124077576) (lf 12416458905) (lf 12416458905)) (lf 1663051) (lf 13872528070710259515496) (lf 981868287690604568)) (node (node (lf 1351843) (lf 9003056024455457079316) (lf 1351843) (lf 1351843)) (lf 138003542139083) (lf 8658067577) (lf 1116994970222805032))) (node (node (node (lf 4765048839) (lf 1117005965339246664) (lf 4765048839) (lf 4765048839)) (node (lf 12148056213) (lf 9003074055346641010738) (lf 12148056213) (lf 12148056213)) (lf 7047274567) (lf 3260743)) (node (node (lf 12013756563) (lf 909834883244310596) (lf 12013756563) (lf 12013756563)) (lf 12953493661) (lf 16175177961) (lf 4832124944)) (node (node (lf 1279072873855819802) (lf 8707754990291166740488) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 12322920488879339913230) (lf 8389615723) (lf 8265006119719660945432)) (node (node (lf 127005875364007) (lf 7453286336677250744356) (lf 127005875364007) (lf 127005875364007)) (lf 6510321693) (lf 17248821441) (lf 1135020364117164072))) (node (node (node (lf 40134926082057) (lf 9298276037806919712880) (lf 40134926082057) (lf 40134926082057)) (node (lf 9076653869361651826838) (lf 8707854095871248138296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 12147990677) (lf 1044950569250971730) (lf 12147990677) (lf 12147990677)) (lf 1441187619047669792) (lf 68727597867123) (lf 98959536488464)) (node (node (lf 1319067) (lf 8707601874500905631764) (lf 1319067) (lf 1319067)) (lf 14698602707) (lf 70926889558109) (lf 810733699665920028)) (node (node (lf 3959808043) (lf 8117459195324550135844) (lf 3959808043) (lf 3959808043)) (lf 1843423) (lf 3178773) (lf 819754093060210740)))) (node (node (node (node (lf 1204357) (lf 9298122882434240004148) (lf 1204357) (lf 1204357)) (node (lf 1966254) (lf 8117396146029278461990) (lf 1966254) (lf 1966254)) (lf 1876131) (lf 3309861)) (node (node (lf 10470113412) (lf 1044916484390510612) (lf 10470113412) (lf 10470113412)) (node (lf 66524816023593) (lf 8707908158857985982556) (lf 66524816023593) (lf 66524816023593)) (lf 8389533805) (lf 3211625)) (node (node (lf 10330428900450345582600) (lf 7305649318299359805448) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 98531217785703672605851654) (lf 8121147447) (lf 123151745351696)) (node (node (lf 6510092321) (lf 8560172037099036901396) (lf 6510092321) (lf 6510092321)) (lf 9076798001593970114710) (lf 909407) (lf 1080962874132037672))) (node (node (node (lf 1122437) (lf 864793387868880954) (lf 1122437) (lf 1122437)) (node (lf 64324987412517) (lf 8560118010396182773810) (lf 64324987412517) (lf 64324987412517)) (lf 15906709733) (lf 3473729)) (node (node (lf 149534722342920) (lf 1062940778773078054) (lf 149534722342920) (lf 149534722342920)) (lf 12550824107) (lf 16175194287) (lf 3449251)) (node (node (lf 3959660571) (lf 8560090965708674318344) (lf 3959660571) (lf 3959660571)) (lf 981897982089117834) (lf 16712130805) (lf 1134990677302902808)) (node (node (lf 1351717) (lf 8117315080136474017828) (lf 1351717) (lf 1351717)) (lf 138003407855771) (lf 8658034801) (lf 1008911876090232872))) (node (node (node (lf 13355786375) (lf 1008926169741606984) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 8560172056890246201400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15638257831) (lf 3342667)) (node (node (lf 29139004497941) (lf 1062957271447494724) (lf 29139004497941) (lf 29139004497941)) (lf 105565599989916) (lf 7852679251) (lf 123151745351747)) (node (node (lf 10805813397) (lf 8707854069482969071624) (lf 10805813397) (lf 10805813397)) (lf 16040714439) (lf 16980599027) (lf 1008889885857742872)) (node (node (lf 1035927981061849222) (lf 7231952429390097743908) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 15101305051) (lf 3219847) (lf 1135024762163740712))) (node (node (node (lf 83572078723204) (lf 828737104602660872) (lf 83572078723204) (lf 83572078723204)) (node (lf 31339772813353) (lf 8707755023276515573828) (lf 31339772813353) (lf 31339772813353)) (lf 136355549880550) (lf 3359067)) (node (node (lf 10268893331) (lf 1098999263142862940) (lf 10268893331) (lf 10268893331)) (lf 1581217) (lf 13724936101522781798452) (lf 117653515862032)) (node (node (lf 1269911) (lf 6789167512429386874900) (lf 1269911) (lf 1269911)) (lf 1728709) (lf 14020102025499227553884) (lf 1008892084880998428)) (node (node (lf 1053944578863022218) (lf 8117477209723059650596) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 1843297) (lf 3326229) (lf 864790089333997620)))) (node (node (node (node (lf 1204359) (lf 9150593965840568942644) (lf 1204359) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 8707908129171172032550) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8929278100447367282850) (lf 3457325)) (node (node (lf 10470113412) (lf 891802892548751396) (lf 10470113412) (lf 10470113412)) (lf 136901614297269) (lf 1135039063399416036) (lf 3408241)) (node (node (lf 10268893321) (lf 9002749773083725561864) (lf 10268893321) (lf 10268893321)) (lf 963883583311200390) (lf 16712130743) (lf 1008926169741606928)) (node (node (lf 12953329817) (lf 9002902902068126203924) (lf 12953329817) (lf 12953329817)) (lf 16711950551) (lf 2105583) (lf 864791188308672552))) (node (node (node (lf 1220741) (lf 963875879145504832) (lf 1220741) (lf 1220741)) (node (lf 64325255864341) (lf 8560172053591711318066) (lf 64325255864341) (lf 64325255864341)) (lf 16443613413) (lf 3178821)) (node (node (lf 1204243) (lf 882803389875388466) (lf 1204243) (lf 1204243)) (lf 16845856939) (lf 1974385) (lf 3219847)) (node (node (lf 10537361547) (lf 8117396129536604045320) (lf 10537361547) (lf 10537361547)) (lf 6241738821) (lf 16712114409) (lf 8855247886883911794712)) (node (node (lf 125356406513826) (lf 7453250307880231714852) (lf 125356406513826) (lf 125356406513826)) (lf 9224371956933029609626) (lf 8657969217) (lf 117653516124200))) (node (node (node (lf 13355901063) (lf 1135030259721961544) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669479) (lf 8117459206319666413624) (lf 135802102669479) (lf 135802102669479)) (lf 16577781927) (lf 3457359)) (node (node (lf 10182836931263069331460) (lf 1044943972181205062) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 516155) (lf 16846332147) (lf 83565568262160)) (node (node (lf 1810589) (lf 6272631656766815633428) (lf 1810589) (lf 1810589)) (lf 1835214) (lf 16846315739) (lf 9150593950447406153752)) (node (node (lf 31338833174537) (lf 8707691955289546227748) (lf 31338833174537) (lf 31338833174537)) (lf 139103053766813) (lf 3293449) (lf 1135030259721961512))) (node (node (node (lf 2885804043) (lf 945830694914506760) (lf 2885804043) (lf 2885804043)) (node (lf 35737953558553) (lf 8707908145663846449220) (lf 35737953558553) (lf 35737953558553)) (lf 7449960491) (lf 3318163)) (node (node (lf 12282159251) (lf 6567707497755597504520) (lf 12282159251) (lf 12282159251)) (lf 614467) (lf 16980549875) (lf 136347495235600)) (node (node (lf 1237135) (lf 7231925398996240449556) (lf 1237135) (lf 1237135)) (lf 1810581) (lf 16980599021) (lf 810743593928343592)) (node (node (lf 20133543972) (lf 8117513238520078680100) (lf 20133543972) (lf 20133543972)) (lf 12987084341976450695200) (lf 3490073) (lf 9150449850652492824628)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298276004821570879540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 8117396148228301717546) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 7047258181) (lf 3309875)) (node (node (lf 1140973575) (lf 1044925280483532836) (lf 1140973575) (lf 1140973575)) (lf 136902151184537) (lf 1957999) (lf 3506545)) (node (node (lf 10268876937) (lf 8560036922513145774088) (lf 10268876937) (lf 10268876937)) (lf 57729259987013) (lf 9150697582724241866934) (lf 819738698689347608)) (node (node (lf 303139) (lf 8707809040083765051412) (lf 303139) (lf 303139)) (lf 2039961) (lf 2056383) (lf 1135007169977434152))) (node (node (node (lf 13221798021) (lf 1116998268757803072) (lf 13221798021) (lf 13221798021)) (node (lf 12148170917) (lf 9002920932959310135346) (lf 12148170917) (lf 12148170917)) (lf 16443547813) (lf 3342661)) (node (node (lf 10134659219) (lf 909828286174543928) (lf 10134659219) (lf 10134659219)) (lf 16980123835) (lf 1657395039200723048) (lf 3359103)) (node (node (lf 1286173) (lf 8117450172732132589576) (lf 1286173) (lf 1286173)) (lf 182525104832580) (lf 16712016057) (lf 819738699897421848)) (node (node (lf 1368103) (lf 9002776810074652622884) (lf 1368103) (lf 1368103)) (lf 8389369947) (lf 17249050849) (lf 136347495497768))) (node (node (node (lf 22541129293829) (lf 8265105228598277226574) (lf 22541129293829) (lf 22541129293829)) (node (lf 135801968320663) (lf 8117477220718175928376) (lf 135801968320663) (lf 135801968320663)) (lf 66528037642281) (lf 3277139)) (node (node (lf 86321931657349) (lf 1044946171204460618) (lf 86321931657349) (lf 86321931657349)) (lf 1564859) (lf 16846315731) (lf 1008889885857349648)) (node (node (lf 221199) (lf 7305649324896429572116) (lf 221199) (lf 221199)) (lf 12470512453668972421186) (lf 16846119099) (lf 85766739132444)) (node (node (lf 57728185999397) (lf 8117450188125295378468) (lf 57728185999397) (lf 57728185999397)) (lf 794719) (lf 3440913) (lf 9150395804158429397038))) (node (node (node (lf 1269899) (lf 738671709124853780) (lf 1269899) (lf 1269899)) (node (lf 66524279136281) (lf 8707908146763358076998) (lf 66524279136281) (lf 66524279136281)) (lf 15906726059) (lf 3473761)) (node (node (lf 13745439023113) (lf 8559955857719852957704) (lf 13745439023113) (lf 13745439023113)) (lf 1663171) (lf 16712114405) (lf 1080962874132037648)) (node (node (lf 2214830097) (lf 9002812830075578630164) (lf 2214830097) (lf 2214830097)) (lf 1098999269451923604) (lf 16980484317) (lf 819754091852234792)) (node (node (lf 11745452199) (lf 9003001990056021557284) (lf 11745452199) (lf 11745452199)) (lf 1843361) (lf 3490077) (lf 1008905279020531764))))))
set_option maxRecDepth 524288 in
private def p15923 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x186630c86bc8d0f2b740a3416582ca1a1a34ec20b0fbd1a6e05884bd0bcb1794350468f802a01b2341c033155919de2d583c907e5138e0f282ac8197032c271822085ff10a45624149806e0522043c2ff010d194e2118aba8c7b009c31e46358aa22b3216dc2db15e916d65748824865706a4572431185aa16d217ac3e115b506ae17a868e833f067c56440c1835603020fdc2db03f50bde17b832a86170bd418541c385ea0c420d0c1a1038507060d081c083fb0b6c0fe42a985ae0aa20d8c19f03610ba616a82e885cf0b54173436385f20d8a186c2f506190c3e17a830e86270bd4189435f85f20d7a1b0c2f906c10e961f083a4868b0f941a246338c6a18ca30cc6350c31179631a85e482cb1a0c0b245ff8d0617fa313c6830ca5178e34185e28bef1a0c2fb46118c4e18422ecc6270bb1002633b80088ceb19dc33a46618cee1982349c69d0d35195e34e86568c2f1a7430b46678d5e199a345c6bb0d71194635d86508c4b1aec31246158d761852303c6c10c0d173636085cc8cdf1b0433746658d82199232ac6c10ca9188e36086228d131a4c35246738d5219ca326c6a90c99181635a860487eb1ad41fa46598d6a19622c8c6c50b211a1e36185908c0f1afc2c844078d12101a302c687080d180e345840682cb181c0b245d38c0a05922e6c60302c900262e980088b93173400443f58b920022155c2d705550ab616b82ac87070f8c1c1438587c60e121a3c3e5068d0d9617c836487e70f7c1fa43f187be0fc20dbc3df07e506d61f481b6834f069c0da43f7831a0fda571c5b915292b7e17f8ae295b30bfc56c4acf85ae2b3a03ac1a700e92b5e17f8ade953f0fa456b436b80760bea1a9c3d7153d08261718208866b0fb41a941e9835607a20f6c1ab03d907ae0d581ea865f0bfc19a426985fe0cba131c2e104c5099e170826684370b8413441cf8352073a0e5c1a9039507be0d581ee835b06b410d421f835a087a180c30106d507260d481c886370bf418d438f87d60e3a130c2e104c109961708264844706b4111421d835a0872110c1ad04410c7617e831c86330bf418c431585fa0c5218bc2fd062d0cc617f833086670bfc19943b587d20ed21d9c3e907650ede1f483b6952f0bfc54b443b88762b42579c1ab15e500fe0d3803e95730b8455c4aaf80762aba587c4310a110b6605c81a505b20352586c67d0beb1abc2fa4b0b878a205a584c02b06052bae57583028827104c284466b8d0619aa310c6af0c4102a62f686a6814f02a4053801e86070bcc1814af996122be439182770f312be61468af896131d14410827b0f512c1e217846c8c0318d430043f987be0fe2582c44f08d92c0e25584a9082d2c0617080f304c12bfe33e86ad8d5e1ab2574cae915fe1c8413c871e95ff0a4413f879695d30a4c13e828f0e7911062208ae88b2b16542cd858095fb0bcc01580d315d60c0a412c82515f92b563a980610e2505be1ef85b907ea2b54175416782ce05bc0954825904a0a3413b879c904b1ec413d882495fb1d0439682750e91085e22b84530b4906960d2821695f706440954acd8b7a2b3257cc73f04ea1d1257bc43b0371175e33b85d695eb02840fe4af3891202340f74af18b4e13a42b64469883e11a230ec81b1026187440f463d864a107c18141bd834e06f20ddc6770c7900fe220803f03752bbe21f85088bdb19dc2f641b5807206d20dec03903792bb621b857d0a112bae31f85ef8c4e17ba574c03f03712b9e20884130ac12b96217844f0131167e2cf859d0b36071c1348177041118762d48549091e0efc2b784bd0d721aec34b45b58b5a0ba21fbc3df0b6a0fda16cc2d90bcd021e104808701560cc216cc6b50c39093e16c824e952b0b5454a4ae3827204dc197461b8d82186a570c67b0bf71aec2fd40998aa2153c20b4095812a003404c41cd8352073256fc08306612b760af80b095b704c41d24ad981060cca56bc55706d20ed256ac6310d031a0c3404ad3886a2b4601c81b8959f153409982aa8abb0b7c2ae8acd89521692565c3e905be157c2d24ac9884206c2034c0690d6f182c2eac6b70ba92b1e0178090958b18dc18145558aaa1692561c157012d2b062de85808be3199436085f0957f172c31b4abd899215fe2bf8498957715a4277414f805e024a0a4c08f0292053c0bd440f881e102c0f645d18ba21a942774ab98a3a03e4132411b80fe0054006807d00de044608d811102f52ade05d80d4956b0be426780bb06c92ace06a85eb8c1a1a4c2f54ab181d61434086852d0a7717dc34186b0836f154c1da4075886a06da039c075001601ca298c5310a761692553c2ff0912023419840c1810207fc0f640bf818202fc0bd46138c3a1ad4351447588ea184a4dbc3ed096a0d4a325c6b50c95190621f8aa68b97172c32044758d6a1a32239c47508e626da07ac0f502f5197e2e8865e8d1f111c18745cf8b9e1a3a557c43305f5190e2e78642860f10d40dc42fb85f60c1a556c1a703692aae30b869d0bf906e60d381b895531ad43094aa7834e06f2552c18907be01841fb8aa3816a178633f849d8d3a178224cc49d08161262550c0f101de007a54fc55302720ed254ec0a101652a6e24a834085d70b541754a9995320a1413682810f392a6654c882504de1ec254cc27305121e5a54bc13702720cca54ac18f05d1) (q (ReplayFast.packedGroup 6 0xfd42f34b4986920d625a3c00f0032024a5a2c01501252d0e09f8094966300bc598436387c60d8a5a0c52509d92cfe007809180320242323c44708cd17462e88646967b104424d4669801606e232bc6570cd100c6018811f00dd2cee2cc85a31673140c2a0427784ee1dfa59bc525007d1ade014810303ba1ada284c4150a111c06016870103612cd6208833096670d8c32fc65f0c8d172632185c8833f00a41198103033d2cc60378b2f802a0242596c349154d0c2e223830a96570e1c594c04f06352c9e2638498887f10fc0dc4b2585be0b8c58c4b2385c60b741064b2181a602a4276419f81a617ac0cf4b1f8646111c0e1c04503852c7601480d30bd606c2572c02d15c92c6e344860c963302040f44b178bc22bd213bc27704ea09ec39942778e3a09dc3c14641806619023f4c04d0391138627087e8962b0fec1ab46b780d61adc0d8413b8276157c1da41f383e60ba2589c12f1623152c1554b0d8a36086a585c18d10192bd60c683f8855b079c1564ae981d614341c142bf87960afa572c42d06052b7625084bc95b711743ee438f81f20e3a566c50d0a55031606480c502f51ce62d881890e712b260c385ad05060ba234ac22d12dd1896312862a88e3181c34a446f88de1024238468782fe178c2ff8686958b178405845d38ba602c20d0c04303412aee031810c9557121c0f74145819e05f40a24677830619da551c5490add2a6e180837e8d7316ac35c45f38be605020b7c16f028d0afe097854b057e051a301c5cf0c7101b6301806c904b17d431682e8903f10fc0de42db83da07a424482da881f2ab40de800d081d206e2f083ea902f0bac0a388138bfe18c2406c0a301611c063808302900f10d42364135826a04dc00f45d3893a174a34ac6950979200e2d683408fef0e7403947ed8caa0d123f4c4dd0b490fae05080b0855b04bc2a582ac81eb0fac07a47df8d1618aa1a0c18b06811e4606f80d9003d1dae03180b28e730fe4586810c8e03184431f46c3816a17841fc46bf82ee04aa1d2c54d06520e92350c2e90c031a940864511814a0d1a076c51101da0e122fec03701210d0617581f301610b6e09d83b6857f15bc0b7c6010d7900fe16d803f102e05bc16586c282df0b6c01f881706821dac0c183c702de1fdc15f820b0fda1c043ef812f0142051c2fe80b089ef13dc2c042db807e205c40f82db0fee1a760c783c502dd1736079826687e701340e642db807e205c40f8701031a0b6c3b582bd0fda152c2d583c5092a1ae216dc03f102e04b60c685ab07920fcc33d867f0bf61274343403f86821e4401f812d0b9a1fdc2e183e706aa1c04401880700ca062c05180b30bb6127430d86550c5e0b9c175827503a216143f482db068a0d1c17087df06520c242578813101a154c28e85a48b9b04b4165876b057e1fb409782d706821e441aa87011006201c0bf806507ca028c05a85db0b9a0e741c886bf0e7104b6096881e873304a4039412d86821e441aa87011006201c03280a3025a1fdc2d6818b073104b63c883410e02200c1aa8807014604b43b58065057a1fb424a80af0bba18540fa81e70d39189e075810c825b01941e5817f015a17742fd8651028e04b4098812f10261fb42af86268d0316b4175462795360c9c1e783b68c3b04e41db44c188b20c6a1a0c81b0f22200c230834109821dac16587f7092612ec35086331546062c38044c18f22206c4018461092612ec34f85e30e0205fc41244bb8982161425d43418f22206c4018461103e16a424784c10d3e1a5c34086270d160d043b5861d102e0f141f9856f031e152c3fb82bd0fd9187640187911036118440f848f0b52130434f85e3073a1ce40338701030a02d21a0c81b103e123c2d483cb0ade150c2c5854b0c3a1fb409d8341064e0edc1e7881703060fca551c5b705d50e6617580b303e7178c318403f8f2200fc0f982cb0fee0e6440b86c38fee1b060c785b905d6185e318868107f10e6630b881b06aa200c380880700ca062c05180b50bb6127432a862f0d820bac39c858507320d1c184880c8c2f124c2db870103160fde17581f70c2e18ba0f9c76b0d86205c1e3876b0d86205c0c1803f0e0205bc3fb82bf03e61fb440d812f07ee2b840a341f3857e082c3f687df025e079c0a38aab03e52a7624e80b28d271a4c25f4a95825e051a04bc083012d1b0e1ce86c2904b019405a46c58c661a82361c76b007e1e4439c870100c205f405a85dd093a185431786c10fee0afc3f681f303ee079c3ef820b0926206a2f9c5fb0be51b0614682e6807f207c01f8b0b1006207c1ce87910e72019c38081850d851a962fb8630807f200c40f8791007e205c2d5870100ca1aa2342c60300e100fe1ce8739103e1e4401f88170b5606241f986850c661a943fb828d15291a9640f803f102e16ac39c818910060fcc33f849d0cf61a2c3c880670d8a0af43f6854b0ade124440d820b0e022a743ef403f90061e4439c80670d8a01cc352803f037a01d4556840900161b02362c791103e1dac401870100ca05fc361c0b50bba185424a81f68bcb179405946c187f624fc4a6831f128a0e4418d41fd894e07f22fec49d0bf918ee32f863a8d7f03ac40646bb8cce0e0a35cc3f30d6b15bc345867a8d5f018405a46a9831a2a8c1f946038092012c0bd40098012180a352c1571221) (ReplayFast.packedGroup 6 0x2bf63d487bf05221c8a540c9d503e22882034c4210646011403441d783ae25440ec892083af078c0eb8a169237246c50b8a0103a6254248dc91b122a0754490491b83c2246a411c84304fa208a508c7af0f3609e43ea49b1864a0c84540491d923a24440ea894c935f27ec0ed89ae923f10a457e491b9366076c50049059362246c489890503b2242a48dc91b03be074448f491b923624e24d8ca1103c6075c0ee89b0942328444d681db13a928460f081d314212f4e212841f140129de2108427085a29da504c4530399246e0ea891a940f284c0f88a06923324a40ea89189377133c27741478306051a4d5c7a901d21eea0d8c1b103b607844d541b19376074c5044069804a01a40d84923924607c44854a1d943a07c44e744bf88ba12fa27ec4fd0a812e262d88aff17112ec61e98580959b1acc5d8438f81960e3a29dc0eb0a762b325e8c4e90b4e062c14283110d662b32371c18702fa1b8a529c18f07f10f461e885808b3b24f41908a528897038457d4047808e112a27bc59d0b2e13da5e7c31f0c8d2f362db82e89797259c11889ca979308bc4be4bc78b66254a5e2c83d10b20a443a84bc388a20c52232c0eb08c92ef62d985b710b1204e2828b8a828306045de8813028129f653e832114e901fe03f807d02f5023e01d808e8907120c0f64bc1811205ea06dcaa101b6007a5dfc48303d50f56335863086d30f541b44bbd83020ba206dc0db02552d4e141803e95930a4456484e916a52e4e1ae8ae8821b0614086436986d22e7a232c187019e11924efc27913bd27a64f4832113c12bc6286852c87e316ac1f8452b89d216c429543f1878a0fc2295c3f10cfa19ec356868b0a5616245784147828e06da350c0eb0d412b86356868b139313a44e44aa381762aca30ec68b15450f5e1eb861c821b018c086495f8b620fe207cc0f90435245e2f885f306460d9a0c4c189030a1bca2f8cb9312be17c4501414795c2051a1b3c367122d27262b585890a5517c61188239139104360758bbb0be2043225cc5af09712eee0758bba952b060c54a4109819e04225ddc309172b14341c246ab8d161aaa4afcb9312c917ce5ca895e821305f42f9810893b70c9419189da817f02fc07d453b8a760432225c44b06252ee607c8266976f00b40d84a7f92a229dc1908a7e8563031c1584bb5932a0c8c4d24baf8a7e2eba0b7c13102de2a8a47bc53f08dd0416067810486cf06bc47b8903045a24c2087c3670275042e087815902152eae02a81ce96bb09045ae49ed94d224ec1928a50853f11bc14f80728d43061c35049c58462255a4afc9ed12be08c44e24ba980fe2eaa4eec9dd13e6278c19b89fc88eb01640e64467848a14e4153444980aa2ea2021c449008611d4233491791ee245a4a9c2e90d6614b24a4c4e91599250e4a48953063e250a5d9c05707160c6a158c2b104412ec62d384e90a552ebe29c8442975b16c40c483f8965f002c5974bab8296023a048c03701212ea612a81ce970b28045c289148d1f00343474ba7856a07ba5c2c32313d52e0e184838481d3063c0744ae382ae0252537c3dd0129185e191832514dd03a62dc861715c502460aa809101d10c06062830093bf143c29649dd9706277c19d89dc97070ce419e89ee95ff2bfc1fc44b9897214b435686989697020404940d5969603525c0c4950fb50d2e1a58ad685ff02e45c242f385e60bfa357c17f0d5d2d0620e8b40848f108c123408785c6021a58dc42116352df60148b80886f10dc5be4555883e2e0a1d2c2df0aa904ce09983a4974b062c1f541a183b6068231ec1810d010fa6179863c860f00cc183435387d20d4a5d1c4310a6e2c125d0c3d506ce2e7e09c83b4973b08cc11b89169737015c18b4b9988a20c625cbc05302f52e565ca822f045a265a5cac979047228f25c9cb93148a08e44bd4b93845e08b44d34b9189c208825c7c18702110bf60d482fd08b2026236ac1810316061c36a44bd892216a425e4b8d810207ba5c5c5970b3a16020a3c183028d2e262d88acc970f00a411c80a8970b13440d24b83863e2c2211ec23d043d2ace0148ab303612e0611981b08afb10dc576857d082a125a5bfc02f009b013403846b78a061ffa320c2ed0545067e0f084210466067c00286b6849309243204b7d8afa125a5bdc1550bf92de601981b8963707840d845e9963606c22eac5d50bd12dde0268b7089d702040f64465904a042221fc039087d091e2b484ea8383119431c40438892010c0ed81c0807b00f41238aac96eb11fc0f74b7385da084a232c5cf08c92dc6017806e8153133c0548ab695630a4c5584b6f881607ba59ec409167910e621c836a96db10541804b6b89b208823efc7df0ad502a605484ee87db0f9c1f683568d270ba4349862e96d30c5c18a800b08120bea5b3c2390361130602c84c08aab16f42aa4b658a7e11b2484c4c9093123de47b822f046223d247bc8f704722422330c6590bcd187e330861e8cbf197c1af4b6385da0b425b0c47d06612d7e20881cc824f049c08c817a96bb0abc1104b5b888e0c8c022830e834311240d04b598cc617bc069438f8a3a0e3a5abc40b08120d2418c8b55802a0cc25a9c6b30a55205e0c08816893715f424d4365817a134c1b2449b886e11f424d46b38c661aca5a8c5b30a561acc5a7c63305d12d362d982e89697))) (q (q (ReplayFast.packedGroup 6 0xfb403f44d787da135a0fec3ed03f91a161f6868493b70fb44ed411187da04421d2c3ed074913861f684e0818b0fb4062463587da18d210bc3ed042d15761f6855c8b4b0fb42d2417b87da05ea180c3ed09ae0c0218cc3ed00ae0c62595c44d16552d7626c8b5c8e030c940f08700968b047c5bb4b1d963a0a1c1408744963b1c8c14187a896070b2c1094ae1889e11aa197cb6d065d2b3620883f293c300ac570497588ba11843b14811805e2d1403847ed873e11ba35cc7d709d21f522f2c00b168902b60c280ac874f0e9c4f04501979608e45e4406d805e01b227ac50109ea105a0adc2370206056a2cbc3c5077e20422c2c495031a1ae210dcb1d043515b611c897480af015c5cb416f878605ba25fc0a303160d0419480b10b0a1fb42ed4009808a0022069c5ad0ad90006000800501a50c262d085970a8102b605180eb00c60c240564451830a018c2f284be826f114409b44f1850a2b341884013802613c2279c01309e5156e009855a876f004c1db45578026155a09ac0130269036600980d881b7004c06d4aa180262c0a195c0130655026600980989233004c550401f8026007a20bc013082d241e1ca851e836306c448c8906940f0bb410649ad940e26b2590c0f9054905d60b98174959316bc5904a538aa62ec2232c5b308c928962dc8a528dbf0a645f0446d884228920c7c18f0dbd023e041808e87cf0f9c2364a5981021c6a053c0130022029a4e4c5a713911196148846493c716b4564406983c201a24efc5b313bd272e4b382291395271605181f28ccb284c53481d513ad16de147845f0b6d160e05188028ae70a344e2410b819e01840854109851604222b8c5a9092215aa29ac1f114d112c62588208868f15cc2c1857086130c2432a8665068e16345c141498a5e14d42d2411b8062046c025804902911a4e26089e30b99116e289845a806b00d403845b78b6e1a4a524c323149118be24e862f05cd24d649a831f1271289e190832514b1248e491893a89fb16ec27e4547864a289a2a2c51704cd101e2a38545080d205e09883c1102d2d860518340928b063440dc81b12bd24fe49f8945063e2532589c3dd06fd25b62d9829105d1174620e85d10355255e4ab896d045e25ca30ec287052600fa2b6c2e90c56125430e40ad8bb602b2288c3090a2115262a485ad0ad918963128b1282eb05d42d24b298992084a562c42d176d098e28b826294ef2b140db490f8b5e117c4874a6d8bc602ba00ec32314d9004e00e8013012526de05589b693cb0d245b049e388aa147459449e187560dfa26fc4df13c91e5e14182710f2d26be14587828a13140422144f98816142220dca77135e278c20d89e089e313c427c841697cb1f64145878e8e0310b43804be384fa1f924afc18d12bd2bae0798baa95c32bac06840f98a3a03e24f2cae113c92f860cb8b988cbf197c58f448986922e6a0f6c485074e0cca046c08d091207b25abc4cb08dd2cd65ab834905f6002c0068b3506312e1e00a800d00e12d7e1a48318964314345c3438f871e2ae235cc3c50d71088e270822282b7133c05d8b20818308140e640b583fe2d7c06040af815e056c05a4bdf8b5a04c41e188168c07180c1f44bc183d202145e04825830e20920d2c0bd034902fe05f817a95c306bc26f8a39045a2642433c493092a219a4ddc409063511b617185c3095e1692219c433089a11b236fc18703161b7a21ec43d06d517a621585e913752aae2d68285062218b4570862a8d7b082c1ac46b38e561d84067878e89e713fc27984168ab700bc55542eb85d615aa1dbc557082e0cb41db42eb8d7a18cc17545298d6614a22abc5570ab6105a31dc4290c752f7655d889c88f30f941f0807b08f20bda5edc36f10ed2f661c388da97af020c0a74bd581062dea5cac08301250bce18585cb05e52aee11c882a8c770c0c31d8ab08cc3198455b4ab1899e0f841f1835e9557020c00f430b87ca0f8c1854a2583be2df2511c63b13d30f841f180bb06c1069626981a4809b00cc02649db85c2145c2d2490f830a0184558405980b2243a00dc5150a810046008801b0125137e26f8239045e25da492ca23144a0c8c492490d921a276c4f449c38dce018c38e49138e6a018437e490f88b20c62486c913121a0c7c487495d80ce019436c471b856e2aaa26fc95d0462270a26dc75f00c21c6a26bc4df09b6169226ac239156501d6121807483fb135c26a85a4814b02940fe4a5d85d2058431685f50f2111fe23f8b8c83e7062c0f949c5831601840f9c1f3016526d60758b948f23061455d459d938a26d209bc4550b49037e2ce8a5c81b3037c06c82e3014e05ec09b879097a711743c747b78f6e1f02029c053062d2f460c582ea897f16bc25f4bb983e602c2355c6ab0ad52e66079812a970f117429647b78f0a1edc3df86eb17a21ea224bc04f00e105be0bf816e88f711ec24b4b1d81e60a9a58dc42d01af02ec58e40d181ae000c068429f853e084a50ac42b170d26be2168bd28dc706143714511894e1442415c02516350da62ab836887af154c1eb48298a3a2ee223ac45908e90d2e240834a90432f54414827d051e2082414c82904ea20fa1a7c34f17311a9635282e68eaf0a3c3ab44b988be12e2411c82304ea0a3c415491d923a26bc0f081d31429114e22981ca97ab1ea43df82790f31) (ReplayFast.packedGroup 6 0x29345328937141e107c02149cf8fae03a43d94795949e24cc0218a0c8513273c144833d0f29273e5288a67066e29824d6c8ff00722e5a091ca5b14d2294449d812313ad24f6491804313590e3652c82010b4a0e343bf474196321ad615e809484ef09dc3a086b487e312542a583f091f32874528461f949e24cc0f089ce83b724ec50981db14d10a26526833b14950a1649e823911f10a06140828d0c3d0a0636d828f0dc109de14086b484eb0a243d48785050a1efa136c27504da09da4fac7d50f5e0a143c648fd8a06207a15bc21709e9099e02c826683d7082c2e282bd056e07ac5df88fc938f2c5c585479985e20adc2d242738f7e1e64139878488ab151c0f886168513039441f82890fdd099e41483151736115413347e7896a1f9a3f2c31b002a1f92421c3570fcf02ac10447e597ce0c6a3cbc6d70dee0a44374473f858e025239ec1ff041a0aec0f5884303d11cc620f842514d11c7e248875a8bab055404a44838baa03420b7c4910b5205ba140c2810e5a09cc38f428185161cf2136c79704d909ee101848284eb0a0413d873304ea1cc213dc28d04f61f92138c495103909be3f3827104de0a1c39f4571938e18743a982890e6912f62b884bc93ab124425d45718b1615c24e3c9c70f7d26fe49b8569127509c639182710f31255e3c686c10f051f9e3f3873504f61e12416c0c304411d0630e82890e8116764ab859d045a08e450d43bd908220ec1de88388eff05440a5817a8917168424544138812104a35ac03f13aa00fc3bf827f0e39030e06186b48b4709ec416426d8e3e09b439045998b4616642a0459d8b3a26fa4eac2931541271e3c2828b0e45261e4c389d5045a28ba3cbc2870f2d25860e3845a843b25844fa8231138d031e06380c315320872518c03f14621e1422f88009463118c5e9479d89020cca3a0c26f0e811cf630e82710f390a06143828104de1cf24e4c5bb0a8112062408a308fbf1ab434589c886cb1f7c58e83650fdd26be3a48be3135e0a445a949af935e1ec24c9c99305412aae4ed898e954309f43984a5788ba1e9a4bac411081611aa47ec8fd0b491dd64ba877508c61d823abc75715f92716573821689b316cc26c47478f560a4439246a18b5a27120e0c41f03820c0a26cc2910d41034e1df80d281b3064406c423d89b208f2225c0f30895115e22b85a48e1318745f2404383b6010a30fc2930e110516097814486cb0a3439a41a586ca187c0d242658e8e295a130c2650352098252fc745019e1db2421c411002a07323a3c747051a0a4c4214a578f5e1f5414887288fbf2c743c247a1949a295c19089368f2b0ce452f46b5818e05ea13cc7a10f2a09e43d343118b5a1f7c18843f1878a16ac35a83f09027061c55544f596120732072c281051e00fa06ec5171671007e06e80e5003d13ce25584f285630b841588b00861312a425584f5061113de40984f6842f2c8c10b44f789ee2a823abc7570e8a0a3c3a943a987520dfa5f9c93714ca07844e947498c3a2fcc14082890e912fce01f8293051e1cca54cc2df02f50fb654c83ec97e31ecc3ee82910e5d056e011815a97df055c04b475785260a3441f4487890e16923a3c7570e8d2fb63eb86c10f652fae42b86c1108119a618a8317081219a25f1c71d0e420a143964ba78f261cbc14587dc97071ea436087ba87db0fb401f828f17c517ce3cf87b304f21f72132c51904c902260448ba689af1bdc03187be82f307f426b416d82da05e409544df81060cd21b3c5f309be0c841b34b1b82062c6a169c55305a515662ae85588c27184c329448b8b36122a493c92717050ade24382b68917122c28c4a7f82a229fa036c02f175201b25f4c253043d2f9e0058092856f0adc0f54be190821fbc274883e93b3015c18d41c9961207224e0c9d9138208c44ad4b8189262e0228fc9d70a3e262227ec517052e13f24c9c5bb13b5263e10b81ce8ab3156420b498d8b4e05ba47fc039169502fe1ff83fb072202fa26bc4d706fd004e009830891fb104420a48fb91f6263c47f8321132523ee47d8325063e23f247dc8fb0646263228cc51b0a32105a53fcb47012603ec03f4a31890a169228fc22d1461105620a851e928f273c4ea831f13a1031626f8367064a17c205fc17b017e03ec062837e92830e341d042cf871a169215ac2b5059d24a615a808916e9249e15a817a8af715dc2bd85a48a7b14cc29e85a489d713ac2058ad0924b0e242d2461794fe185c4a0831f128d151e49289290a8e249a494c31f064224a21c5c38b01f5164e2cd85930a8105360a9814d02f5180e01d8b4a89ab02ec26a41238842180c32341158246045403f4bcb822e04940bd4bc980fe024a5e0c13502f52d9e04c8580885710ac0148b66904f20ec13c8826976f138410f43af875e05d235fc16b0d7d0b8617080f302f5112e14a844a9763169402b834e972f029c1044b9183fe0232584c05500a205ea23dc04503c60c8c081802300d50a7e265829e885f10a458442ff84620bfa1dac08902f504160c0828302090cc6249849510b509a61988269090a0ed2195c42f065611ea1f6ca990efe00fc13c878280af0fb402b406d87da01b209bc3ed026d046e1f6811a82930fb40a440bf87da02fa298c3ed0a61049e1f6812697070fb45e0422387da088a5b6c3ed172103661f680d880ff)) (q (ReplayFast.packedGroup 6 0x2b5c16282cb093615dc5ba8355069a1794591817b0b4a0e7405f825f010e0842279c2bb027913be165849889c31ffc40287350dfa1e142d583c51549137633f8161153912ce07587908947061c286829116a1114605084a308a112c632b851083e7061403185b3052229740f940c784a6031a13dc71b04f512ae165820c895311f421b448b8c4a18f2244c50714a5121e2f080ae881f11345af433383fe1cf42074017801e005c038414382fe050a17dc9bb05f50c761998a8e859f0e445b442b187fa0b3a140c281091507160e2820c82eb20142478800826f04dc18d40f981f22c3418e408b866a022c1588174868f1dd43af877308be1dc20fac3470c3207d2242cb5915690ec650f89d303e2299a199c9fb03e228aa07bc0f717e50ac61d8833285330a6458085cd09ba0ac21d6c237166d0cbe26082090fce2f0a064c0c901160eb4197426196022b341304483964605ea0a9c09502a62f220d6c1ad176d116e2648b72883f1b5438c4315883e0c5222bc3df07c60f9442f4453895e282220fc5970776205216fc2df0fe9072e0e5845315ce115a07bc0f7129a077c48843b5965e0ed220bc4b312c10fc626588f687ab208c508427b84f6169216fc18d0df506b616f81ac876b004459f855a86cb015c1b243b3863e24b21cbc76d078220e21c6c39115350e2e241806a8197032c1bf41c5838a0a8a10dc21b05450d9e4e281cc86cb0e5c18b432d87aa26d218ccadb0fb509e613c8bcc862b165c40c42dd82720eca13cc6c50975031e063821e83d713043f341b981c62bea06cc1c501e6036457d416d890a2b5a07bc1dd03c627ea07ac23701df250c4d88a71064629e206dc00f00322dbc0dc40c5892a1f0200ac0c5073e0052062c4c9012a00540718015012a06445cc80db018a0b2c1f68015012a1afc06282cb02ae0b141448af305b5036e04a82cd018b005404a80e3002a02540c88b9905ba036c1f68015012a06440b384cb01ee1afc57d816d01ea132406d8b9901de082c15e81eb034e06b44828223173627641aa8413018a283a06dc015012a064426586bf15f605b40b380f5058e0b0416e80f1173200441ce82790072036c0418357095a0cd44ec840915a10b7600a80f7012a05b40c881670d7e03d457d84cb024612244ec8b3d15c60a2207bc4c9012a00540718015012a06442658b9901ee0b740d3890504e50b7607b8015012a06445cc82c1058e0e745f58a13104e215213cc905142209e42f940f7802a025457d819102ce03bc0b686bf01ea132c16e80f7034e24143db40f78b8a130c07b42dd802a025409f84cb044a0b1c07e839d127a29444c4873113c109e61f8827885b70834261820885030cb428c42778b622bfc2d8852684df0d4418c4263892a13ba0ccc1991731086648c8afa810b02141da41138226062603f85fc802b132400a415b8a4a10740ad40df862a0c5c2088b54802b037c1cd801481bf00545a3809509860d540c480df0996086410685b5135e26b413389050c2e12541668bf08433082c16382bd034e09dc58c82670445062600a835501be132c2e18b47012a00442618b23031208341b28af90eae26b413185450a2e099c28484e1043205dc22d8417090e12c20c4c2c7057a15c41378b6d04c5037e26480150736037a091c779144e24d206fc4c3002a0fec1ff835509962c8c04a8b470246037c10689ad05122b5c5538adf08220c6411140df899627b45a38095002a0fec1ff83550b862c8c16382cb057a052c0aa81a716da24141448ad7082213e418c80df06ce1e842b4879282472d1c04a84c3002a0fec1ff83550996170c59184b701ee08340fc841f0512020c56b8adf0126104401c8319120a106c091833d0f2903de16382cb057a05540d38b6d120a1e143e084950a3d037614087968037141c560401581ba005426581890b82004407b4015802a037413684c904160b7400a80dd09860e2c0d381890996164c13785c10a82144c00d85c101222b8c47f87e5168e05e400682db04450e2e06e801505ba082c17784c30312132c21f852f0f320b7404a8b47029609bc1ab822306a2015c1c5877e8447185c2a381f11219005606e84cb03121704008801501ef098c2a2851701ee15045b5855d056613cc4ed408d95b20a2200ac4c9011a037426581890b820052046c4c90996062404685c100262c8c0a4854115c616520a4c5750291023626589051086082c571809505120af404683570692273c4a3854703e227b200ac095168e00e440f80930036166400a808301f60e341444013802212a4255801281bb132c0c485c101ba132c0c48b3b0445174626785d094271b041f8882e939f1f043dd83f10f4524f624a8bea91ff025440dc093002a29fa111c73f041a0624265881b00220c242e082229087210c4e74223812a2d1c1608155044626b41254843935612544f642eb8b5a0baa40dc503031112062408ad882f30e4c0bc8a9a89bf01f426f4487964a121c5c64779949e2924499438d82a601fa0c4c4c303120e3410688ff10850e360c4873f034d06260c483a1105216d439f8276831313242658905096e106c1c6892311f21d04192893d03f206223a0ca8114d1062639187bb0dd61efc3bc818910350e3626184cd07422c8c3a0820d071a02523a0c20b0e81283e01f8a0d8f1a1b9c4a28776883f) (ReplayFast.packedGroup 6 0x2c8c0bc43b596460ed2025cb23009508865918220810b2c8c042436596460d920bdcb2302f509ee591827a826f2c8c09b41539646054a27acb2309e9141e59188fe83972c8c0e5414996460522240cb2309010536591814c89e72c8c5e442b796460ada277cb23105913ae591879c81872c8c06144dd96461dfa26dcb231555131e591857a89732c8c4ec406d964601b225acb23131d12c6591853c83932c8c0e4449b96462c22180cb230601015e5918056824f2c8c093449796462db203fcb2300fd07f659181fc890b2c8c342447f964618d223ecb230b4911d6105847488f7089c119897b12ee0c7c4bc445b846a00d2227c1850ed510b65918530884f166c2ac4425964606445e040df8692037a211c357068a0cd220fc03b17290456265811480ab2c8c02a426188c609821fac29309710eee145894885f70bec1dd4329904a2e3a0bec17d0dc6107a0e1cb3303850596081832881ff0be405d80d480ef040407f81648083010403b83f486330c643e0440f8176121216cc4d105b106060c08b4c87e7136c37243e785da29a21e8c4b1177509061208b6a85eb2b8c17a431d81022b0a17ac3d1035e0bd419c833b091a29d4301831c81a32d0c06843d185ea0ce419d8ae314ea11044fd434589860d6a17ac09505ea29cc19e8157150d0bd617a837b13310bd617a844113e10bd604a8373150e04fc17a837915110bd62b48a1506de2a12131c2390846133c55a86590d46098a089cb2302250a660cb829882372c8c08d40c18b7e0bd2028c0510181042e143810a83132c8c0c44329846e247a17ac55307a104c605181310652050c2fc86550cde0d142c582f4876f137439c438d900a1bf43b3898d0ff905f60be817f03021b6a199c2c709e504160c386a50209092e12585b10b6620ea125c8550b7220fa021c441049500d60218991006a26a419e8ae313450cae1a48b14822b10d45704035806a04520fcca9f076d010e22089690c0610e44b981f1135100d601a8969099226a41f3899100720e3201ac4c9135200d40f88972806b00d41958968806b0f9c4c880351206132c4d38325099226a421284b7066625ac02181f909d50f9e1f3860312e50f9e26489a9088207c44b443bb8126137c088c39d06ad00d601a8111132e06ee0178496806b179401a4111877625a44c88111134e108425b831f07ce06ec5e743e78222269c1dd896903be0e644c543b58106004401783b5009624640a643db801e02520ddc69103762b921ddc03315ee26a42208991071b0ce45ca899c865f020c01c8092865709bc4d481f112e6180c5718991067a268a025cb7116620124025814c82f313ec0bc405389821f9c029832e84ff1714105836684fb09f4397879f04fe1f7213ec27d0b461d6a13ec29304fa1d0a16dc2db04250b8e1dd83bf0fad0ac611f868284c316cc147895280ab07fc05a820d00a20154177892683a707741198b1a823b07445be402d823a282c15889cd005a07440e981d5146624c414f8a448223132c3f68072805b098451c826f148e0b8c005802f126200b419c8a3e805b0ac44e68261147200b41378a47084e044430781bb06060c941908a45081e28f2171c2b1139a09bc5238b4b03e2286a137c4c9022b09bc04a41118222291426582b1139a2abc51c842d022a291c0f88a1b01022dec4bf8b7d16e628ca08ac4cb012a2c0c5934111823a0ac44e6826114722b140888ae3022a290c19e8015012a291c137c4ef1651045657182ed14860cf45948a46822322e40888115029d044601782250562273445c8a3308da2ea44bf809116f601f40884261856227343018a1b03e210e4523411d823a2914227826103fe286c10388b904de291c2638b07065614c2137c2b103e2273208ec2b1139a0b8c498838d146617544bf810304662d0c1374113823a044a1c6c26103fe286c15889cd03e2116c523438981062792171c261005e081445c8b7717522f2a167c517139109be15889cd04de20aa130ca0714660b3c52282b1139a098449885d512fe11b430785d708f611d451e426187e62ddc3f48a07081203cc13042cf8996083a158c0390876291c57180931486020c19d8a3e854710d42268b64822b0454347426f8bd60342110c15104de1dfa10ec82908ea0e3a0b9c18f05d1003e1cd800e817f0b3c02c8014810f0cec0f8821c801f12ac1668b03001e0de440883550d7a021c10281730029021e581800f0aea0f9c40885e5168e0de425783550d7a0b8c3bf82b1073a03ec233825f0029003e04385bf07b60b342c082c50a9e003c05f81eb968e0882007c08707b616fc2c0854f0aa60b340aa8441155a003c1c640bf810e02fc1ed82c516060b8c2ca8635171a16fc2c083550aa6120416686bd0022132c2218b670b3e0a8c1f68288817f2c0c1aa82cf010e0f6c16282e30b2a18d45c685bf0b020ffc0aa855309020b3425786bd027e132c5a3814b017e0dac01d8b9707220e741b784191792206c12a89af03d6167428f81f107620cec10e41eb935e00fc491874103d60c8c2318a5513062a8c4e841eb8ff61fbc37e84bf0ff905ce1ce82a6817f00bc3424087810e13241ac408786aa021c2df82c5059615dc05f8173125208440bdc9b70fce12d449284c0817f0ffc23f8b23042226dc5d8838903d5021e1ff85bf08fa2a5c21c834b0106)))) (q (q (ReplayFast.packedGroup 6 0x4015811d06f2231444a804f00ea00bc01881290c9e221445d861108da233208ec02b06f221c208dc43f0055025e51183e8805f004403a802f012e2464563839d084a0d5a03ac04f16e1012e01583e107c60fa431b8aa90cb20d8403a80b7110608f412682510095037e380822501210006015837101be015c00088c9063e0c84473887701a223a419c88db069a0cf447240df8002015c00188c901be045646d833911d20254264815c81bf0004001808301be053c43b40df8002015c00188c9065e226c289830c811f14dc5ab404780561324254816280070dc4015400180ae000c01580bd000627a4331865b0bde190c02388a707ca0f8c06f88cd011e2d6c22380fd10e20c4c094804d000222ec119889481bf2e8c015408f808e229c1f288cd16b62ddc438404b83422202001c0030c6e172c32c89e901bd000e01583e507c20f8c02589e906c20d7c0038003000a1014200840306060c4c18f83210c8a193417b808f06fa21a2047c08f111e2224068834d0235012e32d86430096037e28c80470056037c08a8ba306fa220208ac88f168a22b206fc30d011e21a2025c65b0c86011c186802b0096037c43d8ba310d9037e025865b0c86011c06f8b7f1159037e0238b7f01a222bc19c833d11520d3406f40d181a200aa06fc02b008e2e8c45540d1898a25d421b40bd86fa2212047c37d005501d626980bd06c501be1ba802a80af0de4015404b863e0c2c2aa402b80562abc137849307c60dcc220836f00ae012c03788e711d2239444d833b1576236c1ff860880df124c55886630c2201d40378bdd11d501d6137849311462aec478406f8926133c01583e107c601bc19d889f1132197c59a88968097015c015836f06e6012c557826f09260f841f18893111e222c44684cf0676197c4448b35110d015e015836f06e6012c137849307c20f7c02b889311162234558856906761974047888880af00ac220805700ea00ac1b7844106e609bc24983e107be226c451889d156215a419d865d1132023e339808f027e0f3203ac02b06de0dcc137849301a223a403a88e481a308e401483e1062e103c09f80fd166101d6015836f0076124c19d806f172a236a037c3e104c5015e015826f09260f845ed887d04c621aa025c37b005709bc037802b00960cf45ea81528097012c037802b006e09bc4768339172a2372015c04b00de00ac249811d00ea053432c829f156209bc068833d00ad034613788ed11ca0ce406f88dc80eb012c037802b004e124c214805b04de179c304863707d20c0c19080d1048e0a7c03a88ed11d60ce408a82a305e6237203ac02b00de016c137833d066e23c403a88e1022a0bce00a8b48853f09bc46a833d11b1091e137831d1139034611c842b00ce034208ec26f02370cac446406f809609bc24983e107be233c465856900de19c408d406f892609bc467804b119615a41f083df00de046e5a183cc80df09bc467804b11960cec46386750d4e2f542498659156223242e5826f119e012c465833b118e00ac442806f01be2312037c3e507c601145ad8313119a11142018653048e08e42908807112900ae025826f0056233c465887106762f5c463402b809600ac43c826f009623b419c8bd711b900ae137811b067a21f41378493067a00ac4788b7f115e0334214829f118601bc46c80470c92184408e8307114501be0258b2b06fd00ae017849300560cf413782f311b2013c0378129118608dc1eb805791d2015c0a9432b867a224a18ec33d1145046e137833d1126046c43e4153866e23820a6c321061a2afc217411790f20cf443e409781060204293404b82ae025c0258377110a124c01c889504de233c1f0836d04c6232204bc04b06ee221424983e106da232455a865d0c9a0c744588479012e231a025c377070e012c08b8083065607b40a688690642221a0a6c34b04de124c1f0836d029a0c7c190887b10fa21dc2168ab504c6196c4358643086a011c582886c829b0cac137849307c2236422b8263112e00e45f7411780960e1c24983e1022e0ce443a8889064a237c1b688db04c62b4c44c411780960e1c58a826f10fa0c8419288d911e20d442268bb3029a0252025c02f0096045c0a9438787f60f8c1ef838700960e54425438787f609bc24983e307be0ed431d852f08ae0cac425848d070e0ce4474452f89260ed431d852f06da222a297c42f0c6e0db42e5830d10ed115e1b688d2876b009c0158868869b012c1da839d069a0d5a023c3e507c6011a1ffc5cb166a2c7c46943178cc22ac2064c0fd00e5015e1c38349062e115c06483ff00ad149e4588479118d12361f183df0c762f6442543d79562133c32c86a31681037e1c380de85e70c7c179430b957e0c2a0b1c48d012a057624c858f07c205740b1858707be003c1eb88650d361c5a28cc31f0615124e249826f11e5144e2e5863715c9124e24988a50a260ce419788e28a27124c452844111a10c361f283e3008a0c84186449389262344571833d11dd124e01d81f1169622d2240c25f04b2005220ac2cd135d09c62498270851b1d54146884088232b642088ad9082a1202288c18b177110960088351009e1092130c18b04c10afe2d482be8a13126c25a41d99382076401a822d00590766117856c810b021438d41d183b207440ef8a1683b328040ec89b282f3) (q (ReplayFast.packedGroup 6 0x246c0ef844912750006557844106f20dec21c836f06d610642068167027e0dcc05b840900022804547815d123607742248a6880032abc220837906f610e41b7836b083210340b3813f016e1024000891b03c2078c22489d680030be41b9837b027e0dac205841908720de42208003008e08941608b8d004a259c4fe88a1140a27ac4de80bb004602a42678ab7088e01140d185670aca070c2f3838b01aa0e04020860500f211dc0004025804a20ac304860d0c16172c34485cf154600d444889a1132a133c2f484ed088e011418786470ace159429184a100d5011e1b9837b02ee05a41b5840d08320dbc21c83790882030c5028a91006a011c05c8a6b045a031c01640c386e60dec1b5840b06de10e41bc84410186259c4fe802302b604bc176811916c604ec56c80d70746214c3a688390ace04041fb40c3827e05dc0b4836b081a106421c844109aa268405c850100ea030c10f8253025502e640283bf083e0b743fe40b7951a27e44cf8a8b1296067c11c81e114c62acc05b80b9148208ec5f44167807602540b1c15109e5057654980291349054e4a5890112aa00a44a7414f93260a9a0a6c97112c607c44d0413d8136144209bc1c90272072a097ca670052275a001c36b08122ecc0018094824304bc0908373130104860908989025e15fc09084c9131104be1378989130a04bc19e8980825f10e4095c98900762d2c4b781f10882256a090c33d15c6261208ec4dd0129046e08d80750509046e4858b9d11e9045e5d98002822b04e424140fd9606132c16680fd09f609ac16582cf04d903f6165841481f71d74373878f0f2605bc3c5405785ae04bc02b40f183162d42070c91b03e206c205ac0b50232137405a839d01a30d5c0558a06816b06441ce84cd0986001405a80e3072a0d5c40881b902ce1afc5cc80f101c2005426080d109be0cd410b841103da0eac1d381b50825038601d82fa81a32bac09540b5816a06ec1ca87e5098210241b58014816b0e741ab80e1058e089409f84c90986132c07e80050022137c408844b0d7e086419a8039007600541668b910446106c4108b8317d6187c24a89e11311007e243895e800f0f143e840058736007c0d384c9000e045c03f8baf0a6614fc2e08011073e0d5c1a284df140e082c4db800501a101fe01d8b9501260e6c03e8422800f045c2e084cb000e00ec1bc8093073604542a040079022179400a8453102200542e084c90996007c0d38b47012a179408b8521000e136c05a84fb0a8601fc10681cd057a11141cf837502aa090413f839b06e20b745ca802101f6088c27089cf050e1b743a785850ea903ee25b812309c2261c28f81c1143901fe2e08811002a179426d8b470416081408d81c707360e4c1cf80fb00fd046e26585c1000e13ec40880150bca136c00f84ff0b82004421382d0800f17942e080071022005200fc4cb0a06007c08b85c100220c241cd8357073e137c03985e50126001c01d8014803f0e6c2e080950bca0a7408b801106ae0d1426f820d0126007c4db803b0a7214cc25883a709d501fe26e8b3f033a120c03f82b905a604f208bc5e5072613040dd831b08120dac00a85c1022e0d3c23e82ed14b20b6c106817102d602ac1b28356822f166c28a8136822b168426f835681bf0bb411d8b2081a311f42ab84ea805300a406840d793e6266c068c42b0c1e17b43048659047217a455a83c3156d01d6119845a80df01bc24b801900ea030a04bc6e7073a1c740c280d10f1e082c3bb80a1012e1e1c25383eb0bb6186c0fd81e7057a1e0204bc09701a3003c3c984b7091e034425d839b1461034634f85e30dce0e7438e80af00c61e1205ec777141a1b9c3c28391073a1e2438e83d108a21e1c04bc3550f1d01de0bd835880eb08040f4406f84062efa000c00100ed01ae000847080af00042e9404f80021642025c0010c0d00c62bc857508f900be24d81ce805709ac1f68b990e91009e1cd8aec800f164c26d4005841a105c150400382960882000c00100061134015843108d6132c0014001800200ac00380010006034446c8aaf067a2312001c0010056000c002843d1189001608d80010006225c46b802f000a009c443812101bd009e000800311ae00bc0158097009d001e1ba88d4800b00ac1b880010006235c017811b112e234c002809717aa221a001c003009600c4017802b00ae001c46088e703a60df4447400780ae000c0258031005e0f9419281e100de00160f08325004e0f941f083e3022a0fa438086370c7e18e432586590bb2173c1b0835f000e0014202840300d60bdc234828b117d01be1a487b480af000c025802f023600ac44f889b012e0df443f404b8056015c02583711191012e02b88cd005e046c44a81e1084200c445d80470056015c05e40478466040c06b4031805e046c015803100ae233444a837d110a000c46489e90cc61844415822d116e011c5a388cf16ba07c4458403180de00c4475833d066e23c41c488de806300ac1be802f000600c404b804a8063046c44d826f11d20ce40f888db165a22ca017c02f00620e6403a4031800200c443781bb117900c6017803100eb0004439806f10f2045c19b838910e900c6000802b037600c41be8886806300c408d80010376225c015846d0c1219644f4804f86e2234a018c00111ae06ec43d402f8236) (ReplayFast.packedGroup 6 0x12c1068213004e2d1c1668091008201ae00282a68083054403680fd095e003c0008041002a081426e8941098e11fc046404b816a0252013c3530aa6084c2de837116521602003c095077201ec1df804b000e0b1c03f82bd073a01cc1c8839b008e064c0358369027200040d381eb012e02dc0138413161e0dc425c82dd010609a41aa82ed1702035c2b8851e816f13a4176802c80d7169c37887270f161ee43e4828b00d501fe1ce80e7012101ae0c284e900c614ea003c095009601ec1e2800706d201ac2ea826b058e1e3415e81a703d612541ad820b12121e943bd8b1903ce286403f89bc80d70b1c3c6836900d60af40d381eb092a0bb4484851e80d70b1c07180908097084c00280950096031403d83c500d609941ea8811089501ae03d83c5018a1eec0238095000e04e43d786f300d6026c06e819105c202da06ec7bb008e1ebc0f9872880d71ebc40186f280970ee404a807b078a031400387af0b5a1bcc0c5878d009616242a18b9f17420d7403584f1008d01ae3e587af0de60e7c5e887290c5a03ac35d404b818a01ec1e2800704261ebc2d682d50de601ac06e8bd10c6218a42f1804b0a1603b45d2877a81db17042578acb05a1037603d80c5078a1e343d786f303160372035c0c500f60f143c6800704261ebc379818b00d6037635c89f5092a0c42035c3c50f1a1bcc24a85c1093e16343d785ad03162f44175862d0c52188431183f7068208d4117815f02c2093c155879b00d61e92062c2130736011c1ce807b07220d5407680c501ba1d1c1ce80a310061c8405687ac81db1bac3d480d98b061ed2062c35507220e6c02385a7073a031436b86e90dda1bbc0c38bbb169e19b2062c355073a031439085830e4903161aa83910736011c03180c50f5613643e140c587220e6c023810d03e61eb203dc0950df2036403d87b30736011c1ce872f03e61f0203dc39b008e0e7439786f907221f043e7807b04d612cc08685f70f8e1ac41aa80c480f70e7439786f90f82018c03982c716ae2e9c03d893906aa0c6206cc6f90fae2fb41ad820b0efa25140028046813f05fc232809e818b2b243ed409f813e028c14880c50a1a1364316863101e22f1c031866701aa17444da40c1848a030206bc12308f6243205ac0b50425035633585e3070605840ac80b0819f121c0db40b783162d3431686ad0cce03a41ce80b70a1e277c13080cf064603b41ca87ca819f062c063c07d169902de0c58b4d0c62178c074879b00ca02ba03eca6d0c6100e604d815f09c6082200cc1a7012a0b3421d84410032069c12180950072024c0418157051100660d382430072024c03e8095058e2d2c16d804d087e17945688409039e083405b84c30106132c00280dd047e2ae43f284df0eae185c07782f5092a1494430875b015a218a006c00d003103160c3896c811705c404540c3878204c205ec1d10cc902e61418104816f06a406c4003835a097400140a9845608dc4ac4035873a0d6a016c035005a08a40ec407b8e5e1be43e380ad0f9d011e04a87bf00f61f541ce872d008e1f6437b839106aa1f3405687c4808f01ec3ea839d00e61bdc03d87d5001e12dc24c846f0fba12541ce872d0f7e02a4023806312a102a603d87d516861d8c00787dd073a1cb43d886f703161a0431885e309ae02ba043c3cb0d0d01ee37b807b0ec60f1c0c18a7700f61d8c0af814680f7021c3d8807b0d3a1f72043c2bd05961e9c3ee854b0b0a1bda03fc2270d2901ee16586c10f61011e03f818500c6117405785df0bba178c2fa868b0d3e011c16382cb063212f41c887cd01d612cc1d68106808f0d1c03f845d00c602bc2ef85f5030a0e443e680eb020e021c16482bb0632011c03d407f80fe1caa043c6b314620d1c067807f8e5a1174391407b94ae1e8a03bc72b0dea018c3de4025804a244c3c2406b8abe276a00cc01901022e5a023c48f057d010e49b833d04de24ea020c5bb02f100ee10582bd043900964ae89c2801300fc0678752800f0b8c00387d280032044000400388fa0acc24b4001812a00041b9836f083e0b72000c00306f20dec1b9836f012a04fc000836b08161064204843908822abc01d8ad9004a058c30180410012010c0f88a2c8087010c0f88a28801324440048962808713540a64041923a112407b402586d6102c56c800306f20dec1b9836f012a0094000840d08822abc01d815102c605dc02380410c06010c17682bd023613bc2f8891703b2078c062404385a2010c15980870b39011e0b18ad905820b1c5c68561008705dc2118391073a0ff4283804308fa130c03b8210808705dc12f82da808309c418a85c306aa0e6c2f2803f00820bb410582bd06ce241405e4041892a20544048703097e1fe2012c36b081610e401d8b8b06a6003c0b18ad902ee0102004c02313ee27fc4fd89ef137211cc4f382f90176133c223807b03460022000c09502ce05dc1b5840b06de10e41b98379000600940008b8b06a6003c56c8041866a0d5a012c37306f6059c09f836b083210241b7843906f21104557800300fe180c20f85e5004a2e140a98bb50082135453d8323151501065498323150500960b4844112362eac0e6844915d6096c4db891700861af4015895d124500061bd8167027e0dac206841908120dbc21c837908822abc05b8001120225544a8891509aa))) (q (q (ReplayFast.packedGroup 6 0x1c3401c8517052e1bf40a2870509862b2a01cc70d0dca1c5431e862d0cce1b7417282a70e2608941c883cf0e162ba41ae81a502760372011c39d00120a6c00d826b0d821c3c3b78855030218c4011808710ad008e360801b0ede002414d885504d6060431880110046213c38783c10d0d008e2de829505ca132452983d30a0a13dc08880310a360a0415a81f88037006c1ce86c100120a6c42a826b0e1e062c5a686310bc602c400d839d0d820024011804d10ae0b1441885bd095a0a6c42a826b0e1e062c5a686290c46064404d80a105c21f8c09c884f0a9a00e412b847f01e2022a026c39d05362154135870f03162d34315868b052a1ffc172824b032213a402a884f027204f417040238222006e00482e500d61b0400d87bb0e1e1d3c030818f001209ac14b80c710a9006e1aa800f00460e6c00d85b301ce200c011800904d60d54007839b003616cc07384b701461d2c36486cb009a013a011c00f06aa008c290800905ca02d400786dd030e065403984cb041a1c54375826b0992016c069891b0e1a0954102811480131b0417284c9001214842d9801f012a2044022807906aa003c13380e700ae1b740c38b4d0c561854265805b102624ec52d8a6900d207da02bc0570b660b94290801f0a21015e1728521003e062c5a6862d0bea0d54051874b0f6a0184313805680f31eec387818f0e9e05cc03080e90ae5017e000893280bb20343a580610f69002636080090e260e6c38740098d8200240028854801300240228355001e008e1cd801b85ca007c00d400983161b0417280230012007c42a83550c5e03b2004c0090d82170402e84cb0a820e6c35b405d87361eec3a7876f0726018405c80eb1095008e1cf805c80131b0428b8009008a017c011805d80ba215202fc0450e1e01763fb81130331008e2d98009008a0b9428b801f0a3a142c360818b00462d341a183550c5a18c43dd86cd0d9e212c3b786670d5a178c057851100be01740af8161013a01e4090852d01aa0e1405d85c9035501e60668140808b03cc080402382220026004851705ca007c28e83a106aa006c2d980e700e6142c12684c907f6025409f80910d8e1b74385818713c603ac251807f169a1bf419489bf008a18b431482c10046199c311870505b22ba42a58b11055201e407f40918b6601cc172818b16a226fc08180610121040e5b0874a8037011c389885d15aa1a84423400985ca145c00f851d0742166c28584c9001e05f41fd8595003613941be8b51024200243b94101902206e207bc4cb1671039e073871481db203442340e78f82062c17280e70eaa0a34030857305d203a60b0860081cf0e7c172801f01ce03a442b40e78f820e741aa87550ae6028c424409f831a061441d839d0e8901c6420883f0e0e007c41d818d171220dc29583b9021e0ef202dc4950e29015e1aa804f87222112024c35b0736013c41e8bbd0092214402b88170ee1015e388839b10b2013c41e839d0ea2016c007885b0da21b4c0268391109901360c3804d1699013e0248851012a0f641ce8751001e216c24c8331077e1fdc0aa894f1342040c1768a6680930d6c1cd8049107a1c441ad804f10b6003c3b880350ea20e444268859177a027c1a040498e220d6c027885b001e1dc41c8884d006a1d44075818507360b2402488591002057c084404f806a1d441ad8391109a1c442b18095073621642d3804f107a0af4163883310020cc42a584e90d560eea027c2e510b2169c3a881850da21b4c41e805b17a2013626c862d0c66018402740498162177c33380e700ae20ca019c01f1355005e039811f024a013401980ed04922de43418441170e005c03884850812102c206804901ee0ac458040f781120b6c19985c50986241c23e83af075101be157806e81e30e5426040ed873e01ca073c391079e0e74426839b02761d445c9885881bb1c54382848b0dc9016e5e2801f81ce037407680f100b603dc147801f0f7503de076885501e2016c07380dd090e2892078c757104203cc13581b9012903b61ce875681cf1d5c1ce87a90eae208413580ed01ce13043498015088210cc48240e78e0e20ec0c6824b107e03b41fc867f093a19ec32885fb0cfa199c41b88210eae09d43d480e7095a03c43b6844b00b6007a078c50d031a0f1c05780b103c6026c0af816104ee0cd40a18383064e02ec0b2833e81db0e543ab40e7906a271c38340dd8dd60a3c389401d927e29f4192801c81b3297c3f740d78cee19ec2fd83c91529031622e8461008d02fe4e589d6816f08cc113897c816b090c153407d80fa0b9a027c5f50cce1ab403f8627008a013a054c3c50d51013e2d682d515e226d4251850d083a191c22384e70d1a173c2e58605080e06ac252804e81231ea437580d90f8100be10282e1005d023604683b3125d02361908325147501de1ad8007073a024403b808c81230f64048408d873a01cc046409196861d82046c21316860e743b0839b0e560b1c1768709126d01fe0c3832d169901ee0f78b9680db097c2844055877e1522016c1d9005a08d4054404b8e3e1d62020c0190fee02541ec80010b8e066c04a8355017e1324265839d057a0b1c007820b002a0154048814b000a179415b84f508260d9c1d3828913ba11542b84027851e117c2db82e90b1a14a2003c095000e0b2c04a83b9000e) (ReplayFast.packedGroup 6 0xb2012c0f511f5007e00d8aef06fa005a00dc019073a00940198027004a00640c2800500c60184017839b007e006c2d383db0722007c0758b43008a0af402880430a9602bc2ef85dd0bea199c30a868b020e189c57481f70ade15ac1498028804b00641ed890900360e6c01f802b073a0f3c247804f08be2d5c039802512a1013e00c839b07b6242400d848f009e2d5c0038a8e805700ac00c8061005e025c02a402b80320f6c484801b073600fc22f8b5700be015c3fe83bf151e0f64015405f804e00641cd8b57007e117c1ed890900ca019c039805112a1006e00c83db00360e6c01f8027073a0e4439d880f121e1e4a02ac01907b60152013c02700830e6c00c4027807e00641ed870300821b9c22f802716ae0e7436c861d09220bb44848a68804f0064017805f0dce00bc072803f0082117c034801907b61c0c013856904f101a601f80410dce117c00c83db0e0616a4033849113aa1b6434b868b0ade16242c583f480cf0e7400c405f830e017a013c02f008200641ed87030b52009c373406185ca005202fc18b073a1b62024c463009100d601a890c80bb259411b8a028043017442b8021073a1d52010c0210f820a4c42e805d0736215a010c01505da0084064803880bb0fbc00c4049818a0172002c00500910176002807680b70014581404b800a012a02cc00510cd015e002817480ab001407d4051800a09c2027c005146101360028330808b00143b44043800a1faa020c0050dfd00ce0028736803f0014405401b800a207200cc00506b500560028212801f083c002c8110009002603380650dc1001600680050002005426584cd00321324007804106aa0fec02c820d0bca07fc00d801f001212d40b6828880371324111400f800200542668095001e006c10582c7057a064c23a8155026e0e3c5cc83a08037000400a84cb0032132410681ff0036007c1118001002a00cc04a401b8002005410681ff0996025400c800f0072006c091803388b2045a00dc4c90066006c49e89d6807702f4023403980be00e449d8abd008500e619e8ae3126d00d61138010805f084c01a8039005e1fba01cc6fb006a1ccc3f783550fe202b41c887f2806b0e743f786fb006a01943c140358fea00d416f86c30df500be3fa80350df61ccc57a867f093a113c01a86fb0e66018c01c8af50cfa17d40b0879101fa00bc3fc40358b6216ac01f80350ff100e637d876502fa0f1c06740358736003c1ad40238462008a018c4c90af900ae1c6803e80431f040308714801b02540a5800d024e0084068400d96e600142668021140e0bb404a82a7054a003410280df074100365b98a07095e0bb426e825504b20032010cb73140e12bc5a385e507320bb404a8155027e0e741aa85c300020fc42338005054e0a94112823b0012008426e82550902003616d800d04f500861268177040a029c07c802111f603bc16c80108047134430982fe8037078429a8a20802f147c05b80be802701cc09480170069003e53780950026001400784ab02a2052c16682cb0c820a9c17080ab06ad004e40885bd0992175404a8019168e0b14002800f095605440a582cd059600042578015092e081426e84cb00362b04016801302da255c0158288803715d403680308027132456084430aa2154c17e8ad9136d00460468a37146a0c8c49540098022002417680408013132c0048011073a01cc1aa88350f521c1c3a280610146027c05985db0c36006c011866f098600e40098841099200ec24a80191229004e007876d002603640a780c30aa620e201dc1af03aa246c0708aa705e900e62648921092a0f6c4204023837e095405287e1038e014408e401b80121c1c00887a9073a1d140308073012a003c4208495099224ec002801e8027170c2648489058620e41cb8133105d0046009801104d60e7c00f8197008a008a009c0110012004c3d487071076006c3a280fd00c2013a009c01104d6004c002803a8027004c01c876f0dca0fcc0174039802600e4008804d0e1e1b7406b82870e0a0aec37e404d802600e4008812d0e9e0a1c35787ff0bb60aec105862310620ab43f140398dd61d7c09687ba8027004413580390f820b2400985708073004401c8755059200142b8403980220a1c01c82930b8a09ac164885d0a2e03da01cc26b0ae22014009c4cb059e004c0a44011801201343d487071076027c008874500c200e4002883e809f2104017c5ab01510046004804d0e0e027c41d809509920044079804501c606441cf8295049620fc027882f072a20dc1fc8b890cf213945f086230b7a0f7452984c3041a2b042ca8839010a2b3c10a821b0b3e07141028099005e04d418083051625013e3f782c517c201c2026c095009a0bb4022404d800a0254176803b858e00ec1d04039876e2eb2011c0f31022062436f401b80121c1c3d4874500c202bc00487450eda20ec38387a90bbe12742fa867f0cee2eb4420883f099613f408587ee80130b94360800904d6006c011817d00721eec387874f00c201f201cc03906aa0b9400d802302fa002413582e70c62178c02e80ae80730b9400d802302fa002426486e50072013415387130b66030440b870c809b1b7413582e50a2e0a5c37e82e70c6217fc261814f074a154c382870d0782051201cc6dd0dca170c12687150c7a0f2c3188bdf0bfe)) (q (ReplayFast.packedGroup 4 0x141378023004a001c22f83e6800f005c01180250036000c00285af004213a400387b515ba1a643ef8696800f00043f381e5000e07d2012c0030a4200545ab826f000200941398571053202ac088402583a2004c0eb40238e7e005200bc3db003100462908048801b080c56880810d6a036c000840b036601ea005c01300362ab4005831b004a048a001c04100060052004c8fb024608a4008400385da006400b82cb008e2d5c006839d058e0024039801b0072000c143804a802f011c5ab801907b6005c02c8002802f2e1c563400d802e00641cd800d07b601345ab8003008d005e00c800d07360f6c026826f0002004c5ab803a800709bc00081d703b500060018001002a0bb4137809515c6005c144401f803a03bc30b8011004623ea00bc26b058e009a001c017001e081c00a800304de2e4421f82ed05e207f45a38095083e1ad457182c700b60904013801f11f20cf41d84017805200540018b910a7213ec047826f17ae2d1c04a841f0baa1ad412082c70036009c00b803911f2261c192804c805323f4001c32f01062d1c0498095069600dc006801505e20b1c00d80030059009e01386b500522d1c1204029804e023c0d382cb003600042ea80410062104c00b8019073a01cc08b80350099009e0d38157003600042ea86b50196) (ReplayFast.packedGroup 3 0x3c00a82ed0baa000400c83db05de0bc40018521000e1cfc27c8413073a01cc1bc801b000614845ab80050722002c037808909720022005c00504de014c11140078002000c00280110a422d5c003800b00ea0172005c73f0035001e0008003000a00442908b5704de1d0453486b515e60bd2000c019000600142908b57088210fc01e8001037a10241c8800a800300641fd844100060014008852116ae09bc0008a69149e0cf45324001847e00641ce843f000a00f41fd8001000e00343f340078882000c2908b5700260f6c13783910cd2185c00e80ef003e15a4126827c800b001400b804c800b000c290801516ae)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15923 : (runProg 6 (evenMask 217) (s15923,get4 s15923 0) p15923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h70 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15923 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5548 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1158 88),Z7290,(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u49 Z2511 49),Z3458⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z6107,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1405,Z7795,Z1405,Z1405⟩,(R u113 Z2738 113),Z3762⟩,⟨⟨Z576,Z6746,Z576,Z576⟩,(R u113 (R u65 Z1705 65) 113),Z3006,(R Z4824 u72 72)⟩,⟨⟨(R u15 Z761 15),Z7108,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2203,Z3224,(R Z5223 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5598 u100 100),Z35,Z35⟩,⟨Z1286,Z7431,Z1286,Z1286⟩,(R u49 Z2545 49),Z3575⟩,⟨⟨(R u15 Z308 15),Z6225,(R u15 Z308 15),(R u15 Z308 15)⟩,(R Z1441 u84 84),(R u63 Z2814 63),Z3832⟩,⟨⟨(R u108 Z607 108),Z6777,(R u108 Z607 108),(R u108 Z607 108)⟩,Z1822,Z3071,(R Z4926 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7168,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R u108 (R Z2293 u100 100) 108),(R u127 Z3257 127),(R Z5247 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5716 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1321 94),Z7621,(R u94 Z1321 94),(R u94 Z1321 94)⟩,(R u113 Z2577 113),Z3642⟩,⟨⟨(R u65 Z437 65),Z6483,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 Z1532 94),(R (R Z2885 u24 24) u40 40),Z3881⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z6846,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,(R (R u38 (R Z1948 u6 6) 38) u40 40),Z3119,Z4989⟩,⟨⟨Z940,Z7215,Z940,Z940⟩,(R u38 Z2357 38),(R u127 Z3295 127),(R (R Z5276 u84 84) u100 100)⟩⟩,⟨⟨⟨Z158,Z5837,Z158,Z158⟩,⟨Z1388,Z7665,Z1388,Z1388⟩,Z2666,Z3704⟩,⟨⟨Z497,Z6623,Z497,Z497⟩,(R u127 (R u79 Z1598 79) 127),(R u113 Z2956 113),(R Z4749 u72 72)⟩,⟨⟨(R u15 Z735 15),Z7045,(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2105 u42 42),Z3175,(R Z5070 u84 84)⟩,⟨⟨Z986,Z7254,Z986,Z986⟩,(R u63 (R u15 Z2417 15) 63),Z3395,(R Z5454 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5565,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1181,Z7304,Z1181,Z1181⟩,(R u113 Z2525 113),Z3488⟩,⟨⟨(R u65 Z237 65),Z6139,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1409,Z7816,Z1409,Z1409⟩,(R u113 Z2745 113),Z3767⟩,⟨⟨(R Z588 u44 44),Z6751,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1770,Z3013,(R Z4857 u72 72)⟩,⟨⟨(R u15 Z765 15),Z7116,(R u15 Z765 15),(R u15 Z765 15)⟩,(R u108 Z2223 108),(R u63 Z3237 63),(R Z5229 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5615 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1291,Z7475,Z1291,Z1291⟩,(R u49 Z2549 49),Z3614⟩,⟨⟨(R u79 Z343 79),Z6263,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1469 u30 30),(R u127 Z2834 127),Z3854⟩,⟨⟨(R u108 Z611 108),Z6790,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u38 Z1873 38),Z3093,(R Z4933 u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z7172,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2331,(R u63 Z3266 63),(R (R Z5258 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5767 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1332 94),Z7643,(R u94 Z1332 94),(R u94 Z1332 94)⟩,(R u49 Z2598 49),Z3651⟩,⟨⟨(R u65 Z450 65),Z6547,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u94 Z1539 94),(R u104 (R u88 Z2901 88) 104),(R Z4557 u100 100)⟩,⟨⟨(R u70 Z702 70),Z6855,(R u70 Z702 70),(R u70 Z702 70)⟩,(R u104 Z2004 104),(R u63 Z3127 63),Z5010⟩,⟨⟨(R Z964 u84 84),Z7224,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2364,Z3317,(R Z5298 u84 84)⟩⟩,⟨⟨⟨Z164,Z5959,Z164,Z164⟩,⟨Z1393,Z7685,Z1393,Z1393⟩,Z2671,Z3721⟩,⟨⟨Z506,Z6667,Z506,Z506⟩,(R Z1629 u30 30),Z2978,(R (R Z4773 u72 72) u84 84)⟩,⟨⟨(R u79 Z743 79),Z7052,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u106 Z2115 106),Z3194,Z5112⟩,⟨⟨(R Z1070 u86 86),Z7262,(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R u127 (R u79 Z2443 79) 127),Z3413,Z5519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z7340,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,(R u113 Z2530 113),Z3496⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),Z6161,(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1413,Z7851,Z1413,Z1413⟩,(R u22 Z2768 22),Z3799⟩,⟨⟨Z593,Z6760,Z593,Z593⟩,Z1789,(R u63 Z3037 63),(R (R Z4865 u72 72) u100 100)⟩,⟨⟨(R u79 Z785 79),Z7136,(R u79 Z785 79),(R u79 Z785 79)⟩,(R u108 (R u106 Z2269 106) 108),(R u63 Z3247 63),(R Z5233 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5668 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1298,Z7576,Z1298,Z1298⟩,(R u113 Z2569 113),Z3618⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z6311,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,(R u94 Z1479 94),(R u127 Z2847 127),Z3863⟩,⟨⟨(R u15 Z622 15),Z6817,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z1920 u102 102),(R u108 Z3105 108),Z4966⟩,⟨⟨Z888,Z7185,Z888,Z888⟩,Z2341,(R u63 Z3270 63),(R Z5266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5780 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,Z7650,Z1369,Z1369⟩,(R u113 Z2632 113),Z3672⟩,⟨⟨(R Z482 u42 42),Z6567,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u94 (R Z1548 u86 86) 94),(R u49 Z2921 49),(R Z4577 u100 100)⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z6881,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,(R u104 Z2010 104),(R u127 Z3152 127),(R Z5018 u100 100)⟩,⟨⟨Z972,Z7229,Z972,Z972⟩,Z2377,Z3324,(R Z5303 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5991,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1397,Z7740,Z1397,Z1397⟩,(R (R Z2699 u84 84) u100 100),Z3742⟩,⟨⟨(R u79 Z543 79),Z6703,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u94 (R u88 Z1647 88) 94),Z2992,(R (R Z4779 u72 72) u84 84)⟩,⟨⟨(R u79 Z748 79),Z7078,(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 (R u106 Z2165 106) 108),(R Z3202 u30 30),(R Z5154 u100 100)⟩,⟨⟨(R u22 Z1083 22),Z7269,(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R (R Z2475 u40 40) u44 44),Z3432,Z5534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5583,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1262,Z7421,Z1262,Z1262⟩,Z2541,Z3534⟩,⟨⟨(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102),Z6203,(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102),(R (R (R (R u70 Z299 70) u72 72) u86 86) u102 102)⟩,Z1426,(R (R Z2803 u86 86) u102 102),Z3828⟩,⟨⟨(R u108 Z601 108),Z6764,(R u108 Z601 108),(R u108 Z601 108)⟩,(R Z1814 u100 100),(R u127 Z3057 127),Z4910⟩,⟨⟨(R u79 Z791 79),Z7149,(R u79 Z791 79),(R u79 Z791 79)⟩,(R u108 Z2275 108),(R u127 Z3252 127),(R (R Z5237 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5712 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1308,Z7596,Z1308,Z1308⟩,(R u113 Z2573 113),Z3633⟩,⟨⟨(R u1 Z414 1),Z6446,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u94 Z1483 94),(R Z2880 u40 40),Z3874⟩,⟨⟨(R u79 Z648 79),Z6826,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u38 Z1930 38),(R u108 Z3113 108),Z4977⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z7198,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2348,(R u63 Z3274 63),(R (R Z5272 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5786 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1377,Z7657,Z1377,Z1377⟩,(R u113 Z2636 113),Z3697⟩,⟨⟨Z486,Z6595,Z486,Z486⟩,(R u63 (R u15 Z1572 15) 63),(R u113 Z2947 113),(R Z4737 u72 72)⟩,⟨⟨(R u15 Z727 15),Z7040,(R u15 Z727 15),(R u15 Z727 15)⟩,(R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104),(R u127 Z3163 127),Z5054⟩,⟨⟨Z979,Z7237,Z979,Z979⟩,(R u106 Z2387 106),Z3359,(R Z5310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z6015,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1401,Z7767,Z1401,Z1401⟩,(R u49 Z2719 49),Z3758⟩,⟨⟨(R u79 Z557 79),Z6736,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u49 (R u1 Z1679 1) 49),Z3002,(R (R Z4783 u72 72) u84 84)⟩,⟨⟨(R u79 Z752 79),Z7098,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u108 (R u106 Z2176 106) 108),(R u94 Z3216 94),(R (R Z5212 u84 84) u100 100)⟩,⟨⟨Z1129,Z7281,Z1129,Z1129⟩,(R (R Z2479 u40 40) u44 44),Z3451,Z5541⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5549 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),Z7291,(R u88 Z1159 88),(R u88 Z1159 88)⟩,(R u49 Z2515 49),Z3460⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z6119,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1406,Z7796,Z1406,Z1406⟩,(R u113 Z2739 113),Z3763⟩,⟨⟨Z579,Z6747,Z579,Z579⟩,(R Z1736 u42 42),(R u106 Z3007 106),(R Z4825 u72 72)⟩,⟨⟨(R u15 Z762 15),Z7109,(R u15 Z762 15),(R u15 Z762 15)⟩,(R Z2212 u44 44),(R u63 Z3232 63),(R Z5224 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5604,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1287,Z7444,Z1287,Z1287⟩,(R u49 Z2546 49),Z3589⟩,⟨⟨(R u15 Z309 15),Z6227,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1442 u84 84),(R u63 Z2815 63),Z3842⟩,⟨⟨Z608,Z6781,Z608,Z608⟩,Z1828,Z3073,(R (R Z4927 u84 84) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7169,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2300,(R u127 Z3259 127),(R (R Z5248 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5748,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 Z1325 94),Z7629,(R u94 Z1325 94),(R u94 Z1325 94)⟩,Z2593,Z3644⟩,⟨⟨(R u65 Z446 65),Z6487,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u94 Z1533 94),(R u104 (R u88 Z2895 88) 104),Z3885⟩,⟨⟨(R Z693 u6 6),Z6847,(R Z693 u6 6),(R Z693 u6 6)⟩,Z1977,Z3124,Z4990⟩,⟨⟨Z941,Z7217,Z941,Z941⟩,Z2358,(R u127 Z3298 127),(R Z5286 u84 84)⟩⟩,⟨⟨⟨Z159,Z5862,Z159,Z159⟩,⟨Z1389,Z7676,Z1389,Z1389⟩,Z2667,Z3706⟩,⟨⟨(R u106 Z498 106),Z6627,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u127 (R u79 Z1599 79) 127),(R u113 Z2958 113),(R Z4757 u72 72)⟩,⟨⟨(R u15 Z739 15),Z7049,(R u15 Z739 15),(R u15 Z739 15)⟩,(R Z2107 u42 42),Z3177,(R Z5071 u84 84)⟩,⟨⟨Z990,Z7255,Z990,Z990⟩,(R u63 (R u15 Z2420 15) 63),Z3397,(R Z5469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1217 88),Z7331,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u113 Z2526 113),Z3489⟩,⟨⟨(R u65 Z238 65),Z6147,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1410,Z7840,Z1410,Z1410⟩,Z2750,Z3773⟩,⟨⟨(R Z589 u44 44),Z6752,(R Z589 u44 44),(R Z589 u44 44)⟩,Z1786,Z3018,(R (R Z4862 u72 72) u100 100)⟩,⟨⟨(R u15 Z766 15),Z7117,(R u15 Z766 15),(R u15 Z766 15)⟩,(R u108 Z2224 108),(R u63 Z3238 63),(R Z5230 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5648,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1292,Z7483,Z1292,Z1292⟩,(R u49 Z2550 49),Z3615⟩,⟨⟨(R u79 Z346 79),Z6279,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1470 u30 30),(R u127 Z2837 127),Z3859⟩,⟨⟨Z612,Z6808,Z612,Z612⟩,Z1897,(R Z3094 u44 44),(R Z4934 u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7173,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2338,(R u63 Z3267 63),(R Z5260 u84 84)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5775 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1338,Z7644,Z1338,Z1338⟩,(R u49 Z2610 49),Z3661⟩,⟨⟨(R u65 Z452 65),Z6555,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 Z1542 94),(R u104 (R u88 Z2904 88) 104),(R Z4559 u100 100)⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z6872,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,(R u104 Z2006 104),(R u63 Z3128 63),(R Z5013 u100 100)⟩,⟨⟨(R Z965 u84 84),Z7225,(R Z965 u84 84),(R Z965 u84 84)⟩,(R u38 Z2368 38),Z3318,(R Z5299 u84 84)⟩⟩,⟨⟨⟨Z165,Z5963,Z165,Z165⟩,⟨Z1394,Z7687,Z1394,Z1394⟩,(R (R Z2696 u84 84) u100 100),Z3722⟩,⟨⟨(R u15 Z519 15),Z6691,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1630 u24 24) u30 30),(R Z2986 u42 42),(R (R (R Z4774 u72 72) u84 84) u100 100)⟩,⟨⟨(R u79 Z744 79),Z7067,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2135,(R Z3199 u30 30),Z5113⟩,⟨⟨(R Z1071 u86 86),Z7263,(R Z1071 u86 86),(R Z1071 u86 86)⟩,(R u127 (R u79 Z2446 79) 127),Z3417,Z5529⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),Z7341,(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,(R u113 Z2531 113),Z3498⟩,⟨⟨(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),Z6163,(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102),(R (R (R (R u70 Z296 70) u72 72) u86 86) u102 102)⟩,⟨Z1414,Z7852,Z1414,Z1414⟩,(R u38 (R u22 Z2769 22) 38),Z3823⟩,⟨⟨(R u108 Z595 108),Z6761,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1791,(R u127 Z3049 127),(R (R Z4866 u72 72) u100 100)⟩,⟨⟨(R u79 Z787 79),Z7142,(R u79 Z787 79),(R u79 Z787 79)⟩,(R u108 (R u106 Z2271 106) 108),(R u127 Z3248 127),(R Z5234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5669 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1302,Z7577,Z1302,Z1302⟩,(R u113 Z2570 113),Z3619⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6327,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u94 Z1480 94),(R u127 Z2850 127),Z3864⟩,⟨⟨(R u15 Z634 15),Z6819,(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1922 u102 102),(R u108 Z3107 108),Z4968⟩,⟨⟨Z910,Z7186,Z910,Z910⟩,Z2343,(R u63 Z3271 63),(R Z5267 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5782 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,Z7651,Z1370,Z1370⟩,(R u113 Z2633 113),Z3677⟩,⟨⟨(R Z483 u42 42),Z6579,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u94 (R Z1550 u86 86) 94),(R u49 Z2932 49),(R Z4579 u100 100)⟩,⟨⟨(R u70 Z712 70),Z6882,(R u70 Z712 70),(R u70 Z712 70)⟩,Z2029,(R u127 Z3153 127),(R Z5019 u100 100)⟩,⟨⟨Z973,Z7234,Z973,Z973⟩,(R u106 Z2380 106),Z3325,(R Z5306 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z5995,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1398,Z7745,Z1398,Z1398⟩,(R u49 Z2706 49),Z3745⟩,⟨⟨(R u79 Z544 79),Z6711,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u49 (R u1 Z1669 1) 49),(R u106 Z2994 106),(R (R Z4780 u72 72) u84 84)⟩,⟨⟨(R u79 Z749 79),Z7081,(R u79 Z749 79),(R u79 Z749 79)⟩,(R u108 (R u106 Z2173 106) 108),(R Z3203 u30 30),(R Z5155 u100 100)⟩,⟨⟨(R (R (R u22 (R Z1097 u6 6) 22) u24 24) u30 30),Z7270,(R (R (R u22 (R Z1097 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1097 u6 6) 22) u24 24) u30 30)⟩,(R (R Z2476 u40 40) u44 44),Z3433,Z5536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5584,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1282,Z7422,Z1282,Z1282⟩,(R u49 Z2542 49),Z3536⟩,⟨⟨Z300,Z6211,Z300,Z300⟩,Z1430,(R (R Z2804 u86 86) u102 102),Z3829⟩,⟨⟨Z602,Z6767,Z602,Z602⟩,(R Z1815 u100 100),(R u127 Z3062 127),(R Z4911 u100 100)⟩,⟨⟨(R u79 Z794 79),Z7150,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u108 (R u106 Z2280 106) 108),(R u127 Z3253 127),(R Z5243 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z5713 u100 100),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u94 Z1315 94),Z7602,(R u94 Z1315 94),(R u94 Z1315 94)⟩,(R u113 Z2574 113),Z3637⟩,⟨⟨(R u1 Z415 1),Z6455,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u94 Z1527 94),(R (R Z2882 u24 24) u40 40),Z3875⟩,⟨⟨(R u79 Z660 79),Z6827,(R u79 Z660 79),(R u79 Z660 79)⟩,(R u38 Z1932 38),(R u108 Z3114 108),Z4978⟩,⟨⟨(R Z914 u84 84),Z7199,(R Z914 u84 84),(R Z914 u84 84)⟩,(R u38 Z2350 38),(R u127 Z3291 127),(R (R Z5273 u84 84) u100 100)⟩⟩,⟨⟨⟨Z141,(R Z5787 u100 100),Z141,Z141⟩,⟨Z1381,Z7658,Z1381,Z1381⟩,Z2645,Z3699⟩,⟨⟨Z488,Z6607,Z488,Z488⟩,(R u63 (R u15 Z1573 15) 63),(R u113 Z2952 113),(R Z4740 u72 72)⟩,⟨⟨(R u15 Z728 15),Z7041,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104),(R u127 Z3164 127),Z5056⟩,⟨⟨Z980,Z7248,Z980,Z980⟩,Z2390,Z3392,(R Z5311 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6019,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1402,Z7785,Z1402,Z1402⟩,(R u113 Z2731 113),Z3759⟩,⟨⟨Z562,Z6738,Z562,Z562⟩,(R u113 (R u65 Z1695 65) 113),(R u106 Z3003 106),(R Z4815 u72 72)⟩,⟨⟨(R u79 Z757 79),Z7104,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u108 (R u106 Z2177 106) 108),(R u94 Z3218 94),(R Z5218 u84 84)⟩,⟨⟨(R Z1153 u24 24),Z7287,(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u108 (R u104 Z2491 104) 108),Z3452,(R Z5543 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5550 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),Z7292,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u49 Z2518 49),Z3464⟩,⟨⟨(R u65 Z232 65),Z6131,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1407,Z7805,Z1407,Z1407⟩,(R u113 Z2743 113),Z3764⟩,⟨⟨Z586,Z6748,Z586,Z586⟩,(R u106 Z1758 106),(R u106 Z3008 106),(R (R Z4839 u72 72) u100 100)⟩,⟨⟨(R u15 Z763 15),Z7114,(R u15 Z763 15),(R u15 Z763 15)⟩,(R Z2214 u44 44),(R u63 Z3234 63),(R (R Z5225 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1288,Z7450,Z1288,Z1288⟩,(R u49 Z2547 49),Z3591⟩,⟨⟨(R u15 Z320 15),Z6231,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1445 u84 84),(R u63 Z2820 63),Z3847⟩,⟨⟨(R u108 Z609 108),Z6783,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1834,Z3086,(R Z4929 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7170,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2319,(R u127 Z3263 127),(R Z5254 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5762 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 Z1327 94),Z7631,(R u94 Z1327 94),(R u94 Z1327 94)⟩,Z2594,Z3645⟩,⟨⟨(R u65 Z447 65),Z6535,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 Z1536 94),(R u104 Z2897 104),Z3886⟩,⟨⟨(R Z694 u30 30),Z6852,(R Z694 u30 30),(R Z694 u30 30)⟩,(R Z2001 u40 40),(R u63 Z3125 63),(R Z5002 u100 100)⟩,⟨⟨Z960,Z7218,Z960,Z960⟩,(R u38 Z2362 38),(R u127 Z3299 127),(R Z5290 u84 84)⟩⟩,⟨⟨⟨Z160,Z5863,Z160,Z160⟩,⟨Z1390,Z7682,Z1390,Z1390⟩,Z2668,Z3716⟩,⟨⟨Z502,Z6659,Z502,Z502⟩,Z1606,Z2965,(R (R Z4758 u72 72) u100 100)⟩,⟨⟨(R u15 Z741 15),Z7050,(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2108 u42 42),Z3183,Z5104⟩,⟨⟨Z1023,Z7256,Z1023,Z1023⟩,(R u63 (R u15 Z2421 15) 63),Z3399,Z5510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),Z7333,(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,(R u113 Z2527 113),Z3493⟩,⟨⟨(R u65 Z239 65),Z6155,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1411,Z7842,Z1411,Z1411⟩,Z2753,Z3793⟩,⟨⟨(R Z590 u44 44),Z6754,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1787,(R u63 Z3024 63),(R (R Z4863 u72 72) u100 100)⟩,⟨⟨(R u15 Z767 15),Z7128,(R u15 Z767 15),(R u15 Z767 15)⟩,(R u108 Z2225 108),(R u63 Z3241 63),(R Z5231 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5652,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1296,Z7485,Z1296,Z1296⟩,(R u49 Z2551 49),Z3616⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z6283,(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,(R Z1471 u30 30),(R u127 Z2840 127),Z3860⟩,⟨⟨Z618,Z6809,Z618,Z618⟩,Z1911,(R Z3096 u44 44),(R Z4935 u84 84)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z7176,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2339,(R u63 Z3268 63),(R Z5262 u84 84)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5776 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1341,Z7648,Z1341,Z1341⟩,(R u113 Z2623 113),Z3665⟩,⟨⟨Z459,Z6559,Z459,Z459⟩,(R u94 Z1545 94),(R u104 (R u88 Z2905 88) 104),(R Z4573 u100 100)⟩,⟨⟨(R u70 Z706 70),Z6878,(R u70 Z706 70),(R u70 Z706 70)⟩,(R u104 Z2007 104),(R u63 Z3140 63),(R Z5016 u100 100)⟩,⟨⟨(R Z966 u84 84),Z7226,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2371 u42 42),Z3319,(R Z5301 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z5967,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1395,Z7737,Z1395,Z1395⟩,(R (R Z2697 u84 84) u100 100),Z3724⟩,⟨⟨(R u15 Z531 15),Z6695,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u94 (R u88 Z1643 88) 94),(R Z2989 u42 42),(R (R Z4776 u72 72) u84 84)⟩,⟨⟨(R u79 Z745 79),Z7069,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u108 (R u106 Z2163 106) 108),(R Z3200 u30 30),(R Z5138 u100 100)⟩,⟨⟨(R Z1072 u86 86),Z7264,(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u127 (R u79 Z2447 79) 127),Z3418,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5580,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z7392,Z1235,Z1235⟩,(R u113 Z2534 113),Z3528⟩,⟨⟨(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102),Z6195,(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102),(R (R (R (R u70 Z297 70) u72 72) u86 86) u102 102)⟩,Z1423,(R u38 (R u22 Z2773 22) 38),Z3826⟩,⟨⟨Z599,Z6762,Z599,Z599⟩,(R Z1812 u100 100),(R u127 Z3050 127),(R (R Z4867 u72 72) u100 100)⟩,⟨⟨(R u79 Z788 79),Z7143,(R u79 Z788 79),(R u79 Z788 79)⟩,(R u108 (R u106 Z2272 106) 108),(R u127 Z3249 127),(R Z5235 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5709 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1303,Z7588,Z1303,Z1303⟩,(R u113 Z2571 113),Z3620⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z6347,(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,(R u94 Z1481 94),(R u127 Z2852 127),Z3866⟩,⟨⟨(R u79 Z645 79),Z6820,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1923,(R u108 Z3109 108),(R Z4969 u100 100)⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z7189,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,Z2344,(R u63 Z3272 63),(R (R Z5269 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5784 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1375,Z7654,Z1375,Z1375⟩,(R u113 Z2634 113),Z3680⟩,⟨⟨(R Z484 u42 42),Z6587,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u63 (R u15 Z1563 15) 63),(R u113 Z2940 113),(R Z4733 u72 72)⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z6883,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,(R u104 Z2064 104),(R u127 Z3154 127),(R Z5020 u100 100)⟩,⟨⟨Z974,Z7235,Z974,Z974⟩,(R u106 Z2381 106),Z3352,(R Z5308 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z5999,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1399,Z7763,Z1399,Z1399⟩,(R u49 Z2707 49),Z3747⟩,⟨⟨(R u79 Z545 79),Z6731,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u49 (R u1 Z1675 1) 49),Z2995,(R (R Z4781 u72 72) u84 84)⟩,⟨⟨(R u79 Z750 79),Z7095,(R u79 Z750 79),(R u79 Z750 79)⟩,(R u108 (R u106 Z2174 106) 108),(R u94 Z3210 94),Z5190⟩,⟨⟨(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),Z7271,(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1100 u6 6) 22) u24 24) u30 30)⟩,(R Z2477 u44 44),Z3434,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5585,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1283,Z7424,Z1283,Z1283⟩,(R u49 Z2543 49),Z3553⟩,⟨⟨(R u15 Z302 15),Z6219,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1433,(R (R Z2805 u86 86) u102 102),Z3830⟩,⟨⟨(R u108 Z604 108),Z6775,(R u108 Z604 108),(R u108 Z604 108)⟩,Z1817,(R u127 Z3063 127),(R Z4923 u84 84)⟩,⟨⟨(R Z810 u72 72),Z7151,(R Z810 u72 72),(R Z810 u72 72)⟩,(R u108 (R u106 Z2281 106) 108),(R u127 Z3254 127),(R Z5245 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5714 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1318,Z7604,Z1318,Z1318⟩,(R u113 Z2575 113),Z3639⟩,⟨⟨(R u1 Z426 1),Z6459,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u94 Z1529 94),(R (R Z2883 u24 24) u40 40),Z3879⟩,⟨⟨Z669,Z6828,Z669,Z669⟩,(R u38 Z1941 38),(R u108 Z3116 108),Z4980⟩,⟨⟨(R Z915 u86 86),Z7200,(R Z915 u86 86),(R Z915 u86 86)⟩,Z2351,(R u127 Z3292 127),(R (R Z5274 u84 84) u100 100)⟩⟩,⟨⟨⟨Z147,(R Z5788 u100 100),Z147,Z147⟩,⟨Z1382,Z7659,Z1382,Z1382⟩,Z2664,Z3701⟩,⟨⟨Z491,Z6615,Z491,Z491⟩,(R u127 (R u79 Z1589 79) 127),(R u113 Z2953 113),(R (R Z4741 u72 72) u100 100)⟩,⟨⟨(R u15 Z730 15),Z7043,(R u15 Z730 15),(R u15 Z730 15)⟩,Z2083,(R u127 Z3165 127),(R Z5059 u84 84)⟩,⟨⟨Z984,Z7249,Z984,Z984⟩,(R u106 Z2393 106),Z3393,(R Z5312 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z6023,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1403,Z7791,Z1403,Z1403⟩,(R u113 Z2732 113),Z3760⟩,⟨⟨Z565,Z6739,Z565,Z565⟩,(R u113 (R u65 Z1701 65) 113),Z3004,(R (R Z4816 u72 72) u100 100)⟩,⟨⟨(R u15 Z759 15),Z7105,(R u15 Z759 15),(R u15 Z759 15)⟩,(R u108 (R u106 Z2178 106) 108),(R u94 Z3221 94),(R Z5221 u84 84)⟩,⟨⟨(R Z1154 u24 24),Z7288,(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u108 (R u104 Z2497 104) 108),Z3455,(R Z5546 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5564,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),Z7295,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2524 49),Z3465⟩,⟨⟨(R u65 Z233 65),Z6135,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1408,Z7812,Z1408,Z1408⟩,(R u113 Z2744 113),Z3765⟩,⟨⟨(R Z587 u44 44),Z6749,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1761 u100 100) u102 102),(R u106 Z3010 106),(R (R Z4849 u72 72) u100 100)⟩,⟨⟨(R u15 Z764 15),Z7115,(R u15 Z764 15),(R u15 Z764 15)⟩,(R u108 Z2217 108),(R u63 Z3235 63),(R Z5227 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5613 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1290,Z7458,Z1290,Z1290⟩,(R u49 Z2548 49),Z3613⟩,⟨⟨(R u79 Z340 79),Z6255,(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1446 u84 84),(R u63 Z2826 63),Z3848⟩,⟨⟨(R u108 Z610 108),Z6784,(R u108 Z610 108),(R u108 Z610 108)⟩,Z1871,(R Z3092 u44 44),(R Z4932 u84 84)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z7171,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z2329,(R u63 Z3265 63),(R Z5256 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5766 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 Z1331 94),Z7632,(R u94 Z1331 94),(R u94 Z1331 94)⟩,(R u49 Z2597 49),Z3647⟩,⟨⟨(R u65 Z449 65),Z6539,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u94 Z1538 94),(R u88 Z2898 88),(R (R Z4009 u72 72) u100 100)⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z6854,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,(R Z2002 u40 40),(R u63 Z3126 63),Z5008⟩,⟨⟨Z961,Z7219,Z961,Z961⟩,(R u38 Z2363 38),(R u127 Z3300 127),(R Z5291 u84 84)⟩⟩,⟨⟨⟨Z161,Z5872,Z161,Z161⟩,⟨Z1392,Z7683,Z1392,Z1392⟩,Z2670,Z3719⟩,⟨⟨(R u106 Z504 106),Z6663,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1627 u24 24) u30 30),Z2966,(R (R Z4770 u72 72) u84 84)⟩,⟨⟨(R u79 Z742 79),Z7051,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u106 Z2110 106),Z3189,(R Z5105 u100 100)⟩,⟨⟨(R u22 Z1025 22),Z7261,(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u127 (R u79 Z2437 79) 127),Z3412,(R Z5511 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5576,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z7339,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,(R u113 Z2529 113),Z3495⟩,⟨⟨(R (R (R u70 Z294 70) u72 72) u86 86),Z6159,(R (R (R u70 Z294 70) u72 72) u86 86),(R (R (R u70 Z294 70) u72 72) u86 86)⟩,⟨Z1412,Z7849,Z1412,Z1412⟩,(R u38 Z2767 38),Z3794⟩,⟨⟨(R Z591 u44 44),Z6755,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1788,(R u63 Z3025 63),(R (R Z4864 u72 72) u100 100)⟩,⟨⟨(R u15 Z768 15),Z7134,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2241,(R u63 Z3244 63),(R Z5232 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z5653 u100 100),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1297,Z7575,Z1297,Z1297⟩,(R u113 Z2568 113),Z3617⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z6287,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,(R u94 Z1478 94),(R u127 Z2841 127),Z3861⟩,⟨⟨(R u15 Z621 15),Z6815,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1919 u102 102),(R u108 Z3100 108),(R Z4936 u84 84)⟩,⟨⟨Z864,Z7184,Z864,Z864⟩,Z2340,(R u63 Z3269 63),(R Z5264 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5779 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1364,Z7649,Z1364,Z1364⟩,(R u113 Z2624 113),Z3670⟩,⟨⟨Z471,Z6563,Z471,Z471⟩,(R u94 (R Z1547 u86 86) 94),(R u49 Z2920 49),(R Z4575 u100 100)⟩,⟨⟨(R u70 Z708 70),Z6879,(R u70 Z708 70),(R u70 Z708 70)⟩,(R u104 Z2009 104),(R u127 Z3151 127),(R Z5017 u100 100)⟩,⟨⟨(R Z967 u84 84),Z7228,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u106 Z2375 106),Z3320,(R Z5302 u84 84)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z5983,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1396,Z7739,Z1396,Z1396⟩,(R (R Z2698 u84 84) u100 100),Z3733⟩,⟨⟨(R u79 Z539 79),Z6699,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u94 (R u88 Z1646 88) 94),(R Z2990 u42 42),(R (R Z4778 u72 72) u84 84)⟩,⟨⟨(R u79 Z747 79),Z7070,(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 (R u106 Z2164 106) 108),(R Z3201 u30 30),(R Z5153 u100 100)⟩,⟨⟨(R Z1074 u86 86),Z7268,(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2454,Z3420,(R Z5532 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5582,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1259,Z7395,Z1259,Z1259⟩,(R u113 Z2540 113),Z3531⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z6199,(R (R (R u70 Z298 70) u86 86) u102 102),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,Z1424,(R Z2801 u86 86),Z3827⟩,⟨⟨(R u108 Z600 108),Z6763,(R u108 Z600 108),(R u108 Z600 108)⟩,(R Z1813 u100 100),(R u127 Z3051 127),(R Z4894 u72 72)⟩,⟨⟨(R u79 Z790 79),Z7144,(R u79 Z790 79),(R u79 Z790 79)⟩,(R u108 Z2274 108),(R u127 Z3250 127),(R Z5236 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z5711 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1304,Z7594,Z1304,Z1304⟩,(R u113 Z2572 113),Z3632⟩,⟨⟨Z406,Z6411,Z406,Z406⟩,(R u94 Z1482 94),Z2859,Z3868⟩,⟨⟨(R u79 Z646 79),Z6825,(R u79 Z646 79),(R u79 Z646 79)⟩,(R u38 Z1929 38),(R u108 Z3111 108),Z4976⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z7194,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,Z2345,(R u63 Z3273 63),(R (R Z5271 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5785 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,Z7656,Z1376,Z1376⟩,(R u113 Z2635 113),Z3684⟩,⟨⟨(R Z485 u42 42),Z6591,(R Z485 u42 42),(R Z485 u42 42)⟩,(R u63 (R u15 Z1569 15) 63),(R u113 Z2943 113),(R (R Z4734 u72 72) u84 84)⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z7038,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,(R u104 (R (R (R Z2078 u72 72) u100 100) u102 102) 104),(R u127 Z3162 127),Z5052⟩,⟨⟨Z978,Z7236,Z978,Z978⟩,Z2384,Z3357,(R Z5309 u84 84)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z6007,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1400,Z7766,Z1400,Z1400⟩,(R u49 Z2713 49),Z3756⟩,⟨⟨(R u79 Z550 79),Z6735,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u49 (R u1 Z1678 1) 49),(R u106 Z2997 106),(R (R Z4782 u72 72) u84 84)⟩,⟨⟨(R u79 Z751 79),Z7097,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 (R u106 Z2175 106) 108),(R u94 Z3212 94),(R Z5208 u84 84)⟩,⟨⟨(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),Z7279,(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u6 6) 22) u24 24) u30 30)⟩,(R Z2478 u40 40),Z3437,Z5540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5586,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1285,Z7430,Z1285,Z1285⟩,(R u49 Z2544 49),Z3560⟩,⟨⟨(R u15 Z305 15),Z6223,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1439,Z2806,Z3831⟩,⟨⟨(R u108 Z606 108),Z6776,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1821,Z3068,(R Z4924 u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7161,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R u108 (R u106 Z2284 106) 108),(R u127 Z3256 127),(R Z5246 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5715 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1319 94),Z7611,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R u113 Z2576 113),Z3641⟩,⟨⟨(R u65 Z434 65),Z6463,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u94 Z1530 94),(R (R Z2884 u24 24) u40 40),Z3880⟩,⟨⟨Z671,Z6844,Z671,Z671⟩,(R (R u38 (R Z1946 u6 6) 38) u40 40),(R u108 Z3117 108),(R Z4981 u100 100)⟩,⟨⟨Z917,Z7201,Z917,Z917⟩,(R u38 Z2356 38),(R u127 Z3293 127),(R (R Z5275 u84 84) u100 100)⟩⟩,⟨⟨⟨Z153,Z5824,Z153,Z153⟩,⟨Z1387,Z7663,Z1387,Z1387⟩,Z2665,Z3703⟩,⟨⟨Z496,Z6619,Z496,Z496⟩,(R u127 (R u79 Z1595 79) 127),(R u113 Z2955 113),(R Z4747 u72 72)⟩,⟨⟨(R u15 Z732 15),Z7044,(R u15 Z732 15),(R u15 Z732 15)⟩,(R Z2104 u42 42),(R u127 Z3166 127),(R (R Z5063 u84 84) u100 100)⟩,⟨⟨Z985,Z7253,Z985,Z985⟩,(R u63 (R u15 Z2411 15) 63),Z3394,Z5429⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z6103,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1404,Z7794,Z1404,Z1404⟩,(R u113 Z2733 113),Z3761⟩,⟨⟨Z567,Z6745,Z567,Z567⟩,(R u113 (R u65 Z1704 65) 113),(R u106 Z3005 106),(R Z4823 u72 72)⟩,⟨⟨(R u15 Z760 15),Z7106,(R u15 Z760 15),(R u15 Z760 15)⟩,(R u106 Z2187 106),(R u94 Z3223 94),(R Z5222 u84 84)⟩,⟨⟨(R u88 Z1156 88),Z7289,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u108 (R u104 Z2498 104) 108),Z3456,(R Z5547 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15923 ok15923)
