import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s21790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212853395484) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 8855247895680004816936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5033730061) (lf 1044942878508122180) (lf 5033730061) (lf 5033730061)) (node (lf 8389615675) (lf 120957419880486) (lf 8389615675) (lf 8389615675))) (node (node (lf 11342520453) (lf 13087211584) (lf 11342520453) (lf 11342520453)) (node (lf 11142328850567594852366) (lf 1135006070465888308) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003542139083) (lf 101164197019656) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 127558113624156) (lf 3219847) (lf 3219847))) (node (node (lf 29139004497941) (lf 9297969740255699828752) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499191) (lf 666607518017028104) (lf 1499191) (lf 1499191)) (node (lf 15638257831) (lf 16375513100) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 9002956971651933814852) (lf 3506491) (lf 3506491))) (node (node (lf 120956816408724) (lf 119852807749656) (lf 120956816408724) (lf 120956816408724)) (node (lf 68723839311925) (lf 990882084351082532) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040714415) (lf 1098959680723976212) (lf 16040714415) (lf 16040714415)) (lf 3457393))) (node (node (node (lf 1204363) (lf 810742501865848876) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 1080956277062533160) (lf 101716168335497) (lf 101716168335497)) (node (lf 1695823) (lf 990902975072010314) (lf 1695823) (lf 1695823)) (node (lf 70926889558077) (lf 8560172049193664806954) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1946263563) (lf 119859854393430) (lf 1946263563) (lf 1946263563)) (node (lf 102816485367955) (lf 100063611879478) (lf 102816485367955) (lf 102816485367955)) (node (lf 68725718556701) (lf 7453367386077380771848) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178773) (lf 1044932977064804402) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 927820696129224720) (lf 1237015) (lf 1237015)) (node (lf 31339772813353) (lf 1044909887320743944) (lf 31339772813353) (lf 31339772813353)) (node (lf 131957033582760) (lf 909834881834975244) (lf 131957033582760) (lf 131957033582760)) (node (lf 3293509) (lf 9003002010946742485066) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 756690504942682140) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 778300) (lf 1564855) (lf 1564855)) (node (lf 140753663525096) (lf 9003056024455457079316) (lf 140753663525096) (lf 140753663525096)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 107214061174830) (lf 4630814725) (lf 4630814725)) (node (lf 102816082665643) (lf 837764092986343468) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728595) (lf 666607512983797768) (lf 1728595) (lf 1728595)) (node (lf 139104664527069) (lf 127555697705016) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 11745222795) (lf 837748699420622864) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834789) (lf 8053751872) (lf 33538661834789) (lf 33538661834789)) (node (lf 942187) (lf 738671705165299724) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 8117477220718175928376) (lf 3408159) (lf 3408159))) (node (node (lf 1269787) (lf 85766202163224) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 111057050353676) (lf 66524816023593) (lf 66524816023593)) (node (lf 15772246187) (lf 127550328799244) (lf 15772246187) (lf 15772246187)) (lf 3195219)) (node (node (lf 417827) (lf 819740898383806492) (lf 417827) (lf 417827)) (node (lf 13222035588) (lf 105015306321970) (lf 13222035588) (lf 13222035588)) (node (lf 9224480056519836713138) (lf 801730897652367396) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 837759150552727568))) (node (node (node (lf 11208351879) (lf 102265520652346) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964941) (lf 810743598491795502) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 666607515668217864) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105535) (lf 134153572876356) (lf 2105535) (lf 2105535))) (node (node (lf 3422724115) (lf 756683907872915472) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 8053768276) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852630117) (lf 1044925280483049484) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 7453376426261984362564) (lf 3375405) (lf 3375405))) (node (node (lf 18143888187405) (lf 810743593928343576) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 945837291984273428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7584211051) (lf 107762072190996) (lf 7584211051) (lf 7584211051)) (lf 3514795)) (node (node (lf 774711505958748292) (lf 1134992876326518812) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6107553867) (lf 990896933730746424) (lf 6107553867) (lf 6107553867)) (node (lf 2023543) (lf 7748542328248197529636) (lf 2023543) (lf 2023543)) (lf 10939449368)))) (node (node (node (node (lf 155655) (lf 1134996726765027356) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 837761893963087912) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241787973) (lf 909835989198389318) (lf 6241787973) (lf 6241787973)) (node (lf 16980599003) (lf 8707745999584586399782) (lf 16980599003) (lf 16980599003))) (node (node (lf 2885787659) (lf 113262784593998) (lf 2885787659) (lf 2885787659)) (node (lf 855780147877691534) (lf 1080962874132299828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1126020867820241050) (lf 127552476479496) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935))) (node (node (lf 83417800140907063963435012) (lf 837748699823554576) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407757334) (lf 9127583752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781927) (lf 891813885987192844) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 8707908145663846449220) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 113255469662232) (lf 221207) (lf 221207)) (node (lf 68723570810925) (lf 12819185706) (lf 68723570810925) (lf 68723570810925)) (node (lf 62129856946257) (lf 8707745989688981749780) (lf 62129856946257) (lf 62129856946257)) (lf 3178869))) (node (node (node (lf 1597587) (lf 927836092177694764) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 1134999473396301864) (lf 128105521160357) (lf 128105521160357)) (node (lf 131405532717255) (lf 134153237332048) (lf 131405532717255) (lf 131405532717255)) (node (lf 68726792364093) (lf 11945869362) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3020136461) (lf 138551552344150) (lf 3020136461) (lf 3020136461)) (node (lf 133602945163411) (lf 102260353269818) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053766813) (lf 9002893888271801679880) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326229) (lf 101160438956088) (lf 3326229) (lf 3326229))) (node (node (lf 5838921751) (lf 1080943082923016208) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558553) (lf 81370235961356) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315742763) (lf 1044942872669356044) (lf 7315742763) (lf 7315742763)) (node (lf 3260743) (lf 1044956066809086032) (lf 3260743) (lf 3260743))) (node (node (lf 2214830105) (lf 6641602571436743295004) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 13557555274) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852679251) (lf 8560054952304818077732) (lf 7852679251) (lf 7852679251)) (lf 3441021))) (node (node (node (lf 11074183301) (lf 981891932828155950) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 927836086473326636) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 828737101985054728) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1056891) (lf 13556596796) (lf 1056891) (lf 1056891))) (node (node (lf 13892968591) (lf 1080943082922508304) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412517) (lf 138546787303488) (lf 64324987412517) (lf 64324987412517)) (node (lf 1892547) (lf 81369229328396) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 9002956965054864048184) (lf 3178789) (lf 3178789))) (node (node (lf 6107389979) (lf 810740295393411096) (lf 6107389979) (lf 6107389979)) (node (lf 101717040857256) (lf 129749620613132) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389500973) (lf 1098993765584617484) (lf 8389500973) (lf 8389500973)) (lf 3408215)) (node (node (lf 1466531) (lf 837755296893321244) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 909832140035276850) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727597867093) (lf 7453313358275015016484) (lf 68727597867093) (lf 68727597867093)) (lf 107212048072720))) (node (node (node (lf 13356032135) (lf 102265520832570) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 6863008549512073887796) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327672045589) (lf 8707529810309797806088) (lf 64327672045589) (lf 64327672045589)) (node (lf 1958079) (lf 13556645962) (lf 1958079) (lf 1958079))) (node (node (lf 10134659219) (lf 774698305040252944) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 1135026961187029078) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852564517) (lf 882798990016725004) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 8707755023276515573828) (lf 3506479) (lf 3506479))) (node (node (lf 51131384569877) (lf 1080962874132037656) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 1062930883168428052) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449960527) (lf 120956211920916) (lf 7449960527) (lf 7449960527)) (lf 3309923)) (node (node (lf 30239724216359) (lf 1134992876326535196) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 108864469516348) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880247) (lf 990882084149657636) (lf 16577880247) (lf 16577880247)) (lf 138551552344088)))) (node (node (node (node (lf 1106053) (lf 92369916002344) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 92364614402088) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241787917) (lf 945864779774967878) (lf 6241787917) (lf 6241787917)) (node (lf 16846250203) (lf 107763548586026) (lf 16846250203) (lf 16846250203))) (node (node (lf 5033517067) (lf 1135020368882270286) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 981883682867068980) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 7748434226463977652232) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 1098976173398392882) (lf 3293449) (lf 3293449))) (node (node (lf 83418980840616371656237060) (lf 927820693310537744) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135801968418983) (lf 882810539452432392) (lf 135801968418983) (lf 135801968418983)) (node (lf 66527500754985) (lf 1044936275599491084) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473729) (lf 945864778902536262) (lf 3473729) (lf 3473729))) (node (node (lf 778263) (lf 119852807929880) (lf 778263) (lf 778263)) (node (lf 95509714816837451367415836) (lf 882810541734133802) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13577380161132323209296) (lf 9002920916466635718676) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309941))) (node (node (node (lf 1409359877) (lf 94568939438124) (lf 1409359877) (lf 1409359877)) (node (lf 1044936279962468516) (lf 1134999473396580392) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 113813011087502) (lf 1098993770618060882) (lf 113813011087502) (lf 113813011087502)) (node (lf 114852565098911132447113276) (lf 129754318340146) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5301739535) (lf 1135026965952036954) (lf 5301739535) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 927843785873408058) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 778327) (lf 945830694042075144) (lf 778327) (lf 778327)) (node (lf 3490073) (lf 882806687403638840) (lf 3490073) (lf 3490073))) (node (node (lf 13745439023113) (lf 9298140877041540218896) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279136281) (lf 1564684) (lf 66524279136281) (lf 66524279136281)) (node (lf 16040960235) (lf 1098987168514752524) (lf 16040960235) (lf 16040960235)) (node (lf 3457357) (lf 8707854110164899299410) (lf 3457357) (lf 3457357))) (node (node (lf 4362346521) (lf 774704905868115996) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 14094426194) (lf 614467) (lf 614467)) (node (lf 16846332147) (lf 108862657576996) (lf 16846332147) (lf 16846332147)) (lf 3383707))) (node (node (node (lf 1105927) (lf 107214463828020) (lf 1105927) (lf 1105927)) (node (lf 8633913990596238000266) (lf 94566053576748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119860928987282) (lf 909801896485683208) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007727) (lf 15838576700) (lf 1007727) (lf 1007727))) (node (node (lf 10035389081661512728588) (lf 6862891436130552741904) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524332597) (lf 981897974504931406) (lf 64325524332597) (lf 64325524332597)) (node (lf 1925283) (lf 11006148620) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 1062957271447273532) (lf 3326245) (lf 3326245))) (node (node (lf 14698127515) (lf 92367030124568) (lf 14698127515) (lf 14698127515)) (node (lf 1531963) (lf 860285395295158292) (lf 1531963) (lf 1531963)) (node (lf 139104127639725) (lf 90169885884436) (lf 139104127639725) (lf 139104127639725)) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 9297996768450533867548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 1062947375842844722) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 112434676543674628493180980) (lf 882795691481989156) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1135014318145765392))) (node (node (node (lf 22541666230281) (lf 1135014320964337722) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611226276) (lf 837768491032854580) (lf 11611226276) (lf 11611226276)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 8658034801) (lf 134153975529546) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013723795) (lf 6862999522521609830416) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 105015306608690) (lf 134702591025301) (lf 134702591025301)) (node (lf 7986815079) (lf 13153894412) (lf 7986815079) (lf 7986815079)) (node (lf 3277107) (lf 8560199085085080240196) (lf 3277107) (lf 3277107))) (node (node (lf 85837127663781805736280076) (lf 1080963973643681816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064504365) (lf 860288694903832612) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175194347) (lf 9002812830075578630164) (lf 16175194347) (lf 16175194347)) (lf 3260777)) (node (node (lf 127005338443943) (lf 774711500521963560) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 891820491177246788) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926621122665) (lf 9003001990056021557284) (lf 70926621122665) (lf 70926621122665)) (lf 878296495806578716)))) (node (node (node (node (lf 1597573) (lf 107213658980392) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 927833887852838952) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315431437) (lf 1044943972181205062) (lf 7315431437) (lf 7315431437)) (node (lf 2072701) (lf 7305793452179133595690) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 131954482479188) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 100061330014262) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241869853) (lf 828737103596027912) (lf 6241869853) (lf 6241869853)) (node (lf 3408145) (lf 891810588123512882) (lf 3408145) (lf 3408145))) (node (node (lf 98966516703378) (lf 79172890787856) (lf 98966516703378) (lf 98966516703378)) (node (lf 9076653869361651826838) (lf 909832137216704520) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13282196226605860028456) (lf 120952453562380) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3178821) (lf 1062960569982255178) (lf 3178821) (lf 3178821))) (node (node (lf 1319055) (lf 131949449314328) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 1098983323848310826) (lf 516155) (lf 516155)) (node (lf 1153054011731837160) (lf 8117513229723985657876) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 94568939716652) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 810742498980167724) (lf 1400875) (lf 1400875)) (node (lf 7583965263) (lf 1062977068226936936) (lf 7583965263) (lf 7583965263)) (node (lf 139105067180253) (lf 111063023042616) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9731956875) (lf 756683904919994384) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 113255469662272) (lf 33538930286643) (lf 33538930286643)) (node (lf 17181671584) (lf 9002956938666584981512) (lf 17181671584) (lf 17181671584)) (node (lf 3473693) (lf 891813886658396216) (lf 3473693) (lf 3473693))) (node (node (lf 84626873552489231146975240) (lf 774704900767711256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 107758515421196) (lf 31339638497305) (lf 31339638497305)) (node (lf 16040943819) (lf 1062960569982205964) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 9003074085033454960744) (lf 3457359) (lf 3457359))) (node (node (lf 1319057) (lf 810733700605444124) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 16376127604) (lf 1663171) (lf 1663171)) (node (lf 16577880243) (lf 127554355527716) (lf 16577880243) (lf 16577880243)) (lf 734172510832263184))) (node (node (node (lf 4765048839) (lf 100066497396790) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 1080958476622889004) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995625029) (lf 1062924286097981448) (lf 51132995625029) (lf 51132995625029)) (node (lf 115457138689183988937637950) (lf 13153992772) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 87970662170760) (lf 9297861653864642740240) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538661720085) (lf 1080977168320561230) (lf 33538661720085) (lf 33538661720085)) (node (lf 7315726437) (lf 891802890870751244) (lf 7315726437) (lf 7315726437)) (node (lf 3162411) (lf 115454224498748) (lf 3162411) (lf 3162411))) (node (node (lf 14698111115) (lf 94562295316504) (lf 14698111115) (lf 14698111115)) (node (lf 32439015923739) (lf 891794096455729172) (lf 32439015923739) (lf 32439015923739)) (node (lf 131957302050988) (lf 91269397528596) (lf 131957302050988) (lf 131957302050988)) (lf 3473755)) (node (node (lf 95119098552453) (lf 85769960554524) (lf 95119098552453) (lf 95119098552453)) (node (lf 1908933) (lf 891817741928415288) (lf 1908933) (lf 1908933)) (node (lf 138554908754100) (lf 882795692287361060) (lf 138554908754100) (lf 138554908754100)) (lf 107213926793240))) (node (node (node (lf 9740061028098951421956) (lf 13086933056) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1433647) (lf 98961684168756) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 91268592222216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105597) (lf 15838576720) (lf 2105597) (lf 2105597))) (node (node (lf 14161436819) (lf 810727103535677456) (lf 14161436819) (lf 14161436819)) (node (lf 1098979476296319124) (lf 115461539487826) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6912794663) (lf 14093533196) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 1098986069003206724) (lf 3522871) (lf 3522871))) (node (node (lf 121506840682645) (lf 927843783054671896) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 909832139095752740) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040943823) (lf 828743700665794580) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 127005875364007) (lf 6715425583125804515368) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315529803) (lf 909834883244310596) (lf 7315529803) (lf 7315529803)) (node (lf 2056315) (lf 97867675353126) (lf 2056315) (lf 2056315)) (lf 89620667170844))))) (node (node (node (node (node (lf 90117) (lf 981891931620196380) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 810740299956912168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315628107) (lf 1044942872669577284) (lf 7315628107) (lf 7315628107)) (node (lf 8255135803) (lf 134151559610406) (lf 8255135803) (lf 8255135803))) (node (node (lf 11342585993) (lf 138549404860480) (lf 11342585993) (lf 11342585993)) (node (lf 11142328850567594819598) (lf 8855364995867386429492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407855819) (lf 9127297032) (lf 138003407855819) (lf 138003407855819)) (node (lf 3285391) (lf 129757136912476) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 819734301314039824) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796967) (lf 860277697908342792) (lf 31339772796967) (lf 31339772796967)) (node (lf 16040911047) (lf 891810587452260364) (lf 16040911047) (lf 16040911047)) (node (lf 3178813) (lf 8560280149878373056580) (lf 3178813) (lf 3178813))) (node (node (lf 120957017759892) (lf 131948912050200) (lf 120957017759892) (lf 120957017759892)) (node (lf 35738221912093) (lf 1044940127917113380) (lf 35738221912093) (lf 35738221912093)) (node (lf 8855513644349823500462) (lf 7748515297854340235284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023))) (node (node (node (lf 1335435) (lf 819749701120606252) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 92367030485032) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535523139655) (lf 1044946171204460618) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727329366109) (lf 8707746001783609655338) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 24740957921293) (lf 131954482479190) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213615283) (lf 1080963974181027894) (lf 133603213615283) (lf 133603213615283)) (node (lf 8389369885) (lf 7748515291257270468616) (lf 8389369885) (lf 8389369885)) (node (lf 3195157) (lf 1062947375842721842) (lf 3195157) (lf 3195157))) (node (node (lf 3691192343) (lf 79170609250320) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 1062924286098661384) (lf 31339772813337) (lf 31339772813337)) (node (lf 7449976939) (lf 107757508788236) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 990907372917112912) (lf 3342661) (lf 3342661))) (node (node (lf 1564815) (lf 756690505076899868) (lf 1564815) (lf 1564815)) (node (lf 1564847) (lf 13154902084) (lf 1564847) (lf 1564847)) (node (lf 1990771) (lf 91270471270436) (lf 1990771) (lf 1990771)) (lf 3375485))) (node (node (node (lf 10000343173) (lf 927848737299611694) (lf 10000343173) (lf 10000343173)) (node (lf 96218878664843) (lf 837764094328520748) (lf 96218878664843) (lf 96218878664843)) (node (lf 50033618231379) (lf 738665108095467528) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153060609606975724) (lf 129754720993336) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13892706443) (lf 79169132363792) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834773) (lf 138546787287104) (lf 33538661834773) (lf 33538661834773)) (node (lf 106994141370981130044981282) (lf 9932275724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 990893079265935416) (lf 3473695) (lf 3473695))) (node (node (lf 1946378251) (lf 85767678558232) (lf 1946378251) (lf 1946378251)) (node (lf 66524816023577) (lf 115455096930316) (lf 66524816023577) (lf 66524816023577)) (node (lf 1941613) (lf 129749620490252) (lf 1941613) (lf 1941613)) (lf 3277139)) (node (node (lf 1351843) (lf 819740899725983772) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 97862910705714) (lf 1630279) (lf 1630279)) (node (lf 2007157) (lf 801730898994544676) (lf 2007157) (lf 2007157)) (lf 89619861864464))) (node (node (node (lf 13355835527) (lf 107214866481210) (lf 13355835527) (lf 13355835527)) (node (lf 33538124849165) (lf 819750793988456494) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158293) (lf 7231790284410349322248) (lf 64327135158293) (lf 64327135158293)) (node (lf 2056439) (lf 13288210502) (lf 2056439) (lf 2056439))) (node (node (lf 5570207763) (lf 756683908007133200) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 138546787303508) (lf 101716973740181) (lf 101716973740181)) (node (lf 7315693637) (lf 1098968476816801804) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 891820483728162884) (lf 3391789) (lf 3391789))) (node (node (lf 33537319477269) (lf 95661806960664) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126004372998078618) (lf 990873288258060308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7584211047) (lf 111060607123476) (lf 7584211047) (lf 7584211047)) (lf 3162467)) (node (node (lf 810740302977712260) (lf 981870486714236956) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7181295691) (lf 1044940129259290680) (lf 7181295691) (lf 7181295691)) (node (lf 8121147479) (lf 8560199067492894195748) (lf 8121147479) (lf 8121147479)) (lf 13086933016)))) (node (node (node (node (lf 155659) (lf 1135014318951071772) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 837761895305265192) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315529797) (lf 909835982755938374) (lf 7315529797) (lf 7315529797)) (node (lf 16980598971) (lf 891803991053746214) (lf 16980598971) (lf 16980598971))) (node (node (lf 5033271307) (lf 981897981551394894) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260774) (lf 98964100251700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1126020867820175514) (lf 129751499767816) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178761) (lf 828760191998033970) (lf 3178761) (lf 3178761))) (node (node (lf 83418980840616371656237074) (lf 837748701299949584) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107957927) (lf 860285394489851912) (lf 101717107957927) (lf 101717107957927)) (node (lf 15503777959) (lf 909828284765110284) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 9003056050843736145988) (lf 3375425) (lf 3375425))) (node (node (lf 221199) (lf 1080977167783411736) (lf 221199) (lf 221199)) (node (lf 68723570810909) (lf 860285396771553322) (lf 68723570810909) (lf 68723570810909)) (node (lf 70926084186217) (lf 9002893894868871446548) (lf 70926084186217) (lf 70926084186217)) (lf 3195253))) (node (node (node (lf 7158066364012550996100) (lf 927848737165393964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 981877085797302312) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813078204559) (lf 990907379560972370) (lf 113813078204559) (lf 113813078204559)) (node (lf 114852675792889672658419804) (lf 107764085456946) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 80999653353768227677749252) (lf 1080983770423492698) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133603213598867) (lf 1080966172667019322) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353181) (lf 7748542312855034740744) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 945857082320977976) (lf 3375385) (lf 3375385))) (node (node (lf 12282159251) (lf 79172890968080) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 105014366601228) (lf 66524816023607) (lf 66524816023607)) (node (lf 8255266891) (lf 1062957271447273484) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 1098999263142838352) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 774704902110019612) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 655423) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852679219) (lf 97867541135396) (lf 7852679219) (lf 7852679219)) (lf 3506557))) (node (node (node (lf 13221666949) (lf 1080971124630487086) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 94563637657644) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 102158438020455122562727954) (lf 74770817318920) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1056887) (lf 655420) (lf 1056887) (lf 1056887))) (node (node (lf 7600842263877932630150) (lf 79172890460176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 131949449314368) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892515) (lf 945837291111350284) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8560280143281303289912) (lf 3195173) (lf 3195173))) (node (node (lf 10537361555) (lf 819747494782369816) (lf 10537361555) (lf 10537361555)) (node (lf 12416630964) (lf 134153237331980) (lf 12416630964) (lf 12416630964)) (node (lf 110016824881924623630630956) (lf 1044956066809085964) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424599)) (node (node (lf 1351717) (lf 837755298235498524) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 945860937054306354) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528305913909) (lf 828752496758816804) (lf 66528305913909) (lf 66528305913909)) (lf 981891930814890000))) (node (node (node (lf 7305658333200028598407) (lf 107214866661434) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532865973856059404) (lf 819754092523339828) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327135043605) (lf 9002677715489687502856) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058960071049406) (lf 120959835799626) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10403094675) (lf 774698306382430224) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573461) (lf 131949449314390) (lf 134702322573461) (lf 134702322573461)) (node (lf 6778560549) (lf 1044928579017981964) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 9002902928456405270596) (lf 3162419) (lf 3162419))) (node (node (lf 51131384569869) (lf 98964099989528) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 1098983322371915796) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449927759) (lf 129752305074196) (lf 7449927759) (lf 7449927759)) (lf 3342691)) (node (node (lf 88859811084653856798556166) (lf 6715389554328785485864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 6375997500) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781943) (lf 1044925280483409956) (lf 16577781943) (lf 16577781943)) (lf 756694358065217564)))) (node (node (node (node (lf 1138821) (lf 107213658521640) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 92364748619816) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315529741) (lf 990900782491205702) (lf 7315529741) (lf 7315529741)) (node (lf 16846250171) (lf 11409162282) (lf 16846250171) (lf 16846250171))) (node (node (lf 11476787339) (lf 10939449428) (lf 11476787339) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 1080962874669400116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68725718605909) (lf 8707664918298619166728) (lf 68725718605909) (lf 68725718605909)) (node (lf 3326217) (lf 882803388868755506) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626131) (lf 79170474868752) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 882780300131205128) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13282160193960349040680) (lf 107756703416332) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506497) (lf 1098987168514834502) (lf 3506497) (lf 3506497))) (node (node (lf 86441664369572614215221262) (lf 131948912230424) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 95509714830349899516968988) (lf 891817740988891178) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 132507192107241) (lf 990873288056635412) (lf 132507192107241) (lf 132507192107241)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 981879287706239020) (lf 2483101701) (lf 2483101701)) (node (lf 1044928033423917192) (lf 6862999537914772619308) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130855776895118) (lf 1044956066809110620) (lf 130855776895118) (lf 130855776895118)) (node (lf 114852675792886373586534460) (lf 134152364916786) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5301723147) (lf 131954482544752) (lf 5301723147) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 1135009369000935482) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778319) (lf 990866690986868744) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 7748515317645549535288) (lf 3375389) (lf 3375389))) (node (node (lf 31337759301653) (lf 1080943083460100112) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542185) (lf 778252) (lf 35737953542185) (lf 35737953542185)) (node (lf 16846266603) (lf 111056043720716) (lf 16846266603) (lf 16846266603)) (node (lf 3490125) (lf 9003002015344788996178) (lf 3490125) (lf 3490125))) (node (node (lf 4362346513) (lf 6862999529118679597084) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 14765514844) (lf 680003) (lf 680003)) (node (lf 16443662547) (lf 111061680865316) (lf 16443662547) (lf 16443662547)) (lf 3408255))) (node (node (node (lf 1006706695) (lf 98966986227764) (lf 1006706695) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 1135001672419377196) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133055068520594) (lf 74772159496200) (lf 133055068520594) (lf 133055068520594)) (node (lf 1007711) (lf 16375513148) (lf 1007711) (lf 1007711))) (node (node (lf 87970662170760) (lf 702640711002193936) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339638464533) (lf 1080977167783477326) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990851) (lf 828752495148040204) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1098986069003108412) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 1134999473395925016) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487979) (lf 860288693830090772) (lf 33539064487979) (lf 33539064487979)) (node (lf 139104396091565) (lf 6567779561946705330196) (lf 139104396091565) (lf 139104396091565)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 85767544635420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630405) (lf 1098983324385181746) (lf 1630405) (lf 1630405)) (node (lf 112434676557187076642734132) (lf 909817289648865316) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 107212852920344))) (node (node (node (lf 9740061023700435124228) (lf 113262784528448) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129753983303844) (lf 8855274923874838855732) (lf 129753983303844) (lf 129753983303844)) (node (lf 51133398278219) (lf 738665111048454152) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658034753) (lf 14093533264) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161207443) (lf 810727102059282448) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 12818571324) (lf 134702322458773) (lf 134702322458773)) (node (lf 7047274567) (lf 13288128524) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 8707773037675025088580) (lf 3309875) (lf 3309875))) (node (node (lf 85837127663780156267462668) (lf 100063611633688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504349) (lf 105014366797860) (lf 33539064504349) (lf 33539064504349)) (node (lf 16175194343) (lf 828743699323617300) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 100616656707719) (lf 774711502937882664) (lf 100616656707719) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 891820484734795844) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528306077753) (lf 8707908128071660404772) (lf 66528306077753) (lf 66528306077753)) (lf 878297595318222876)))) (node (node (node (node (lf 1138823) (lf 1134999476013858856) (lf 1138823) (lf 1138823)) (node (lf 101716168335525) (lf 927833890268758056) (lf 101716168335525) (lf 101716168335525)) (node (lf 7315628045) (lf 1062958376529264710) (lf 7315628045) (lf 7315628045)) (node (lf 68727732084845) (lf 7453367404769078444074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624500363) (lf 13087211604) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 1080963973643763766) (lf 102816619602099) (lf 102816619602099)) (node (lf 68725718605853) (lf 8117396129536604045320) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457297) (lf 909824986633027634) (lf 3457297) (lf 3457297))) (node (node (lf 98966046916740) (lf 1134986279256588304) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653868811560468630) (lf 105012487913480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16175145191) (lf 127550328635404) (lf 16175145191) (lf 16175145191)) (node (lf 3195205) (lf 1098989367538090058) (lf 3195205) (lf 3195205))) (node (node (lf 1564833) (lf 6641584557038233780252) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 12819251250) (lf 516151) (lf 516151)) (node (lf 132507124990184) (lf 9002956945263654748180) (lf 132507124990184) (lf 132507124990184)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 1135001675037114412) (lf 4630618117) (lf 4630618117)) (node (lf 32438747504683) (lf 9297969755648862617644) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465169) (lf 1062977062656868447) (lf 5436465169) (lf 5436465169)) (node (lf 141304224719085) (lf 12348686392) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9731956871) (lf 774698303697911824) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 113257751363648) (lf 31339638579237) (lf 31339638579237)) (node (lf 843877) (lf 8560280116893024223240) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 7748524324844804292664) (lf 3490077) (lf 3490077))) (node (node (lf 10330320810210796666888) (lf 810733698323546136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279119913) (lf 108864469516300) (lf 66524279119913) (lf 66524279119913)) (node (lf 16040943787) (lf 1098989367538040844) (lf 16040943787) (lf 16040943787)) (lf 3490127)) (node (node (lf 303139) (lf 8855247889082935050268) (lf 303139) (lf 303139)) (node (lf 1728707) (lf 16375513183) (lf 1728707) (lf 1728707)) (node (lf 16846315731) (lf 129753378816036) (lf 16846315731) (lf 16846315731)) (lf 878287698908119056))) (node (node (node (lf 9597689991) (lf 107214598045750) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964965) (lf 1135001672419835948) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045651) (lf 1098953083653816328) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105595) (lf 115461874925636) (lf 2105595) (lf 2105595))) (node (node (lf 10738606216) (lf 6346436645261274316816) (lf 10738606216) (lf 10738606216)) (node (lf 64325524299813) (lf 1135020364117508174) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852597349) (lf 909817289648668684) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 129749620490300) (lf 3244331) (lf 3244331))) (node (node (lf 14698373275) (lf 1080958476085461016) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550600218) (lf 909832138022010900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138554371817644) (lf 97866467393556) (lf 138554371817644) (lf 138554371817644)) (lf 3490139)) (node (node (lf 99517145063557) (lf 1134992876326354972) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613961) (lf 909832140437930040) (lf 1613961) (lf 1613961)) (node (lf 16443654324) (lf 891802891542118436) (lf 16443654324) (lf 16443654324)) (lf 13086752792))) (node (node (node (lf 9731907719) (lf 119857706909760) (lf 9731907719) (lf 9731907719)) (node (lf 25841409253391) (lf 98961818386484) (lf 25841409253391) (lf 25841409253391)) (node (lf 104576584825608357357895706) (lf 7231889363602151653384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105585) (lf 16375513168) (lf 2105585) (lf 2105585))) (node (node (lf 7748434236364146507923) (lf 8043591143241168617488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 105012487356424) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16040927463) (lf 14764703756) (lf 16040927463) (lf 16040927463)) (node (lf 3359035) (lf 8117513256112264724548) (lf 3359035) (lf 3359035))) (node (node (lf 87971467575444) (lf 1135009369000722456) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723570860061) (lf 909817291058266148) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943791) (lf 7748461254658811691028) (lf 16040943791) (lf 16040943791)) (lf 3211631)) (node (node (lf 6715398561535624495238) (lf 6862999535715749363752) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436432397) (lf 107758515519556) (lf 5436432397) (lf 5436432397)) (node (lf 8389615731) (lf 101166210285606) (lf 8389615731) (lf 8389615731)) (lf 107212853215260))))) (node (node (node (node (node (lf 155653) (lf 1080971123422527516) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 819747495453573160) (lf 1384489) (lf 1384489)) (node (lf 6241738765) (lf 1062957271447494724) (lf 6241738765) (lf 6241738765)) (node (lf 16980599027) (lf 801731997163995174) (lf 16980599027) (lf 16980599027))) (node (node (lf 756683911430455428) (lf 138551552344128) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971431) (lf 927840487338524724) (lf 131403384971431) (lf 131403384971431)) (node (lf 1126020867820241098) (lf 9127460872) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3293443) (lf 134155183489116) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 819734305072136208) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 860280996443275272) (lf 30239992635415) (lf 30239992635415)) (node (lf 16040911015) (lf 1044932977064558604) (lf 16040911015) (lf 16040911015)) (node (lf 3277117) (lf 8707854102468317904964) (lf 3277117) (lf 3277117))) (node (node (lf 270363) (lf 8053587992) (lf 270363) (lf 270363)) (node (lf 68723839311917) (lf 1062939679261450276) (lf 68723839311917) (lf 68723839311917)) (node (lf 1974385) (lf 8117450179329202356244) (lf 1974385) (lf 1974385)) (lf 3506545))) (node (node (node (lf 1597579) (lf 837764099630121004) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 1134999473396285480) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806791) (lf 1098989372571549770) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329366077) (lf 8707908131370195288106) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946296333) (lf 13087211606) (lf 1946296333) (lf 1946296333)) (node (lf 102816619585683) (lf 1135007169977974838) (lf 102816619585683) (lf 102816619585683)) (node (lf 16980353243) (lf 8117450172732132589576) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 8707854092572713254962) (lf 3277077) (lf 3277077))) (node (node (lf 5838675991) (lf 1134986279256752144) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 1098983321566609416) (lf 66524279136309) (lf 66524279136309)) (node (lf 8255283307) (lf 945863679390810124) (lf 8255283307) (lf 8255283307)) (node (lf 3162439) (lf 1044950569250865232) (lf 3162439) (lf 3162439))) (node (node (lf 855771900466610318) (lf 756690507358601244) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 11806492703664705601592) (lf 13154115652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986913395) (lf 747687702123823140) (lf 7986913395) (lf 7986913395)) (lf 3391869))) (node (node (node (lf 11074084997) (lf 107214061338670) (lf 11074084997) (lf 11074084997)) (node (lf 129204361732267) (lf 837764096744439852) (lf 129204361732267) (lf 129204361732267)) (node (lf 63227757748243) (lf 9126903816) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153060609606975708) (lf 134152767569976) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11745222791) (lf 927820693310210064) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299827) (lf 119852807929920) (lf 64325524299827) (lf 64325524299827)) (node (lf 1925351) (lf 81367887151116) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 1044936275599687736) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 85769960259608) (lf 3959660571) (lf 3959660571)) (node (lf 66524279021593) (lf 127556167467020) (lf 66524279021593) (lf 66524279021593)) (node (lf 68726792478765) (lf 134148203872268) (lf 68726792478765) (lf 68726792478765)) (lf 3342675)) (node (node (lf 1368227) (lf 819740899860201500) (lf 1368227) (lf 1368227)) (node (lf 12027736550504854511682) (lf 882810542271004722) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68727597867123) (lf 9002812838871671652388) (lf 68727597867123) (lf 68727597867123)) (lf 107212047908880))) (node (node (node (lf 11208417415) (lf 927848738104918074) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723173) (lf 837765196256067630) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045637) (lf 7748299118475156291592) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056431) (lf 120959567364166) (lf 2056431) (lf 2056431))) (node (node (lf 3422740499) (lf 756683910288834576) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025331) (lf 1080983764853276758) (lf 134702591025331) (lf 134702591025331)) (node (lf 7315693605) (lf 11408850956) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 7748524331441874059332) (lf 3457325) (lf 3457325))) (node (node (lf 33537050976269) (lf 819754091852234776) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998013082) (lf 1044940126843371540) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7584211023) (lf 9932767252) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 810742502000967812) (lf 1080949679992782876) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302214667) (lf 1098983324787834936) (lf 5302214667) (lf 5302214667)) (node (lf 8121147447) (lf 9002920925262728740900) (lf 8121147447) (lf 8121147447)) (lf 119859854393368)))) (node (node (node (node (lf 548875) (lf 774711505823563816) (lf 548875) (lf 548875)) (node (lf 31338833174537) (lf 837761897721184296) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436383245) (lf 108864469598278) (lf 5436383245) (lf 5436383245)) (node (lf 16846315739) (lf 101166478721066) (lf 16846315739) (lf 16846315739))) (node (node (lf 2885804043) (lf 1080977173353726030) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260750) (lf 981883680853770292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1126020317460381850) (lf 134149546344456) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211529) (lf 9002839868166017318962) (lf 3211529) (lf 3211529))) (node (node (lf 83418980840614172431630340) (lf 837748703581650960) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669491) (lf 860288693024784392) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076870068535266164902) (lf 101160438923276) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 9003074065242245660740) (lf 3408193) (lf 3408193))) (node (node (lf 778267) (lf 5772050456) (lf 778267) (lf 778267)) (node (lf 68723570745373) (lf 860288695306485802) (lf 68723570745373) (lf 68723570745373)) (node (lf 62129722695761) (lf 891794095449096212) (lf 62129722695761) (lf 62129722695761)) (lf 3228021))) (node (node (node (lf 1089541) (lf 94568939421740) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 9298140890235679752232) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405532684431) (lf 1044950569250971730) (lf 131405532684431) (lf 131405532684431)) (node (lf 114852675792889672658288700) (lf 11946033202) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1140973579) (lf 119859854639194) (lf 1140973579) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 1135009369000771642) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138553297944732) (lf 8560199052099731406856) (lf 138553297944732) (lf 138553297944732)) (node (lf 3408153) (lf 1098979471933276216) (lf 3408153) (lf 3408153))) (node (node (lf 12282159239) (lf 1134986279256768528) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 90166329114636) (lf 31339772715033) (lf 31339772715033)) (node (lf 8255266859) (lf 1098986069003108364) (lf 8255266859) (lf 8255266859)) (node (lf 3342663) (lf 1099005860212703312) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 774704903452196892) (lf 4362346525) (lf 4362346525)) (node (lf 565315) (lf 1564752) (lf 565315) (lf 565315)) (node (lf 7718199347) (lf 101166076067876) (lf 7718199347) (lf 7718199347)) (lf 3539325))) (node (node (node (lf 13221798021) (lf 107214061633582) (lf 13221798021) (lf 13221798021)) (node (lf 8633913991695816810658) (lf 981879282807078956) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 102158438020456222074355730) (lf 882780298318807048) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1056879) (lf 14764703804) (lf 1056879) (lf 1056879))) (node (node (lf 1187857) (lf 6198808649475800924176) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 113255469711438) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990891) (lf 1044916484389896204) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 909834881834975292) (lf 3260709) (lf 3260709))) (node (node (lf 10537361547) (lf 92363272028184) (lf 10537361547) (lf 10537361547)) (node (lf 12416630952) (lf 738671709124853780) (lf 12416630952) (lf 12416630952)) (node (lf 139104396091627) (lf 1062977062656868364) (lf 139104396091627) (lf 139104396091627)) (lf 3473751)) (node (node (lf 88253503491431971867082756) (lf 837755298369716252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503843527) (lf 990896933328093234) (lf 15503843527) (lf 15503843527)) (node (lf 112434676557187077582389300) (lf 8117396144929766834212) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 1080971122617221136))) (node (node (node (lf 1122313) (lf 102265521111098) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856010252) (lf 819754093865517108) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12618104422856248672278) (lf 90169080578056) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8658067577) (lf 127556905664586) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013707411) (lf 774698308798349328) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 138546787582038) (lf 101716973625493) (lf 101716973625493)) (node (lf 1892455) (lf 12348489740) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 909834882237677636) (lf 3195187) (lf 3195187))) (node (node (lf 85837127537679366701088780) (lf 837769590141796376) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026781) (lf 12819136548) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449731119) (lf 134150351650836) (lf 7449731119) (lf 7449731119)) (lf 3178857)) (node (node (lf 88859811120682653817520134) (lf 774711499179786280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 127556167467068) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 135805928259766) (lf 1098968476817162276) (lf 135805928259766) (lf 135805928259766)) (lf 878294296783290396)))) (node (node (node (node (lf 1204357) (lf 92364614205475) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 92367030321192) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628101) (lf 990900776048754758) (lf 7315628101) (lf 7315628101)) (node (lf 16846119099) (lf 127554758180906) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624270987) (lf 13086933076) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 1135006070466347060) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398294557) (lf 9002812823478508863496) (lf 51133398294557) (lf 51133398294557)) (node (lf 3293453) (lf 8117450195821876772914) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626117) (lf 981863889644290064) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 891817738707189768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13282196222757368004648) (lf 5369200652) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522881) (lf 945866977925791818) (lf 3522881) (lf 3522881))) (node (node (lf 1319067) (lf 8053768216) (lf 1319067) (lf 1319067)) (node (lf 1564735) (lf 909832139498405930) (lf 1564735) (lf 1564735)) (node (lf 141303419347177) (lf 1044916484390387732) (lf 141303419347177) (lf 141303419347177)) (lf 3375481))) (node (node (node (lf 4630585349) (lf 981891932693938220) (lf 4630585349) (lf 4630585349)) (node (lf 1044936279962468488) (lf 810742495222071340) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130855776862350) (lf 1062970465587028060) (lf 130855776862350) (lf 130855776862350)) (node (lf 139105067245805) (lf 12348522552) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301723143) (lf 138551552344184) (lf 5301723143) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 981886979388653626) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2105565) (lf 1044909887320621064) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 8117450199120411656248) (lf 3391773) (lf 3391773))) (node (node (lf 18143619751945) (lf 1134986279257047056) (lf 18143619751945) (lf 18143619751945)) (node (lf 35737953542169) (lf 105015306240012) (lf 35737953542169) (lf 35737953542169)) (node (lf 15906726091) (lf 945866977925742604) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 9003056064037875679324) (lf 3359055) (lf 3359055))) (node (node (lf 10805813393) (lf 810733699129049116) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 15570821224) (lf 1614019) (lf 1614019)) (node (lf 16443662515) (lf 11006509092) (lf 16443662515) (lf 16443662515)) (lf 3506559))) (node (node (node (lf 2617319431) (lf 107214464286772) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 1080958476085788716) (lf 1417261) (lf 1417261)) (node (lf 1089990970752647314) (lf 990866690986311688) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974959) (lf 108864805060676) (lf 974959) (lf 974959))) (node (node (lf 9731948680) (lf 702640712344371216) (lf 9731948680) (lf 9731948680)) (node (lf 64325255864357) (lf 113257751429198) (lf 64325255864357) (lf 64325255864357)) (node (lf 1990819) (lf 90163980304396) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 945866977925742652) (lf 3211559) (lf 3211559))) (node (node (lf 14698111123) (lf 810742494416699416) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487963) (lf 882810540257738772) (lf 33539064487963) (lf 33539064487963)) (node (lf 138554573168874) (lf 7453223277486374420500) (lf 138554573168874) (lf 138554573168874)) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 85767678853148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1908935) (lf 105015708975160) (lf 1908935) (lf 1908935)) (node (lf 139104664576181) (lf 1098968476816998436) (lf 139104664576181) (lf 139104664576181)) (lf 107213658325016))) (node (node (node (lf 9740061028098481635332) (lf 13086916672) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15839109290) (lf 837768494790950964) (lf 15839109290) (lf 15839109290)) (node (lf 67626072694859) (lf 8117306057544056471560) (lf 67626072694859) (lf 67626072694859)) (node (lf 8657969217) (lf 14764703824) (lf 8657969217) (lf 8657969217))) (node (node (lf 12013756563) (lf 7600869285471334072336) (lf 12013756563) (lf 12013756563)) (node (lf 828761849185206420) (lf 107764958093380) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 7047274535) (lf 13556596748) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 9002920942854914785348) (lf 3326259) (lf 3326259))) (node (node (lf 85837127663781805736230924) (lf 1135007169977434136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860085) (lf 882810541331480612) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175194319) (lf 7231952420594004721684) (lf 16175194319) (lf 16175194319)) (lf 3342697)) (node (node (lf 127005875314855) (lf 783718699776720936) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436432453) (lf 909834881834975295) (lf 5436432453) (lf 5436432453)) (node (lf 13872528070710259515448) (lf 93469628776486) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 819744752848519196)))) (node (node (node (node (lf 1204359) (lf 783720904101576748) (lf 1204359) (lf 1204359)) (node (lf 92919941079177) (lf 92364748783656) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124504285802479684) (lf 1062958370959122502) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 68727732084797) (lf 7748515309948968140842) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 909820593553129611) (lf 138551552344148) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 100617462112403) (lf 100063611715638) (lf 100617462112403) (lf 100617462112403)) (node (lf 8389369941) (lf 990866690986704904) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 945853783786258482) (lf 3490065) (lf 3490065))) (node (node (lf 810733704834072708) (lf 927820693713305616) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1515577) (lf 990896930509520904) (lf 1515577) (lf 1515577)) (node (lf 15638257833) (lf 129749620326412) (lf 15638257833) (lf 15638257833)) (node (lf 3227973) (lf 8117513259410799607882) (lf 3227973) (lf 3227973))) (node (node (lf 1269911) (lf 6862945485923151052828) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 12819300408) (lf 516143) (lf 516143)) (node (lf 140753663541484) (lf 8560280123490093989908) (lf 140753663541484) (lf 140753663541484)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 837765199141748782) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 819749694476828716) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434513) (lf 1099005865245966440) (lf 62127843434513) (lf 62127843434513)) (node (lf 141304224719069) (lf 115461069619256) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11745239183) (lf 810727101253746704) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579221) (lf 1135020364117164096) (lf 31339638579221) (lf 31339638579221)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 9002902921859335503928) (lf 3522845) (lf 3522845))) (node (node (lf 10330428900450345598996) (lf 819740897712504856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279119897) (lf 108858027065356) (lf 66524279119897) (lf 66524279119897)) (node (lf 16846250187) (lf 115454224498700) (lf 16846250187) (lf 16846250187)) (lf 3539279)) (node (node (lf 319523) (lf 810733702887145500) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 860288695843356722) (lf 1613893) (lf 1613893)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699)) (lf 878294295977984016))) (node (node (node (lf 10134560903) (lf 981884785264377910) (lf 10134560903) (lf 10134560903)) (node (lf 33538124898317) (lf 810743594733699118) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995624981) (lf 6051198663690790535176) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105591) (lf 120959433146436) (lf 2105591) (lf 2105591))) (node (node (lf 1204243) (lf 6641584550441164013584) (lf 1204243) (lf 1204243)) (node (lf 64325524299797) (lf 119852807929940) (lf 64325524299797) (lf 64325524299797)) (node (lf 7047258181) (lf 90165322481676) (lf 7047258181) (lf 7047258181)) (node (lf 3260715) (lf 134148203872316) (lf 3260715) (lf 3260715))) (node (node (lf 1286173) (lf 94566053412888) (lf 1286173) (lf 1286173)) (node (lf 94905178124557991190806554) (lf 909808494965243924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 138554573168812) (lf 101165002326036) (lf 138554573168812) (lf 138554573168812)) (lf 3539291)) (node (node (lf 99517413499013) (lf 927827290917290012) (lf 99517413499013) (lf 99517413499013)) (node (lf 1908873) (lf 105015709139000) (lf 1908873) (lf 1908873)) (node (lf 138554908754100) (lf 8117459195324550135844) (lf 138554908754100) (lf 138554908754100)) (lf 113262784528408))) (node (node (node (lf 11342520455) (lf 119859854393408) (lf 11342520455) (lf 11342520455)) (node (lf 61026049810471) (lf 1080962874132135988) (lf 61026049810471) (lf 61026049810471)) (node (lf 121510733439179) (lf 7453250292487068925960) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 120960372670546) (lf 3162371) (lf 3162371))) (node (node (lf 1220629) (lf 8855247882485865283600) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 74773166129160) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16577798375) (lf 15570108428) (lf 16577798375) (lf 16577798375)) (node (lf 3391803) (lf 8560235113882099269700) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489084564) (lf 5637668888) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738221977645) (lf 105014366961700) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911055) (lf 9002839851673342902292) (lf 16040911055) (lf 16040911055)) (lf 3285391)) (node (node (lf 8486322024707362447522) (lf 810740296198815784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 6241738821) (lf 945863680263340100) (lf 6241738821) (lf 6241738821)) (node (lf 8389615723) (lf 11140562982) (lf 8389615723) (lf 8389615723)) (lf 927848736091652124))))) (node (node (node (node (node (lf 286725) (lf 107212853674012) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 819747499211669544) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480589) (lf 1098986074036666436) (lf 7315480589) (lf 7315480589)) (node (lf 16980599019) (lf 882796791798988838) (lf 16980599019) (lf 16980599019))) (node (node (lf 1138699) (lf 113262784577614) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 981883680853753908) (lf 131403384971407) (lf 131403384971407)) (node (lf 990912328639266970) (lf 120955406614536) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 129757942218856) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 9297978747454954586128) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 12818907144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781959) (lf 882806686598234124) (lf 16577781959) (lf 16577781959)) (node (lf 3326269) (lf 9003002007648207601732) (lf 3326269) (lf 3326269))) (node (node (lf 778273) (lf 138546787123224) (lf 778273) (lf 778273)) (node (lf 68723839311901) (lf 12819152934) (lf 68723839311901) (lf 68723839311901)) (node (lf 62129856946281) (lf 8560172037099036901396) (lf 62129856946281) (lf 62129856946281)) (lf 3539313))) (node (node (node (lf 1335443) (lf 94568939257900) (lf 1335443) (lf 1335443)) (node (lf 101716168319113) (lf 92367030501416) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 120959097602128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727329235005) (lf 101167015591986) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3020038157) (lf 138549404860502) (lf 3020038157) (lf 3020038157)) (node (lf 133603213631667) (lf 102260219052090) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853149) (lf 8707745983091911983112) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 882806686598266936) (lf 3293461) (lf 3293461))) (node (node (lf 5838659603) (lf 981863889644470288) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558569) (lf 105013292728332) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315742795) (lf 990899676335603724) (lf 7315742795) (lf 7315742795)) (node (lf 3211591) (lf 1098993765584617552) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 9297915703657241051164) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 13289119814) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255348851) (lf 93469494558756) (lf 8255348851) (lf 8255348851)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 107214061355054) (lf 13221568645) (lf 13221568645)) (node (lf 102815948431499) (lf 9297996777246626889772) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 801715503818178568) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153060609606910172) (lf 13153894460) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13892706439) (lf 79170474541072) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 8053768256) (lf 29140480991253) (lf 29140480991253)) (node (lf 1990887) (lf 882786895388639244) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1098979471933440056) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 774711497837576216) (lf 6107144219) (lf 6107144219)) (node (lf 101717107974313) (lf 127550328922124) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389533805) (lf 1044950569250865164) (lf 8389533805) (lf 8389533805)) (lf 3359063)) (node (node (lf 1400995) (lf 819740902141902876) (lf 1400995) (lf 1400995)) (node (lf 12027664488512300269574) (lf 891817741525762098) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528306159701) (lf 828752495416639524) (lf 66528306159701) (lf 66528306159701)) (lf 927848735286345744))) (node (node (node (lf 13355901063) (lf 107214866645050) (lf 13355901063) (lf 13355901063)) (node (lf 59926403915789) (lf 95665565204526) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995510293) (lf 8117233999950018412552) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023663) (lf 129755660517446) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 6641602564839673528336) (lf 5570453523) (lf 5570453523)) (node (lf 99517816152213) (lf 119854821228630) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852564549) (lf 93462515236876) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 8117459212916736180292) (lf 3359023) (lf 3359023))) (node (node (lf 51129237020685) (lf 98960341893144) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 1044916484390510612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584210991) (lf 115458653700116) (lf 7584210991) (lf 7584210991)) (lf 3260771)) (node (node (lf 1368103) (lf 85769960734748) (lf 1368103) (lf 1368103)) (node (lf 58829174300683) (lf 107764957872188) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986667575) (lf 945846087204864036) (lf 7986667575) (lf 7986667575)) (lf 13087211544)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878296496611885096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 9297996775047603634216) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628113) (lf 945864786217418822) (lf 7315628113) (lf 7315628113)) (node (lf 16846315707) (lf 11408998442) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033385995) (lf 113262784872526) (lf 5033385995) (lf 5033385995)) (node (lf 1071961176664227982) (lf 98964100268084) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 801715505831755784) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 891810587452342322) (lf 3260681) (lf 3260681))) (node (node (lf 83418980840616371454885892) (lf 9297996761853464100880) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 105012487749640) (lf 135802102669479) (lf 135802102669479)) (node (lf 1908841) (lf 990893079265738764) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 7748542346939895201862) (lf 3440961) (lf 3440961))) (node (node (lf 188431) (lf 8053751832) (lf 188431) (lf 188431)) (node (lf 95509714830349899919687708) (lf 93464864194602) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13577380161132323242064) (lf 7748542319452104507412) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3277173))) (node (node (node (lf 872488965) (lf 107213927120940) (lf 872488965) (lf 872488965)) (node (lf 828755251310133384) (lf 1080956277599633448) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130855776895174) (lf 1062964968028889170) (lf 130855776895174) (lf 130855776895174)) (node (lf 114852675792889672121417788) (lf 115460666966066) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154255887) (lf 1135026963804553306) (lf 3154255887) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 927843783591706682) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 778331) (lf 8707773004689676255240) (lf 778331) (lf 778331)) (node (lf 3424537) (lf 7453367412465659838520) (lf 3424537) (lf 3424537))) (node (node (lf 100065692762246) (lf 981863891657768976) (lf 100065692762246) (lf 100065692762246)) (node (lf 66524279136297) (lf 105014769303564) (lf 66524279136297) (lf 66524279136297)) (node (lf 7181262891) (lf 1044943972181000204) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 1099008059235991632) (lf 3162443) (lf 3162443))) (node (node (lf 2214797329) (lf 774704903586414620) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 778320) (lf 581699) (lf 581699)) (node (lf 16577896691) (lf 11006345252) (lf 16577896691) (lf 16577896691)) (lf 3359103))) (node (node (node (lf 882795696851320965) (lf 1135002774548742190) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 8633859947400709554314) (lf 1080958476085624876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133055538421954) (lf 891787497707765768) (lf 133055538421954) (lf 133055538421954)) (node (lf 1056863) (lf 15570108476) (lf 1056863) (lf 1056863))) (node (node (lf 44531361882121) (lf 6641530507245635469328) (lf 44531361882121) (lf 44531361882121)) (node (lf 33538930286613) (lf 113257751412814) (lf 33538930286613) (lf 33538930286613)) (node (lf 1925315) (lf 1098959680723648524) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 107757508788284) (lf 3309861) (lf 3309861))) (node (node (lf 12550643867) (lf 92364614205464) (lf 12550643867) (lf 12550643867)) (node (lf 12416614568) (lf 12819005460) (lf 12416614568) (lf 12416614568)) (node (lf 132507057873069) (lf 1099005860212703244) (lf 132507057873069) (lf 132507057873069)) (lf 3490135)) (node (node (lf 88255274414894044227608610) (lf 8855274910680699322396) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13893165191) (lf 1044940128856637490) (lf 13893165191) (lf 13893165191)) (node (lf 112434528969722038816768052) (lf 9002839860469435924516) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 107212048367632))) (node (node (node (lf 13745036271623) (lf 107214866939962) (lf 13745036271623) (lf 13745036271623)) (node (lf 130303739125925) (lf 819754096281436212) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104422856248573974) (lf 738665109706276872) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8658067521) (lf 129755928952906) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161191059) (lf 6715425569931664982032) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 12818571276) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449944167) (lf 491532) (lf 7449944167) (lf 7449944167)) (node (lf 3227955) (lf 7748542345840383574084) (lf 3227955) (lf 3227955))) (node (node (lf 85837127663781805736280084) (lf 100059853537304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311931) (lf 860285396368900132) (lf 68723839311931) (lf 68723839311931)) (node (lf 110620845065368920025317422) (lf 801722102901522452) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211625)) (node (node (lf 100617059377319) (lf 7600833269868454576168) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 134153237332028) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528440393833) (lf 8560280132286187012132) (lf 66528440393833) (lf 66528440393833)) (lf 774708756574732316)))) (node (node (node (node (lf 1335429) (lf 92369916461096) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 1134999473396121640) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241689613) (lf 1044943978019749958) (lf 6241689613) (lf 6241689613)) (node (lf 9298289549712696230074) (lf 129753781469226) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476885643) (lf 119859854393428) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 100061195796534) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8389369947) (lf 7453313342881852227592) (lf 8389369947) (lf 8389369947)) (node (lf 3375377) (lf 8707746006181656166450) (lf 3375377) (lf 3375377))) (node (node (lf 85771907383428) (lf 1080943082922835984) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 891787499385962504) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13282196226605860044840) (lf 115454224334860) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3547567) (lf 990902974870585418) (lf 3547567) (lf 3547567))) (node (node (lf 1319063) (lf 138546787303448) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 1044940128319766570) (lf 532543) (lf 532543)) (node (lf 1153054011731837160) (lf 1098959680724140052) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 1080958479508570156) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962452104) (lf 810742496564248620) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1071970524325265550) (lf 1098999268176199772) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139105067245789) (lf 107764488110136) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5301985295) (lf 702640708586242064) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 113255335444544) (lf 1482805) (lf 1482805)) (node (lf 1810593) (lf 8117513223126915891208) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 9002893914660080746552) (lf 3440925) (lf 3440925))) (node (node (lf 31337759285257) (lf 756690501989793816) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023605) (lf 107756703440908) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906726059) (lf 990902974870536204) (lf 15906726059) (lf 15906726059)) (node (lf 3408207) (lf 9003074078436385194076) (lf 3408207) (lf 3408207))) (node (node (lf 1319069) (lf 810733700471226396) (lf 1319069) (lf 1319069)) (node (lf 1630403) (lf 15839256684) (lf 1630403) (lf 1630403)) (node (lf 16577880275) (lf 120957285662756) (lf 16577880275) (lf 16577880275)) (lf 3539327))) (node (node (node (lf 4764803079) (lf 1135006073083625524) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898341) (lf 1080958476085805100) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 1044909887320064008) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974943) (lf 111063828348996) (lf 974943) (lf 974943))) (node (node (lf 10738606222) (lf 702640712478588944) (lf 10738606222) (lf 10738606222)) (node (lf 64325255864341) (lf 1135020364117229646) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089999768120737954) (lf 882795691481792524) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3326247) (lf 1098989367538040892) (lf 3326247) (lf 3326247))) (node (node (lf 12550627467) (lf 837764092583575576) (lf 12550627467) (lf 12550627467)) (node (lf 67624059232307) (lf 891817739512496148) (lf 67624059232307) (lf 67624059232307)) (node (lf 1135039063399415980) (lf 738671708118220820) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440987)) (node (node (lf 99517413531813) (lf 1080949679992602652) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630345) (lf 882810542673657912) (lf 1630345) (lf 1630345)) (node (lf 16913441010) (lf 7453367401470543560740) (lf 16913441010) (lf 16913441010)) (lf 94568939094040))) (node (node (node (lf 9740061028098951421958) (lf 10939449408) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15839109284) (lf 9297996781644673400884) (lf 15839109284) (lf 15839109284)) (node (lf 104576584825608357357961290) (lf 8707601867903835865096) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249050865) (lf 15570108496) (lf 17249050865) (lf 17249050865))) (node (node (lf 14161240211) (lf 810727103401459728) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296319140) (lf 108864469721158) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 7986798663) (lf 655372) (lf 7986798663) (lf 7986798663)) (node (lf 3424567) (lf 1062957271447371844) (lf 3424567) (lf 3424567))) (node (node (lf 121506572230805) (lf 102258876825624) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064438813) (lf 891802892548751396) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175194287) (lf 7305739396888977145876) (lf 16175194287) (lf 16175194287)) (lf 3178861)) (node (node (lf 100617059360903) (lf 783718702192640040) (lf 100617059360903) (lf 100617059360903)) (node (lf 6241787979) (lf 909834889686761540) (lf 6241787979) (lf 6241787979)) (node (lf 13872528070710259417144) (lf 765703200144965670) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 837759151358033948)))) (node (node (node (node (lf 1335431) (lf 878297596391964716) (lf 1335431) (lf 1335431)) (node (lf 128104447402149) (lf 981877083783987240) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285399777292) (lf 1098987173548294214) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 70926889558125) (lf 8117450191423830261802) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1140957195) (lf 119857706909782) (lf 1140957195) (lf 1140957195)) (node (lf 133602945179827) (lf 1135007169977516086) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241820701) (lf 1062924286098374664) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 990889780731052082) (lf 3522833) (lf 3522833))) (node (node (lf 98966516703364) (lf 927820693847523344) (lf 98966516703364) (lf 98966516703364)) (node (lf 35737953558581) (lf 1044940126038065160) (lf 35737953558581) (lf 35737953558581)) (node (lf 16175145129) (lf 134148203708428) (lf 16175145129) (lf 16175145129)) (node (lf 3260741) (lf 9002956974950468698186) (lf 3260741) (lf 3260741))) (node (node (lf 1269903) (lf 756690503600504860) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 1564732) (lf 1564859) (lf 1564859)) (node (lf 140753663541480) (lf 9003001981259928535060) (lf 140753663541480) (lf 140753663541480)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 95668450885678) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 819749698234925100) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965201) (lf 1099008064269221996) (lf 7583965201) (lf 7583965201)) (node (lf 141304224653533) (lf 120958627840056) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 13892722831) (lf 819734300642705424) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864371) (lf 5772050496) (lf 64325255864371) (lf 64325255864371)) (node (lf 942183) (lf 9003074032256896827400) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 909828285167910968) (lf 3359007) (lf 3359007))) (node (node (lf 10330428900450345598984) (lf 837755296490422296) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953443865) (lf 111063492804620) (lf 35737953443865) (lf 35737953443865)) (node (lf 16846250155) (lf 120952453726220) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 352291) (lf 9297969746852769595420) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 97860763222066) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16309182643) (lf 6789203550022498926628) (lf 16309182643) (lf 16309182643)) (lf 774708755769425936))) (node (node (node (lf 11208302727) (lf 1135007172595253302) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723179) (lf 810743596075876398) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 81372987424776) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105583) (lf 129755526299716) (lf 2105583) (lf 2105583))) (node (node (lf 1812111379) (lf 756683906530738192) (lf 1812111379) (lf 1812111379)) (node (lf 64324987297813) (lf 131948912230484) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047258149) (lf 990882084149297164) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 1098993765584617532) (lf 3326251) (lf 3326251))) (node (node (lf 15944730714125) (lf 1135001672419213336) (lf 15944730714125) (lf 15944730714125)) (node (lf 855786745484361882) (lf 105013293219860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1957999) (lf 9932603412) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 810742502202319010) (lf 85767679016988) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 127556637982856) (lf 945860937456959544) (lf 127556637982856) (lf 127556637982856)) (node (lf 16913440948) (lf 909817290051633188) (lf 16913440948) (lf 16913440948)) (lf 13086916632))) (node (node (node (lf 9731907717) (lf 131954482479168) (lf 9731907717) (lf 9731907717)) (node (lf 61026049777679) (lf 98964100087860) (lf 61026049777679) (lf 61026049777679)) (node (lf 138003542139091) (lf 8117333079141820743688) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 134154512400466) (lf 3187075) (lf 3187075))) (node (node (lf 46730922074131) (lf 810727105817378832) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098979476296204436) (lf 860268901815189512) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15638257863) (lf 15838576652) (lf 15638257863) (lf 15638257863)) (node (lf 3440955) (lf 8707809066472044118084) (lf 3440955) (lf 3440955))) (node (node (lf 120957017759898) (lf 5771886616) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738221977629) (lf 945846088077295652) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911023) (lf 909808493555843092) (lf 16040911023) (lf 16040911023)) (lf 3375473)) (node (node (lf 8486285992611741450374) (lf 810740297540993064) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7315480645) (lf 990899676537126980) (lf 7315480645) (lf 7315480645)) (node (lf 8389615707) (lf 11140726822) (lf 8389615707) (lf 8389615707)) (lf 107212853379100))))))
set_option maxRecDepth 524288 in
private def p21790 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3db2254c4a91e950a2e1d1828a83c7070c0f141df8386077a125c1c70495093e0e3824e849b071c12643ef87720fba1f6c3b907d93d160e48f44862b0e8418a431987420c6218dc3a10635113e1dd844e86cf0e7c1b34361873e0d821afc39f06bd08060e2820083fb07140fe4203838a080a128c1c704a10ab60e482ac856307241584451877611420fdc1c503f50c4e1d08312862f0e8418b42b583920ad2157c1c9055d0ace0e482b284a7071c12943d1876e0f421f8c3b907e10fce1dc83f288ab0eec22a4feb876e3faa7dec1c71f793eae0e18faaa01b012c7ab500b81c20a5c375810ea013040c545500781b201840ff46af8f321aba146c1fb0402141414646c18d82064a802c03f077d400e08790019f4e0efa3a7c7610e9d1bde3cc86f69fff09041af4ffd83f600440f14ffb8b9e3fe61df8ff78e421e427fac0e1140d3fce35387909fe301847f381fe9fdf153426b4fed82b2047a7f5c0690a160f427f4c1c90c16181415a4fe7818a030401543bf875a0efa7f2cd691c9a059467d44538776114a7f1c1c30a02078400882009fc306b41b6814502dd3bee2318efa9dfb11ac2318efc993b02e40d246bd8e2e1af2633c1490c06110c23c4c4b8c160d82502c5730ae2135a3cbc7990f2d204e4098a05129a0cac4a54a0586860cc45024813868a0cbc1a0896e8fab312c3ea83431025312e1a283410fb531066258c6702d205ac6204c6798ce059462a4c618a021482625cc611896059c64e4f8789ae14843038f869fbf367c78384611e65281e1d6803f021a3e9c1df44538b7e114a4b9ca0712e53f760a6817a9dbf19dc2a986429da7360476f84611da539fe7308d6d08c239fa229c0f908a5206640c8881067e1f9a7edc3b90a82135a1b1c39f06c52a76022805f01091b7e38486de940f2a7419f8329140d2a7650a832d15393f6602683c092e725cc4a8832713093f5e07784549fab010c08b801d0109142628485050cd53f4e1208360852f070414b4fd184d233427e7c3bb01de114a7e6c60b06c53e1e33b8f869f970eec2294fc9838607847e3c55109ad3f1627980570a2a01d43b9c7730d231d7c3484fc39a6234ec2118d449dd73bac77a84231df11cbe0e2850103f91b9e39786e6850702bc1414365873e0d927e0c39f0c160d927dfc14f02fd3ef62a0809b04a13eee0da80d6851f0e8c1474fb999ca33bc12f8cfe9f6f137428a4fb585163ece2bf857b09ad3ec60df8089047d3ebe26e83be9e87070c10d8317040529be64080cf19d925967a189651f5e29ac1a18a6e9f5f0ca41988a7e92cb3d0c4b589650656259a7d6c1bf012208fa390c75f0e413eae02681e29f533d8408646a78ebe1a9a7d3c7230d531c243544fa5809a078230bc4c5098e185a78cc50b1e313e8e2b3839d015e0a027d0c0bd01ad3e7e33783a69f33070c1798f989f3b1b6436446eb8d42036e3cf86ea81ab036c0cc80d49f37070c1768f998092078a22bc0f908ad0c1e1cd83069f2f0edc03180c907a13e563d886e68d6b1e9c35a4f938e5e1cd2303c6070c0a135a7a3cdb51bfe082464241e1838607820ffc1c503fd3c660e28f469a87350c77b8f8d1dd9350e78c840107fe350a78ccf19083234ca7c8c18b01a13e3e0a3847a9f1b101c1ff8d229ea303247a84f8b8a6a15627c4c39f0c263e1e2b8866a9f0b0e7c30a866a830716bc2ed4181830206540c14f83859611ac070810e9f03137c0e94f7f80e63df6365868d8f421a327bdc5770b393de60ae84ac9eef05742388f758c3212b27b9c1bb0d921c643b681d3077e172c28a4f71842e01ca7b7c21703a1188e31184690ba13db60dd803904ce07523c9c1bb05b6095c0ea471d8e3a1de63c987789ed718942e846838d061e3c2e84f698b2a164c3354f6788c6038c0874f6589d20b7c0ea4f63821e3d8636686a58efa1a927afc1250bc604fc2fb8f5d8d621d843cd46878aea167208fc6090911046608f8015023116861dc86868b37166c32f85a08d0f150404d83f08d03136c34686910d021a1c3c587730b9e12fc28a4f5b81d603a40d24f598dd61e7c3c44f518b0210ca36bc3a305191a2634486d68e571d7c395472f8f621dfa392c79f0e5d19fe33f8724800f001c00282c51ea11cc63c187309eaf0ed41e046d98f3e1b62201c4031cb91d0e34187429eab13cc1e44f538a2a1dbe340876e9ea30d4c2d582988de31a0c37847278d021c9a36ac7a10da90a261d182888da71e7c3694f4f8dde1b6e3c986da83cb070c0f2469b8f061a6a7a6c12d025600aa7a5c6091e9305442444f4780d208021d4c39707513d1617180ed05610c861908337063e0ccc50343219e8a2a741908a149e8b0c9419d8a049e873d0c7a2833d064a25ba7a2cf43153a0c8c4c24f43866e0c7c19a89729d8309846d34eb5832e06740bf4e8d9d1a3ad42008ec09d1b101420b8eae9bab06640cf817e9b9f0c2c1a541d1837607426e2cdc51d1a3d0c6ea82bb1d2137166e782d105720b346e24f419e820b441668dbc8cc3198432d814f06c53d0e15f82d51b813cfe6d782c91c513a3679f8dcf9b9e0b1416d8dbe9b9f373c1608e8c9e8336b416d8e449e7f371c74582c91d59019603080650349317679f8c5d005e00cc6604c5d9e7e317401c8c409e7f00c401b803d18853cf6134825f19c93cee12f82651b4d) (ReplayFast.packedGroup 6 0x25ac47f89bd140628e453f81b510aa214c1b78a751f760e7c0a780d502f602e402d80ed06c619843328a6187ba167a501c96b11fe034c7dd80bf140628e63568a94940729fc33780d314c22a142538a9107c22a3c80a841319dd26f64b588ff14c22a4c21c8a85017e3eec069496b94c210fc21d8a93150a15d44b5867b0b3e147c1ee8a03069e41b47d78c808273184c124836480b7010c02d802a81a7393453f89bd10aa214c83f8139152619dc0dc8a8b07060db451c8a750aa60e7c305859b204a167432186670ae63e1c2da83dd01a63f32545d009137904e67268a7f14c219d421c8a85037202fc545896b151e049406c8e4d137a29fc0d6813920ca1abc38783aaa0cb020c832507f952a26f453f8387201325ac08c8a8b0206357a09cc1ad00da020c501896b067e040c09c4e4d91fe2984726843f152610ec54285750cf629fc4de900907060db451c8a750aa60e7c305866b0306190a804c8ff151626f4052896b0232040c6624e4d91fe29fc4de8a95070e40242518e4ca01326f453f81ad209e1c4c35d8387091e02940ba900912d50f3e1e78430a0fb0544253817ea0f7010c83cc0ed0235404605c80d694c3298480880d4a0ef056c1b150118106404283ac4cd0bb50a9612382a4a0e701140f25071879e10d2837c10302d941b6038896aa0cf0ea40b88e6b8d761c4a530c8ff14c239aa81dd03b077d3efe73c82651b6939ae51c80a719ed298647f906714fe1ab40db8cf71c9621544298a950cde0dbc53a814f1cd63efc0bd8a61094e2a2c2ef8e7b0c4a39e4836854f201a3964200845f1cd239cc1f980ef0026046a836ce791526159c2c7877f1f2a3e8c11c83650c261552835c67b206141a633b85531ef5419e47f89bd014a33da152c2a500554196501833f12d505360a5814d005540f61b5903ca0c716cc7e746c38d361b0a39bc7550e6d41863bf858ea0bf33ec67883fd19e939ae0a787b1048239ac0bd80ed04e201247f3505d843e3e6282dc3e120b315b421345b98b7219aa82bc56d0501415602481e4a09714543b786ca9cd7053c82544059cd6105c2028e569cd739742008e6aa0a7182425286468d3f02bc2b3869e9f830904816819f1f8141460a2836d02e1413e1c3866f0751413605780d0a0970904816866506c9412633d84b8a08f14dc12650458cde410e1d490418c5e40fe3be870ca07b06cc0538ff08d5b19e4356503b8da21c8a81cc60307c211ea81bcf4d063140d630a848ca06715dc818c51f0b3d3fc61d48ff101a140be05d80d8a05b090436b46c18d6a1b02815c62f20531af43d6502781060352812c51f0b35408e0a4847a817b02f47dd5021879a135a80fc05f03fd3e467c88170a02329fc8088a02a03b14040ff501b824a04fa356c1b7095612e209dc6ad027540662b2842681a7067c06950178bfe11ea80ac48f094e2a4454585ff088618bc23b90138e121eaa808c96b069e0cfc71d500f820605ba7ffc35b04721b5a7fdc1ad0cea0ea27f8c69d0e253f8e1d4826d0dca1c427e9c04503c53f4672e840d19f53ed62058cf08f0f1c543c346ad8d6a1ab27d7c33f14fd1ac635887129f3f110c23c4f8f8aee1b5a7c6c5810dad09ce2a182729f071d0c38f4dd98802376236fc6df0d8d017602481e280b7016c02e81a49f03064c3b4469f81a2163c34f87869ee715d421a4085803602127b2c4e71ff53d562ba85969e8717fc3c74c678aea167a4b9c45f1ac120662bb828a902703e42df82b28fab139c7b947b79e8607fa146c1c505191ed61d18fb48f6707147f8462389c2188a3d8c39f1ffd1ebe2578c668f4f00d47d747a58faa20621e0c3b907811e861328fd085070e74141479f87463f4a3ccc81312e51e4e1cb8f9e8f1f12bc7c74783875e3d523b0c03d1ec91d7e27487928eb706ec7c0471787f23e321f4c03f1f050a4e0e08292839b06ec0e643ab872e0eaa140c39d050108fe0df823e87970ec41f443c5875e0f12184c3af079507b61cd8308837b06f40f641eb837a07aa0e9c1bb03a5073e0dd81ce83ab06ec0ea429983820a6214ac1c105290e9e1cb83a6874b0e5c1d24449876611221e3c3af078d0f261d783c8888f0ecc223444d8766113223dc4af08f5109e259842688ef12bc23b46bf8e2e1afa38ac7170e291be638b86f88d3f1c5c34f41938ec2064a35dc7610d751cce3b087328e771d8439d47098ec21d6a34ec7610d391ac63b086b08e0f1c2438346d18e121b42349c7090d251bd638486f4801f1d7c00746958ebe1a523c0c7830f011ce63c187388dcb1e0c372474b8f321d2a3bec7a70f491d563d387548dfb1e9c37e46e38f4e1b8a3b3c7b10ecd1a163d886848ea71ec43a947478f621d1a39ac7b10e691bee3d886fa8ef71df43c747058efa1c122b7c7a10add1d8e3cf87628cfb1e7c33e473f8f3e1cfa32cc7b70cb11dae3d986588ed31ed432c47678f5e19622b7c77b0add130e3b384c28ecb1d9426147638ec6130a363c76b09851b163b484c283271b140c946c38d86064a35fc6c703251a1635f8192801f1a14007467d8cfa003a1aec39906b90d6e1cc835a88f312bc23c446d896211b2237c4b108dd112e1d9844a9fb7087c7f14c4b873e312a54ec21d15393f661da8fd89faf071c7ed4fcd873e3f327d6c3bb1fad3db62978fac88af16fc22b4f4b89ca)) (q (ReplayFast.packedGroup 6 0x80c26381ce960b01041d681bb073e0e841d18205042e07ec0fe909915f62e5400d84c51616094c2d58b05161e1b2433f87630a5e2c52587c39f0746094c582875f161d073e17f8c2705ed049e5c3808916da2c645b78b1d024e1dd436881d3039e010412a90471722095c5f34b1d8742081410a821721320d345864127824e0f92531c5d70f3713342aa43e581122e8a093cb8701122db46048b1916de431c02081d30d9e1b343908705077e049c60f8b7117260f945ab82eb21a62f1c5f48c1306a6095c24f849d07210f962308467181e304c2d990ac824f2e1c0448b6d00822c645b781d30d9e1c841df86c90cfe0eb40dd83a1074613cc86685130b0a298c07e846108ce2cfc18e8bcd024e014402b8203164a2c7426286410aa9049e33883c90612159421c85e320ca1e6c3a7873b08da063c093842707ca003a59fc585170e02246048b1907420e8c86884c50aaa0bfc17a8641217a30aa531cb8701122c645b78b6d219a13cc02081d30d9e1a44364867f1812150c5318b4f167e2f341788b24967f16141d083a321ae017c10184c5098e156461382f721a62cfc2048bb2967f2cfc5af4c27873e0e8407682b496bf30a48698c26967f0ff420b8b3f16be09c286bcb2521a62c741fe82371629298e3388057219e01cc1e48309035e10f42b2828321ae0d0c53150d7824a4194373cf5d02790a0e84b86e7050543561938aa0a1a70e841d182f10c82175c26390d183fa080c02f8236a15b19042eb49f988fa113a196c32d13f13fd62358ff4981342b460450cd808243340e950cf80ae01d2604cb9d17970e844b24b798be6016a5b9c03d026e084c0a14a69873e0e841a98a7114d20cac02d4b7196be2cec2008c0896df0adc1568b6f16ea2de45e24b6f97960adc1568b6f16e642b45b84b7385722dca5e5c2b7219e2f2c16082bb215a2f525e6c22121312f2e1568bd3179e2f2c102821721322c2a5e5cbcd00822f2c0e84bcd84aa411c5c5825717812f2e3678721077e176c2ef85b30c822f2c22c8bcca19f0adc15682c917354336365876f214530363958c0d07e1432e81d81d295f70e7c1d083a303f607f400e8afaa193015c09b8074855b0e7c1d083a3055e0ab4263801d0405303621083c896332e8c5db841916612c5686383a1074607ec0fe909900a2006c2628b1516320fc42108782972b431c1d083a309da13cc101805f16292df68638ba696f30b045f34b5f873e0e8c5adc5410136094a5a2cfcb186125ae4b58514966b14a43b14b2f80223d5a593c0151ead2c6e0678bac95f7131c15a408981122e1a45fc7430e51073626f904b0eb5068e45f832b1185022659390c7073e19a40d183a107463f647ab801100260054016804b008e07ec1018205098a131c28e8253011210d41f84089873e0e8415a8afb01120ec40458b5f163630345be8057073e0e8415a81bb039a19f407180e116573f2c5e541cd8d161b2403980a7039a074416384df179d2c9e863839f0cd2068c1d083a3086a3f647ab801100260054016804b008e07ec1018205098a131c28e825307e20ad457d83fb01132d6c6048b9516322de45e483af037e09640448057058e038486481cc95f72d145938b3b166a2cfc57d8b2b165e0ebc0e082c701c2015c048875b2193003c36750c787420e8c862c50b00d2080a861c4c50036080a860c4f30789298e1d083a314c60cc44b150bf8b66175a85ec39f074242ee07c85bf05692b2e29a85548007000c002823f1e9e0a6254dcacb06622a6a85cc39f074625dc4b1823b12b142de1d08a51065228fa823c39f0746411a85ac10d1fe6173a859c36d14ed42c61a985291f6142be1a98298a15b0e841a550ab8b66176a4dfc6410bbd26ce4da89b306de26fa854c4f3214f015c18450a5807a04347b081d2a14713cc7db50a18b5a039c224509f81de046a84ec77b0d99426e0238f56865b426c193832d12cd426e4a4832913f942661d083a300be07ea84bc5670b1d42561cc86010ecd3fc60d98ff09e3b071c0e2828a8b7b110c1f084911e3916e62de85b88c5f18043174ec79af23b1c16f8dca940700ac7f38a02839b00f40e65093814a06ac0b850918cf6423e0dc84b8a11b14dc2aa5059816e4162810c3eb2041422e2f1812508dd050e03a8f7d03a502ee05c80bb00550286050814302e142262f3812903d9421e09285e308d90a4614885c305f942161098db8a10713ac1df4a7586f629d2840cc811c82085c6d6507f9e9a00ac14e8316a0e30a841b1506d8662048c2f281eca0cb178c2fa40f7829605ea079c0f701e60692830c66f0bfe125c821502b894e12e280ac0c70aea41c2804c14f06c9184e307861309ad3ebe2c080c908693e4612c8b6c9f1b36bc67782591c1d1b9617390548dc314dc127426b84760dac13586e10dca3e5438882810c9a0ea27c3c5b50bb539363b39060952b06ac34e86bb1f21031606281f7051d1b0e36180d0952701540de4a858b022a12548c0ed05592a3e37c865895173f9c147448787760ee42434a8581920a3a53fcf511f7a1b0239ec6bf0e7923fe32e865f11fd29d60a28601205605c251cd0290c59280e12186d6937b051c23c496b8ede1d9242ac1ef05160a24333885491ff07bc147885583420c62360c0c91f19034e09286c080b7034c02d89bd10a706dc824405b81a6) (q (ReplayFast.packedGroup 6 0x13a428886ab1ece1a8435286a70e7e1b343c8844b0ec2174412a82590c32156c29b853518fe11cc63e46ab8a22011c0258c408a2306ec023802d0a21188e29b85588a2314443b082631905144627482df08c616a407185108a8314d41f8416187b2011c026802d16ae058463b841318e5058623185a901c60b7c2748161197a3d2c36486cf0d9a1cfc353877b08963d9c31185d108e205747ba8cba82c3058464545118d921b3c366873f0d4e1dec2258f671eee1742224c54107e5058627482df08c616a407183b31e962cfc28886cf0d9a112422586a70ef604947b386230ba2173c0b0815f0c3617cc09f86ab0ea6101c23d4b57808e3232055c06f015507b654781ec8a8b18647bc451185be06ec3a287430e7e1b443c4875b0ec217442e785110a8a130a5aac4f300ae0f225a9c2dd07c605943c886a71ecd2d4629482611f612d2e27a8a92968b13cc28a4b3f9f523d2a59dc04103a92cae123815706bd2c9607382c105322c3c0ea44bd807a0d4c070823f0dba1b6437886c9053212f40ea4b1f85d63e1a58ec47d1f592c6e3bd829907d20dec2e84b19874e2bec2fa4b158c36187c588c7670f2a17da587c0db0d912c360108252961706b48334b0581ce16b4225400b80160a62581c5350ab52bfe1b78a3495f71c543ce46c785321bd4363470381b61c0a57bc6730bea1e7438a83aa952319cc1d54a69870e291a532cff90ba125b626685d69297038401f810d0dd60a5a344c6890e451e0e09b894a8eeb12fc14b46df8cfa1a82157c39f074216d417482ae8a5b0e7c1d082e71521144e09b8a06828701541048142888b0e841a643e388c616a47b542ad8be6173a001c35300050896279851281cb16cc7e54089873e0e8c0fd4051970e0e841d1808901ca1cbc10f8225039e2e8c0288041006a2c0a028c3a107461cbc10f8b6d00a20adc16682bb055a2f02028c4eb07420e8c280820300a21cbc102822503a61b3c3488b0700e62c6c5984395808240ec0e8430989ce0b5411ec041219507ee13b82710a6e094a0e7c3a107461cbc1118b9c81cb02245c380e507c6073c10d8b9c839f0f8c11e8bb5072a073c86381c507420e8c0fd81fd1ffa2bec028801b098a13b41848b11161a2c2c7cd852d15fe2c9401f877486130e7c1d183a103fa13140fd801b04a607147fe82b709da014457d83e3047a09541ca90c706122fc45eb8bc517220ebc7cd852d03822d546038be701c216ac1a9844505322fdc60686f286130e8c1d081fd098a07ec00d84ed098e00740288afb038a3ff41f1823d04aa2ed41ca90c7006a0c2436f87750f0616b44b683a3074207f40fd84c7003a14b45a2478383820eb41cf83a3074207f426281fb0036094c0e28ffd056e13b402890c70f060efc38c867f01b61d8c532852d16d62e645f780e1215d29961cf83a304a62f645c683c90a5e10841f88bda8f070e8c1d081fd03f6131c00e878316a611844b6cfcb17bd1b1639586c48f0707041d6839f07460e840fe84c503f6006c12984ed098e00742968b6b17322fbc233846106a630dc618844508aa11f4612477584aa1b7c1d0834d0b860be236fc1c1075a0e7c1d18253056e0bb47cc8bd9171a2f945ea85ab06a611145ed83f107e610843c1872d0cfe1bd438c8299077e039c2328bdf08fa2f82222c52f0dbe3db2184c035218e0eb41cf83a3074207f426281fb0036094c27684c7003a014457d83e3072a2f1c5de8b8b1f3614b40df8b5117a611ac1df87190cfe0f24184842107e22f2429780910ec619f42228b2a87c70e841f187988ecb0e843cc45c7843200d4391871b0d261dbc03a83311f6d0f8e11e81d717950a4e1d083a3002207640fd423d976a0e545d185c704362e7486382930b8e1dd44b6820507c600d41d6839f07420e8c5d38b8909e6433c0df8137169e1be45dc89650be60b9c7db90b717362e7c3b785ab06a61d9411e8a6492db00d486385c7043608140248b9d169e43245d34775839e2c1a37cc2f303c90a4e86385c7040a086c37c8b9d0b8e081434987750d16036c1f181cf16fa428c5e582b705e60ba45c48b07169e2e7c5cd813706a6038485c832b05251be63498775173a25b420c84010df22e9c27990a30a2617cc2c28f8b18491be661f86f9183525b659d8b4b0df317cc8514659898a156a2e3c3a1074607ec00881e087c70e7c1d083a3049a430c125439587c6300427384e3187a30e42968395172e09bc823452d838a0e841d1821b05de3ff21cac3e31802139c61e90c7182e073c58f8035097a2f8c29682ad179e0e545f6452d97c62c7c1cf83a1056e0ba41798bcf17da2d941a9813701c225dc4b68299064e1bcc1f2c691219d0f8e26e8ba2872b0ae453441cf843a4262072c08901ca073c26f84dd16e9073e60084eb170503960728bb4824f13142aa40e5970e02245b681bb18122c645b7812707ca0eb40208b0503a61b2436786cb0cfe036c34887210ede073c3d3846b08be2c3c58a8fb70a2617bc2f885c70ec615840728057219e0f24184807308720f8c0589087084e0a5639c874c81cb0c745c390c7072a2bdc5b88b5717260b8c2968bc717d219641a986f905320a5407281ec962b431c2798ba6961f170c8638b0f09e6303c85e82f6961f3edc28985f317b2015c1e4843917b9073e60485c307420e8c583805f179a) (ReplayFast.packedGroup 6 0x41be0d4906ea1eb2aac2e04b7d868e416c5be49c7892e404a4a2c2410546312a194c9c706522512879c2b505f943c607785c09d7f17547d9453b88023afa129c6690a76094c04b80930349404e337836f184e404c3174d3387c234ca877c1c721db070c138491b92360e2c479405980b206f209fc125027e4192807c4a1201d0dd62ea82fc86e70dcc1ba89da95f72bec83250eb836206a44694e8b8a621552482cd731d160b1c6e340f181e200aa480c3dd045d0cd6480833512320cf44614335866a0cdc465490180b623cc1a188bc834724040d183430662240a480c91911960ca448248d991b20e041c388ce91b323641bf8900a1d3065425c50e7832a12b425c49178ce619c448b50e58d7605ca871d0c706354386089817a927b2504195893c9b0f175414f82f681e319a40788d86993b19a403580971939437e0dc80bf01ad41f618b82210635025e04b806a98df19cc1d34a9b876e2a6a555c0ef022d2a8e28183d095370ee483e89d7817e10c24ddc9bb14fa2aac1b989d6930719cc637497192e20cac4c14a7395462a6a035c53b04a5007e00f801b002207cc7a6806a939f0da41bf838113a126ee4e789bb06da29ca4e7c37f06d2273a83ec4c920f9437633486650cbe435a86dc53907e1436600880130195093e29d824ea1af142410150d385363f340ce8316a1a315c42ad50cd853e080c11850cb8042045a864c4ab2121431e0cb9084a15f0d0c857412182420c6a81fc1250bc60cf481f46e78dce17da61fc2a3187d430e320855aa0af19b42e49056a1730f7406a50b7898e13342c150518966309c3019050831306a40c483a6949b29241f08a4ca163065c25c50af820606c41c384a10f26062638787130d5e1aec0c450a3866a016a381c70307214276332865f0c8941de15190769b8b17646e25099862e0c5409681fea10b068406b4a35894228d283ec4cf0b0541b60818fb0a0cf053c82fc29b06c5416e0e281c9062906260c4813ca0af4254300837b0f4618b2828c7550ed513ee27d8520a09f14c42ac45798afa15e2826c2a306c5410e33685c90be91ac619a81b10d6140ae1a3902aa07f04142e58fb0a0730bbc321502b83de407a358c10106fe1ac2814c6650cbe190a80fc29f0629401e0e483bb0b7e135a3ecc7d70fb2135a7ffc29f062d2f6e0548bda9ffb0dbc30085c90c591cde6138737185128d6316902902dd255651a8343066e255251ac959067a28d27f9c0e317a93f4e80f90069b3b19b42e48d9c9f6f040c0b94fb18dce17d27d4c12908d93e0602b90a9166b2cd40394a8f8736179c54790889ef30a6c17e4aa386860ca45514f7583de0d1c1184f6f85363f327b5c29b1ec73f347afc19d06350c1e09183068917122c24281551f953d76252848a9e9713cc0e64c4180ae3104112412f9eb604ba6d0c5e5066217da6cec49d0c65361e07a81a4827f3d7409f41eb80662e9c02b8f7e830b01040e9417589f207aa0b9c173030a05d20c4c18902dd32f67f58f97051131fe03481fe98fb361c5f38da0986317940918f808d131a246184c77880e109a637c3a717172e2c3874c5f81da0ac2620c77300e530fe0a7836295ff17945884a339466291e57f838106d2291a57fca4106ea294a36fc6df021d28ce51d8aff146506d60da817a987b16ac0708298987303845eb47d5875a1f525c6c46317192c962d68b248a27137428944bd858612f2501cf1d14050ab626d82ac87c70b741f14b5389c22d4a141c567050530de26e90cc96e70b4c5b94bef89f62fba5e2c4df17892f4e01e8bd2986313748024b3f806e2cfa615c25f216130a605b905a984f052481c4c25836641325d3c033174d2d2e1088b4a983f06dc8154c1b835a413a60bc1b720f91e9e1d687a68ec306ec3b04c13817e3dca607c195033e035a606c47d07e502ae1d8808b015619f2604c0430235301e27d84fd0cd530062da82e50bb50c1e2f2830697ef129c4294bf18cce19942e08a0497df14c426b4beda1022fa610c908497cf11942358d9c97cb06c409e47e3838a0edc28586068fc31f843f184d697c706b40d981b1116d15e62bc84d697c316d42eb4bdf8372035a5eec141033e3ffa5edc1ad20a12f66593845097af16ac14b4bd5807a3d8c0e94bd385a6074a5e7c2ef0bb52f3639586ce979700c48644bc986163d125e3c21d1fa52f1610b81d2940f00fc1df871901b6038414b906d140d2f0684e81d2977b0ba47e94bb3899a156a59ac6930e5906fe0df84d916691ac609e86b1074d2e9e26f8f6e973f14dc1284b998766117c3d3473d8e7a109a5cbc0ed05650bae2da80ed05d60aca5cac2271fa52cee2758b3a972705944db4b9180b213e41e44b8d8b522e0c7b34683868a3d7a05ac6830e3d02ce05980b50cf92e2e3cb85f6970f04345c1cff30ba12df618b8319053e07d426b4b75816e415a37cc0490df12dc681f862c96df03bc2284b1b8b5603841df87190e461c7c06d86a91635115e1dd845696d70b7c0e94b658a6a0fb25afc61502b60d925abc66f0bfe410a202c40520bd1bae375829883d701640f5416182c2011c0258c5e8a230f6411b4161808e0134016801302c22d5c2888b5f18e20fec6394b5f88c616a4071853507e611c422587450d5231bc59fc2dd02ca3d9a355c6090909144623185a901c6011c01681bb05be)))) (q (q (ReplayFast.packedGroup 6 0x3f64806909b005a0f4c57e874108c611a43964afd96522bf459e8b2d179a444a396c3d31eae004c84d900d1fb21cb45dd474189622c045a68b59042e033c7c0472d8e822ddc1fd90c10e5a1b445848b6316c2442c5ae4727977630747ab8013005a012c023804d07a61c9c223874121821cb434986d116ee2c245948b01019e015c7b84b09a2262c225bbcb2d16fe2e041fd910b16f51d0660a8b3d18220fec8858c0a8e4f1d143a086d10e4e430488d8b5922262dda60ecf571776012c023804d183a10445968afd222e444a60ec41116512e168908b239fb2426c5c28c1d1692033c591512196662e9288fc6790c892cce2068b32898b13142ac511d85ae0ab288dc3d3162d446600e8116983b12c41ed83d31646307401982171f01445e364867f21820f4c59e4bcd979a430288ac40b1869444e16f8bc4a22312bc2588adc9f07117c1df8f83088f12bc25885a9088d442e29a8c0ca18312cc25890c097a708545e951038b5a0a5a2e3c4f500aa1c642e386d3152543ae02681e4a1931894270854a9f3b153c26b4683835e01c43414449813611224d4c67b0aea12e40cc843491cf26a447380a9119d26a605280a7135107567ce81d4a10b168406083f08b6f16ec2db866aa0ef0b7c5ea50718a821684060c0c10dad41662a18f7aa05716c42d7866a95f706cc3398afb075540a61c283a8a00f06cc1b583a89fff159421e858e9fdb07bc42a826f04612f962ba86558cf6167a2c8c1250bc619cc1d5870f0d5e1d2c3cb8be5210e118c2fa40798caa164203bc079000201da7ddc4e707d216ac5c14f618a0e19aa4b6c1b30751074e01e81d31ec204222abc96d0aad3a1672c8e7508ce35926b4cfed1cba3a142358d689cb7119c72d4b8b97160eaa73ece5d1cfa11846b44fa18a7a0fb22ccc6650cb616627aec51b0c0d2dd6332865b0b3904465ba90590e761ba2085c4eb08c2038c8524005822200140854f3b85de3eaa764c4c50a413ade1b7899c82cf059c0b58d5e8f4b0edc3d24e7f81362d6c838802a9413267c50b837b141138562358b3a84b333f412c8e1487c713841f14b53806e2d4a721c1af21d5350e3048f5c9a7317a47ff4ce78bd240aa183c331060d328e30a9076978b00cc5e24c3f8c1e30fa63fc50b18fd02ae01780aa8e7b12cc39e46c783821b1a54dc64105fd263e19f8341131d1e9628184d68a0b350c8818d38836b16041dc8ce721b502ee0da90270cce141405d8799218e0c6205dc0d501760f6c0da857b9c8638ec2058e368a0b035405d81b500f6409c0e28505194615ec73f85d509ae0ee43d28a9a9cff199432f80bb0c852a6e7218e3b07f238e205dc0bb0c82197c84740bb8176409c06a81b500fe0f6c86390290fbf38ec05ece37081a33b205dc1b50fbe0bfc17b80ed0392154c06a807f022e02f47dd8a9b01751f7e06a81b500fe409c333904f0fbe19047ab8dd10f321e9482d91069ba338ec6e88e3e8fbf413c81380d50fbe06d403f82f705fe03b486481169ba3102471b4c9d8be639ea3efc04503c106d664e81b50aa6374413b41b59cfe32740da8641212106d606a83db204e32742a185771ff215d42b985710cce0d347b58c0f218e0c6c75b82e3200e06d44b9882f110e21d43ef884510ce1ffc0d880b7015209aa211c4231cad3b0645188ab0886226266acf3b19a914e629c83ec993b327473fd02701aa01ec0dc8e7f210a3b22712c1b91f4137ce6f98e251a9934e669c83fb081a3bca69ccd2b07ea34e2673c0231f6533567608cd504b6339a760c2671d8125164a28fb2a1c736d459d8e589ff3017c6514cdd88c6349264ec0d500f6409c33381b9069a39fc64e82e121c5327606a81b9204e01ec73f8667069a3dac7d0904f218e32741384cdb99ba0fd466d4e7f9f42328a6becd7d19a9174e273803f08d63fe42e94973a22225cc73f503b8822105c72c4fed9fda35b42328d609fdb11a42338e608917122c2a080211f963fb281cc1031b1f0f842218d8ea053199c3cc87a51ffe0c642828fc88f0f1e1c87c4fef8536312a6e9cc811c8208446fd49ed89be015c7bf4189820606224f5c9ed13e60cac4f5494793da251c1a189f29ba3199432f903894973a1c64582171b751e1e3c38d669487292c4d6836d148535f66e884011ba535ee7f68540971b139c0b28b8c96772cec2758041207535d66ba8d7d08be35ea51ec341065e28f263cc21318f13b26333902905ca442a75bc31b03920a7c7f74eb385fe0c2c17e4ca38a0a07fa105c20b0399324601a8f6498d731ac23584611d9131ae75b84631d6531962d485ab1921318e6518c6318ca117c6354ca3994611ac2308cb8994732a42318ca29913322410a8c6ca223444473f4d639ac635a41fe8d60a223118c2358e5a81b302fc0dc80d8a21f16a42e8510d82b63f32885c31b069936ce1fa8db2a213199432f8643220f17545024e2584b23892127c285049d3dfe0198f7f03a503c60e480f0a1ff00fc2358f649c17015c02a8e0a9c2f385c87f510587324142881c3f90816395a70bcf3b1c2e095c6dd51019c1e09847284f3d84ba3cf470b50ff9c1e394412d8dae927b199432f86430baa15e2194c93d065143f633480f381e6114249ec343127936666cc845f1b0943ee0eb8558a1f319d41d550f799fa17cc6804d678cea163a4b9c9731acd) (ReplayFast.packedGroup 6 0x3462245c0e308c612262d4844a88f3124c3d7444d892a26f2219c64b0c92110c236847903231d543a4418d874615fc3354187940a167a05dc4b30176064425784b115a102ee22680bb030e1ab450985d6830f11340c880bb030e19e430484b9032a12242d9818d091618420c6c5b31eae00547e54187832202ec2e18653096606340c3864f096210ca226c1910176170c32984b3031a061c32784b1094e1294219cad713ba2b344c4872d157110ae252811e82ab05640aa4191832219e421585d7017510ae0c880bb0b8616d421586790cae12bc0c3864f09622ba45628ae70866128458c4433895e12c41c3836f13c6198455a442b8322196c32f80bb0b6610ac2198489033e10d433d867915960f4c3084433896a0642215c42f085610ca1d5c0a5161506461d5848f032202ec2e186570ca612bc32784b115ba1294571844d15be151c31587a90f2e263457085f506862afa226c191096211344918c130a0f0f54633444d817615d42588191095e2b7460f89df0756129405285d715de40aa1d5c1912222423c0c883ab0962248a1d5c4b9032a121c0c8819b033202ec258843f11262b7c2ba89a9205640842194191895e12c4495844d0d5a06444f184a5211e275446b8943087e0d0c4f285750755064649580bb0b86141c33286f5097206540c88487091216cc7e580270af1064632b84af030e064432784b1094241b44c846f58a0e113435680bb095e12c425286411142227c49e8a8d020e04644f34507889a24ac1d58507094a1282283c3ab1256113405d84b9032a06640cd8433086a40ac1dc83cd094218241f5848909ae009c7e544a1895e12c4562834313210eae22680bb095e12c41d58ac510f221dc25283c5117e0fac25c85af09ae066428384348757195c495864f0176170c2fa879d0e2a061c1d5444d896211342578ae9183e27a449580bb0b86195c0c381910c9e265c0818fb106862b22226c0bb1256175c2d785b30b62168c5f085df056e170c32b8653095e193c2588a35183e128424e87290aea3a2c4f285470c5630bc5e887a901ce1e5c22689430bea1d1419886f522051ca660f86570c9e12c43358f85074227344ea89c51ffa0cac3d487972085128605d85d70b5e16cc2d885a317c2177c15b84af096212843358af915e2039c22687450dea0a641bd8af2894328d42ba8e8b017624ac2eb85b30bbe170c329818d030e193c2588729215e12841bd8ca315511ca605d85c30962264c4c1854707b21ca251ac0bb0bae133425784b1146a3d5c009804707a60fcc06c842f124e15d421f8ae4946b02ec2eb85af0b6228d42ba866b15ea10345774a35895e12c405d8ae514c6151c602840d1691260e329818d030e193c258897f13260e1c2a389831469284e2d885b31e91279e5b48413165126560ad861506c5260e6178461180924ae05d84af09622b9c4ca8c1f13ce127c081892b094a12e45b1819520c6047a495c4b113ce26542e18653031a061c3278aed09420e1c56348bf8c121294335819b09711cb61c384a08e532c8c61d4727832e05ea373c4d50bad1846308911517fd12862508a39201d1846204840f1809172e0bb8116888f0ee4396415582aa00aa215c19f085612321d3d041074d0fde0ad903481771c9c5dd84af096202ec57391111322172457486ad13c6040c223834315890f1633c8610817702ec1e285cb07ee2fe42048c2087ef0fd41fb8bfe8b9702ec3938728878b02ec3938bbb078a12942e586e70e530f645a383fb18451b9e05d872718062fe41ea83f9085e30142ba8e8a8c2312948748d428b9710341fa8b408277183430884d6817702ec45f8727177612bc258813b0cf619e42e586e70e522b9c5758aed07d612742a3855518691ca625885c9132e1ca456445cb8cae12bc0c384b115ba2b8455f898d15be2b8c1f583430a8e15544c18627186904ee3938657030e193c258813b15c22afc4c68343171504ee05d84b9036e423c45f8727177612c437385cb1256279c21f849f15d630cc28f813a8b9712e40cb84af096217242e58a1313221d0c4cb4a13877212bc2588447063a0d14198834310ee29ec5628a9914260fac69c8b7d0bd6135a373c4690dce0f6461948bf81762eec25984af09622b4456a8acd0b922b5c33c87438c121912394c343088d1b9e235846917fd111e32b81870322193c373413b831a061c0c884b113ce26545138103014a05b4038813a878b12cc25884a5159a2b542e48ad681772eec39380bb08fa22fc1ec83c517fa10345a143c597761c9c05d847d165a22fc1ee83d915fa0f143948743088e117c5d24afd97e62c2458b43c5896612c41e283c70976000402b8f83162522fe59684b3096230646168afd07b6300c273845f1f06111c00088be95fb30b45968c19096612c41ef8b2115fa015c22388bf917e0f1a596c3d307ae0f545908c03185a2c2601a84e71f0502ee5dd84b3095e12c4568911115ce17242e58ae9151a2c24572843f124e02fc05d843507ae0362584c72716120f4c1ea8b3318052c2625884af09662b442ba84b51ee602541f985350b39026604c83f29603004c8654afda01a0f64616846316cd1d0623e8c0d099a113a393c7410e4e102c5d2474187a61c9c5dd840b08262ce4806909b1fb22bf2393d1210e4e2e12396c53509ad1c9e5dd87271eae)) (q (ReplayFast.packedGroup 6 0x365a428c89b09a60ed41dc83bb1166214442d88b50d5a201c43587cf10eb10fc05285051a7a348c856887388be3512435c85b116a100c45688b311360edc1dc83bb13ae223c21c83e11e2a218e22188a490b7186439c48519166226c428867908061ab484788ad100e1f3c24880a5087e34fa428c4d30bae21422dec3b9077616f2428c8b311360ed41dd88b50e5212742a38f311e0a117c79b433986720d1402d4841896212bc45047fb85360be23edc5e310011f161a18c6f20ca0dbc43546978b5a1a5a3c2c6ab0aa91d662008ed68e630dbc09446fb814a1f42376c26316751a7e21f869e830b13ac0c246d58606260c37686d500b11a5e073835305323d3c7b644f995ca273a239c29b062a0c4c33189d4872b139c22f839480b313e402c413389a6133c26481330fc108e61db83b913ad04a609486fb110a00a400c83b707720eec201887d10ea275c35687db022e21e443990390ff504a63e286fb110a04a457584ab0eb104a637d8885080621f41dc83bb025233d42398cf8825333ec37d8885080621f425781710e6221fc42087c5015e0e7424784ab0ff621d421f81ab028e034436186970d323e543a986b510f23e8c0b687af025208e4083886310b63fbc4284759814a1fea398c6fb110a1aac39888728df7186437d87398e52107237dc6fb0ff621d457e887d0c32134c1dc83bb0d5621cc1f088791102175c22185c91e3d1bee4408619083a1ca435588730df621d41dd83b907ee218c0b888410ada12cc251878520ad1bee43e84a302ba18640b8884107c23d0c3ac8739185210ec21c87c510fe12b484846ab876e0ee457741719c4a05c2201c4a5080510f6333828a883b0ed41dc850488070ee41dd86aa82e305c42bb840282e32bc4439817110c60eec1dc83f710fa0f843e2843b10ea21e42218f1482e31f145788873087605c421e888482e310743e28af110e6100c1dc860110a61fec0d580a509460dec0b88d370d660f8437d8bdd090e21f220ec7c515e221cc2018731110a2c3c20e47318f8a10ec21e441d891e0e645788873016212cc20e87fb028a05c4359868510f204943ed441d8c02123c33d8af110e610ec0588afd10fa21d41f08c270eb21d4c39887390f46109c3269059083905c605281708f0b178c43c441d87720eec20e862b0b1f117c78a443d8f8a0ee435683c50ff621f40528d3288072bc4439887f0aca1f1421e83b507722bcc57a8b0f15f21e142c78547110a395c58484ab08052c263e283b50ff602946784af9887a02c434e873b01a2406405283e116121fea57ac43d01622bd457c80d1161f06bc3ed4b0990fa2bf6253815095f310f40588401083240647c98ffe95eb159434b869d0e6a1e1480c83ff0b1d2bce33888808c5f0dec3174af18b020edc1dc80c9086d05f60ce819702f92bbe2ba842e82a305442434aed893a12444584aeb876a0ee42024ae987c2221a0bfc1b702fd2b9e78c8a8495cb0e1c4d949cf9366273c8594ae38c7e18e43354ae182f6053c0fd4adf853607ea56ec36f0c5d14c629885330cd52b5619e89fc95a313ac1ca4aa98aee2aa2506ca15141a0dbc5184ac98baa298a563cfb309ae14dc36b4ac5950a436c2d0828a957f2a142d0438b87162ab22eec2f30bb92a3629b8a8c956b2f8417a40bf817e02e41f84aa98cee167a54cc65d0cce167a005c353001608fa546cb9f049a024c147423d89d608f2535cc7f0d823faa51cc575154511b61978a6a852b178c092843d0aca02c4213829508d928d621f9096837b16ac15f81bc800b400400247a19e7a3ee229ec7a11b76098c67f409f813e106471544818a7a12041f943ef88921b041f741eb84021cbc03086d6813f027c209900d1add027e5938a8d1f9628d47ec8037082628e41e98dc31d3a3a640dd8267174e0ecc071805703d61b2404f867c87cb0f943674a8d946a3f642668f570026104c2038a391b863a6c1338ba707e20f4c36484211d3229ee33f8b5494730f647504a3588260f6c6474a1388fa11524f4c9e9058e0b6474849e99b020b046b849e78c2a417a34fc1ab014a1a7a4f2c36d1ff505c60a2837b02e107ae10b81ea936726cc4e783731391278e2dc82b493bf02a458549998b52038c85a47819c1a389c1a98e348e2329cc4cc40798ce21c3c38887970f0201e42fb49dd8736048c35f49d5833a0d8a4e6c66f028e126c58549c58bd20c6418d829f069d100e1ff8402937b183c8264997859636f2136c0a90a9209b24c9cf931851082610382091901264663c8dfa931b301c290447f88fe113a4c4cc6b1ae91bd637a83db21be24f24c1c0e72205250e0738b0f220524f65b2892b925624f472c84011cd124f61fd840d1cad24ae67b8cf107ea33d2491c9231bb2377a491c3fb081a375a37ac3db036e1bd428248d78cce3fe418c48bf8be634c244fc53b112714d41f9459183621642097c12f034921de268855a8a7714ec6838d0d07ea342a29dc53b1d620fec757453b881a14ea373c6e705ed1d5627184dd09ce3ce2396cec90aa91ca626785548deb437c80883ee8cc30e8c33d85770cd5195e14e83128ca705340bd46439eb6302228acfc70c850a5e19381e91bf5059e0b38cc302d233ba0dec4f50606083c28a876d0da6036c0de8009052d193e02481e08c2309bc0f044a189d22f0488744938c82) (q (ReplayFast.packedGroup 6 0x1ffa0bfc0b7113a05c60128867029e12ac0bf4149828e12641c189de816f0eec1dc802510ce0fdc44b80b710b61aac44383e10ffe05243e48151887639a20a4c3bb07720fdc37a80d4816f0094433861907760ee41fb8897092e05742568424804b034c1cc80b7031219b40a487ff0efe2bf444b8497004a150c2a388990cf61aac44390510ada3dec42240258312052405b80d30cda00943ff8afd112e125c267815102e2155435581292026221a0b8c3b50e623b420a8c7ff15fa225c24b860102a2408c3a987a3096505463ff8afd112e0fd41f088870d561ca43988eda8293062424e80d30b92134c01285d700520ed400c83bb029205c40a881171fbd05c60b8814903121274069866d0c0202dc1cc8afd100212c41d587670abe0edc1dc84b5085e21cc3fe88050ada1fcc712859f0f76143c28f87d30d061fb20b8c14901a602dc57e87da8293062424e80d30b9219b430084d3004a175c1da83b902e2178c3e78149089a3bd41f088891df21aac1fc87291e1911361dc844d202e1d4c3d18f1b081618aa226c4cf07c20ffc1fa88890f0a3cba0b8c18901a6134c01285d70e72210424e85c90cda18041a883990d56113444583ab0ece15b442481711c4a3ff43e587a90f5a06cc3cb87150f8a1f921d5c66d0f460eaa226c49d0b9219b41cc844d1112309c828856d0ea6211c3d18ffd02e1113624e8601076a0ee41dd844308f23c0478f875307fe1e8c31543ab9ffa04a20c4c025115202dc40580d3113a06241d588b10f5e110c3ab874b210e1fa21d5c025016e2bf44054189891e0544576416f873219c442840b7816e0dec300802502ba05bc25683ab09a6175c0698189112e109621283b90e7234dc3558ae8884b029439c90910f91062633683b507720eec2e48f211e663c1c316840108c243943d5416f8312180405bc12902de009444e83ab01a602dc3f443ab8946127c44e418983120ee41dd865b096a12120c4c3b907760624243848d0cca0eac012873914c203521d5c4d3004a175c06983b5076e0ee439c86ab07561f243e887c70b923f0c7758401081a3c6a1d5c0250e721aac052848f028a134c01285d701a60ed41dc85050a8605bc84986bb0f560eac44e866d0c5d0eae1dc83b50a0a150c1db83bb1b3a224421d8fc31a7a117c6914189832a12e4607816f028a00941da83b9091e14142a1812901a619cc0d68b0b208a1bea012c403004905be1b68128826706c487c4025892619e41db83b90d5a009425c908f033210c409987ff0ffa1eec24883e108763c5a099c49902661f2444380a5087634fa099c12906da126406984d3099e132405b87e10b7a1f7205bc67306860622012c717091e124c30184af0732034c1db83b9077602dc57881710ce6009444683e1184e228c76087090bc63c3c78a84250ed1009606980b702e219cc57883a30fce123c356849309a60ed41dc8e250aee41a428290ad15c600943fe87bb0fe210ec058903c804b0d4401284cf04a2034c0b8867309a613240d6836d089a17b43898c6f063a0d0442a880f200e1ef205bc717091e1ab424983b5077202dc42587f30d56210c613875d0d7a04a45ed881f0aa6141205bc717091e1ab4249839901a602dc40287db0d561ff42b6886320a102de3f38717091e124c0a484af0732034c09481ad06da0eac35587cd1112309c05b875d0d7e1af438a816f026631ba3e6c6730f5e1d7438a83a8875704a41b6867302920e641db83b90756275c446856d20a2178c45143ab82520eac3e647e78e2e123c35684930c0612bc1cc80d311321ffc3bf86ab110e309c3ae87090d7a1f9c422856d0ed2218e33981288fcf05c48348bdb105d1c5e247849301a60edc1dc867110c61dfc38b855f0aca10bc443477f8fce034a38bc603095e0e641da83b707721da43b390510e121dfc443902315e2275c42287c90e2e28d2431c0d30ce2123c35684930c0612bc1cc88630fb621cc3b487090f5e2002439c3b70772157c2b2842f0ff9218e431812890df348c4398d3c889b0db430183b507761132431c36d091e124c30184d3076a0ee41dd8505215a3fec389844d8d761c247f0844d01fa118c76948518aca4142249c3b50772141424988ab076e0ee4356867901a619c44018897093e214443189d7111610e426983b5077642b4094836d1db23b3c22f8edc90c7200c44b84d3076a0ee41dd88750f9521460a2908f02521f2c1b683aa8927225c42688350d56222c1da83b707721ab44018377093e02a428284931f860ed41dd8d1308be345a426c5530839201e2218fa88fcf178c44a47cf8bc62282259cadd0251034e42886ab111e226c1dc83bb096622940698afd115a0f842218f15081a34d2069c851113622943f386ab111e00a400c83b90776201c08b810301a6100c6c788ac81a721443f3880703521f3c84883b9077622d425683f710de0dec0a280d289671f3c1dc83bb10c622b41fb840315fa21bc45a880706f6051409481ad01a72144355888f1c4a213405b839d0966226c3f388a501a6403a431c8510d56223c44d83b507720eec1f088631ddd1f3e42886ab111e1f3c21d83b9077621f443c8f15080234f243ec8510d56223c3e7843b076a0ee477683e1115a2bf440380a51a4521e6428889b09a600a400c845f08c2229422188ad08062fdc2eb886b822e) (ReplayFast.packedGroup 6 0x2fc220ec01917dd100e00c8a0287ef006483f43ef80323eca1ddc0190c250eae00c87b2874b0064502439d80321ed21cbc0191f910dfe00c860686e700647a6402b803200aa1b4c01909ad03062d083ef0a7203021afc9971b550d6607085ab0d8d0a5e332859e85030e1c4e6420d841a171a13ec06d17d909ee2dd847e84f3137c5e94273836643e2135c12b0cad02ee05d8bae847702ec5fd41b5803209e40da8fe684130e6c61841e980821f520eac4b1151d052e10b89ec82430da41b940af82964382048c6c1197900960128da31b5a0834636401799ca095c6684007802e1ab40034027887e1e1a00bc027002e43bc1fb87ee804f07240e380071896005c0ea87f8802f43bc00b40238996148200bc0910392071c0038c4b002e1efc20e83f6802f07240e38007189606d426a80270046134400b80af104a209c1dd90df10520fc40909091105a3d5c24784a50a0a20cc22a864107c21cdc76683971da904860e481c7000e312c41281b509a2156441b8207087220cc24c8736815f001c0e481c71896048443083bb07ed02460f48091035607240e38007189606d4877827b015e08242588b8f10d208ec41840af84e602bc41881250fad02be0d581b5015e070c0e380a319aa09aa139c0070392071c625827284f7001c0e481c718960514139c3f7104908260da80af073a1a140c9870b0dd225b43268673050221b411d8838840f19e482941e9a1de07240e38007189621840908826812307a41b68377012107a60e481c7000e312c43081d5a1de0eea09ec4b9032e0c6a090c37707ed001e00382550386071c43b8e16800f07240e3809121de20ec0038121070e0d7c0a787ee800f07a4877883b0122001c26a84d1099607543ec8347104620e418e866f038606c409e879283ab43bc26a81d5104107a687781c9038607a4373882083d313540e481c3056e37120eac1d50bb2394a0eac1c903863cfa09ec13d0e1d06b605d8bea8283147c1194007800e02468778826800f43bc139800709aa070c26881c5099620ec41281210cde37f45d08daf040e0e94389870b012206c43ec41218806209a048c1b5073a07240e281c71bfa383c71481e904fa09ec1ac8823212a064c2f08120800f06d40e481c704120d841af844d0bf205040a781ad1106206c42f88af10120c9c0f480070122126423d40918eae1bdc84488a6800f06b440d844d10be07240e3835f029e20241a881b503d2220c0e481c3038a071c14b8dfd1b4637d46fc837f1eda14bc04884bd10ae1b7436c8d590de21b2417880071c0506b60e481c706be053c0d690ed0fdd001e003875e835b06d40e481c706be053c0d681d5089a0eac0f48209070e21ec24d8209038a12b470040038b5a000c59243ab90b20e1c3fa41d590220e1c3f541ad836a06b40ea81e904e743bc40641ad8392071c1af814f06c217e4226820903862164411885d0fea06b424d827283ab07140e18da5039238140e38df706be053c1b085f904120d4487781d484e709cc82241d5904e203441987ef064e126c0d689cd07562d5c01c82c909d207545a8444d839207140e3836106be198c7af44259c5a0d4c709441d8f861f041b687b888070dbc41243bb87761fbc1b6882487770dac1c187f6832306443d741b5802e3d5c1dd81c5038e206478e84d5036a14140e184d1038e09c42ac43bb877643bc40e83f78386071c7c643bba1de207441f836b070a20f41db884e8773123c429420982b608221dbc1c9038e312a183c6330c9218c2148c019128904f62f281230d5e1bdc3cb813d060e17d407e8290876b1ab42eb43ab8cde2dc41d2439998ca32542d68cb882cf059c7f2436786f62a02104c1c9038e18541b3417f887e10e4462417189ce0efa094d02d033e1ec2069c5e7100d02de2b389931acd00a66da8c371cb1009610489908033009406984d300520ed400c83b707720eec05b817102fe1aac09485d707560fdc57e887110ca172477583f50732118408b8d90875702dc0bf84d30252175c06983b90756100c2068d3b07720eec22f8d3488070ed41dc83bb1dde3bd42e488b1088622a21d5c129016e05c40bf84d30bae1aac06983b507ea0fec21285c91a590e5e2068396825304a4575439788be34ea11cc265164905fe11c80b707720eac20e8403072e05fc78b4403876a0ee41dd8402883b08e405b84d3076a0ee41dd85d7072e100e2c78eec872f0ee478d4239816e009406984d300520ed400c83b9077608e41fb840315fa175c43885c91df23c9c230886a847305c435580b701a6134c20e85d7084a17241da83970471109645883e1112110760b880b709a62bac255841d089a154c85683e11006109441a444d82e21aac25587fd016e134c20e8553215a20ac212c0a904710eae2478aea87330ee41dd8f1f07ea3c9a1cbc4011df108e61da83bb10dd06267468d0e825302dc1da83bb02fe04a20b8caeb0e7205c40bfc641083905c639c8aeb076a02dc1dd812992e600a400c84ab022d02de01280d30efe219c05b889d02fe2264338812903120eec1dc83f7112e05c43ff8149105e08e42af85671f82211211cc129072e08e20c4c439087e062211cc4af076a0ee41dd8e691ce6396423a83ff1c99062644382390f9105fe05b889d109a034c094867307760ee4012886707ee225c417817f0292))))) (q (q (q (ReplayFast.packedGroup 6 0x423413847f5939627841b789d28fe711d421a47f187de0a3a201ccf1006e3582062c0c508051fbe78584691e051dfe31d877e8c2f185c28441f983f20da2307c717092517d62dc83148a73398473884011a01073610b81cc89af0b5c2fa44cb8706135a259c4630a71076e1a381da816f10e405b44af800e132a1f4c007095d0eee2c983ba876f00fc1f4415f806e057a148c3b705210e3600384b284db0e34136458f88d6163a1cec00707390d863078360897b19e425e47ed8082420a3d8c08100fa1ec23f5c54d000e0da2284c1e70a110a960e482a487ef416c1fb4479800e11e23f4cd5d1c6e36b430a8e448f9f0f6c03d80850f9e15d43dad0db1255082e27a820a8d13001c23f83a50a19099e003834d0e2e0d340428007008a2a743da82668af3056c0fd438b853e0bd21a0c34512310cbe1a08946849300ac0dcc153049102e62bc8a97065e2b0203fc6891d8d01ee06a8083213601ec1c587990fbd01ee85c8655218e38940dc857301063f4c03f8a9900f602e41a788d68f171e2c0e283128fcf10442048d128ebb11743ae8f008fc31f8467f8fb519ed1f863f08e590fcb106473c47e18826103472f471d944628441a1894e8a97164c2ca85010f5d124e82d849286cb1c742a54249800e09241b2436185460d823edc01303f50e9e3ed83a68fbb168413847db94120e1c1b68a0e874f269c75b899e8717409c1a642ab8cde0e9a0b9ce6b02e5092612482ab06c50d9e1b38a70824304841c547d98fb231441ff8c588fb310642008cae8eaf3f7c3ab8efb08b51f5e4aa895d214629423eac3a50ca91f4e5d981868fa308c48398234820b03f408247c794b60dbc52246478f8e256206bc6770c8d019603281fe8173431c06b831b0172072414e802a8f9f0f7432a46c79e8238d43638d5e8f9b0dec52047cb98fe0f7a3e4c36d14d11f1e4af836f12ad1f1676d8d1508323b3a3e1c40b0826344a193ca3d14a20c9c51f43418682294419f895c86830d041a289588f8300544f141fd83ce07f4284c0510a111efe553837713a502760ce809d06e504be0a6812e81eb0e841b9802b034a03d418d464d9246193466b47bd99363b2c10b8dcc8c07180c84047bb9462254c50b8a2514521ee61a185908677006c1e84339a056175a199c3390f720ccc19d89848f73016c1a2834112cd19364918cda865b0a74326432186420cb2133c31906360b841a7425b84b6099c67547ab89be00cc3d547b586e60d323d5c217188114e6018853884cb36d472582651cf10fd61fa87ab13920de44ed47b384be33a23d8c00700551ebe1d083690e2e16e484c426199c209846d447ad96622edc1338b6c88db25244a6833712a10cb6196805b068211b23d0c7a122023ee23d5c36b070a27421fac383071a0ddc55642639c96391c1fa8e4884bb40ac2dc82fc802f3e3400b826304ba369a373c255208e1b9a3d4ce3519da098c6d647a38a9a0dfc100453d8a7a36bc67782671ca11e4e33b81868dcf2e247c88b308d131b9c34482d51b2d1e2e38b831680f701ec81747858ce217da3bfc5310ab1042e09b810a8e730e7c3358f890e711d9e2db8fca852f196c14b41d389be074a100c7170cd5018603082008ebf19ac284871704011d76233845a8eaf116c2358fde8e73183c1b44737874606447cb473188c211ac6a44729998e333c22f8cca8e2f17ac2f483688e2311ac2348f048e1714dc1b440cb8126032a37dcb83021d18162ad860506d106f62f984db03791bd62d085048dd32a7c19889868623079c02885b9062214c41b446e78d12355a341c0e320ed0aae1558368883b18ec815435f800e0d7a1ddd0b708390d7e1dd8364820f33842f98ce2820b1a0c1af41018202041445e8107116d04160818105119d040646388f702022352363c2d305ae36f2362c2d31b691af66da8cf704c6392a242c13b09091aae32e86670b391a2616982d71bd91a1653989710e211a0e16f89e88caf13a401e8b6a8ca7075c2ad464d825603ea319c217047918c610c8bca8c5f139c802462d859630e21f4c46b07d23e9c0b8462b8042046a22dc62b08b6366c2328d8288b7116422d8d8a8c5736646cf40c981923dca30ac2df1c290cb6190832c8c072fa464445cf89b6180c2e7415f81be057c08745198b5214620e6c0330399184e067814a828700cc0a1460791960d0446146039ea61e2a2fac5ab060630e47ac911c8bcf05944cd45bd89ce16f22f0c4c70bb5171e34480588b7b0b2c7fa45bb86620cbc867400386a6000a002c03f0009163e1658fba8af30d0486a420b807a082a2b6c4cd0ab112f6252908e83b73dd40f78ce703b609ac1f784bc810b004c042453985ae04dc4cc451989d6010422f8a648837106c72f45178aea40c2164ce2d1cf60b246da45158a8e1e1a281cd6d1ab60b246a8415b82b6279a26bc0a31fe11356063802a89a708a47cd44d18b660bc42ed40018002002408644cf8d8a0f22225c0e3089512ee28c84bb0a2d06462818f6081a706440694019803239fa265c019158d132600c8fc6897b006454544b380323afa258c0190a2904ee00c813a82ab00640aa44af8032194a0c3c019030d053600c814c8927006481b448780323d7223fc0191f3903c600c80f088f70064883447980324422152c0190549007e00c801e88eb00642bc444d8032) (ReplayFast.packedGroup 6 0x27433c834d07420f7c144818d0c6a12320c6c18d07be001c33c8191063619141e686091f4210120c8c5510e2e0e8433c84b70c722b8c2c1827b03221e9414f87e6831b0f7c0038a850fea0e742d083c5080a001c2a88717074219e431c8ae3031a1cdc1f7829f10890a262a88feb0f5e1f8c2c080be83e339f422e8e5a813b07c400386790aa20a240eb821b06961c5c04e89bf0853300409e409d800e07c414481d903ae0d2c10d855104de19e41ef8429063602741e68615080910a62a887170742129457187cb12550a2600386790aa208cc0f3805105120d2c0fa830f06fe19ac26a83df085224aa422c0070cf21f9c18d84b721f90a26119843d07bd07c60038679051208cc13881ef03e20d2c0d2831b094a0f7c224880e851309bc0eb82889087071c41087e6906305dc40c448d8baa12320d2c6350c7617540d2443d887a31fa3f4c2c30fd236aa3e7c63b0f9e176a409d0c507bd0e76535839d098e02423f3c4c906fe170221ec34721890aa61548fd11ce90aa681d8cf1081233da0bdc19f033205ea144c34f0696076410d843d055106d6145839d0512199c33281b501da43c227ccdb51cee085c64242a9873a0a240d082a903690d9e5af8b2b07e505be2f2816e82430d9c4d984f902410d9e27c8367136513563f3866a8187030c26a47cb88522d923d7cc610f951d662f28af68e732f8c3c346159af62d920d2c509099105e60bc87af0c2a35f20bcc7591a3d05de0bc81770349160e31c8ae30322160a216c8f7151210fc39c427b84f6154425280bf085a43f2403c8bd11e6164447c462b802618aa3f3c5090b051ce647b8a7914be2a240d988308907016c4db88f714be201c544431b800e0dfc3224133936e1264543409d9026001c1a583a10e2e0c6c0cb81a1013a03cc241911e80f301e409946178c2e07fa20bc7390fce105c7674841893e12744d3483f92de25dc4c080d312fd20c62b387869033004488c481388ae2d7c40947af998a10046bf473191c210fc510448d8322132204cc53501310db6621821919c10cf652e8a67067a258a19bc213043237ba195c9fb13360db44fe43258276123218fc32506560cdc18f8aa08e531cc4394432586562a5c1928ac08e631cc466e8d2c8e73344c68a84091a310cae02d8a79065629b22fac5490ba111e633b84790b3915ee6778e4b019e320a19dc4e3046a0cec33d80071532061c3cc901f066512ce2f984db09650cee271867b0a76167c2b9857521b60cec1ef44e38a3e1f7c27185930cf6146c3cc83a1000e1ce42a7847f0e2e17d2271c51f0af619ec00384e2867f0cfc41844e386661e6435584e30b3918ce6428db51cee18cc72c4739800e1e6439c88190f5e20f629a892a8e73001c29b87391519202e04d880a905f236448d88d286530ca44e089410662276238ec1a10139181e47488ed068622ea04ac0950349138e18a829f07490d16417898706f225da1a0c71d131e25f41a28ac0867f181c19f8340818b15dc062436589c60d941df40a78152029c46a40658a120192413c83d189120967a08825104e394a41ecd11042e334a41dc435018e407241ccdb5190a084c71d483794de38ea41ac717063120ce05480a711991ce638b8738906322e4472834311bd07ae28081ea905f0e141b5897a905b1c5c18a482ba1321cba414cec51932085c6e5482785aa36ba412cf411c69208e23a842e903f103476847f59592208a1bdc81f0fea2b0c1bd8aa690470fbc2eb8551102120864ca8450903f1fd41c3836d156512d621c843f1239116e25a845b095920767668ecf07f6344a40dc81b1a4e05a4663481b82d605946c24375853e0dd2408c63b0c6a02fa393c19d0e4d203e7a88fea901b0554246475d9c960b646da4757807e400a22dc13b0cd50ff61d087991739070e3ab845b08d21d720c4ce8d0312070c1fe8d0a83a3137c82581d08fdf30342668a128fd30b643f4441b8fde33c420d8e5c8fdf1fbc20a841719fd1fbe741841919f51fa61638e28817b36bc5688e46810b021419980bd010a0d3c71d40bd87b61fa404283330179056e63e815b0fdd1fa6042834e8f9f42dc81546f58dea35a2154c2a906351bd623e8972880711f4228403b880600fc01d8cc28d8b1b1421f843911e91b1647e843b1505183e3628d6488db39646da8e7b0c2a3592199c33308da183c1a190a28c1f2b5450a450384aa1fa2129c431085e3ebc0cc81a104a5099e6b282df1cf5041608285028403099c307820119fd183e20983f919e9099e67b8e69080e39e2100c3fb1cdd02161ed808483873a34683415b98fa2f9c2338f34810b02143f040bf87420802042c15b04ce24ac3ef80bf0a6a01140e18085153a183c3cc45799f5e1bd20adc7e102b602fe4958535017d056e2bc808504ce24ac3ef88930f9e07ec0ad87988f9f0214495854107ae3eba2bcc08504ce1f3c2ae892b0fbe150444985790dc2005c19745798af229fc14d910c90172b143ff457995ce3eba133c5790fc224ac29a8267017f02fc5ef4579869a202c1eb892b04e21684224809b0af1202e3e787e110133e2c49545799f5e15e2403c6710d3d07e612281f8900b117c7394327864e27aa401cb5b1f5e1682400cd6508d239ea3ffc449132a2d6a3fec46b1c8d1fe671b8d5d08c238f2015c1c701f242ec123802a8fef)) (q (ReplayFast.packedGroup 6 0x6dc7ee8ae085bb016c4b2833503460c4c21f867103ce0a0c19442c5866603b44b2416b8d5a00ea038c3fd1896148463084fb09fa0c5457187991c7e38d46768781190205ac4ce88d100e224fa012c60318c20092076c0ed10aa23fc33186670a6e02fa153c3d907b608da120c50305b9055616982cd05aa360201dc03b058a05541208fd90fed090601583330961055601d802b04823f640aa8291959614ea0aac03b04822b2c7ec81dd0056049c003850d10322aac0aa8290848300ec162872d00561e6c2a182ff201a3f3c17f8fd505ee0954301827106320a9c12083a71b8e3a9c75683951d550a9e1538e4519da1eec2e4831a86331e6419f829b074e15ea162c02b058a046418c8fd9086e0cf44b2431980761fda162c03b04f7075c3fb42439206244448a89090bca44120fcce351c8a0b1471340ed90aa07bc121826f045e0c640408372807703b430c802b090607e417f850d1fb200ea0fcc551000e1c5c8698b0110320fdc0ee8d8703f609c40fc83ef04f5143617f82f903ae3f6422984c992e60d02241c02b01da046419e82dd01da016c08c833d0056120c2648085106e0272241c05b0232150c24181791c6a35740b28cec867b00ac2a183350666132419e85038a0635b41678e528a070b4416b8d5e899321547f681ef04de240219ec05b034619c4186869f06530cf41a18960861b26d41a1893a834729f41a1896881db1864015830d01da075c7ec81dd0f3200ec08b80ef160203ac215889e80770adc17c84531c6a39146768d5d1c6e00ec5c68e3c81db0adc01586790c320bfc17b80ed201a114c7f482710c8a1294224853b03460ca4342864d014a10fc69e8d450a32348a186c02b12ca0c347ec84b1823210de21a82dd9c6a391416e8d5c886b38d47228ced1aba38dc2358b92861b0c344b281190056140a186c02b07b60f6411b8965023210d441b86031172239448b88e30e620c3446e44359af220a4754807f0bce34321ddcc5302c232c2187c0a50d8a33246a284631a790c36721903e85c726ec216805b013a05e4338843f0d3e1ce452e4223885e10c432f8222856b005402590f2854b0e84186853085430a2c725402b803e0f64015428f900239d2145ce7b0c4e39d212eccfb1d0236dc64386131cc9094e129843f08762b62129c93308722482094c129087e10ec5694129925210e448f412187b608ca015c121003e3f6401587f71fb20d3c1a68f791eae004c003855106ea1c5c75981fb09920fbc1e9850c8243007c7ec8f57008e08cc090834b03de07d43fb834b061e373c094801e82f326e449d8591136904a67ec8f57002a004c138884303f5048600f8fd90fee007c0158f57008e0d1c0038fd9002208cc138801505fa3fa433c81e700a2435c28484b1050a0972069c2e320f1024e487892d120e034c498402ba01a007e00f802b045a0212015c0931d1600aa078cdb115a23952061c0ed0b81026e06184348057007c042802b044e09c2015c02b003e0d2c049879b010a026c09085d9010201f4110822704aa0a9421b82b3004207ec078828e8243020403e82271e8a2e5c15282708137024c3cd802b0bb2007c0428227013604141108083077609542a1831d024211b421689731ad227e421786c482430954542828b051e04a42d080f182f604840bc881c813700ac00f8085044e0eec04d8271010a01f41108083101610bc065834b074204640db86428137007c042822104a500ae0498a63003e02141a38221044e024c04d82fd0056007c042822701261e6c1a382710a6e03c458682b480570bf4040807d040a0954145828f01e200ac0bd828792e602f204dc01f010a0884113809b1255094e54281530515026e1388253013603b43d84253901609c2124cd651ce6091e2308e588047008c492415582aa0c920dcc6650cce0b8c87a40f1848e0a843d8409381260eec00f808500fa0204078801f010a089c003827102a619940dc40f18afe02141108a85000e0fbc03e8081044e199c13882870b42090c1e280f1071a16d41a5837320f903c63338845213a12dc07841b98afa09c4124843104a606e406140938776007c0428227012609c40a9c5a11255024e110822704e2024c30582470f6206e40a9850d06c617ac150834a8b07101422482708acf24ac15484a51125020e041808487770f5c00f437f83ae08ca04ec80711ed007e04e801f0aaa1cb429b822904e10aae12a8ad11b65008e1558912803f1ab404e8551003e008c33c83d50a4213ec1a684fd074202fc57186090972066421a8b6508090a9e4fa8a21134223845088567087e06ac3c3427b8cf20e8c3f88ae30447066425c40f58b5e013e09e834a803f027428e8007099208a411186790aa209ec1a58717003e19042da813c803f001c08c804f0cf2154428e837f017e1c5c2648271054e191421b83d5096e094c1dd8243050e007c07a427b813a147400384c90baa0dfc33c8645045209c4252827a891b2d6c1294249800e2d6c04d824881272a1413881fb086e024a16dce4b1cf60b6c6da42a78e2e0a9c7b14437957e2d6a049c093086d05be47788f511e223f40b788fa873b11ac72c412f822a04ba18dc9a5014a2392148c4ad0809027604e8acb12550a2660b827b889224aa0c6c80f07bd02f61bd80bc813b02740c6834e83230a447e0418d800e) (q (ReplayFast.packedGroup 6 0xdbc3378ab1155e04fc4bc409d907e2ae455d81af0cda04fa049cacd156e2bec5674063816e0274049866d0486018c1b787b91181027612a80f10556108c48e409b8492438a04ac22121ba2cbc08240678046019c044c2f10bbd019e03385df0045019e011800700ce146c2ca859308fe1114815406ba17e03ea033c08500460b9417780070cf619540c385750aee16cc3ee8319052e19ec033899521ce0d8a033c6550ae615dc33d8a9900ce12b409e8c7f0c2e2cbc1ef4067800e0c940ac81fa8047008c2a9802a80c7242c493892d138e247a011c06b0056001c01183dd15320a5c33d86550cc2061c042857303ae01f403190cd05ed018e011802b010a020403e806b03ae08141ee86550aea19a4003867b030e2a6414b866107b609540e480630196019c0dc81b7025d019e17e80a908a60a8c14340638046021403581d704e1008e035802b0a9e001c031826f0ca60774033851b0b2a0f541ec859308fe0d8404d83a10e2e02fc14f85b70bf218340448543063a0bb404a88530972070c1bd81a70af6105c0114095895a12dc39380951255026e0f5834d0675022684c809d01920302033c06b00c600ac2a7865300ce0d347ec82b280cf01ac01580630a9e194c13780071fb219ec32a83df030e15d4551806714d62712031c06b00c60bf417f802b000e022428f851b08fe0a7c1a6408980d6018c17e82ff0056001c33d8655052e061c3348577053e0d341bf8105165e435a031c0070056018c28d847f0b26165428f900d00d6153c04d8b01011216e417b834d0e2e02fc22d813b0b05026e003802b00c6164c1ea900d00d60454089809b17ee24f205bc92f123224d448689c71241018e015900d0caa0f7c3348a391032018c033883110a501ae05b834f0056147c05b806b172a3f641ef867b0caa0ad428b817b80361ed2035c02b00d6030e1ed82b080d700ac28f8007016e0a5c54c8233069619543308dcf03e628e422683df1eae09c40098015104201aa05bc02b01860ccc042854f000e09041378fd903c6017419d8011052602dc0bd828d1f1e152c0e242418056030c19980850a9e090415983d50582006c80a83f10a750b062c9833b203a0324838853a85672a6414b86610389090680683d9106e1b1c30188dc818700ac28f82b303b23f64160807d07ae087454c82970d12030c08c824100b610d419a90f7014a0c32061cbf701522dbc06142c180560cec1ef8069056b28e432a42b3854e00ac158c2710cf6145c0a942a5869e1fd41a6413d827a0d32148c829052232d410a8c72852308641098dea85130cdc65d821518e9030e061811a84af0f343f941c587be31fc19d40098d22002403a41a38742068a001c257000506960e281a481d703ac2e541db800e076a076c0ed148d031e06383ce850719bc814427b8dce1eb20e4c3470109071e0e3870a836b0ebc2674019838e00620d1c6770f4505e60e4831082ef0b2c1ac40038582000a0a4c5610ac61d8a093c51d06d104164098232813b1c5c04e410186d6272a076c37d06e20e2455640b7906e04044178d72815306dc1f4403b902608d2015c02b0aba00ec3568b01201a159c2ae409d8e3a0c5a04cc0a511d500ee01580a9013a00ec2ae84c50ada02641cb8fa50026159a04cc34d0aba19e404c82fc815f27d450f8a21143202dc50840a9813a00ec1a3802b098a15b42ae86790bda02a47ec8f570ab20ad41cf8530815300ac2b6809d00760d1c26285ed0aba05bc33c80a921f614d42988ba3166210045d440a98ada113c311801712e611b4475843f14a9027601d82ff1fb200ac404403b813a00ec08c409d805600ec2ae809d02de02a402d834f066603b40938cec815300ac04e81df069e1b1a04ec02b013a156429a90eb12550276015856d01523d5c00a855d007602bc0b7845501da001c02d85590a6a0a9c18e8179013a0f4c411830e815f3d5c00a802b0ab215b42ae81050d8e0ac433c82a48153081401d802b0ada15742a180af029202a40b7c679094a1d0a054c05b01520c7422781270e5105264db8a3711ee2a2453c80a7035619d41c18fe3047a344a054c44f0e5202a44c4412782f2029404e40a980b61f5c054830c81db26dc51b8a8914f22a1c33a8148815f00ac363834b020a157433c8099854a156204ac099012a224a01dc02b0d5a1572015c02b02de02bc3cc803b01da049c7ec8177095637420bbc7990521049e14182fe815f05bc01d81b701da02bc0d1826f03ba3f640da82e7024e15442558eb50f15049e1d08007024e2b2c38e8313075605dc20241b5836e305c17c8fdd08ae224c4b983410a75068e01d80ed05fe09c4806828882df00ec07686ad04f505ae26385e9213103b601580ec81ef109472540ed8076068c137816b0aaa14cc8048acb0f36049c12a8543000e305c07b805d00922e5c159805b05ba0b1436084af036a03b46ea8a9d091e20dc0b742dd982e3eb408d80e905ba38f471a8e0d1c721a5c71342b382d61e6c01d81a304de15542999009024e03dc565879b172e0ca207bcc17036e150c0bd872701ee12bc15984551fb2090416e87f908590ca680681f904c60b4429c41a3867a068c141d00d0fbd068e2a18007104a016c1998335058a068c194843f0ce20a0c0f3890104610ca6194805a867b05ac3cd812700760c640bd84ae8633) (ReplayFast.packedGroup 6 0x2d548548295219d07260218aaa838b007c46d41c380f6007a0dcc47d089106ae1138084834f089c06a41a580f60f6400e41a398560d4c36e87050721067631e86371319066e2f6844f065906461188084807300e40198c4482cf005c0b3813e80df01bc0da4189803e09da0bdc1471f3d00a60118e3b0c1e00a20b6c5ab01c21bea0acc1b10bc60d0c57b414b8aca10e428a4079868601e20a1c7870e261a7439d8c7701a104fe4d689b1127226ac3dc89ae827b409c09dc08501a904ce82d83150b6a0da2097c529047d04b61108084824f0b2c61e410580f6007207dc92b055212945b240f5996e058462a40f199a2311410b8cfc819706ac052816c819301cc3b98b44818f39dc6da8c850296398a061c7cd14a5027e623809f192501c63ec807081830ef428240bd9aee3af42318eba816f0a243de40b58eaa02d478584e11e1102d626c84db1e1902be16b8b788153139c05a40038a52000a04ecdf304c2096c6f9409b890e1662049c7c3012502563d98d2a8127207c68e4071994e32842038c4c809f09646dc40299cee00a473140278c8200aa00ec027003a088400f804f0126155c31d8641180212e40cd807101ea176a038c557068e175403840938056013e013801d045a08840038a990caa19ec04980950c82300423d804e812b024c013801d045a19542ba816f127901c626285ed0efd007604e8095003a007c03840958136027400e8095004e175432086350c76001c0548535080902a609383690a1208ca04ec01d0055026e00e803a812b0bbc015401d804e147c04a83df003a007c04d823303ca004415a409b80d228e204ad06b004d0076013851f068e007411986550a3e15dc04a401d804e024c33b851f000e0bbc17082970c8a0f7c3c9859f1532170451c801d094a1142049c67b003e2ecc013851f000e061a038c56d0bb5009e0498071004d024e01d8071810a01c42ba859307be05ec51c4071812601c400386770b3e146c0d183488127021403880070126146c2c981a30699024e0388677000e0f7c55487930b3e10f41a689c5025a28e2038c01f107a156a031c01f0ab500ee00f855c804f007c2b684c5000e00ac32084470809009673d8b1d1009008e73b8db5042a38ea00fc0070046018c01283a3003e00ec01385db083a01c47ec80931eae0a14023822e80e3001c00f802300c600ec013807101131ab408c4071800e007c0118063004a00ec01382c50c82176c26385b3074610742c08615090a16d43568e3f016e1fe409940278aa2154c87d80268077018c00f8025004615442a9800700761fd440885db0b6a20b4142807104e100ee042802300c618d431d8553004a0e8c4c6801f0c821e6401d85db0b6a1e7c044900d1f56180c0c08e35016e0caa044c02300c6190401283a3003e1e6401d85db0b6610742c08615031100ee1d1863b0aa219040d2838d03222a1484281891eae1f04044401f80c6008c2a9801f004a154431d8641000e00ec05e834b0e2e07bc214403b8aa60a92012c0070046018c01d80a9004a026c2a880270c7619042ed85b50139026e011800700c6154401286350c7600ec054807d024e16d42d7851d004e25942a9854307ba08bc0e7820309aa1074008801d018e157c08d87ff06ce38d405b86ad05c501f611b823100fa142410140278aa206942ea81270461009603180a90076008c31d86350aa2154c32086190b8609542a18007010a00941fe898d015e403406088110e2e157c04d83331b5a38d46408d5d05b223744a48a0113fa04d401340c1810a1e640fe8dad1c6a38fc7208c811aba37ec26f8ba705b205a410586c90d9a050c3698705026a2d2c3ac8392815f154c04280250c82095406080af066636b471f8e3715a211648558e3c815f154438b8811010a154c01286410a8606942ea90d304d620b441a847505d6067407287dd0856358c0f880ae81831e646d68e3f1c6e2b4422c84671c7a418c6ae40a980c6008c2a9801f0076001c05480bd06960e847ab809318021f3c00987ff03f63f340cf83d3086102fe6da8e4b05b2359205ec551034a17547ab812701020dfa054c0630aa6007c01d80230aa2001c1a68717069e026e0d28f6b0fb63d5a01dcfd900c6026c03881d70046154432080070076049c10f80a8816f389c71a82c31ab900ee03881d7000e008c031809b00762f1c2a886410bb602a62da882d12ca374201dc63b0aa219042ed85b500760276858878a8137018c2a98fd9003d01c603185530046026c0388fab0c820ccc6e840719f3219040b3855301360604042826f0aa2001c0d282e9105a312c03887991ba61e044ce409b9e76007a031c06314c6008a049cfd904e1019e12e8e7480c7008c03180670a3e16542c985df17c20ce404483a307421cbc27140678046177c033806303ae030c11b40678046019c2ef40899fb2403417a406780c6008c0338fd9201a2ad2033c063010a0aca031c0230112008c03385df05de175c2d885af068e42fc28f820504aa018c33d86550cc2214c25c8517012a06543ee837f137a0f6c6b181f10179018e003802300ce177c17785d70b6216bc1a382b7217e147c102831d0b8609542a1848f0cf6195433085170abe1f7404a837f00da01f404083d7213620342568c3f04c6026c031843b0126027456d8abd15f62b5a04ec09d0366)))) (q (q (ReplayFast.packedGroup 6 0x14940bb400f813e13842d581c101be2f5c37884c30a4e025402b81c101be2f5c379872b001e0f2485380870842178c1f88bf51621037e1cd8afe813f0ebc1d88095813e3862006c4e104be0d4c29481270dde1b6c097800d0a4213b40bb400b813a014c00282b7012a097c294800b01bd025615b8211000a027402986250b5602d40918094816b0f6401b4095812a384204fcee71dc206e47724095806e069c17083d50a0a15e43ff40738c4a1384234816902d900de002809d0b56014c1088071006203840e081a705de0adc7ec80b5006e02540b2809f1e120514120810f1c461a8433f80731dd20ebc02b84f316aa1b7c3b1842107ce168477940738422014c0b2807100620adc00280e1021e1a8c346809d04aa0c040d3821b1dee3824067805500e505160d38037056e0844002807100a602747ec82ef016a027c176871103e20234282409f812a0594070846b0ead02562d5803101c23534695846b045a1d5c1df812302c61c643108a7504b100de029809d0c4a069c1778fd9016a001410882ed056e025404f816504d200dc0d184070b1e3bf40ad8e2103723bc204fc6250b56048c694409580a6027431281a705de3f6405a80050b56084415b809f028a048c674809506a614a4005825b0eee43242c68242828b18940b2826916a600dc0d1858f08d2387470f808d080e386a04fc053013a18940d382ef1fb202d4002821105da0adc04f8037028a1bd422441459fb2069c28240df8eee432204fc053013a069c1778fd9016a0014108807105da0adc18e809f08d633c204fc6250b5600c407081c102da08842e881fb103604c43c4878d16722cdc06d87790c5a049c1ab8377013e34940dc8d210762149c86487630b16052427884f503d9027e39f85ab03820ecc24490a108e21124690852721921d8c2c5814909ea075204ec1a705de3a247ec82ef1cc20bbc2058e7a80a70bbc72981a71ca23f6410887fd000a01c410882b71c8e06b427085ab006202a40f290ff0c3e186c38c80530e3501c60d381ab00e2327c10882e105de0bb404f8fd90139027e0b28c5880e306ac64180050356069c10882b7013e037c2d584e10c4a048c7ec8c4d02ca09a401b81a308d231ec65281b900e1048e01f846b0151037e0d582ef1919027e0d582ef013e316c20c8fd91951027e17682ef0356037c0028211056e13843128037013d037e7ec8c62813f189427082ef03560b841cc8211056e17443c8872103ca3f646264037806e05940b640058356069c170809f02460f6400282e11c55001610882e105de38cc0c98123056e0c7400280df07aa2efc5e1846b006213841df87190cfe143c7478057078e429c2b584bf09ee43fc58a80a881bf084417082ef1c6611ac018819309c20efc38c80050cfe0adc31280a9097e037c85384191a05037e1ea8122800b0b841778e33042211ac018819309c20efc38f877b000a051431283e302d2102c15b82e105de38cc108846b0152168c0c98e9f1d3a27e41ff8e9a800b084401881930246143c17082ef1c660adc18e814509c211ac3ab80df000a0efc39186a91ece1c1c31285d30152178c84384c10b4e1d243a386fd0f2a1e142fb83650ce6097c1ae838e8327069c1708e30828b0b84714412385c2048c0d3814503263f6474a840f1d25064e20a840b1d3d05167518ea51fb2102474b412382460b847ec8e2a82470b841778e33042211ac0d38755007e0adc0f287190e461c7c39f86a90ef6048c717808d0181048e071910f09123ddc7b3408d880600843a04053876e16f40d480db024e051431685ab01c20704235803f075a048c1ad85290ec6014c12484ef0411014e029808d0cf9048e2f2839b024603840e0803f075a1bfc38086fd0dee1e5c0c9876b140e368405984ef0b0e148c13f856e84b71c0c093425981b6049a10dc21b1e3109562d5900a849327743ce8da08487348c0b28ece8483059401b80e10b560d4c375810e847f16ac054c0a902e108e633b8644827704ec00f41c39596070c58140c980ae0322116c4db045908461768211034e35aa116c62708ca07ea0d3c22d1fb2069c00e422d8276007400f8fa48423084420c82ed198508467ec82ed1ac1002e36c80db0b56002a0fdc5d11fee1e9a04ecc69192632fc1db8ca68007000c7ec8ce0800708b46a0840f1a96000c6a3803d9eae004c00a87ee80074034666822d013a353c7ab804718ae110401e84e503960f4c697805716e6344468d8c011a0a07ec0018351100633aa04ed00d199a00f46a0840f1a9613940e5822d0a860b7c108846308e2112404e87610d9e1b34353877b1ece1514887422f87a63eba001c4e5000508b673683f91ced002601e8657214a0024367422181c216ac5c3421185be13842d4846309161d1439f86d10f1217d43b0417b892a05ea105c67b0d0d081e2a98206819702c40a383e101961acc39a8753084e19443c740a5906604fc05288da834304f400f41678302059a030c1a1062e0182101c3450c8d07f6173804920f107ee6708d051a3608e46a340ed81da07ec5408a3b06d629da0fdc61914660de41c28a7083e736342318f1283e33bfc78684631b1105ae14f816a8127024c3e241ef8c822ecc85641eb8a661812039c21100e50796235862e8217084c169810a80ef085c13c81371efa01da0e7cb45044a) (q (ReplayFast.packedGroup 6 0x38b40b98e3b0267178418f9075030604ca0b9c0fd1cf60a3c26b40958456089c07e809482db0b3c72540959f0e02520b5c0831539025e09b809682a3054403d86410c723b7c05487df21363f6441b82a70f52180c46d40a98c7e18e4320861902da05441ec8edf0b2615343f583dd0312168c0b18c811c6e391471e81f9006a117c05441518c8204f40154111837e04420a6c01f1605000e20980028293007c7c5904f085d04ae6c98ec31e4632cc79484b31e5504863a781d4822b19ec7aa410182021efa013c0270075044e0bf898b08762322076cfaf091901f636980db0eea2a4a032c4a302e6306a030c5ab059643fa029c31d03ae076410e849312c9006e00d812100c1006e029807b0c0e006c0d981af12b1006e00d806500f6014c303807d153219ec5f28c1f0326292452683ed02a101f6356807d00ca044c2a180530686255c4af820301d9044e032854300f6014c30386ad00fa257452d8a51148a1f1c0d780ed8c020ee482240c59aca321473d8e771cc604dc018809789b63f12035c67b000e1f4c2cd405380c21ab400d806b00fa025c02981db000e1f54266824d0ab61e8204bc31d01da394c72780af0be6357c02d9055104901f60a7805300c20c7400d86ad052e166c83387d103ea2ecc0e3835e80a7006c2cd8297063a259403086ad00a6197c2bb85710ca601f2035c01b0caa214c2b8801b2186166a030c31d00c2006c199879902d6001c3ea40658036166a030c57700a7195400dc0070d5a0c7428f808507b20cec02987990666006c03081dd00ca07dc062814d02560a740354065803601ec1ec831d0a3e0ccc00f879902d609d428f8085063a0cec280807b003e3f5c28240618a3e0c74199801b0f32014c04283d906761404003838b08fe09da00dc51f063a0ccc3cc808507b20cec2808007003615dc2b8816b06d1006e28f831d065e0ccc3cc808507b20cec280806103fe004400d81e100ca0a6c1258e170b2a05e2032c51f010a0c741ec833b0a0201840ff801103c20ccc02982f480c3147c042831d0f320f6419d850100c219742f4859d095e01840cf851f0f3217a432e831d0666014c04283d90676140460f83b50336115426440618a3e1e64042831d07b20cec28080650dae018433d866116ea14040bc40658a3e1e641ec833300ca05248338fbd0a09019628f8085063a0ccc3cc805307b20cec28080070cb614fc0bb87fb04a2004c0f082fb02c60da2029c31d0a3e02141ec833b0a021e6419980530c9e0cbc03281971a7214f40e3801680cb147c18e8333010a0f6419d879900a619ec032405380f6007c355805280cb147c18e8333010a0f6419d85010f321ab4327832f00ca164c0bc81a305ed019670b8b750b3a3dec833809700c9014e08a81130a02147c06281ff00a6006c1738ade814f0694053412180f60482004c4db042e002208ece7704323212085c04905e61774356811c80e738ec6428d651cb2042c739406b80d601ca0f8ce731aca3efc12390e281af001c1d2409b8136035a05dc0bb1c9907b605d86c283bf02ec35f41d581761da20dcc2cd05720b3c6da8e2d03fa35920bbc17706d106d600f81ee835b007c7c541898ab2156c28d86770fd6164c0c441ab89ce05c47b2871b097e3d4a053c3d507b2029c271410194860e0c08041a996aa015c59a419d978a00cc1f2405180a20672032c05100c9069e02887668347014419c419380a214c2079c05101e5062602885b682ef0144815416d80a2301a0b1c0510b71056e02887b6829301447b4414580a219aa0a1c0510ebd030e1fa80c2825f06cc2b280b1028609ca061c13f0f92030a031c537027a018a093c5d506d1048e00f8f7a8243007c81240df840a021205ac0051f5502ce2d98bce80e701cc17e40a78aea3ebc41d409f843e3182006c2290019027616682b9059e354a04cc0a7013204fa04ace771c7639ec0578d64810f39dc2798e6280e7001417c40718c82298a004c2df001101460388fd9010e01cc5ce807100a2079c1d08121069901ce0398bb5010f0f640384073863a01440f3850f00e62e6c04382af0139021e28780731736021c5a790bd1762014410784f5177217cc16b85a908c6173a043c31d00a2079c1d0852d046209ec193813d031101ce043807300a2143c18e81e7012a02761188764812b0e841798964810f0254028407380a20c0c0438072812b06f45dc4073969e0144107850f063a01ca043d09b00e101ce0f383a1046a1e0c583407196622e8c2068bac80a7140441540378b7e2f22007c5f304322d12006c00503bd002e67f80cf1cf1001605a81a7000a002c72f4005813a014c10880710062001415b846b09ce2c6a005c005013a16ac0298211056e189405a8123000a014c108809d001e1e2406d812706aa18b41cd87910d4e19fc15b80370452002c2c28071006203840e0800d07aa148463084ed00e6348c1218e0b1dc6381c203810907920ebc182813501661cf2039c41319e100360078789056e08440028053013a00dc114800b0b0a003403884e1006201cc2d581c102920ecc1ea809e801f0adc108800500a6027401b822900161614006807109c2189401880730a1e16ac07081c1063a0f8c2e885cd08d619c47ec85211d92318427684ff013e08ec043800f0a4616242b28e0b036a3b8a043c4e106ae) (ReplayFast.packedGroup 6 0x1c473b807305b62f12039c0711cee00a473d8e73003632143678721201a2e6472c40719ce600a473d805f07b2396422f83d91cb2006c6da80d50fc2007471d88390611017e7ec805f0a861f8202fce79005239ec02f8d6500363f647398e5908be000473b84d31c76392c1688c85006a16a406a83d51cc605c464887190e46036c34985bb130638b400f86e480bf00a402f806187b205ca02fc01b009b39dc7ec8000805339cc014804d00be01846b284611fb23962030d00d003638ec03080011ced018658f8e2d1f32081482e8dff07aa398c36a81b91c95017e0268e3b1ce6006c6da883900be359403083d91cb22c7c71682bb01ce16b40c286c901b60a641a880f707aa03b40a94061803632146da8033107238ec73b80191cb20f4c7318b1f1c5a0aec3ad8f4b00c2067202fc01b190a36d4019804d107238ec07e813700e60f6473b82790d9e1a448678176809b00a4739801b190a008c6b2803108c2038c72c83d9180239dc7258cf7009a059435e8e2d0fd236d427c8ba70382074c26f86c90d9e2c9434a835101ee02ac73485a1045e2d6a014c01b0052017c0118d6500e213e41ec819280e3008c6b2804d82ca013202fc029040a39cc00d8c851c7620e408e8f9907b2359472c813700be0ba47c3405f840a3e646b28e3b1c5a0af42d6894b060202e2014c02900be3592030c3311285017e8068053804638ec72c804500a608f46da905d05e604ca029c2b70111011672c801b1cee000400c402980520adc2ed85b51c5a0b0c72540439fb2010607e8db50c1e0b1c71d8c011c5900a673980e30036321401880291c7604dc08686a30d1a010473b8513219e05dc72c404180360f540bf8c84805339cc0128e59005200fe1ec8e768053009472c8fd91b6a137c0b28ff2804b006c1de823d1b6a00040028e77045227fa00dc01b004a037c04282271b6a0f6c72c8029017e08f2014c3db1cb2006c6b2846b020100961ed8e3b0036359472c83dd1cee009471680291cf617cc03040299c76006c6b2802507ba396400c8e770052021472c803f040a030c0c04029808a078c5e3807c804b006c6b283dd1cb200640128e7b177a0ba404a40259cb2006c6b283dd1cee00fc057846b01be060200dc083010a0f6c72c83dd003639ec0118e3b00320bcc37c862b0306014a011c2f10111006e1ee8e77003602140b582271bfe38ec0de8e2d05ce065a00dc04307ae398c1ee80871cee0f6c72c83ad010a08146da801903d204b4069801d0cfe1b4c6ff8e2d1cf22e440ba85ab07fe044200cc025077a00a40c8805f0086008c73b8db5008238ec15487e1125603ac1eb8535010e006c0e48119160239cc0c085410902117c7d78e7b003209c4861401b9b6a006c35e8071193a0742012c3bd0052008c6da8e3b046e33dc06a82a90fc224ac03a86ad0d7a2b4400d80710f36009203ac1a1014900a60118e3b1aca183c01440558182023420d40218042024473d402180aa39dc2698e3b006a05c438c87230da61a4c03a802106060c8c1988e2d1eca0b9c2d18c5e8043008473b40599bfe39646428035060205c438c86d3004301641ea8e6280030084000811b9cb233dc06a8419003a39e2010ce590042359402480911cf6119422f8e7501d239ca07cc005213d03a60778451094e045a048c2f3011302242ef40218a1e396423584611cf639cc05980e51c7603e409f40019cb2321401a8e3b0a1e04743d387230d521a4c0108d65026e01d40b680008043143c1ef8e3b190a39643d3820d1bfe142c03487190e7e047401a81810092066c73d86f920c639cc58f81831c5a2c14238811b004203a40ad8091031a09141f9419b8be606ac1688e4a832f02bc83d8d64815f02bc71d41819cb206046b282b7047a36d40028e3b032e39ec1748e2d01c2144c642808502d601f603e8dfe832f17cc0d54181856e396426e83bf047a1c7c6da877b05ce0bcc7168e7b0b5600141568e3a809b02cc7398cf7009a39d422e800501fa392c0c08c01136e0b0c716404d816639cc0028c010bbe26fc7168e4b0d5a39e416189b708c2396402683c1080e39a20b2ccf702ca392a0c9c3dd1cb239cc23080fd1b6a1d7411e82051e8e31840d281f11c9505ce73d8e731cb233dc0f287230d522cfc72540299b6a39640148e7b01fa05f40b98e8482fb08f472c40299cee38ec72c80fd0be611ac01483d70c6505e671682bd063a08146428031026e05e411b8db502fa39640c286cf0d220f540bfd0cf1cc505f618e851102f301f46ff821f1fb204fa0bbc3d31cc504fe73b8c85026e38b415e80e101fa396428985bd020311847428e7b1ce616cc4fc90ad018101f671682bd01c208141818101190a00c409b805500fa1a2c03a41019c5a08140808db521360c0c15e8e59030a04fc3644101845639dc7168101037a39ea080c50f063a079c11a8231018638b41818205213639642e381008187030c84d8e5902e7118473985b3215a1f8209fc6d300b204061eb8e62818703f4061909b1d09030e1138e3b045639dc10e8dff1c5a05cc73a830301fa05dc0eb8e4b02d2030c356813f138611cc08040c39c96075c10e8dff044e38ec716830302f211cc189817d018505e671d8179154a25d41a186e882f3392c0eb8e751c7618a473c89c30036155a0bbc2271c7608ac73b821d1bfe))) (q (ReplayFast.packedGroup 6 0x3edc35b86b30d6a1d2c3a9870d12da192432580290876286c513812502f611bc51583c3004100a61c181b3093e028c7db86b50e1a25b435c869b1a7e0344252818b031e28ac2198a26804b01ec47281b305061c343be86e30e261ccc35d80a305020e0c2a48065094609b48228307152a028432b85fd0bf60b7c21d86c921fe1c941e5841e804312944d4401b8a360da2007c5b501ad0036474843f149d00266af890505a60af46e040018012003c1ec800d0a3e00a400087e112562b2c29a8c0d0d5a2c02007c021001e0024014800d003608dc1198023006e39ec16d804b1c5900860078029001203bc000800d00360f4c1ea8403046e035400e8504801f00a400080091fb203bc201892a8013006c0148d65001a002471d845302f100266b280290002003c01e80091cf616cc8568200801300246da801b190a00c40068205005211045d582df09d2195c36486cb0cfe1dbc1ec8e7707a6398c022803f0339003e6b280091b6a00341028e590eba06143678721001e079473d400f9cb200a400085b3215a39e41ff89f91cd10026006801b04520132000c05f0002003400d8c85001238ec11b860f0a3e0f541ec804300ae398a004c001001a08140048e591d0a02fc0124009801239ec0008d651cea30040208e2d1c9603840b483d91b6a359400682051cee137c1e9803517a90026007800d040a00046b28db50cae1b2c3b786c90cfe13a416f8e7508d2006c6428031005211045d580211cc60f6473b8045001200fe7a590a916aa08942d385a50be2421c2b2812080430f4c007c0011aca36d416f8e7508d20034102817c800339d400680290036008400082370466008c01b8e7b1c5a0b242d5804507a63964232803e8003008473b802901de006c642800107a6398c0298e7b09b6114c7e58e2d0b46012471d85f3001e0afc3b8877b05421732024c04901f1014e0778052809716ac0224021801a147c01480ef1cea012c04f80211cf6014e2d9810a804337fc1ec8e59001a143c102801b190a1194010404b803632141ea8e6300ae00341ec851f0052010c15b90ab05b5010e72c8db509d60034102801b190a3dfc20d8405019a06b2006c00d008600a41ec81a1125614d40c44043801a00661ec87e0801b003400c8d650086012c73d846b07a63962025c0290b660f4c72c8e85215a0152021c019001a00d40218d65001a39ec030839c8087010c0068019006a006c6428e771cc635940188029016638ec09b86310d1e039435280dd02ca0422021c00d003200d400d8e77056e3eac00040359aca02fc73b8db509be06ec00d84f9190a398c02b83af006200a42208bab178a031c0ce86c90d9e1b2c0d780ff026219fc348876f0cfa073c056808f011607b200cce770052006c64280ef008636d427c8033009638ec00c8e5907a6398c01a805185aa17cc7a5404b80360144025811a80a3008c73d8e77008636d426f801b09f200a4077800d190a2eac84f80d3022e0adc7258e2d0d5a2f142d586cd0ef601442e686250c4218745e286cb0ede073425d84ef09e202ea028c5c90f75011600d8c851cee36d45e286cb0ede1b3c34886c90cfe137c01981bb09f200a42208bab1cc6021c06383af168a2d541128763039e17bc2f885690a4e14ac05d40438052012407c8f99001a00a471d8045008601c2022ce7b009200a41e98e5908ca03a473a40439f3239ec15f85ab038239dc2f9801b023a136c024802901de32147318087075e003c4b587710ef61734725828b0c4a100c73c8e690c2214bc709403581ca39ea006c00d1aca00d4806803f9cee006c0008633008a008c16d4035807e006c642800d1aca0f6472c803500a23e6402e8e7b056e0b9c0218e4b1c5a39e4312823e80a338ec72c801b1b6a20e402983091cf5010e09d864e807f00346b283d91cb200a426884d31b6a392c16d86ed19ed003600d8c8500a204dc71d803f008602d40068e5919ee035400f87e48087006c6428051026e38ec01f8db507b239643ae823d1e8e01646da8265167500fe00d8c8500a204dc71d8135026200a42208bab1cee01d46da803f00e61a94731808700fa010c5e280c7039a1b2433f90a916aa421c058874d0ea21a6c0ef815f01a1010e07e804304cd01f600d83de80eb02d4000407380e638b400d8db5058e0f4c319407388a600a2028c0290036321401880510d4a01cc6da80fd00ea099c08680e100e101d6014807300a21a9400d8c850062010408680dd01c901ce02886a500363214018802900e616cc2ed82b705d204340708e2c80e703f403080291cf639642de807188a638b2030ce7b00360f4c05a83d91c7639dc08e85f301890146028803f8e3e1b3400d8c851b6a018473d807100822f1401f40718fda3962030cdb50e3e1b3400d8c850062195c27c83d900c1014638f868f0036321401880511cf601841e980b51cc638ec318803e80c305c472c40518d1e00a42d980b300be018402285db0bae42b423c805080c300a40598e3b003632141ec83d31cee18c4731405f9fb20aa202cc10518c1008602c8020805339cc00d8c85005239ec2d4805f1b6a00cc27480711aca099c071846300c21b2436786cd0e7e1a9c3bd844b021e443c238815d093618642568e7480c301c46b2805f1b6a00a473d801b0cae018427c40718036321402f8db50052) (q (ReplayFast.packedGroup 6 0xf6400184d91fb20f4c1ed8cd101e200046798c4500720024017400387b2000c0004005800a0aa2006c4130001002e005800d1915002e3f08fd90fc236ec019801900da292c74383d30002002c73381a908721eaa006c3db0fc10016002801a801316340014007802200160d080070b260024035800501f500267ec8009001e0032003c0190ca90016002807b0aea2bbc01a859f0cee0532002c1a1000a001c32c801307ae0f4c19d806907a1004e33d8506800f001c00286770a9a0f4c009857507ae0cec03487e30a2e050a009c3d3000a3fac1eb833a80230684311900d1fb200340f780308013003400483d90342001484d82a707a6180c0f7802100cd00268068005001202746ae82d9058636fa006c00507a640341ed800d0022123c7ab8fd907b2004c016801d002a0eec00f8013004e0fec00b401d800a0074148802707f6325c6388215195900460088000802f05846554011801a0f6c80683d3000a3f641ec8c5d0022005c208801f98b6310c6248c5700a2313a00bcfd907b23d5c00680150051004605b8411003900367ec83d900220f6c80683d3000a00940158017001a10446f78df1066e007a006cdeb052237b46ab8de900fe17cc00684690d01005e00283d3201a0f6c00883d9004a00ac2478023002a005a015cc5d003a338466c8cc119c6041c04b4023891e00440128f5700260f6480683fb004e378c00a8022804f068409e8005007a05344498a9b09521b1c4734025800a334c6e5841107f637346e481510385005e6f58ded1bce372c2598d5680230f640028011039609f2008c1cb07b6001400883d9004a0052008c01107b640341e983d91eae04f400980170056009c0a6816f112500ae0e5801107b23d5c009804f0342018c3118aa90dc1009e0d0813d13e20714013843f087600fc57789ee804f3cb479284631b29005e0e58005046d00460e5850f042e00ac00a8033201a0f4c002813d034200dc2c281490022005c21f84390351005e0e5850f002a0f6c8068005004e04aa008c13d0b0a00ec30c81cb000a004403f8f131e22005c2504011827a161400284b5002202f201bc4df042e00cc01b802f0082357475e8ebb017a3424341815d0131010610b850f006605543ad86cb0ede12ec02085f3019e01dc6b6403789be072c03f875b0d961dbc11284bb1d7217cc789402f844a31043b6843b14f500567ab8015034200bc5d98fca805f00bc09e8f57002a0f6c80683d3000a19dc0d385770aea1b1c86c8067096e1294079402f83423d5c00a856d1f9500ae10b850f03960f6c0028025846e0082011cde51bc212cc6aa401f99be00bc1e98ddd09b617cc06480cf1bd100760218826802f07cc788401184a6044c21c843f06862442006cc731bb62f2c6ab40058342005c006906b000a434400b4005803a001400b807b000e003433b854d1eae403428b8011002602041f88141206240cc12790dd06160f145ec844d036a00c200bc13d034215742ac85350c4600ac320802302ce3f64202400d803a0f64806800d0cf602d409e801f000e0d3c1a6818706ea01aa006c025002e00741e9813d003e3e2c013803f04460004089800d096a04a43dc8252804b04f400f86230a6e007409e801f000e19ec1a7834d0e2e3d5c0318013004a2e7a00bc01d016a005a00dc13d004d00661ec82a907ba03541ec83dd000e006400e81b5003e00dc013851f0a36165419d81eb028a006c5d981630bd202a41908fdb05ed006e003883d0035007609e801c800b0014875404386da08541098c56807f296452b895b149e1ee452a40258c163dbc7b58fef028a055c1274021804a1ab4010849d0f7500860228025008628944a78a1111c206c4010834117ee28842a3843f007e1e1c2b0856303622a44387874b0d5e205450e807902b2406c84584db0b8a01ba022c045144a12445164045893a125c50f404380f61eec24e8a21129e28441a081b10296020c06c8a18804b009442089a109462892012c0430932127c2478a1f097a253c00386090cf228740108125008a28641e284b914220fac0ca81990ce61ac408f802513fe11042298127210e3f3411c87511416288438a89e4808b238421d80b1004228441a08673099600fc4f882071441010e4d08021126e268c3dc899e808322fc697403f887204ba01bc593209d00d628f80a6806309c40b34029808e03d2012c4c704ad00860008021145e10fc21c88e521be286a010ca15102e01ec33d88e5004226943568a31004a27dc01489f3006228341c0814f00b604e461f80010876286c2ba801f0036165a018c07b11ca06cc3568a310cde0ea4389873b0e1219ec0db8c1f2092288c515848f0bfe2d5c2a180311852286c04983d9022900c61fc84770886289a014c6ad146206cc2a4838520c2307c5154025804226943568a31142a01ec47281b3004a27cc2a4838520c22fdc51540258cf601ec0914021804228c4251807b02ba0c6c50a83870cde23944b687130d76288c7db8950804300844f98a1500f623940148025143600c424784a5144628ac065810312a100c601089f30aa6205c04d402580f62394014815d0636154c08a906913ee309434c86b5004a123c2528a231456051c83789508053154c03d88e50876082c50d402587aa26a2010c07b11ca28541c180a3004a28c4511849f12a2) (ReplayFast.packedGroup 0 0xc00087e08007001c00240018002001c0054001801a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21790 : (runProg 6 (evenMask 217) (s21790,get4 s21790 0) p21790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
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
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h70 h88 h94 h96 h100 h102 h104 h108 h112 h114
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u106 := (R u112 (R u108 (R u100 Z2279 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u76 := (R u112 (R u108 (R u100 Z2286 100) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4168 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z967,Z5232,Z967,Z967⟩,⟨(R u38 Z1931 38),Z6558,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z3128 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4548 u96 96) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1153 u24 24),(R Z5541 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2329,(R (R Z6794 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3320,(R (R Z7561 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z471,Z4825,Z471,Z471⟩,⟨Z1341,Z5959,Z1341,Z1341⟩,⟨(R u113 Z2624 113),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,Z7758,Z3595,Z3595⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z5007 u76 76) u96 96),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1513,Z6219,Z1513,Z1513⟩,⟨(R u127 Z2852 127),(R Z7127 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R Z5295 u106 106),Z1004,Z1004⟩,⟨Z1977,Z6615,Z1977,Z1977⟩,⟨Z3190,Z7450,Z3190,Z3190⟩⟩,⟨⟨(R u38 Z256 38),(R Z4676 u107 107),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1267,(R (R Z5636 u106 106) u124 124),Z1267,Z1267⟩,⟨Z2367,Z6840,Z2367,Z2367⟩,⟨Z3412,(R Z7615 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z512,(R Z4881 u124 124),Z512,Z512⟩,⟨Z1396,Z6019,Z1396,Z1396⟩,⟨(R (R Z2695 u114 114) u124 124),(R Z6993 u70 70),(R (R Z2695 u114 114) u124 124),(R (R Z2695 u114 114) u124 124)⟩,⟨Z3639,Z7814,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),(R Z5066 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7171,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4328 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1051,(R Z5352 u96 96),Z1051,Z1051⟩,⟨Z2083,(R Z6713 u70 70),Z2083,Z2083⟩,⟨Z3220,(R (R Z7509 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z340 79),(R Z4739 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1293,(R (R (R Z5736 u96 96) u106 106) u124 124),Z1293,Z1293⟩,⟨(R u49 Z2518 49),(R Z6884 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3462,Z7663,Z3462,Z3462⟩⟩,⟨⟨Z618,(R (R Z4910 u76 76) u96 96),Z618,Z618⟩,⟨Z1412,(R Z6071 u70 70),Z1412,Z1412⟩,⟨(R u113 Z2745 113),(R (R Z7019 u70 70) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3699⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5116 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z6406 u94 94),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨Z2961,(R Z7216 u94 94),Z2961,Z2961⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4470 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1086,(R Z5429 u124 124),Z1086,Z1086⟩,⟨Z2145,(R Z6737 u94 94),Z2145,Z2145⟩,⟨(R u127 Z3252 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4777 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,(R (R (R Z5841 u106 106) u107 107) u124 124),Z1316,Z1316⟩,⟨(R u49 Z2546 49),(R Z6914 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3527,Z7733,Z3527,Z3527⟩⟩,⟨⟨Z682,(R Z4952 u76 76),Z682,Z682⟩,⟨(R Z1495 u94 94),Z6147,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2808 63),(R (R Z7085 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3763⟩,⟨⟨(R Z913 u114 114),(R Z5177 u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u38 Z1873 38),Z6478,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3018,Z7266,Z3018,Z3018⟩,(R (R Z4098 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4186,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z973,(R Z5247 u96 96),Z973,Z973⟩,⟨(R u38 Z1935 38),Z6570,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z3153 127),Z7360,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4628 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1176 u88 88),(R Z5569 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2344 u111 111),(R (R Z6803 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3328,(R (R Z7566 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨Z480,(R Z4838 u96 96),Z480,Z480⟩,⟨Z1366,(R (R Z5975 u24 24) u88 88),Z1366,Z1366⟩,⟨(R u113 Z2635 113),(R Z6973 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,Z7766,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5030 u76 76) u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1518,(R (R Z6294 u24 24) u88 88),Z1518,Z1518⟩,⟨Z2862,Z7135,Z2862,Z2862⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4282,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1011,(R Z5302 u107 107),Z1011,Z1011⟩,⟨Z2015,(R Z6650 u104 104),Z2015,Z2015⟩,⟨Z3197,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u38 Z267 38),(R Z4692 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1277,(R (R Z5657 u96 96) u107 107),Z1277,Z1277⟩,⟨Z2384,Z6847,Z2384,Z2384⟩,⟨Z3420,(R (R Z7636 u94 94) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z531 15),(R Z4891 u107 107),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1400,(R Z6031 u70 70),Z1400,Z1400⟩,⟨(R u49 Z2707 49),(R Z6998 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3647,(R Z7827 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z759 15),Z5074,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),(R (R Z6370 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2920 49),Z7199,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4352,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,(R Z5365 u96 96),Z1058,Z1058⟩,⟨Z2107,(R Z6719 u70 70),Z2107,Z2107⟩,⟨(R u63 Z3232 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4748 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1297,(R (R Z5742 u96 96) u107 107),Z1297,Z1297⟩,⟨(R u113 Z2532 113),(R (R Z6894 u70 70) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7677,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z634 15),(R Z4923 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6095 u70 70),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u38 Z2773 38),(R Z7026 u70 70),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5127 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),Z6418,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2977,Z7230,Z2977,Z2977⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4490 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5509,Z1096,Z1096⟩,⟨Z2155,Z6746,Z2155,Z2155⟩,⟨(R u127 Z3261 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4788 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,(R Z5856 u107 107),Z1323,Z1323⟩,⟨(R u49 Z2550 49),(R Z6936 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3542,Z7739,Z3542,Z3542⟩⟩,⟨⟨Z690,(R Z4976 u76 76),Z690,Z690⟩,⟨Z1501,Z6163,Z1501,Z1501⟩,⟨(R u63 Z2820 63),(R (R Z7091 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3773⟩,⟨⟨Z922,(R Z5182 u107 107),Z922,Z922⟩,⟨Z1897,(R Z6498 u94 94),Z1897,Z1897⟩,⟨(R u127 Z3057 127),(R Z7274 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4210 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,(R (R Z5261 u96 96) u106 106),Z980,Z980⟩,⟨(R u38 Z1939 38),Z6579,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z3164 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4648,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1235,(R Z5579 u124 124),Z1235,Z1235⟩,⟨(R u38 Z2353 38),Z6812,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3357,(R Z7587 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z485,(R Z4851 u96 96),Z485,Z485⟩,⟨Z1382,Z5990,Z1382,Z1382⟩,⟨Z2656,(R Z6979 u70 70),Z2656,Z2656⟩,⟨Z3617,(R Z7776 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5042 u76 76) u107 107),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1525,Z6310,Z1525,Z1525⟩,⟨(R Z2884 u24 24),Z7151,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4290 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1018 u88 88),(R Z5312 u124 124),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6670,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3202,(R (R Z7499 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z309 15),Z4708,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1285,(R Z5685 u124 124),Z1285,Z1285⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6863 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3437,(R Z7645 u104 104),Z3437,Z3437⟩⟩,⟨⟨Z567,Z4897,Z567,Z567⟩,⟨Z1404,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1404,Z1404⟩,⟨(R u113 Z2727 113),(R Z7008 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3675,Z7838,Z3675,Z3675⟩⟩,⟨⟨(R u15 Z764 15),(R Z5086 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6378 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2943 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩⟩,⟨⟨⟨Z88,(R Z4380 u96 96),Z88,Z88⟩,⟨Z1074,(R (R Z5371 u96 96) u124 124),Z1074,Z1074⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6723 u70 70),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3238 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4756,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1301,(R Z5823 u107 107),Z1301,Z1301⟩,⟨(R u113 Z2536 113),(R (R (R Z6903 u24 24) u70 70) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,(R Z7695 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4935 u76 76) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1447,Z6118,Z1447,Z1447⟩,⟨Z2788,(R (R Z7039 u24 24) u88 88),Z2788,Z2788⟩,Z3724⟩,⟨⟨Z887,Z5137,Z887,Z887⟩,⟨(R Z1817 u107 107),Z6443,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2990,(R Z7238 u94 94),Z2990,Z2990⟩,Z4048⟩⟩,⟨⟨⟨Z158,Z4512,Z158,Z158⟩,⟨(R (R (R Z1123 u70 70) u88 88) u94 94),(R Z5521 u96 96),(R (R (R Z1123 u70 70) u88 88) u94 94),(R (R (R Z1123 u70 70) u88 88) u94 94)⟩,⟨Z2295,Z6756,Z2295,Z2295⟩,⟨(R u63 Z3269 63),(R (R Z7545 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4814,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5903,Z1330,Z1330⟩,⟨(R u49 Z2596 49),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3559,Z7745,Z3559,Z3559⟩⟩,⟨⟨Z695,(R Z4988 u76 76),Z695,Z695⟩,⟨Z1505,Z6186,Z1505,Z1505⟩,⟨(R u127 Z2834 127),Z7106,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3797⟩,⟨⟨Z950,(R Z5201 u106 106),Z950,Z950⟩,⟨(R Z1920 u102 102),Z6534,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3082,Z7289,Z3082,Z3082⟩,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4248 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R Z5285 u106 106),Z990,Z990⟩,⟨(R u38 Z1943 38),Z6591,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3177,Z7444,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z238 65),(R Z4664 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,(R (R Z5602 u96 96) u107 107),Z1260,Z1260⟩,⟨(R u38 Z2357 38),(R Z6822 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3393,(R Z7598 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4857 u96 96) u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1392,Z5998,Z1392,Z1392⟩,⟨(R Z2673 u36 36),(R (R Z6988 u70 70) u94 94),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3632,(R Z7801 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5054 u76 76) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6346,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2907 u88 88),Z7159,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4306 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5338 u124 124),Z1023,Z1023⟩,⟨(R u38 Z2033 38),Z6702,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z3211,(R (R Z7504 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z328 79),(R Z4734 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,(R (R Z5726 u96 96) u107 107),Z1289,Z1289⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6873,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3455,(R Z7653 u104 104),Z3455,Z3455⟩⟩,⟨⟨Z586,(R Z4905 u76 76),Z586,Z586⟩,⟨Z1408,(R Z6063 u70 70),Z1408,Z1408⟩,⟨(R u113 Z2738 113),(R Z7014 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,Z7852,Z3684,Z3684⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5109 u107 107),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6398 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2953 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4426 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,(R Z5415 u124 124),Z1082,Z1082⟩,⟨Z2141,(R Z6729 u70 70),Z2141,Z2141⟩,⟨(R u63 Z3247 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4767,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1305,(R Z5835 u124 124),Z1305,Z1305⟩,⟨(R u49 Z2542 49),(R Z6908 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3517,(R (R Z7712 u94 94) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4941 u76 76) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1464,Z6135,Z1464,Z1464⟩,⟨(R (R Z2802 u102 102) u114 114),(R (R Z7054 u24 24) u88 88),(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩,Z3738⟩,⟨⟨Z902,(R (R Z5146 u96 96) u124 124),Z902,Z902⟩,⟨(R u108 (R u100 Z1858 100) 108),Z6458,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z3013 u114 114) u124 124),(R Z7250 u104 104),(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4532 u96 96) u107 107),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1129,(R (R Z5535 u96 96) u106 106),Z1129,Z1129⟩,⟨Z2318,(R (R Z6765 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4820 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1337 u94 94),Z5931,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2610 49),(R (R (R Z6953 u24 24) u70 70) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,(R Z7753 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z710,(R Z4994 u76 76),Z710,Z710⟩,⟨Z1509,Z6202,Z1509,Z1509⟩,⟨(R u127 Z2846 127),(R Z7111 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨Z961,Z5222,Z961,Z961⟩,⟨(R u38 Z1927 38),Z6539,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3124,(R (R Z7307 u24 24) u88 88),Z3124,Z3124⟩,(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4172,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z5233 u124 124),Z969,Z969⟩,⟨(R u38 Z1932 38),Z6559,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z3140 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u100 Z186 100),(R Z4550 u96 96),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1154 u24 24),Z5563,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2338,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2338,Z2338⟩,⟨Z3324,(R (R Z7562 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨Z472,(R Z4827 u96 96),Z472,Z472⟩,⟨Z1343,Z5962,Z1343,Z1343⟩,⟨(R u113 Z2632 113),(R Z6962 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3598,Z7763,Z3598,Z3598⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R (R Z5009 u76 76) u96 96),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1514,Z6222,Z1514,Z1514⟩,⟨Z2855,Z7131,Z2855,Z2855⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4262,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R (R Z5296 u106 106) u124 124),Z1005,Z1005⟩,⟨Z1978,Z6619,Z1978,Z1978⟩,⟨Z3194,Z7451,Z3194,Z3194⟩⟩,⟨⟨Z261,(R Z4684 u107 107),Z261,Z261⟩,⟨Z1268,(R Z5650 u124 124),Z1268,Z1268⟩,⟨(R u38 Z2368 38),Z6842,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3413,(R Z7616 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4883 u106 106) u107 107),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,Z6023,Z1397,Z1397⟩,⟨(R u49 Z2701 49),(R (R Z6994 u70 70) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3641,(R Z7819 u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z754 79),(R Z5067 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6362 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2912,(R (R Z7174 u24 24) u88 88),Z2912,Z2912⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4340,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1052,(R Z5356 u106 106),Z1052,Z1052⟩,⟨Z2084,(R Z6714 u70 70),Z2084,Z2084⟩,⟨(R Z3225 u94 94),(R (R Z7510 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4740 u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1294,(R (R Z5737 u96 96) u106 106),Z1294,Z1294⟩,⟨(R u49 Z2524 49),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,(R Z7669 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4915 u76 76) u107 107),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1413,(R Z6079 u70 70),Z1413,Z1413⟩,⟨Z2753,(R (R Z7020 u70 70) u104 104),Z2753,Z2753⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,(R Z6407 u94 94),Z1765,Z1765⟩,⟨Z2965,(R Z7220 u104 104),Z2965,Z2965⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4472 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1093,(R Z5432 u96 96),Z1093,Z1093⟩,⟨Z2146,Z6738,Z2146,Z2146⟩,⟨(R u127 Z3253 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4778 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1317,(R (R Z5842 u106 106) u107 107),Z1317,Z1317⟩,⟨(R u49 Z2547 49),(R Z6916 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3528,(R Z7734 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z683,(R (R Z4955 u76 76) u96 96),Z683,Z683⟩,⟨(R Z1496 u94 94),Z6155,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2811 63),(R (R Z7087 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩,⟨⟨(R Z914 u114 114),(R Z5178 u107 107),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u38 Z1874 38),Z6482,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z3024 63),Z7269,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4188,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,(R Z5251 u106 106),Z974,Z974⟩,⟨(R u38 Z1936 38),Z6571,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u127 Z3154 127),(R Z7363 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1177 u88 88),(R (R Z5570 u106 106) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2345 u111 111),(R (R Z6804 u24 24) u88 88),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3351,(R Z7567 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z482,(R Z4843 u107 107),Z482,Z482⟩,⟨Z1369,Z5978,Z1369,Z1369⟩,⟨(R u113 Z2636 113),(R Z6974 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,Z7767,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z732 15),(R Z5033 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1519,Z6298,Z1519,Z1519⟩,⟨Z2870,Z7136,Z2870,Z2870⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4284,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1012,(R Z5305 u124 124),Z1012,Z1012⟩,⟨Z2016,Z6658,Z2016,Z2016⟩,⟨Z3198,(R (R Z7491 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z268,Z4700,Z268,Z268⟩,⟨Z1280,(R Z5660 u96 96),Z1280,Z1280⟩,⟨(R u112 Z2390 112),Z6857,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3432,(R Z7637 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4892 u107 107) u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R Z6034 u70 70),Z1401,Z1401⟩,⟨(R u49 Z2717 49),(R Z6999 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,(R Z7829 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),(R Z5077 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z6373 u24 24) u88 88) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2921 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4360,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R (R Z5366 u96 96) u106 106),Z1070,Z1070⟩,⟨Z2108,(R (R Z6720 u70 70) u94 94),Z2108,Z2108⟩,⟨(R u63 Z3233 63),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z349,(R (R Z4749 u76 76) u124 124),Z349,Z349⟩,⟨Z1298,(R (R Z5750 u96 96) u124 124),Z1298,Z1298⟩,⟨(R u113 Z2533 113),(R Z6895 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z7682,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z645 79),(R Z4924 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z6098 u70 70),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2775,(R Z7031 u70 70),Z2775,Z2775⟩,Z3719⟩,⟨⟨Z864,(R Z5131 u106 106),Z864,Z864⟩,⟨(R Z1789 u36 36),Z6426,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2981,(R Z7231 u104 104),Z2981,Z2981⟩,Z4032⟩⟩,⟨⟨⟨Z139,(R Z4492 u107 107),Z139,Z139⟩,⟨(R Z1100 u24 24),(R Z5510 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2156,Z6747,Z2156,Z2156⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7542 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4792 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1324,(R (R Z5860 u107 107) u124 124),Z1324,Z1324⟩,⟨(R u49 Z2551 49),(R Z6943 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3553,Z7740,Z3553,Z3553⟩⟩,⟨⟨Z691,(R (R Z4977 u76 76) u124 124),Z691,Z691⟩,⟨Z1502,Z6166,Z1502,Z1502⟩,⟨(R u63 Z2823 63),(R (R Z7093 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3774⟩,⟨⟨Z940,Z5195,Z940,Z940⟩,⟨Z1911,(R (R Z6507 u94 94) u104 104),Z1911,Z1911⟩,⟨(R u127 Z3062 127),(R Z7275 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4212 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z984,(R (R Z5262 u96 96) u107 107),Z984,Z984⟩,⟨(R u38 Z1940 38),Z6586,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z3165 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4650 u106 106) u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1256,(R Z5584 u124 124),Z1256,Z1256⟩,⟨Z2354,Z6816,Z2354,Z2354⟩,⟨Z3359,(R Z7590 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z491,(R (R Z4852 u96 96) u106 106),Z491,Z491⟩,⟨Z1388,Z5991,Z1388,Z1388⟩,⟨(R Z2670 u36 36),(R (R Z6982 u70 70) u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3618,(R Z7781 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5044 u76 76) u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1526,Z6314,Z1526,Z1526⟩,⟨Z2886,(R Z7154 u104 104),Z2886,Z2886⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1019 u88 88),Z5328,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6691,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3203,(R (R Z7500 u24 24) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z315 15),(R Z4724 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1286,(R Z5692 u106 106),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6865 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,Z7646,Z3451,Z3451⟩⟩,⟨⟨Z568,(R Z4901 u124 124),Z568,Z568⟩,⟨Z1405,(R (R (R Z6047 u24 24) u70 70) u88 88),Z1405,Z1405⟩,⟨(R u113 Z2731 113),(R (R Z7009 u70 70) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3677,Z7839,Z3677,Z3677⟩⟩,⟨⟨(R u15 Z766 15),Z5103,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6386 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2946 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4414 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1075,(R Z5372 u96 96),Z1075,Z1075⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z6724 u70 70) u104 104),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u63 Z3239 63),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4757 u96 96),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1302,(R Z5825 u107 107),Z1302,Z1302⟩,⟨(R u113 Z2537 113),(R Z6905 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,(R Z7696 u94 94),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z656 79),(R Z4936 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1452,Z6122,Z1452,Z1452⟩,⟨Z2794,Z7040,Z2794,Z2794⟩,Z3733⟩,⟨⟨Z888,(R (R Z5141 u96 96) u106 106),Z888,Z888⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6446,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2991,(R Z7240 u94 94),Z2991,Z2991⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4524 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1125 u70 70) u88 88),Z5529,(R (R Z1125 u70 70) u88 88),(R (R Z1125 u70 70) u88 88)⟩,⟨Z2300,(R Z6757 u104 104),Z2300,Z2300⟩,⟨(R u63 Z3271 63),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4815 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1334,(R Z5911 u94 94),Z1334,Z1334⟩,⟨(R u49 Z2597 49),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,Z7746,Z3560,Z3560⟩⟩,⟨⟨Z696,(R (R Z4989 u76 76) u124 124),Z696,Z696⟩,⟨Z1506,(R Z6190 u94 94),Z1506,Z1506⟩,⟨(R u127 Z2837 127),(R Z7107 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨Z951,(R Z5206 u124 124),Z951,Z951⟩,⟨(R Z1922 u102 102),Z6535,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3086,Z7290,Z3086,Z3086⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4250,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,(R Z5290 u124 124),Z998,Z998⟩,⟨(R u38 Z1944 38),Z6594,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3182,Z7445,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4668 u106 106) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1262,(R Z5605 u96 96),Z1262,Z1262⟩,⟨Z2358,Z6825,Z2358,Z2358⟩,⟨Z3395,(R Z7605 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4858 u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1393,(R Z6002 u104 104),Z1393,Z1393⟩,⟨(R u100 Z2679 100),(R (R Z6989 u70 70) u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3633,(R Z7802 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z745 79),Z5059,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6350 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7162,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4310,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1025,Z5339,Z1025,Z1025⟩,⟨(R u38 Z2034 38),Z6703,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3214,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z331 79),(R Z4735 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1290,(R (R Z5730 u96 96) u124 124),Z1290,Z1290⟩,⟨(R u49 Z2509 49),Z6878,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,Z7654,Z3456,Z3456⟩⟩,⟨⟨(R Z587 u44 44),(R Z4907 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1409,(R Z6066 u70 70),Z1409,Z1409⟩,⟨(R u113 Z2739 113),(R Z7015 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5112,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6399 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2955 113),(R (R Z7213 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4428 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1083,(R Z5417 u124 124),Z1083,Z1083⟩,⟨Z2142,(R Z6730 u70 70),Z2142,Z2142⟩,⟨(R u127 Z3248 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4768,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1306,(R Z5837 u124 124),Z1306,Z1306⟩,⟨(R u49 Z2543 49),(R Z6909 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R (R Z7716 u94 94) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z660 79),(R Z4949 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1471,Z6138,Z1471,Z1471⟩,⟨(R (R Z2804 u102 102) u114 114),(R (R Z7082 u24 24) u88 88),(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩,Z3739⟩,⟨⟨Z904,(R Z5147 u96 96),Z904,Z904⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6462,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),(R Z7258 u104 104),(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4534 u96 96),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1141,(R (R Z5536 u96 96) u107 107),Z1141,Z1141⟩,⟨Z2319,Z6783,Z2319,Z2319⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z455,Z4821,Z455,Z455⟩,⟨Z1338,(R Z5954 u70 70),Z1338,Z1338⟩,⟨(R u113 Z2621 113),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3589,Z7755,Z3589,Z3589⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5001 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1510,Z6203,Z1510,Z1510⟩,⟨(R u127 Z2847 127),Z7112,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3820⟩,⟨⟨Z964,Z5223,Z964,Z964⟩,⟨(R u38 Z1928 38),(R Z6543 u104 104),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 Z3125 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4148 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4180,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z5236 u96 96),Z970,Z970⟩,⟨(R u38 Z1933 38),Z6563,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z3151 127),(R Z7321 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4552 u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1168,(R Z5564 u124 124),Z1168,Z1168⟩,⟨(R Z2342 u111 111),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3325,(R (R Z7563 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z475,(R Z4836 u124 124),Z475,Z475⟩,⟨Z1355,Z5970,Z1355,Z1355⟩,⟨(R u113 Z2633 113),(R Z6968 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3602,Z7764,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5010 u76 76) u96 96) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1515,Z6227,Z1515,Z1515⟩,⟨Z2859,Z7133,Z2859,Z2859⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4266,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R Z5297 u106 106),Z1006,Z1006⟩,⟨Z1983,Z6626,Z1983,Z1983⟩,⟨Z3195,Z7486,Z3195,Z3195⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4688 u107 107) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1273,(R Z5652 u124 124),Z1273,Z1273⟩,⟨(R u112 Z2377 112),Z6844,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3417,Z7628,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z519 15),(R Z4888 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,Z6026,Z1398,Z1398⟩,⟨(R u49 Z2705 49),(R Z6995 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3642,(R Z7820 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z5071 u124 124),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1628 u24 24),(R (R Z6363 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2914 49),(R Z7177 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4344 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1053,(R Z5361 u124 124),Z1053,Z1053⟩,⟨Z2099,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2099,Z2099⟩,⟨(R Z3226 u94 94),(R (R Z7511 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4743 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1295,(R (R Z5738 u96 96) u107 107),Z1295,Z1295⟩,⟨(R u113 Z2530 113),(R (R Z6890 u70 70) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3465,(R Z7670 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4919 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1414,(R Z6090 u70 70),Z1414,Z1414⟩,⟨Z2762,(R (R Z7021 u70 70) u104 104),Z2762,Z2762⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5121 u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1786 u36 36),Z6410,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2966,Z7226,Z2966,Z2966⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4484,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1094,(R Z5452 u124 124),Z1094,Z1094⟩,⟨Z2153,Z6742,Z2153,Z2153⟩,⟨(R u127 Z3254 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4782 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1318,(R Z5854 u107 107),Z1318,Z1318⟩,⟨(R u49 Z2548 49),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3531,Z7735,Z3531,Z3531⟩⟩,⟨⟨Z688,(R Z4966 u76 76),Z688,Z688⟩,⟨(R Z1497 u94 94),Z6158,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2814 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩,⟨⟨(R Z915 u114 114),(R Z5180 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u38 Z1875 38),Z6490,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z3025 63),Z7271,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4190,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z978,(R Z5256 u124 124),Z978,Z978⟩,⟨(R u38 Z1937 38),(R Z6574 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u127 Z3162 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4640,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1179 u88 88),(R Z5572 u107 107),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2347 u111 111),(R (R Z6805 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3352,Z7577,Z3352,Z3352⟩⟩,⟨⟨Z483,(R Z4847 u124 124),Z483,Z483⟩,⟨Z1371,Z5982,Z1371,Z1371⟩,⟨Z2645,(R (R Z6975 u70 70) u104 104),Z2645,Z2645⟩,⟨Z3615,Z7768,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5036 u76 76) u106 106) u107 107),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1520,Z6302,Z1520,Z1520⟩,⟨Z2871,(R Z7138 u104 104),Z2871,Z2871⟩,Z3845⟩⟩,⟨⟨⟨Z35,(R Z4286 u106 106),Z35,Z35⟩,⟨Z1016,Z5306,Z1016,Z1016⟩,⟨Z2022,Z6663,Z2022,Z2022⟩,⟨Z3200,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z302 15),(R Z4704 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1282,(R Z5662 u96 96),Z1282,Z1282⟩,⟨(R (R Z2399 u102 102) u106 106),Z6860,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3433,(R Z7642 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z555 79),(R Z4893 u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,(R Z6035 u70 70),Z1402,Z1402⟩,⟨(R u49 Z2718 49),(R Z7000 u70 70),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3651,(R Z7831 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),(R Z5081 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2932 49),(R (R Z7203 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4364 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1071,(R Z5368 u96 96),Z1071,Z1071⟩,⟨Z2109,(R Z6721 u70 70),Z2109,Z2109⟩,⟨(R u63 Z3234 63),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z353,Z4751,Z353,Z353⟩,⟨Z1299,(R (R Z5817 u106 106) u107 107),Z1299,Z1299⟩,⟨(R u113 Z2534 113),(R Z6898 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R Z7689 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4926 u76 76) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z6103,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨Z2781,(R Z7034 u70 70),Z2781,Z2781⟩,Z3721⟩,⟨⟨Z885,(R Z5132 u107 107),Z885,Z885⟩,⟨(R u100 Z1797 100),Z6434,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2987,Z7234,Z2987,Z2987⟩,Z4040⟩⟩,⟨⟨⟨Z141,(R Z4506 u124 124),Z141,Z141⟩,⟨(R Z1102 u24 24),(R Z5514 u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2212 u44 44),(R (R Z6750 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3265 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4797 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1328,(R (R Z5862 u107 107) u124 124),Z1328,Z1328⟩,⟨Z2594,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2594,Z2594⟩,⟨Z3555,(R Z7741 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z693,(R Z4979 u76 76),Z693,Z693⟩,⟨Z1503,(R (R Z6178 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u63 Z2826 63),(R (R Z7094 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩,⟨⟨Z941,(R Z5197 u96 96),Z941,Z941⟩,⟨(R Z1918 u102 102),(R Z6522 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z7277 u104 104),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4225 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z985,(R (R Z5266 u96 96) u124 124),Z985,Z985⟩,⟨(R u38 Z1941 38),Z6587,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3166 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4652 u106 106) u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1257,(R Z5586 u124 124),Z1257,Z1257⟩,⟨Z2355,Z6817,Z2355,Z2355⟩,⟨Z3378,Z7593,Z3378,Z3378⟩⟩,⟨⟨Z502,(R Z4854 u96 96),Z502,Z502⟩,⟨Z1389,Z5994,Z1389,Z1389⟩,⟨(R Z2671 u36 36),(R (R (R Z6985 u70 70) u94 94) u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3619,(R Z7797 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5045 u76 76) u107 107) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1553,Z6318,Z1553,Z1553⟩,⟨Z2896,(R Z7155 u104 104),Z2896,Z2896⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4296,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1021 u88 88),(R Z5329 u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6695,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3208,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z318 15),(R Z4732 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1287,(R Z5693 u107 107),Z1287,Z1287⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z6866 u104 104),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3452,Z7648,Z3452,Z3452⟩⟩,⟨⟨Z576,(R Z4903 u124 124),Z576,Z576⟩,⟨Z1406,(R Z6050 u70 70),Z1406,Z1406⟩,⟨(R u113 Z2732 113),(R Z7010 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3680,Z7850,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z786 79),(R Z5104 u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6390 u24 24) u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2947 113),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4416 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,(R Z5400 u106 106),Z1076,Z1076⟩,⟨(R Z2134 u106 106),(R Z6727 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3241 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z4761 u106 106),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1303,(R (R Z5826 u107 107) u124 124),Z1303,Z1303⟩,⟨(R u113 Z2538 113),(R (R Z6906 u70 70) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,(R Z7706 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z657 79),(R Z4938 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1453,Z6130,Z1453,Z1453⟩,⟨(R (R Z2800 u102 102) u114 114),Z7045,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3735⟩,⟨⟨Z889,(R (R Z5142 u96 96) u107 107),Z889,Z889⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6450 u94 94),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2998,(R Z7247 u94 94),Z2998,Z2998⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4528 u96 96) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z5530 u124 124),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨Z2312,Z6760,Z2312,Z2312⟩,⟨(R u63 Z3273 63),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4818,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1335 u94 94),Z5915,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u49 Z2598 49),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,Z7747,Z3561,Z3561⟩⟩,⟨⟨Z697,(R Z4990 u76 76),Z697,Z697⟩,⟨Z1507,Z6194,Z1507,Z1507⟩,⟨(R u127 Z2840 127),Z7108,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3800⟩,⟨⟨Z952,(R Z5215 u106 106),Z952,Z952⟩,⟨(R u38 Z1925 38),Z6537,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z3094 u44 44),(R (R Z7293 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4254,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R (R Z5292 u106 106) u107 107),Z999,Z999⟩,⟨(R u38 Z1945 38),Z6595,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z3184,Z7447,Z3184,Z3184⟩⟩,⟨⟨(R Z244 u70 70),(R Z4672 u106 106),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1264,(R (R Z5606 u96 96) u124 124),Z1264,Z1264⟩,⟨(R u38 Z2365 38),(R Z6835 u94 94),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3397,(R Z7612 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z510 u106 106),(R Z4876 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1394,Z6014,Z1394,Z1394⟩,⟨(R u100 Z2683 100),(R (R Z6990 u70 70) u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3635,Z7804,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z747 79),Z5061,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6354 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7167,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R Z5341 u96 96),Z1027,Z1027⟩,⟨Z2040,Z6706,Z2040,Z2040⟩,⟨Z3215,(R (R Z7506 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z334 79),(R Z4737 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1291,(R Z5731 u96 96),Z1291,Z1291⟩,⟨(R u49 Z2511 49),Z6881,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3458,Z7659,Z3458,Z3458⟩⟩,⟨⟨(R Z588 u44 44),(R Z4908 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1410,(R Z6067 u70 70),Z1410,Z1410⟩,⟨(R u113 Z2743 113),(R (R Z7016 u70 70) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5113 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,Z6402,Z1712,Z1712⟩,⟨(R u113 Z2956 113),(R (R Z7214 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4450,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1084,(R Z5420 u96 96),Z1084,Z1084⟩,⟨Z2143,Z6731,Z2143,Z2143⟩,⟨(R u127 Z3249 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z406,Z4770,Z406,Z406⟩,⟨Z1307,(R (R Z5838 u106 106) u107 107),Z1307,Z1307⟩,⟨(R u49 Z2544 49),(R (R Z6910 u70 70) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3522,(R (R Z7717 u94 94) u104 104),Z3522,Z3522⟩⟩,⟨⟨Z671,(R (R Z4950 u76 76) u124 124),Z671,Z671⟩,⟨Z1473,Z6139,Z1473,Z1473⟩,⟨(R (R Z2805 u102 102) u114 114),(R (R Z7083 u24 24) u88 88),(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩,Z3741⟩,⟨⟨Z907,(R Z5166 u107 107),Z907,Z907⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z6466 u104 104),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R (R Z3016 u106 106) u114 114),Z7261,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4536 u96 96),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1142,(R Z5539 u96 96),Z1142,Z1142⟩,⟨Z2326,Z6785,Z2326,Z2326⟩,⟨Z3317,(R (R Z7553 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z459,Z4823,Z459,Z459⟩,⟨(R Z1339 u94 94),(R Z5955 u70 70),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u113 Z2622 113),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3591,Z7756,Z3591,Z3591⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1511,(R Z6206 u104 104),Z1511,Z1511⟩,⟨(R u127 Z2849 127),Z7117,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩,⟨⟨Z965,(R Z5224 u96 96),Z965,Z965⟩,⟨(R u38 Z1929 38),Z6547,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z3126 63),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4184 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z972,(R Z5245 u124 124),Z972,Z972⟩,⟨(R u38 Z1934 38),Z6566,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3152 127),(R Z7355 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z194,(R Z4624 u106 106),Z194,Z194⟩,⟨Z1171,(R Z5567 u106 106),Z1171,Z1171⟩,⟨(R Z2343 u111 111),(R (R Z6802 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3326,(R (R Z7564 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨Z478,Z4837,Z478,Z478⟩,⟨Z1364,(R (R Z5974 u24 24) u88 88),Z1364,Z1364⟩,⟨(R u113 Z2634 113),(R Z6972 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3604,Z7765,Z3604,Z3604⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5011 u76 76) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1516,(R (R Z6238 u24 24) u88 88),Z1516,Z1516⟩,⟨Z2860,Z7134,Z2860,Z2860⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4270 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1010,(R (R Z5301 u107 107) u124 124),Z1010,Z1010⟩,⟨Z2001,(R Z6638 u104 104),Z2001,Z2001⟩,⟨Z3196,(R (R Z7489 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u38 Z263 38),(R Z4690 u107 107),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1274,(R (R Z5656 u96 96) u106 106),Z1274,Z1274⟩,⟨(R u112 Z2378 112),Z6846,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3418,(R Z7633 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z525 15),(R Z4889 u107 107),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1399,(R Z6030 u70 70),Z1399,Z1399⟩,⟨(R u49 Z2706 49),(R Z6997 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3644,(R Z7822 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z758,Z5072,Z758,Z758⟩,⟨Z1629,(R (R Z6366 u24 24) u88 88),Z1629,Z1629⟩,⟨(R u49 Z2917 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4348 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1057,Z5362,Z1057,Z1057⟩,⟨Z2104,(R Z6718 u70 70),Z2104,Z2104⟩,⟨(R Z3227 u94 94),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4744 u76 76) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1296,(R (R (R Z5741 u96 96) u107 107) u124 124),Z1296,Z1296⟩,⟨(R u113 Z2531 113),(R Z6891 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3467,(R Z7672 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z622 15),(R Z4921 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1422,(R Z6091 u70 70),Z1422,Z1422⟩,⟨(R u38 Z2767 38),(R Z7024 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5125 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1787 u36 36),Z6414,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2968,(R Z7227 u94 94),Z2968,Z2968⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4488 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,(R (R Z5462 u96 96) u124 124),Z1095,Z1095⟩,⟨Z2154,Z6744,Z2154,Z2154⟩,⟨(R u127 Z3257 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4785,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1322,(R (R Z5855 u107 107) u124 124),Z1322,Z1322⟩,⟨(R u49 Z2549 49),(R (R Z6935 u70 70) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z7737,Z3536,Z3536⟩⟩,⟨⟨Z689,(R (R Z4968 u76 76) u96 96),Z689,Z689⟩,⟨Z1499,Z6159,Z1499,Z1499⟩,⟨(R u63 Z2815 63),(R (R Z7089 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3771⟩,⟨⟨Z917,(R (R Z5181 u107 107) u124 124),Z917,Z917⟩,⟨Z1887,(R Z6494 u94 94),Z1887,Z1887⟩,⟨(R u63 Z3037 63),(R Z7272 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4192,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z979,Z5257,Z979,Z979⟩,⟨(R u38 Z1938 38),Z6578,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z3163 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4644 u124 124),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),(R (R Z5575 u107 107) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,(R Z6811 u104 104),Z2348,Z2348⟩,⟨Z3355,(R Z7579 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z484,Z4848,Z484,Z484⟩,⟨Z1376,(R Z5986 u94 94),Z1376,Z1376⟩,⟨Z2647,(R Z6978 u70 70),Z2647,Z2647⟩,⟨Z3616,Z7770,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1523,(R Z6307 u94 94),Z1523,Z1523⟩,⟨(R Z2883 u24 24),Z7146,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4288 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1017 u88 88),(R Z5310 u124 124),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6667,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3201,(R (R Z7495 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z308 15),Z4706,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1283,(R Z5681 u107 107),Z1283,Z1283⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6861,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3434,Z7644,Z3434,Z3434⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4896 u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1403,(R Z6042 u70 70),Z1403,Z1403⟩,⟨(R u49 Z2719 49),(R Z7006 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,(R Z7832 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z763 15),(R Z5082 u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2940 113),(R (R (R Z7204 u24 24) u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4366,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1072,(R Z5370 u96 96),Z1072,Z1072⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6722 u70 70),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u63 Z3235 63),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z366,Z4754,Z366,Z366⟩,⟨Z1300,(R (R Z5821 u106 106) u124 124),Z1300,Z1300⟩,⟨(R u113 Z2535 113),(R Z6900 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,(R (R Z7690 u94 94) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4930 u76 76) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R Z6114 u24 24) u88 88),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2783,(R Z7035 u70 70),Z2783,Z2783⟩,Z3722⟩,⟨⟨Z886,Z5135,Z886,Z886⟩,⟨(R u100 Z1798 100),Z6438,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2989,Z7237,Z2989,Z2989⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4508 u124 124),Z146,Z146⟩,⟨Z1109,(R Z5519 u124 124),Z1109,Z1109⟩,⟨(R Z2214 u44 44),(R Z6753 u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3268 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,(R Z5879 u70 70),Z1329,Z1329⟩,⟨(R u49 Z2595 49),(R (R (R (R Z6948 u24 24) u70 70) u88 88) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3557,Z7742,Z3557,Z3557⟩⟩,⟨⟨Z694,(R (R Z4980 u76 76) u96 96),Z694,Z694⟩,⟨Z1504,Z6182,Z1504,Z1504⟩,⟨Z2829,(R Z7100 u104 104),Z2829,Z2829⟩,Z3794⟩,⟨⟨Z948,Z5200,Z948,Z948⟩,⟨(R Z1919 u102 102),(R Z6530 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3073,Z7287,Z3073,Z3073⟩,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4246 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z986,(R Z5267 u96 96),Z986,Z986⟩,⟨(R u38 Z1942 38),Z6590,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3175,(R (R Z7409 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z237 65),(R Z4656 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,(R (R Z5601 u96 96) u106 106),Z1259,Z1259⟩,⟨(R u38 Z2356 38),Z6821,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3392,Z7595,Z3392,Z3392⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4856 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1390,Z5995,Z1390,Z1390⟩,⟨(R Z2672 u36 36),(R (R Z6986 u70 70) u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3620,(R Z7799 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5046 u76 76) u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6338,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2906 u104 104),(R Z7157 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4302,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1022 u88 88),(R Z5333 u106 106),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2029 u111 111),Z6698,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3209,(R (R Z7502 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z320 15),(R Z4733 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,(R (R Z5725 u96 96) u106 106),Z1288,Z1288⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6870,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨Z3454,Z7651,Z3454,Z3454⟩⟩,⟨⟨Z579,(R Z4904 u76 76),Z579,Z579⟩,⟨Z1407,(R Z6061 u70 70),Z1407,Z1407⟩,⟨(R u113 Z2733 113),(R Z7012 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3682,Z7851,Z3682,Z3682⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5108 u106 106),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6394 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2952 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4418,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1081,(R Z5405 u107 107),Z1081,Z1081⟩,⟨(R Z2135 u107 107),(R Z6728 u70 70),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3242 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),(R Z4762 u107 107),(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1304,(R Z5827 u107 107),Z1304,Z1304⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6907 u70 70),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3506,(R Z7711 u94 94),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z658 79),(R Z4940 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1454,Z6134,Z1454,Z1454⟩,⟨(R Z2801 u114 114),(R Z7046 u104 104),(R Z2801 u114 114),(R Z2801 u114 114)⟩,Z3737⟩,⟨⟨Z901,(R Z5145 u96 96),Z901,Z901⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6454,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),Z7249,(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4530 u96 96) u107 107),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R (R Z1128 u70 70) u88 88) u94 94),Z5531,(R (R (R Z1128 u70 70) u88 88) u94 94),(R (R (R Z1128 u70 70) u88 88) u94 94)⟩,⟨Z2316,Z6762,Z2316,Z2316⟩,⟨(R u127 Z3292 127),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4819 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1336 u94 94),Z5919,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u49 Z2608 49),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3575,(R Z7752 u104 104),Z3575,Z3575⟩⟩,⟨⟨Z704,(R (R Z4991 u76 76) u96 96),Z704,Z704⟩,⟨Z1508,Z6199,Z1508,Z1508⟩,⟨(R u127 Z2841 127),Z7109,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3810⟩,⟨⟨Z960,(R Z5220 u124 124),Z960,Z960⟩,⟨(R u38 Z1926 38),Z6538,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z3096 u44 44),(R Z7296 u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1000,(R Z5293 u106 106),Z1000,Z1000⟩,⟨(R u38 Z1949 38),Z6598,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z3188,Z7449,Z3188,Z3188⟩⟩,⟨⟨(R u38 Z251 38),(R Z4674 u107 107),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1265,(R Z5607 u96 96),Z1265,Z1265⟩,⟨(R u38 Z2366 38),(R Z6837 u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3399,(R Z7614 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4877 u107 107),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1395,Z6018,Z1395,Z1395⟩,⟨(R u100 Z2692 100),(R (R Z6991 u70 70) u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3637,Z7807,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z748 79),(R Z5062 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7169,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4326 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1048,(R Z5350 u124 124),Z1048,Z1048⟩,⟨(R u38 Z2046 38),Z6710,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3217,(R (R Z7508 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z335 79),(R Z4738 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1292,(R (R (R Z5732 u96 96) u106 106) u107 107),Z1292,Z1292⟩,⟨(R u49 Z2515 49),Z6883,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7660 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z590 u44 44),(R Z4909 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1411,(R Z6070 u70 70),Z1411,Z1411⟩,⟨(R u113 Z2744 113),(R (R Z7018 u70 70) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5114,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1736 u36 36),(R Z6405 u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2958 113),Z7215,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4466,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1085,(R Z5424 u106 106),Z1085,Z1085⟩,⟨Z2144,(R (R Z6734 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3250 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4773 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1308,(R (R Z5840 u106 106) u107 107),Z1308,Z1308⟩,⟨(R u49 Z2545 49),(R Z6913 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R Z7722 u94 94),Z3525,Z3525⟩⟩,⟨⟨Z676,(R Z4951 u76 76),Z676,Z676⟩,⟨(R Z1494 u94 94),(R Z6142 u104 104),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2806,(R (R (R Z7084 u24 24) u88 88) u94 94),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R Z912 u114 114),(R (R Z5172 u106 106) u107 107),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6470,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),(R Z7265 u104 104),(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩,(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4544 u96 96),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1148,(R (R Z5540 u96 96) u124 124),Z1148,Z1148⟩,⟨Z2327,Z6789,Z2327,Z2327⟩,⟨Z3318,(R (R Z7556 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z463,(R Z4824 u124 124),Z463,Z463⟩,⟨(R Z1340 u94 94),Z5958,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u113 Z2623 113),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3593,Z7757,Z3593,Z3593⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R (R Z5006 u76 76) u96 96) u107 107),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1512,Z6211,Z1512,Z1512⟩,⟨(R u127 Z2850 127),(R Z7120 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3826⟩,⟨⟨Z966,(R Z5228 u106 106),Z966,Z966⟩,⟨(R u38 Z1930 38),Z6555,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u63 Z3127 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4164 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21790 ok21790)
